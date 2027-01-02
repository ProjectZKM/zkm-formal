"""Check the execution adapters with freshly regenerated machine relations."""
from hashlib import sha256
import os
import shutil
import subprocess
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
from contextlib import ExitStack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from vm import ROOT, audit
from sources import PINS, require

# Manual ABI model in tests/Execution/Runtime.lean. The existing Syscall
# checker separately pins halt.rs and commit.rs on the executor side.
ENTRYPOINT = {
    "lib.rs": "83bdfcbc3b35b7fe36e636039dd09ea70c21e9f39a49451eddeb55b7791dd530",
    "syscalls/mod.rs": "b5ab4da844ec66e012128f2e2f691b95b7612afd3dd7087f06ebda04d3faa35f",
    "syscalls/halt.rs": "c58b43dff2db7f91384b048e00152fcc178ada189e299fe5ac8f47ecdc5e13c6",
}

PROOFS = {
    "Memory": ("Bus", {"ZirenDet.Bridge.Memory." + n for n in ("sent_origin", "supplies_reads")}),
    "Step": ("Operands", {"ZirenDet.Step.register_reads", "ZirenDet.Step.word_reads"}),
    "Receivers": ("Linux", {"ZirenDet.Receivers.linux_reads"}),
}


def runtime_sources(stage):
    """Compare the reviewed guest interface against Step's verified archive."""
    repo = stage / ("Ziren-" + PINS["ProjectZKM/Ziren"]["rev"])
    for name, expected in ENTRYPOINT.items():
        source = repo / "crates/zkvm/entrypoint/src" / name
        require(sha256(source.read_bytes()).hexdigest() == expected,
                f"Review the syscall_halt model against {source.relative_to(repo)}")
    print("PASS reviewed syscall_halt sources, loop sizes and call numbers")


def adapter(component, stage):
    module, expected = PROOFS[component]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    audit(stage, env, HERE / f"{module}.lean", expected)


def history():
    audit(ROOT, os.environ, "tests/Execution/History.lean",
          {"Formal.supplies_reads", "Lib.Memory.read_tuple"})


def main():
    history()
    with ExitStack() as stack:
        stages, runners = {}, {}
        for component in PROOFS:
            path = HERE.parent / component / "check.py"
            # Each staged component owns a different module named interactions.
            sys.modules.pop("interactions", None)
            runner = runners[component] = runpy.run_path(str(path))
            stage = stages[component] = Path(stack.enter_context(TemporaryDirectory(dir=ROOT / ".work")))
            runner["check"](stage, *([] if component == "Memory" else [False]))
            adapter(component, stage)
        step = stages["Step"]
        runtime_sources(step)
        combine(step, stages["Receivers"], runners["Receivers"]["syscall"])
        successors(step, runners["Step"]["ROWS"])


def combine(step, receivers, syscall):
    """Rebuild the required receiver imports in the Step environment."""
    target = Path("Projects/Ziren/ZkmCoreMachine/Receivers/Compose")
    missing = []
    for module in syscall.closure(receivers, [target, target.parent.parent / "Syscall/Examples"]):
        src, dest = (d / f"{module}.lean" for d in (receivers, step))
        if dest.exists():
            if src.read_bytes() != dest.read_bytes():
                raise ValueError(f"Conflicting staged sources for {module}")
        else:
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src, dest)
        if not dest.with_suffix(".olean").exists():
            missing.append(module)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(step), os.environ["LEAN_PATH"])))
    syscall.alu.compile(step, env, missing)


def successors(stage, rows):
    from dispatch import assemble, NAMES
    path = stage / "Successors.lean"
    # The staged Projects root shadows the Lake build. Make the disjoint
    # recursion subtrees visible to the composition theorem.
    built = ROOT / ".lake/build/lib/lean/Projects"
    for name in ("ZkmRecursionCircuit", "ZkmRecursionCore"):
        link = stage / "Projects/Ziren" / name
        if not link.exists():
            link.symlink_to(built / "Ziren" / name, target_is_directory=True)
    imp, body = (ROOT / "tests/Execution/Join.lean").read_text().split("\n", 1)
    path.write_text(imp + "\n" + assemble(rows) + "\n" + body)
    names = {*NAMES, "successor", "unique_step", *(op + "_exists" for op in rows)}
    expected = {"ZirenDet.Step." + name for name in names}
    expected.update("ZirenDet.Receivers." + n for n in ("receiver_sound", "response", "finish_at", "mixed_shard"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    expected.update("ZirenDet.Receivers." + n for n in
                    ("checked_fragment", "mixed_next", "hardware_refines", "seal_eq"))
    expected.update("Composition.Ziren.Execution." + n for n in
                    ("fragment", "published_fields", "execution_root"))
    expected.add("ZirenDet.accepted_ziren")
    audit(stage, env, path, expected)
    # Build the checked statements as ordinary Lean modules. The last audit
    # follows their proof dependencies all the way through the two nonempty examples.
    for module in ("Experiment", "Verifier", "Singleton", "Successors"):
        if module != "Successors":
            shutil.copyfile(ROOT / f"tests/Execution/{module}.lean", stage / f"{module}.lean")
        subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"],
                       cwd=stage, env=env, check=True)
    for module, names in (
        ("Boundary", {"ZirenDet.Receivers." + name for name in
                      ("plain_refines", "link_frames", "delay_required", "boot_frame", "terminal_pc")} |
         {"Formal.Execution.accepted_path", "Composition.Ziren.Execution.execution_path"}),
        ("Journal", {"ZirenDet.Receivers." + name for name in
                     ("events_of_run", "writes_of_events", "called", "events_sealed")} |
         {"ZirenDet.accepted_program"}),
        ("Idle", {"ZirenDet.Receivers." + name for name in
                  ("active_endpoints", "resume_joint", "resume_boot", "resume_refines")}),
        ("Runtime", {"ZirenDet.Receivers.halt_last", "ZirenDet.accepted_runtime"} |
         {"ZirenDet.Receivers.Suffix." + name for name in ("length", "quiet", "checked")}),
        ("Halt", {"ZirenDet.Sample." + name for name in (
            "acceptance", "write_controls", "plain_acceptance", "missing_commit", "runtime_controls")}),
    ):
        shutil.copyfile(ROOT / f"tests/Execution/{module}.lean", stage / f"{module}.lean")
        audit(stage, env, f"{module}.lean", names)
        subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"],
                       cwd=stage, env=env, check=True)
    audit(stage, env, ROOT / "tests/Execution/Guest.lean", {
        "ZirenDet.GuestExample." + name for name in (
            "stepCheck_all", "finish_check", "decoded", "call_air", "call_reads", "alu_air",
            "safe", "bus_ok", "count_accesses", "checked", "supplied", "value_at",
            "accepted_call", "network", "inputs", "determined", "change_ok", "front",
            "norm", "projection", "identified", "reads", "reject_changes", "binding", "acceptance",
        )
    })


if __name__ == "__main__":
    main()
