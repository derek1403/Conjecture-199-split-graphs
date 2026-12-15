"""Run under an environment with Lean 4.33.1 and the pinned Mathlib on LEAN_PATH."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import re

stages = {
    "A": ["A", "Finite"],
    "B": ["B", "Counts"],
    "C": ["Exchange", "Distances", "Ends"],
    "D": ["Initial", "Main", "Theorem"],
    "E": ["Closure", "Hall", "Lower", "Upper", "Final", "Audit"],
}

if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    env = os.environ.copy()
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="split199-") as out:
        env["LEAN_PATH"] = os.pathsep.join([out, env.get("LEAN_PATH","")])
        for stage, modules in stages.items():
            for module in modules:
                print("Checking", stage, module, flush=True)
                src = root / (module + ".lean")
                if re.search(r"\b(sorry|admit|axiom|native_decide)\b",src.read_text(encoding="utf8")):
                    raise RuntimeError(f"Review placeholder or unapproved declaration in {src}")
                result = subprocess.run(
                    ["lean", "-o", str(Path(out)/(module+".olean")), src.name],
                    env=env, cwd=root, encoding="utf8", stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                print(result.stdout, end="")
                result.check_returncode()
                if "sorryAx" in result.stdout:
                    raise RuntimeError("unexpected placeholder in dependencies")
        print("All modules compiled.")



