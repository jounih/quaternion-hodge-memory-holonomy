"""Replay the bundled Lean certificates and regenerate the published figures."""
import os
import subprocess
import tempfile
from pathlib import Path
from generate_figures import generate

HERE = Path(__file__).resolve().parent

def main():
    from revision_evidence import revision_tex
    if revision_tex() != (HERE / "revision_measurements.tex").read_text():
        raise ValueError("Digit and model audit tables differ from the observations")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = {**os.environ, "ELAN_TOOLCHAIN": "leanprover/lean4:v4.36.0", "LEAN_PATH": tmp}
        for source in sorted([*HERE.glob("*.lean"), *(HERE / "lean").glob("*.lean")]):
            local = work / source.name
            local.write_bytes(source.read_bytes())
            subprocess.run(["lean", "-DwarningAsError=true", "-o", source.stem + ".olean", source.name], cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", "--fresh", source.stem], cwd=work, env=env, check=True)
        from evidence import replay
        generate(replay(), work)
        for output in work.glob("*.pdf"):
            if output.read_bytes() != (HERE / output.name).read_bytes():
                raise ValueError(f"Regenerated figure differs: {output.name}")

if __name__ == "__main__":
    main()
