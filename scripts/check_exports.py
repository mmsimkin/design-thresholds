# SPDX-License-Identifier: Apache-2.0
"""Compare a trusted local build and replay its exact Solution export.

Run from the repository root after lake build, with Python 3.11 or later.
The output directory must be new. It retains the exports and Comparator report.
This diagnostic uses local artifacts and cannot certify Palomar's isolation.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import subprocess


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def dependency_paths(root, prefix):
    """Use only Lean, Mathlib and the package revisions in Mathlib's own manifest."""
    packages = root / ".lake/packages"
    mathlib = packages / "mathlib"
    if (mathlib / "lean-toolchain").read_text().strip() != (root / "lean-toolchain").read_text().strip():
        raise SystemExit("Lean and Mathlib toolchains differ")

    def revisions(project):
        return {p["name"]: (p["url"], p["rev"]) for p in read_json(project / "lake-manifest.json")["packages"]}

    expected = revisions(root)
    if expected["mathlib"][0].removesuffix(".git") != "https://github.com/leanprover-community/mathlib4":
        raise SystemExit("Unexpected Mathlib origin")
    if {k: v for k, v in expected.items() if k != "mathlib"} != revisions(mathlib):
        raise SystemExit("Expected exactly Mathlib and its pinned dependencies")
    paths = [prefix / "lib/lean"]
    for name in sorted(expected, key=str.lower):
        package = packages / name
        actual = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"], text=True)
        if actual.strip() != expected[name][1]:
            raise SystemExit(f"Wrong revision for {name}")
        library = package / ".lake/build/lib/lean"
        if library.is_dir():
            paths.append(library)
    return paths


def targets(prefix, config):
    """Follow the target order in Lake.CLI.Check.compareIt for Lean 4.37.1."""
    source = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text(encoding="utf-8")
    block = source.split("def primitiveTargets :", 1)[1].split("def builtinTargets", 1)[0]
    primitive = re.findall(r"\x60\x60([\w.]+)", re.sub(r"--.*", "", block))
    if len(primitive) != 26 or len(set(primitive)) != 26:
        raise SystemExit("Unexpected primitive targets in this Lean release")
    legal = config["permitted_axioms"]
    if not config["theorem_names"] or set(legal) != {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit("Expected the three standard axioms and at least one theorem")
    return ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *config["theorem_names"],
            *legal, *primitive, *config.get("definition_names", [])]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New directory for exports and reports")
    parser.add_argument("--challenge-only", action="store_true", help="Stop after the independent Challenge export")
    parser.add_argument("--trusted-local", action="store_true",
                        help="Allow Comparator on trusted exports without Linux bubblewrap")
    args = parser.parse_args()
    root = Path.cwd()
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    bins = prefix / "bin"
    paths = dependency_paths(root, prefix)
    config = read_json(root / "comparator.json")
    names = targets(prefix, config)
    output = args.output.resolve()
    output.mkdir()
    scratch = output / "judge"
    scratch.mkdir()
    env = {"HOME": str(scratch), "TMPDIR": str(scratch), "LEAN_ABORT_ON_PANIC": "1",
           "PATH": os.pathsep.join((str(bins), "/usr/bin", "/bin")), "LC_ALL": "C"}
    print("Compared theorems:", *config["theorem_names"], flush=True)

    def export(module, libraries, dest):
        local = dict(env, LEAN_PATH=os.pathsep.join(map(str, libraries)))
        with dest.open("xb") as stream:
            subprocess.run([bins / "leanexport", module, "--", *names], cwd=scratch, env=local,
                           stdout=stream, check=True)
        print(dest.name, dest.stat().st_size, "bytes, SHA-256", digest(dest), flush=True)

    # Compile the original Challenge under a fresh output alias. Neither the
    # project's Lake configuration nor its proof modules supply the statement.
    source = root.joinpath(*config["challenge_module"].split(".")).with_suffix(".lean")
    alias = "PalomarCanonical" + secrets.token_hex(12)
    (output / alias).mkdir()
    olean = output / alias / "Challenge.olean"
    subprocess.run([bins / "lean", "-o", olean, source], cwd=root, check=True,
                   env=dict(env, LEAN_PATH=os.pathsep.join(map(str, paths))))
    config["challenge_module"] = alias + ".Challenge"
    challenge = output / "Challenge.export"
    export(config["challenge_module"], [output, *paths], challenge)
    if args.challenge_only:
        return

    solution = output / "Solution.export"
    export(config["solution_module"], [*paths, root / ".lake/build/lib/lean"], solution)
    # Judge precomputed streams only. Replay both independent kernels separately.
    config.pop("enable_nanoda", None)
    config["external_kernels"] = {}
    judge_config = output / "comparator.json"
    judge_config.write_text(json.dumps(config))
    cmd = [bins / "lake", "comparator", "--json", "--config", judge_config,
           "--challenge-from-export", challenge, "--solution-from-export", solution]
    if args.trusted_local:
        cmd.append("--inadvisably-no-sandbox")
        print("Local diagnostics only. Comparator will read trusted exports without bubblewrap.", flush=True)
    report = output / "report.json"
    with report.open("xb") as stream:
        subprocess.run(cmd, cwd=scratch, env=env, stdout=stream, check=True)
    verdict = read_json(report)
    print("Comparator and Lean kernel:", verdict["judgement"], "sandboxed:", verdict["sandboxed"], flush=True)
    if verdict["judgement"] != "accepted":
        raise SystemExit(f"See {report} for the failed step")
    subprocess.run([bins / "con-ron", "--jobs=2", "--verified", solution],
                   cwd=scratch, env=env, check=True)
    print("con-ron passed", flush=True)
    nanoda = output / "nanoda.json"
    nanoda.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(solution),
        "permitted_axioms": config["permitted_axioms"], "unpermitted_axiom_hard_error": False,
        "num_threads": 4, "nat_extension": True, "string_extension": True,
    }))
    subprocess.run([bins / "nanoda_bin", nanoda], cwd=scratch, env=env, check=True)
    print("NanoDa passed", flush=True)


if __name__ == "__main__":
    main()
