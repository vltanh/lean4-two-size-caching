"""Synchronize the standalone statements and check their Comparator names."""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "Palomar"
LIB = ROOT / "TwoSizeCaching"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    solution = (PALOMAR / "Solution.lean").read_text()
    results = solution[solution.index("open TwoSizeCaching List") :]
    statements = re.sub(r"(?m)^  exact TwoSizeCaching\..*$", "  sorry", results)
    names = ["Caching." + t for t in re.findall(r"(?m)^theorem (\w+)", results)]
    if statements.count("  sorry") != len(names) or len(set(names)) != len(names):
        raise SystemExit("Expected a separate direct proof for each statement")
    challenge = (LIB / "Defs.lean").read_text() + "\n" + statements
    config = {
        "challenge_module": "Palomar.Challenge",
        "solution_module": "Palomar.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    for filename, content in [
        ("Challenge.lean", challenge),
        ("comparator.json", json.dumps(config, indent=2) + "\n"),
    ]:
        path = PALOMAR / filename
        if args.write:
            path.write_text(content)
        elif path.read_text() != content:
            raise SystemExit(f"{filename} differs from the library or Solution")
    if args.write:
        return
    audit = (ROOT / "scripts" / "Audit.lean").read_text()
    modules = {
        str(p.relative_to(ROOT).with_suffix("")).replace("/", ".")
        for p in LIB.rglob("*.lean")
    }
    expected = modules | {"Palomar.Solution", "TwoSizeCaching"}
    if set(re.findall(r"(?m)^import all (.+)$", audit)) != expected:
        raise SystemExit("Check the module list in scripts/Audit.lean")
    checked = (ROOT / ".lake" / "compared.txt").read_text().splitlines()
    if sorted(names) != sorted(checked):
        raise SystemExit("Compared names differ from the Lean axiom audit")
    metadata = (PALOMAR / "formalization.yaml").read_text()
    if re.findall(r"(?m)^ +lean: (Caching\.\w+)$", metadata) != names:
        raise SystemExit("Comparison targets differ from metadata alignment")
    results_doc = (ROOT / "docs" / "results.md").read_text()
    readme = (ROOT / "README.md").read_text()
    for name in names:
        if f"`{name}`" not in results_doc or f"`{name.split('.')[1]}`" not in readme:
            raise SystemExit(f"Missing result entry for {name}")
    for page in [ROOT / "README.md", *(ROOT / "docs").rglob("*.md")]:
        for link in re.findall(r"\]\(([^()\s]+)\)", page.read_text()):
            if "://" not in link and not (page.parent / link.split("#")[0]).exists():
                raise SystemExit(f"Broken relative link in {page.name}: {link}")
    print("Challenge and Comparator statements agree with the library and Solution.")


if __name__ == "__main__":
    main()
