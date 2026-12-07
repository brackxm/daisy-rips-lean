"""Regression checks for the maintained Lean license coverage."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_lean_layout import LEAN_LICENSE_HEADER, check


class LeanLicenseChecks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.work = root / "lean"
        self.work.mkdir()
        self.license = root / "LICENSE"
        license_source = Path(__file__).resolve().parents[1] / "LICENSE"
        self.license.write_bytes(license_source.read_bytes())
        for name in ("DaisyRips.lean", "lakefile.lean"):
            (self.work / name).write_bytes(LEAN_LICENSE_HEADER)
        (self.work / "AxiomAudit.lean").write_bytes(LEAN_LICENSE_HEADER + b"import DaisyRips\n")
        work_override = patch.dict(check.__globals__, {"WORK": self.work})
        work_override.start()
        self.addCleanup(work_override.stop)

    def test_empty_license_is_rejected(self):
        self.license.write_text("  \n")
        with self.assertRaisesRegex(SystemExit, "Missing or empty Apache 2.0 license"):
            check()

    def test_incomplete_nonempty_license_is_rejected(self):
        self.license.write_bytes(self.license.read_bytes().split(b"END OF TERMS AND CONDITIONS")[0])
        with self.assertRaisesRegex(SystemExit, "Incorrect Apache 2.0 license text"):
            check()

    def test_crlf_checkout_preserves_license_and_headers(self):
        for path in [self.license, *self.work.glob("*.lean")]:
            path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
        with redirect_stdout(StringIO()):
            check()

    def test_additional_top_level_source_requires_header(self):
        path = self.work / "Additional.lean"
        body = b"def exampleValue := 1\n"
        path.write_bytes(body)
        with self.assertRaisesRegex(SystemExit, "Missing Lean copyright and license header: .*Additional"):
            check()

        path.write_bytes(LEAN_LICENSE_HEADER + body)
        with redirect_stdout(StringIO()):
            check()

    def test_duplicate_header_is_rejected(self):
        (self.work / "DaisyRips.lean").write_bytes(LEAN_LICENSE_HEADER * 2)
        with self.assertRaisesRegex(SystemExit, "Duplicate Lean copyright and license header"):
            check()

    def test_colliding_module_paths_cannot_hide_a_file(self):
        nested = self.work / "DaisyRips/Example/Term.lean"
        nested.parent.mkdir(parents=True)
        nested.write_bytes(LEAN_LICENSE_HEADER)
        dotted = self.work / "DaisyRips/Example.Term.lean"
        dotted.write_text("def exampleValue := 1\n")
        with self.assertRaisesRegex(SystemExit, r"Multiple Lean paths resolve to DaisyRips\.Example\.Term"):
            check()

    def test_historical_source_is_excluded(self):
        evidence = self.work / "evidence"
        evidence.mkdir()
        (evidence / "Historical.lean").write_text("-- Historical source\n")
        with redirect_stdout(StringIO()):
            check()

    def test_legacy_flat_import_is_rejected(self):
        (self.work / "DaisyRips.lean").write_bytes(
            LEAN_LICENSE_HEADER + b"import DaisyRipsActive\n"
        )
        with self.assertRaisesRegex(SystemExit, "Legacy flat import .*DaisyRipsActive"):
            check()

    def test_missing_lakefile_has_clear_diagnostic(self):
        (self.work / "lakefile.lean").unlink()
        with self.assertRaisesRegex(SystemExit, "Missing Lean source: .*lakefile"):
            check()

    def comparator_sources(self):
        directory = self.work / "Comparator"
        directory.mkdir()
        target = "Comparator.DaisyRips.testResult"
        original = "@_root_.DaisyRips.testResult"
        for name, body in (("Challenge", ": True := sorry"),
                           ("Solution", f": type_of% {original} := {original}")):
            imports = b"import AxiomAudit\n" if name == "Solution" else b""
            (directory / f"{name}.lean").write_bytes(
                LEAN_LICENSE_HEADER + imports + f"theorem {target} {body}\n".encode()
            )
        audit = self.work / "AxiomAudit.lean"
        with audit.open("ab") as output:
            output.write(b"#print axioms DaisyRips.testResult\n")
        config = self.work / "comparator.json"
        config.write_text(json.dumps({
            "challenge_module": "Comparator.Challenge",
            "solution_module": "Comparator.Solution",
            "theorem_names": [target],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        }))
        return config

    def test_comparator_must_stay_out_of_production_imports(self):
        self.comparator_sources()
        umbrella = self.work / "DaisyRips.lean"
        umbrella.write_bytes(LEAN_LICENSE_HEADER + b"/- import Comparator.Challenge -/\n")
        with redirect_stdout(StringIO()):
            check()
        imports = (
            b"import Comparator.Challenge\n",
            b"module\n  public meta import /- /- nested -/ comment -/\n  all Comparator.Challenge\n",
        )
        for header in imports:
            with self.subTest(header=header):
                umbrella.write_bytes(LEAN_LICENSE_HEADER + header)
                with self.assertRaisesRegex(SystemExit, "Comparator challenge must be isolated"):
                    check()

    def test_comparator_challenge_requires_an_independent_statement(self):
        self.comparator_sources()
        path = self.work / "Comparator/Challenge.lean"
        path.write_text(path.read_text().replace(": True", ": type_of% @_root_.DaisyRips.testResult"))
        with self.assertRaisesRegex(SystemExit, "must state its type independently"):
            check()

    def test_comparator_solution_must_use_the_named_production_proof(self):
        self.comparator_sources()
        path = self.work / "Comparator/Solution.lean"
        path.write_text(path.read_text().replace(":= @_root_.DaisyRips.testResult", ":= True.intro"))
        with self.assertRaisesRegex(SystemExit, "must use the type and proof of DaisyRips.testResult"):
            check()

    def test_comparator_rejects_a_stale_target_list(self):
        path = self.comparator_sources()
        config = json.loads(path.read_text())
        config["theorem_names"].clear()
        path.write_text(json.dumps(config))
        with self.assertRaisesRegex(SystemExit, "Comparator theorem lists must match"):
            check()

    def test_comparator_builds_axiom_audit(self):
        self.comparator_sources()
        solution = self.work / "Comparator/Solution.lean"
        solution.write_text(solution.read_text().replace("import AxiomAudit\n", ""))
        with self.assertRaisesRegex(SystemExit, "Comparator.Solution must import AxiomAudit"):
            check()

    def test_axiom_audit_reaches_production_modules_transitively(self):
        module = self.work / "DaisyRips/Example.lean"
        module.parent.mkdir()
        module.write_bytes(LEAN_LICENSE_HEADER)
        with self.assertRaisesRegex(SystemExit, r"AxiomAudit.lean must reach.*DaisyRips\.Example"):
            check()

        (self.work / "DaisyRips.lean").write_bytes(LEAN_LICENSE_HEADER + b"import DaisyRips.Example\n")
        with redirect_stdout(StringIO()):
            check()
