#!/usr/bin/env python3
"""Audit QuantumImmanantPetz and replay one export in three independent checkers.

Static mode inspects source text only. It runs no executable, writes no
kernel reports and makes no assertion about elaboration or paper coverage.
"""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "QuantumImmanantPetz"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern|"
    r"if_pos|if_neg|dif_pos|dif_neg|dite_cond_eq_true|run_tac|run_cmd|ofReduceBool|"
    r"ofReduceNat|exact\?|admitAx|unreachable!)\b|set_option\s+linter\.|"
    r"\bSum\.noConfusion\b|\bFinset\.prod_le_prod\b"
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

HEADLINE_TARGETS = [
    "QuantumImmanantPetz.petz_data_processing",
    "QuantumImmanantPetz.petz_root_transfer",
    "QuantumImmanantPetz.overlap_permanent_monotone",
    "QuantumImmanantPetz.exact_repeated_permanent",
    "QuantumImmanantPetz.mixture_petz_at_equality",
    "QuantumImmanantPetz.classical_sqrt_recovery",
    "QuantumImmanantPetz.classical_sqrt_optimal",
    "QuantumImmanantPetz.fixed_graph_detection",
    "QuantumImmanantPetz.unrestricted_coverage",
    "QuantumImmanantPetz.symmetric_immanant_real",
    "QuantumImmanantPetz.immanant_increase_iff",
    "QuantumImmanantPetz.quantum_residual",
    "QuantumImmanantPetz.simultaneous_weighted",
    "QuantumImmanantPetz.balanced_port_probability",
    "QuantumImmanantPetz.triad_phase_criterion",
    "QuantumImmanantPetz.path_control",
    "QuantumImmanantPetz.simultaneous_eighth",
    "QuantumImmanantPetz.directed_immanant_real",
    "QuantumImmanantPetz.abelian_orbit_test",
    "QuantumImmanantPetz.normal_degree_test",
    "QuantumImmanantPetz.normal_character_formula",
    "QuantumImmanantPetz.four_state_obstruction",
    "QuantumImmanantPetz.three_state_obstruction",
    "QuantumImmanantPetz.two_state_obstruction",
    "QuantumImmanantPetz.three_mode_determinant",
    "QuantumImmanantPetz.canonical_bunching_recovery",
    "QuantumImmanantPetz.reciprocal_determinant_recovery",
    "QuantumImmanantPetz.finite_rotation_envelope",
    "QuantumImmanantPetz.dominated_reference_tail",
    "QuantumImmanantPetz.marked_triangle_bound",
    "QuantumImmanantPetz.ternary_character_antitone",
    "QuantumImmanantPetz.localization_remainder",
    "QuantumImmanantPetz.unique_minimal_normal",
    "QuantumImmanantPetz.exceptional_normal_characters",
    "QuantumImmanantPetz.simultaneous_capped",
    "QuantumImmanantPetz.faithful_two_obstruction",
    "QuantumImmanantPetz.faithful_three_obstruction",
    "QuantumImmanantPetz.faithful_many_obstruction",
    "QuantumImmanantPetz.ordered_gap_obstruction",
    "QuantumImmanantPetz.root_fidelity_data_processing",
    "QuantumImmanantPetz.root_fidelity_increase",
    "QuantumImmanantPetz.root_fidelity_corners",
    "QuantumImmanantPetz.classical_arrow_criterion",
    "QuantumImmanantPetz.quantum_arrow_criterion",
    "QuantumImmanantPetz.fidelity_edge_criterion",
    "QuantumImmanantPetz.trace_norm_formula",
    "QuantumImmanantPetz.binary_quarter",
    "QuantumImmanantPetz.phased_permanent_growth",
    "QuantumImmanantPetz.phased_bunching_recovery",
    "QuantumImmanantPetz.signed_gaussian_growth",
    "QuantumImmanantPetz.gaussian_equality_recovery",
    "QuantumImmanantPetz.permanent_cycle_criterion",
    "QuantumImmanantPetz.gaussian_cycle_criterion",
    "QuantumImmanantPetz.classical_rational_rows",
    "QuantumImmanantPetz.quantum_rational_rows",
    "QuantumImmanantPetz.fidelity_rational_rows",
    "QuantumImmanantPetz.decreasing_immanant_iff",
    "QuantumImmanantPetz.unrotated_mixture_rate",
    "QuantumImmanantPetz.weighted_observable_contraction",
    "QuantumImmanantPetz.rotated_mixture_rate",
    "QuantumImmanantPetz.complex_mellin_normalization",
    "QuantumImmanantPetz.averaged_mixture_rate",
    "QuantumImmanantPetz.rotation_probability",
    "QuantumImmanantPetz.all_moment_cycle_criterion",
    "QuantumImmanantPetz.repeated_moment_recovery",
    "QuantumImmanantPetz.inverse_moment_criterion",
    "QuantumImmanantPetz.inverse_moment_recovery",
    "QuantumImmanantPetz.elementary_normal_support",
    "QuantumImmanantPetz.exceptional_character_test",
    "QuantumImmanantPetz.three_column_cancellation",
    "QuantumImmanantPetz.two_sided_residual",
    "QuantumImmanantPetz.triple_fifth",
    "QuantumImmanantPetz.optical_sector_pair",
    "QuantumImmanantPetz.optical_sector_probability",
    "QuantumImmanantPetz.seven_photon_obstruction",
    "QuantumImmanantPetz.binary_word_necessity",
    "QuantumImmanantPetz.symmetric_group_classification",
    "QuantumImmanantPetz.involution_generators",
    "QuantumImmanantPetz.abelian_matching_necessity",
    "QuantumImmanantPetz.exponent_two_classification",
    "QuantumImmanantPetz.matching_factorization",
    "QuantumImmanantPetz.abelian_directed_classification",
    "QuantumImmanantPetz.abelian_two_group_classification",
    "QuantumImmanantPetz.abelian_prime_divisors",
    "QuantumImmanantPetz.alphabet_compression",
    "QuantumImmanantPetz.finite_alphabet_rows",
    "QuantumImmanantPetz.classical_arithmetic_test",
    "QuantumImmanantPetz.quantum_arithmetic_test",
    "QuantumImmanantPetz.fidelity_arithmetic_test",
    "QuantumImmanantPetz.character_arithmetic_test",
    "QuantumImmanantPetz.cube_polynomial_average",
    "QuantumImmanantPetz.power_tail_control",
    "QuantumImmanantPetz.five_letter_classification",
    "QuantumImmanantPetz.finite_census_certificates",
    "QuantumImmanantPetz.sample_sylvester",
    "QuantumImmanantPetz.sample_whitening",
    "QuantumImmanantPetz.sample_collision",
    "QuantumImmanantPetz.sample_flag",
    "QuantumImmanantPetz.sample_small_state",
    "QuantumImmanantPetz.sample_posterior",
    "QuantumImmanantPetz.sample_three_letters",
    "QuantumImmanantPetz.sample_coverage",
    "QuantumImmanantPetz.sample_four_letters",
    "QuantumImmanantPetz.sample_binomial",
    "QuantumImmanantPetz.sample_extensions",
    "QuantumImmanantPetz.sample_eight_letters",
    "QuantumImmanantPetz.sample_gaussian",
    "QuantumImmanantPetz.sample_reciprocal",
    "QuantumImmanantPetz.sample_mixed_optics",
    "QuantumImmanantPetz.sample_cut",
    "QuantumImmanantPetz.sample_prior",
    "QuantumImmanantPetz.sample_seven_port",
    "QuantumImmanantPetz.grid_series",
    "QuantumImmanantPetz.grid_path_coefficients",
    "QuantumImmanantPetz.grid_marked_grid",
    "QuantumImmanantPetz.grid_port_grid",
    "QuantumImmanantPetz.grid_fold_grid",
    "QuantumImmanantPetz.gaussian_normalization",
    "QuantumImmanantPetz.gaussian_transform_integral",
    "QuantumImmanantPetz.gaussian_inverse_integral",
    "QuantumImmanantPetz.gaussian_wick_integral",
    "QuantumImmanantPetz.prior_deficit_estimate",
    "QuantumImmanantPetz.prescribed_petz_constant",
    "QuantumImmanantPetz.root_fidelity_affinity",
    "QuantumImmanantPetz.negative_unphased_criterion",
    "QuantumImmanantPetz.mixed_photon_law",
    "QuantumImmanantPetz.mixed_photon_bounds",
    "QuantumImmanantPetz.entries_iff_common_recovery",
    "QuantumImmanantPetz.singleton_recovery",
    "QuantumImmanantPetz.classical_posterior_control",
    "QuantumImmanantPetz.complete_support_transitivity",
    "QuantumImmanantPetz.group_character_counts",
    "QuantumImmanantPetz.group_character_totals",
    "QuantumImmanantPetz.quantum_orbit_rows",
    "QuantumImmanantPetz.classical_orbit_rows",
    "QuantumImmanantPetz.fidelity_orbit_rows",
    "QuantumImmanantPetz.photon_factorial_moments",
    "QuantumImmanantPetz.photon_generating_function",
    "QuantumImmanantPetz.faithful_ordered_gap",
    "QuantumImmanantPetz.interior_spectral_radius",
    "QuantumImmanantPetz.one_point_recovery",
    "QuantumImmanantPetz.logarithmic_bound",
    "QuantumImmanantPetz.simultaneous_weighted_cap",
    "QuantumImmanantPetz.fidelity_preserving_readout",
    "QuantumImmanantPetz.readout_threshold",
    "QuantumImmanantPetz.pure_output_criterion",
    "QuantumImmanantPetz.nonnegative_output_growth",
    "QuantumImmanantPetz.seven_state_channel",
    "QuantumImmanantPetz.intensity_transform_criterion",
    "QuantumImmanantPetz.intensity_moment_criterion",
    "QuantumImmanantPetz.intensity_inverse_criterion",
    "QuantumImmanantPetz.resolvent_constant",
]
SPEC_GATES = [
    "QuantumImmanantPetz.Audit.spec_gate_" + name.rsplit(".", 1)[1] for name in HEADLINE_TARGETS
]
EXPORT_TARGETS = [*HEADLINE_TARGETS, *SPEC_GATES, "QuantumImmanantPetz.Audit.verified_bundle"]

# This index identifies where to inspect each result. It checks names only.
# Equivalence with the mathematical text still requires mathematical review.
PAPER_TARGETS = {
    "thm:polar": [
        "petz_data_processing", "resolvent_constant", "quantum_residual", "simultaneous_weighted",
        "simultaneous_weighted_cap", "simultaneous_eighth", "simultaneous_capped",
        "logarithmic_bound",
    ],
    "thm:equivalence": [
        "entries_iff_common_recovery", "exact_repeated_permanent", "interior_spectral_radius",
        "one_point_recovery", "reciprocal_determinant_recovery", "mixture_petz_at_equality",
    ],
    "prop:reference": [
        "prior_deficit_estimate", "prescribed_petz_constant", "complex_mellin_normalization",
        "rotation_probability", "unrotated_mixture_rate", "rotated_mixture_rate",
        "averaged_mixture_rate",
    ],
    "thm:refinements": ["binary_quarter", "classical_posterior_control", "classical_sqrt_recovery"],
    "thm:sharpness": [
        "two_state_obstruction", "four_state_obstruction", "ordered_gap_obstruction",
        "faithful_ordered_gap", "faithful_two_obstruction", "faithful_many_obstruction",
        "classical_sqrt_optimal", "singleton_recovery",
    ],
    "thm:triple": [
        "three_column_cancellation", "two_sided_residual", "triple_fifth",
        "three_state_obstruction", "faithful_three_obstruction",
    ],
    "thm:reality": [
        "symmetric_immanant_real", "directed_immanant_real", "immanant_increase_iff",
        "root_fidelity_increase",
    ],
    "thm:graph": ["fixed_graph_detection", "unrestricted_coverage", "complete_support_transitivity"],
    "thm:normal": [
        "normal_degree_test", "normal_character_formula", "unique_minimal_normal",
        "elementary_normal_support", "exceptional_normal_characters", "exceptional_character_test",
    ],
    "thm:derivative": ["quantum_arrow_criterion", "fidelity_edge_criterion", "classical_arrow_criterion"],
    "thm:criterion": [
        "decreasing_immanant_iff", "character_arithmetic_test", "classical_arithmetic_test",
        "quantum_arithmetic_test", "fidelity_arithmetic_test", "cube_polynomial_average",
        "classical_orbit_rows", "quantum_orbit_rows", "fidelity_orbit_rows",
        "alphabet_compression", "finite_alphabet_rows",
    ],
    "thm:symmetric-group": ["binary_word_necessity", "symmetric_group_classification"],
    "thm:census": [
        "five_letter_classification", "finite_census_certificates", "group_character_counts",
        "group_character_totals",
    ],
    "thm:directed": ["abelian_directed_classification", "exponent_two_classification"],
    "prop:abelian": [
        "abelian_two_group_classification", "abelian_prime_divisors", "abelian_orbit_test",
        "root_fidelity_corners", "abelian_matching_necessity",
    ],
    "thm:phase": [
        "intensity_transform_criterion", "intensity_moment_criterion", "intensity_inverse_criterion",
        "permanent_cycle_criterion", "gaussian_cycle_criterion", "all_moment_cycle_criterion",
        "inverse_moment_criterion", "negative_unphased_criterion", "gaussian_equality_recovery",
        "repeated_moment_recovery", "inverse_moment_recovery", "phased_bunching_recovery",
    ],
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


class CommandFailure(RuntimeError):
    """Keep full diagnostics for the JSON report even when the terminal truncates them."""

    def __init__(self, cmd, proc):
        self.command = cmd
        self.returncode = proc.returncode
        self.output = proc.stdout
        super().__init__(f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if proc.returncode:
        raise CommandFailure(cmd, proc)
    return proc.stdout


def audit_inventory(definitions):
    def source(stem):
        return (ROOT / PACKAGE / (stem + ".lean")).read_text(encoding="utf-8")

    specs, main, audit = map(source, ("SpecGate", "Main", "Audit"))
    required = Counter(n.rsplit(".", 1)[1] for n in HEADLINE_TARGETS)
    declared = Counter(re.findall(r"^def (\w+) : Prop :=", specs, re.M))
    exported = Counter(re.findall(r"^theorem (\w+) : SpecGate\.\1 :=", main, re.M))
    gates = Counter(re.findall(r"^theorem spec_gate_(\w+) :\s*SpecGate\.\1 =", audit, re.M))
    require(len(required) == len(HEADLINE_TARGETS), "Duplicate headline target")
    for label, targets in PAPER_TARGETS.items():
        require(targets and set(targets) <= required.keys(), f"Invalid target index for {label}")
    paper = ROOT / "_refs" / "main.tex"
    if paper.is_file():
        labels = re.findall(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}"
                            r"(?:\[[^\]]*\])?\s*\\label\{([^}]+)\}", paper.read_text(encoding="utf-8"))
        require(Counter(labels) == Counter(PAPER_TARGETS.keys()), "Paper label index mismatch")
    for label, inventory in (("declarations", declared), ("proofs", exported), ("gates", gates)):
        require(inventory == required,
                f"Wrong {label}: missing={required - inventory}, extra={inventory - required}")
    require(Counter(PRINT.findall(audit)) == Counter(EXPORT_TARGETS), "Wrong audit queries")
    bundle = audit.split("theorem verified_bundle :", 1)[1].split("\nend ", 1)[0]
    for name in required:
        block = audit.split("theorem spec_gate_" + name + " :", 1)[1].split("\ntheorem ", 1)[0]
        require(block.rstrip().endswith(":=\n  rfl"), f"Expected definitional gate for {name}")
        rhs = block.split(f"SpecGate.{name} =", 1)[1]
        remaining = definitions.intersection(re.findall(r"(?<!\.)\b\w+\b", rhs))
        require(not remaining, f"Unexpanded definitions in {name}: {sorted(remaining)}")
        require(PACKAGE not in rhs and "SpecGate." not in rhs, f"Non-native RHS for {name}")
        expansion = rhs.rsplit(":=", 1)[0].strip()
        require(" ".join((f"SpecGate.{name} = " + expansion).split()) in " ".join(bundle.split()),
                "Gate statement missing from bundle: " + name)
    for namespace, expected in (("SpecGate.", required + required), (PACKAGE + ".", required),
                                ("spec_gate_", required)):
        names = re.findall(rf"\b{re.escape(namespace)}(\w+)", bundle)
        require(Counter(names) == expected, f"Wrong {namespace} inventory in verified_bundle")


def audit_imports(imports):
    """Check the project modules reachable from the library entry point."""
    visited, active = set(), set()

    def visit(module):
        require(module in imports, f"Missing source for {module}")
        require(module not in active, f"Import cycle at {module}")
        if module in visited:
            return
        active.add(module)
        for dependency in imports[module]:
            visit(dependency)
        active.remove(module)
        visited.add(module)

    visit(PACKAGE)
    require(visited == imports.keys(), f"Unreachable modules: {sorted(imports.keys() - visited)}")


def audit_delimiters(name, code):
    # Keep line numbers when removing documentation and literals.
    plain = re.sub(r'/-(?s:.*?)-/|--[^\n]*|"(?:\\.|[^"\\])*"',
                   lambda m: "\n" * m[0].count("\n"), code)
    pairs = dict(zip(")]}⟩⟫", "([{⟨⟪"))
    pending = []
    for line, content in enumerate(plain.splitlines(), 1):
        for symbol in content:
            if symbol in pairs.values():
                pending.append((symbol, line))
            elif symbol in pairs:
                require(pending and pending[-1][0] == pairs[symbol],
                        f"Unmatched {symbol} at {name}:{line} after {pending[-1:]}")
                pending.pop()
    require(not pending, f"Unclosed delimiters in {name}: {pending[-5:]}")


def audit_controls():
    labels = []
    for path in sorted((ROOT / PACKAGE).glob("Controls*.lean")):
        code = path.read_text(encoding="utf-8")
        groups = re.findall(r"/-! (NC-.*?)-/\s+def (control_\w+) : Prop :=(.*?)\n"
                            r"theorem \2_verified : \2 :=", code, re.S)
        for comment, key, body in groups:
            ids = list(map(int, re.findall(r"NC-(\d+)\b", comment)))
            size = re.search(r"baselineQ.all id = true ∧ mutationsQ.length = (\d+) ∧ "
                             r"mutationsQ.all Bool.not = true", body)
            require(size and len(ids) == int(size[1]), f"Wrong control list length in {key}")
            labels.extend(ids)
    require(sorted(labels) == list(range(1, 116)), "Missing or duplicate negative control IDs")
    return len(labels)


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings, imports = {}, {}, [], {}
    theorem_counts, definitions, declared_at = {}, set(), {}
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        header = re.match(r"module\s+(?:public import [\w.]+\s+)+@\[expose\] public section\b",
                          "\n".join(lines))
        require(header, f"Unexpected module header in {name}")
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if module == PACKAGE or module.startswith(PACKAGE + "."):
            imports[module] = re.findall(rf"public import ({PACKAGE}(?:\.\w+)*)\b", header[0])
        counts[name] = len(lines)
        digests[name] = sha256(path)
        code = "\n".join(lines)
        audit_delimiters(name, code)
        theorem_counts[name] = len(re.findall(
            r"^(?:(?:private|protected|public)\s+)?(?:theorem|lemma)\s+", code, re.M))
        definitions.update(re.findall(
            r"^(?:(?:private|protected|public)\s+)?(?:def|abbrev) (\w+)\b", code, re.M))
        namespace = re.search(r"^namespace ([.\w]+)$", code, re.M)
        for match in re.finditer(
                r"^(?:(?:private|protected|public)\s+)?(?:theorem|lemma|def|abbrev) ([.\w']+)",
                code, re.M):
            target = (namespace[1] + "." if namespace else "") + match[1]
            location = f"{name}:{code.count(chr(10), 0, match.start()) + 1}"
            require(target not in declared_at,
                    f"Duplicate declaration {target} at {declared_at.get(target)} and {location}")
            declared_at[target] = location
        for match in FORBIDDEN.finditer(code):
            number = code.count("\n", 0, match.start()) + 1
            findings.append(f"{name}:{number}: {match.group()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    require(sha256(ROOT / "lake-manifest.json") ==
            "34d3e5481f9c649be53703e4d4481f19d143f18a4f22d48ce934ccd0af4b43aa",
            "Unexpected dependency manifest")
    require(sha256(ROOT / "lean-toolchain") ==
            "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
            "Unexpected toolchain file")
    lakefile = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require('rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"' in lakefile,
            "Unexpected Mathlib revision")
    audit_imports(imports)
    audit_inventory(definitions)
    return {
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "theorem_count": sum(theorem_counts.values()),
        "theorems_per_file": theorem_counts,
        "headline_count": len(HEADLINE_TARGETS),
        "spec_gate_count": len(SPEC_GATES),
        "negative_control_count": audit_controls(),
        "target_count": len(EXPORT_TARGETS),
        "paper_target_index": PAPER_TARGETS,
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in EXPORT_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--leanchecker-out", type=Path, default=ROOT / "leanchecker_report.txt")
    parser.add_argument("--paranoid-out", type=Path, default=ROOT / "leanchecker_paranoid_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    print(f"{report['theorem_count']} theorem/lemma declarations, "
          f"{len(EXPORT_TARGETS)} explicit audit targets.", flush=True)
    if args.static_only:
        print(f"Indexed {len(PAPER_TARGETS)} labeled paper results and "
              f"{report['negative_control_count']} negative controls.")
        print(f"Static inventory passed for {len(HEADLINE_TARGETS)} results, "
              f"{len(SPEC_GATES)} gates and the bundle. Forbidden constructs: 0.")
        return

    report.update(status="running", stage="environment", lean_version=VERSION, threads=args.threads)
    for path in (args.json_out, args.axioms_out, args.leanchecker_out, args.paranoid_out, args.nanoda_out):
        path.parent.mkdir(parents=True, exist_ok=True)
    try:
        remote_audit(args, report)
    except Exception as error:
        report.update(status="failed", error=str(error))
        if isinstance(error, CommandFailure):
            report.update(failed_command=error.command, exit_code=error.returncode,
                          diagnostics=error.output)
        raise
    else:
        report.update(status="passed", stage="complete")
    finally:
        report["elapsed_seconds"] = elapsed(started)
        args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    count = report["nanoda_bin"]["declarations"]
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


def remote_audit(args, report):
    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    report["stage"] = "build"
    t = time.monotonic()
    checked([lake, "--wfail", "build"], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    report["stage"] = "axioms"
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    report["stage"] = "checker discovery"
    bins = {}
    for name in TOOLS:
        output = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env)
        choices = [line.strip() for line in output.splitlines()
                   if line.strip().startswith("/") and Path(line.strip()).is_file()]
        require(choices, "Missing binary " + name)
        bins[name] = choices[-1]

    report["stage"] = "export"
    with tempfile.TemporaryDirectory(prefix="quantum-immanant-petz-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary, output_path in (("leanchecker", args.leanchecker_out),
                                    ("leanchecker-paranoid", args.paranoid_out)):
            report["stage"] = binary + " --from-export"
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            result = report[binary + "_from_export"]
            output_path.write_text(
                f"{binary} --from-export\nLean {VERSION}\n"
                f"SHA-256 {report['export']['sha256']}\n"
                f"PASS ({result['seconds']}s)\n{result['output']}\n", encoding="utf-8")
        if args.fresh:
            report["stage"] = "leanchecker --fresh"
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        report["stage"] = "nanoda_bin"
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"===========================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            report["stage"] = "archive"
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

if __name__ == "__main__":
    main()
