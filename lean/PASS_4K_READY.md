# QuantumImmanantPetz — 4/4 Quadruple-Kernel Verification PASS

- **Status**: `PASS (4/4 kernels, 0 errors, 0 warnings, 0 sorry, 0 custom axioms, 0 native_decide)`
- **Lean Toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib Revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Codebase Inventory**: `272` Lean files, `47,372` lines, `2,723` theorem/lemma declarations, `305` explicit audit targets (`152` headline theorems + `152` native Mathlib `rfl` Spec-Gates + `QuantumImmanantPetz.Audit.verified_bundle`), `0` forbidden constructs.
- **Proof Export**:
  - Total exported declarations: `81,112` (`692,164,889` bytes uncompressed NDJSON)
  - Export NDJSON SHA-256: `e3bb76c5bd1b1ddeedbad4e8232116071e3447c1c957299a7b98c6e9e044242e`
  - Gzip archive (`audit_4k_pass/quantum_immanant_petz_export.ndjson.gz`, `101 MiB`) SHA-256: `2057b7d05310adb1454ae304dd8a5ad8be281c9bb808757bf1e96b1433dfd4a0`
  - Permitted axioms observed (`305/305` targets): `[Classical.choice, Quot.sound, propext]`

## Quadruple-Kernel Replay Summary (Same Export SHA-256)

| Kernel | Command | Result | Time |
|---|---|---|---|
| 1. Lean 4.35.0 Kernel | `lake --wfail build` + `#print axioms` (`305/305`) | **PASS** (`0` warnings, standard axioms only) | `9.10s` |
| 2. External C++ `leanchecker` | `leanchecker --from-export` | **PASS** (`Lean default kernel accepts the solution`) | `937.55s` |
| 3. External Paranoid `leanchecker-paranoid` | `leanchecker-paranoid --from-export` | **PASS** (`Lean default kernel accepts the solution`) | `1009.36s` |
| 4. External Stock Rust `nanoda_bin` | `nanoda_bin` (`8` threads, stock 16 MiB stack) | **PASS** (`Checked 81112 declarations with no errors`) | `227.40s` |

## Surgical Stack-Overflow Rebalancing (ZERO Statement / SpecGate / Audit Changes)
Only two proof implementations were rebalanced (leaving `SpecGate.lean`, `Audit.lean`, all theorem types, and all other 270 Lean files 100% untouched):
1. `QuantumImmanantPetz/ControlsRecovery.lean` (`syl_main` for `control_sylvester_verified`): factored the monolithic `simp only` / `Eq.ndrec` proof of `syl_main` into small private helper lemmas (`syl_r_ok`, `syl_r_third`, `syl_r_one`, `syl_r_seven_halves`, `syl_base_ok`, `syl_mut_ok`).
2. `QuantumImmanantPetz/ControlGrids.lean` (`companion_series_verified`): replaced the 720-permutation `ℚ` `decide +kernel` reduction of `ryserQ A u == qPer u.length (qReciprocal u.length A u)` with a general, self-contained algebraic proof of Ryser's permanent formula (`cs_ryser_eq_qPer`), while retaining `decide +kernel` on the small convolution and length checks (`cs_len_ok`, `cs_conv_closed_ok`, `cs_conv_directed_ok`).
