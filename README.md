# Quantitative simultaneous quantum recovery from overlap permanents, subgroup immanant monotonicity, and multi-photon interferometry

[![Lean 4 Quadruple-Kernel Verified](https://img.shields.io/badge/Lean%204-4%2F4%20Kernels%20%2B%20nanoda__bin%20PASS-brightgreen)](lean/PASS_4K_READY.md)

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
Preprint 1.2.0 · December 17, 2026 · [Repository](https://github.com/zxcipo753/quantum-channel-immanant-monotonicity-petz-recovery)

## How well can one channel recover all the states?

Let $\rho_1,\ldots,\rho_n$ be density matrices and $a_i=\Phi(\rho_i)$ the outputs of a common quantum channel. For a fixed $0<\alpha<1$, form the overlap matrix before and after the channel and compare their permanents.

$$
B_{ij}=\operatorname{tr}(\rho_i^\alpha\rho_j^{1-\alpha}),\qquad
B'_{ij}=\operatorname{tr}(a_i^\alpha a_j^{1-\alpha}),\qquad
D=\operatorname{per}B'-\operatorname{per}B.
$$

Theorems 1 and 3–5 give the optimal powers in the bound

$$
\inf_{\mathcal R}\max_i \|\mathcal R(a_i)-\rho_i\|_1
\le C(n,\alpha)D^\gamma .
$$

The infimum is over a single recovery channel used for every label. The trace norm is unhalved. The constants are independent of the Hilbert-space dimension, ranks and smallest positive eigenvalues.

| Experiment | Optimal $\gamma$ | Recovery construction |
| --- | --- | --- |
| Two quantum states | $1/4$ | Polar alignment with equal weights |
| Three quantum states | $1/5$ | A minimizing contraction with trace completion |
| Any fixed $n\ge4$ quantum states | $1/8$ | Polar alignment of two block rows |
| Classical distributions and a stochastic channel, $n\ge2$ | $1/2$ | Posterior mixture |

For one label, constant preparation has zero error. With three labels the two directed triangle products can detect a change to first order. With four labels two independent binary distinctions can require the same output direction, while every contributing permutation crosses between the two pairs at least twice.

Corollary 2 characterizes exact simultaneous recovery by $D=0$. Every Petz channel based on a mixture with strictly positive weights recovers the family at equality. Proposition A gives exponent $1/24$ for these prescribed maps, fixed rotations and a continuous average. Optimality for the prescribed maps remains open. An entire root fidelity array can stay fixed while the minimax error tends to two as the number of labels grows.

## Subgroup immanants and interference

- Theorems 6–8 identify the universally increasing irreducible character, determine which subsets equality of a subgroup permanent certifies, and characterize characters with nonpositive real parts away from the identity.
- Lemma 9 and Theorem 10 characterize universal decrease by countably many explicit character inequalities. The criterion supplies finite witnesses of failure. We give no general stopping bound for acceptance. Theorems 11–13 and Proposition B give finite classifications for the full symmetric group, all actions through five letters, abelian directed actions and specified symmetric abelian actions.
- Theorem 14 gives the cycle phase conditions for Gaussian intensity transforms, positive integer moments and inverse moments. Both phased endpoint correlations must be positive semidefinite. Recovery from equality requires the omitted pairs to be unchanged and the tested quantities to be finite.
- At a specified balanced port, preparing canonical purifications at each endpoint gives bunching probability $n^{-n}\operatorname{per}K$ for the affinity matrix $K=B(1/2)$. The permutation sector probability comes from a separate projection. Direct injection of mixed states can change the bunching probability in either direction. Even with pure inputs and outputs, discarding one tensor factor in a seven-photon example lowers the specified balanced-port probability by $425/(128\cdot 7^7)$.

## Repository files

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | Compiled preprint PDF |
| [main.tex](main.tex) | Self-contained manuscript with proofs and bibliography |
| [verify.py](verify.py) | Exact finite enumeration, arithmetic checks and negative controls |
| [lean/](lean/) | Lean 4.35.0 formalization (272 files, 47,372 lines, 305 audited targets, 4/4 kernels + `nanoda_bin`) |
| [README.md](README.md) | Results, scope and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Citation metadata and preferred preprint citation |
| [.zenodo.json](.zenodo.json) | Preprint deposit metadata |
| [LICENSE](LICENSE) | MIT License |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 digests of the release files |

## Reproduction

Run the following commands from the repository root. Tectonic builds the manuscript with its embedded bibliography. A first build may download TeX resources.

~~~sh
tectonic main.tex
~~~

The verifier uses only the Python standard library. The reference runs used CPython 3.9.7. Each command below writes one compact JSON line to standard output. Run the four commands sequentially.

~~~sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PYTHONHASHSEED=0 python3 -W error -I -B verify.py
PYTHONHASHSEED=0 python3 -O -W error -I -B verify.py
PYTHONHASHSEED=0 python3 -OO -W error -I -B verify.py
PYTHONHASHSEED=42 python3 -W error -s -B verify.py
~~~

All four runs exited with status zero and empty standard error. Each returned **PASS** with **3267 checks**, including **115 distinct named negative controls** from **NC-01** through **NC-115**. The four outputs were byte-identical. Their SHA-256 digest, over 1,449 bytes including the final newline, was

~~~text
fa172959e6060930680537df816487f4f2d78e74ab0bdd58a2c525ef2fecbd1b
~~~

The first three commands use isolated mode, which ignores Python environment variables including the requested hash seed. The last uses the explicit seed 42 and disables the user site directory.

## Scope of the finite checks

The exhaustive computation in Theorem 12 covers 37 subgroup actions up to relabeling. Weighting by distinct conjugates gives 195 labeled subgroups and 729 labeled subgroup–character pairs. The verifier reconstructs characters over the field of 601 elements and lifts cyclic multiplicities to integers. It checks normal-subgroup identities, disjoint products, single-cycle exclusions and partition witnesses. The symmetric column below combines the constant, nonpositive and further product cases. The directed column keeps the real-valued characters among them.

| Letters | Labeled subgroups | Up to relabeling | Pairs | Symmetric | Directed |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 3 | 2 | 2 |
| 3 | 6 | 4 | 13 | 7 | 5 |
| 4 | 30 | 11 | 95 | 35 | 21 |
| 5 | 156 | 19 | 617 | 167 | 97 |
| **Total** | **195** | **37** | **729** | **212** | **126** |

Other checks concern selected larger actions, singular recovery identities, examples for the sharp powers, three-state exponent arithmetic and compressed matrices, cycle coefficients, reciprocal determinant coefficients and optical normalizations. For the seven-vector example, exact arithmetic in the fifth cyclotomic ring gives input and output permanents of $6185/128$ and $45$, respectively. The Python verifier does not implement a proof assistant or exhaust larger actions; machine-checked proofs are provided separately in [`lean/`](lean/).

## Formal verification in Lean 4

The [`lean/`](lean/) directory contains a Lean 4.35.0 formalization (Mathlib revision `56a00585`) of the finite-dimensional recovery bounds and sharp exponents, exact recovery criteria, prescribed Petz estimates, root-fidelity obstruction, character classifications, Gaussian phase criteria, and selected optical identities and counterexamples (`272` files, `47,372` lines, `2,723` theorem/lemma declarations, `305` audited targets including `152` native Mathlib `rfl` specification gates, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`). All `305/305` audited targets depend solely on `[propext, Classical.choice, Quot.sound]` and pass four independent kernel checks on the identical proof export (`81,112` declarations, raw NDJSON SHA-256 `e3bb76c5bd1b1ddeedbad4e8232116071e3447c1c957299a7b98c6e9e044242e`): `lake --wfail build` (`0` warnings), `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and stock Rust `nanoda_bin` (`0` errors). The compressed proof export archive (`quantum_immanant_petz_export.ndjson.gz`) is attached to the GitHub `v1.2.0` release.

## Citation and license

Please cite the preprint by Peiwei Wu and Qian Peng using the preferred citation in [CITATION.cff](CITATION.cff). The manuscript and code are distributed under the [MIT License](LICENSE).

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

Copyright (c) 2026 Peiwei Wu and Qian Peng.
