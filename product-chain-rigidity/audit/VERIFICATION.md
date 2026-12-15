# What the evidence establishes

All references below refer to the accompanying drafts. The scripts and formal proofs are separate forms of evidence. For each conditional Lean result, the hypotheses in its declaration are part of the result.

## Article A

| Claim | Evidence | Scope to check |
| --- | --- | --- |
| Theorem 1.1, existence | [FromSources](../lean/FromSources.lean), `Indicios.Rigidity.solved` and [AuditV6](../lean/AuditV6.lean), `V6Audit.page68` | Complete Lean proof for prime $q$, symmetric, strictly positive, positive definite stochastic $K$. The latter statement expands the product masses and both information terms, divides by $n$, and minimizes over a single site permutation and independent label permutations. |
| Theorem 1.1, effectiveness | Sections 3–6 | Written proof. An oracle providing successively tighter rational entry enclosures suffices under the hypotheses. The rational-input recursion can be prohibitively large. |
| Theorem 1.2, necessity | [Twins](../lean/Twins.lean), `V6Audit.twin_counterexample` | Complete finite counterexample in Lean for a pair with identical rows and identical columns. It only needs unit row sums in addition to the pair condition. Applied to doubly stochastic kernels, this gives zero loss and positive distance. |
| Theorem 1.2, sufficiency | Section 7 | Written proof for prime $q$ with connected bipartite support. The two positive semidefinite kernels need a **common** output partition. No simultaneous diagonalization is assumed. |
| Theorem 1.3 | Sections 8–9, [Bridges](../lean/Bridges.lean) | The general separated-eigenvector argument and the explicit coefficient are written proofs. `V6Audit.page102` is existential. `oneContrast`, `remainingContrasts` and `ternaryShort` verify selected scalar bounds and summation. In particular $D\le (947728/63)B\le16000B$ under the stated input bounds. |

[check_pairs.py](../checks/check_pairs.py) counts the zero-loss classes of two-site ternary permutations for six kernels. [DirectedScan.py](../checks/DirectedScan.py) independently constructs 280 partitions and 5,040 classes. It checks all 5,039 nontrivial classes against each of 669 connected kernel representations. A representation is an integer numerator with common row and column sum $D$ for $D=1,\ldots,6$, or the specific example with $D=12$. Repeated rational kernels are possible. The test uses equality of integer masses, including at zeros. Eight representations have twins. These 3,371,091 comparisons concern zero loss in dimension two only.

## Article B

The dimension-free assignment estimate, both endpoint limits and the uniform order bound are proved in Sections 2–3. The high-noise expansion is relative to the leading term. At the opposite endpoint the supremum over the truncation parameter stays outside the infimum over codes. No interchange of these operations is used.

- [Ternary separation](../checks/II/Separacion.py) uses exact counts and rational intervals. The displayed decimal comparisons are diagnostics. The two-site limits have values $49/36$ and $2/3$ with multiplicities 3,240 and 3,456.
- [Binary certificates](../checks/IV/Certificate.py) check four polytope vertex sets of sizes 30, 28, 42 and 23 and isolate the transition within $(0.424902080726,0.424902080727)$. The seven-site check treats 230,705 profiles. A profile is a candidate vector of sorted absolute correlations.
- [Eight-site certificate](../checks/VII/Verify.py) handles 1,885 low-mass states and 40,825,552 larger profiles. After the deficit tests, 39,808,894 remain. Two are equality profiles. 23,755,817 pass the simpler test and 16,053,075 the quadratic test. The distribution of supports and signs requires the additional proof of Section 7. The two eight-site equality classes have 158,544,691,200 labeled maps each.
- [Second enumeration](../checks/VII/Audit.py) uses a different antipodal score summation and exact rational minima. It shares the price table and underlying mathematical reduction. The elapsed-time field varies. The minimum reported by this audit is for the grouped tests that survive its preliminary filters.
- [Fourth](../lean/Fourth.lean), [Majority](../lean/Majority.lean) and [Seventh](../lean/Seventh.lean) include interpolation, small constructions and algebraic inequalities. The full classifications require the analytic reductions and enumeration.

## Article C

- [SharpRow](../lean/SharpRow.lean) proves `Indicios.SharpRow.row_bound` given the scalar Stein inequality and elementary constraints. [CheckRow.py](../checks/CheckRow.py) verifies the two printed coefficient lists and an alternative bivariate positivity calculation. [Checks.py](../checks/Checks.py) includes rational variance arithmetic. It separately tests 65,536 Boolean rows and uses floating point on 1,680 balanced ternary rows. The latter exercise is a numerical search for counterexamples only.
- In [Bridges](../lean/Bridges.lean), `cubicSlack` proves $1-p\le7(1-z)$ given the Stein estimate. `outsideBand`, `diffuseFourth`, `varianceBandLower` and `varianceBandUpper` verify parts of the estimates at the new cutoffs. `columnCharge` and `columnBudget` charge diffuse column mass to the complementary rows. `IndiciosPrincipal.jointBound` gives the final bound with $10^{-41}$ from explicit inequalities, including the Stein bound, the column variance controls and the cubic assignment credit. The probabilistic derivations of those inputs are in Sections 2–3.
- [Mixtures.py](../checks/Mixtures.py) explicitly checks the selector construction, a block assignment and a stronger finite inequality for 17,550 four-branch multisets on two bits. The equality of infima over dimensions and the transport criterion are written arguments in Section 5.
- [Orbit verification](../checks/VI/verify.py) and [full enumeration](../checks/VI/full_check.py) check the same [table](../checks/VI/orbits.txt) by different routes. They recover the three correlation numerators $(-1370020,1359468,-1370084)$. The latter checks all 529 entries for 8,388,608 words. [Sixth](../lean/Sixth.lean) verifies conditional arithmetic. The file expansion is checked in Python. The exact upper bound is a witness, with no optimality conclusion.

### Additional regression tests

The old module names reflect earlier drafts. [TwoFifths](../lean/TwoFifths.lean), parts of [Bounds](../lean/Bounds.lean), and [Exclusion](../lean/Exclusion.lean) retain weaker estimates. The older $10^{-128}$ calculation is a regression check. The proof of the current gap uses the cubic-mass cutoff. `Control.py`, the 15-bit example and cycle tests also retain earlier checks. The 8,192-bit clock test checks selected operations symbolically and on test inputs. It does not enumerate the full cube. The copies of `orbits.txt` and `small.py` under VII support these tests. The driver checks that their contents agree with the VI data and source.

## Recorded build

The [Lean transcript](lean.txt) covers the project modules built from source in a fresh temporary directory with the pinned, locally built Mathlib and Lean 4.19.0. The axiom reports for the queried declarations use subsets of `propext`, `Classical.choice` and `Quot.sound`. The audit did not rebuild Lean or Mathlib from source or fetch dependencies over a clean network. The [Python transcript](python.txt) was produced with the exact versions in [requirements.txt](../checks/requirements.txt) and Python 3.12.6 on 64-bit Windows. The verification driver stops on subprocess failures. See [reproduction instructions](../README.md#reproduce-the-checks) for commands.
