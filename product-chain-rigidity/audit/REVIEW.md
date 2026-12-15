# Questions for an independent reviewer

These are three standalone drafts. A reader can evaluate one article in isolation. The [verification map](VERIFICATION.md) identifies all computer-assisted claims. Where an argument fails, please record the smallest counterexample or the first inference that requires a stronger assumption. A related theorem in different notation would be especially helpful.

## A · Identifying a recoding

**Primary question.** Does the zero-loss obstruction for a pair of indistinguishable symbols exhaust the obstructions to a uniform linear bound, under the prime-alphabet and connected-support assumptions?

1. Compare the definition of $D$ with [AuditV6](../lean/AuditV6.lean). Check that the permutation and individual alphabet relabelings are fixed before the word is sampled. The normalized formal statement concerns existence.
2. In Section 4 examine a proper common component and the case of a connected graph separately. Check the pullback for positive eigenvalues, the multiplicity of a minimum on a component, and the comparison of information after taking powers. A collision between a product eigenvalue and a one-site eigenvalue is permitted.
3. In Sections 5–6 check that the bound on the number of retained inputs is chosen before shrinking the accuracy. In particular, audit exact balance by the frequency lattice, the use of a common lag and termination at equality of computable reals.
4. In Section 7 try a singular transition whose repeated row pair differs from its repeated column pair. Check why one projection works for both kernels, the case of a zero eigenvalue on its orthogonal complement, and the KL comparison for paths containing zero transitions.
5. For the ternary estimate in Sections 8–9 check the fourth moment, the bound on pairs and triples, the one-to-one assignment and the division by the squared lag eigenvalue. A formal arithmetic implication alone cannot verify those analytic inputs.

## B · Optimizing over all word lengths

**Primary question.** Are the endpoint controls uniform even for sequences of codes whose word lengths diverge and whose average distance tends to zero?

1. In Sections 2–3 test the projection argument on an output approaching a relabeled coordinate. Track the error relative to the leading term and the orientation of each inequality for the truncation at the other endpoint.
2. In Section 5 distinguish a bound on sorted row profiles from a feasible permutation of the cube. Check the four polytope regions, the interval separating the two candidates and the passage from row inequalities to a single assignment.
3. In Sections 6–7 try to find a feasible profile removed by a prefix or antipodal bound. Check the integer ranges and the exceptional profiles. Then independently verify the equality reduction and distinguish labeled maps from equivalence classes.

## C · Separating one output from many

**Primary question.** Is the gain over the sharp scalar coefficient uniform under arbitrary padding by unchanged coordinates?

1. In Section 2 check the sign of the Stein remainder on a two-point fiber, especially when the output is constant or decreasing. Verify the tangent at one and both polynomial certificates.
2. In Section 3 keep the signs of the matrix in the operator norm. Independently bound the variance from each side. Look for any missing factor of the dimension when summing derivative errors, or an illicit use of conditional independence.
3. Reconstruct the 23-bit permutation with the archived table. Check the fixed complement, the action on ordered pairs, the direction of the cyclic shift and the exact matching weight.
4. In Section 5 check that the selector argument preserves the ratio after increasing dimension. Audit the dual criterion including zero denominators and the order of its quantifiers. No equality of fixed-dimensional infima is asserted.

## Comparison with prior work

Useful starting points are [Choi, Wang and Wolfer on product projections](https://arxiv.org/abs/2404.12589), [X. Wang on bipartite graph products](https://arxiv.org/abs/2611.00775), [H. Wang on noninteractive simulation](https://arxiv.org/abs/2611.11974), [Rubinstein and Safra on Fourier concentration](https://arxiv.org/abs/1512.09045), [Li and Médard on Boolean noise](https://arxiv.org/abs/1801.04462), [Yu on small-coefficient Khintchine estimates](https://arxiv.org/abs/2608.29703) and [Narang and Ju on hypercube bijections](https://arxiv.org/abs/2509.00716v2).

The literature check is targeted. For A the central comparison is a stability bound for the recoding map itself. For B it is the optimization over all dimensions and retention parameters. For C it is the sum of fourth powers with a simultaneous assignment. We make no priority claim for the standard projection, concentration, normal approximation or transport tools.
