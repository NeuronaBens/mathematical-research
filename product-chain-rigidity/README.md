# Indicios 02 · Stability of product representations

**Gabriel Eugenio De la Puente Bozzo** · [*Neurona bens*](https://github.com/NeuronaBens)

Research drafts for review · 14 December 2026

[¿Dónde están las piezas? · Ensayo visual en español, 10 páginas](donde-estan-las-piezas.pdf)

A bijection can completely change the names of the states of a product Markov chain. If corresponding output sites still account for almost all the information between successive states, how many output letters must we change to recover a relabeling of the original sites?

For a uniform input word and a common one-site transition, let $B$ be the mutual information missed by the sum of the corresponding site pairs. Let $D$ be the minimum expected Hamming distance to a fixed permutation of sites with a separate relabeling at each site. The articles study $B\ge cD$ for **all dimensions**. They use natural logarithms. Dividing both sides by the word length gives the per-site formulation.

## Reading the articles

| Article | Main result | Files |
| --- | --- | --- |
| A · Quantitative rigidity for recodings of product Markov chains | For a prime alphabet and a doubly stochastic transition with connected bipartite support, a positive coefficient exists exactly when no two symbols have both identical rows and identical columns. A specified three-state kernel admits $c=1/16000$. | [Manuscript](papers/rigidity-of-product-markov-chains.pdf) · [TeX](papers/rigidity-of-product-markov-chains.tex) |
| B · Noise dependence of stability under bijective recoding | With retention $r$ and uniform refresh otherwise, the optimal coefficient has order $r^2(1-r)\log(e/(1-r))$ for every fixed alphabet size $q\ge2$. Both normalized endpoint limits have variational formulas. | [Manuscript](papers/noise-stability-under-bijective-recoding.pdf) · [TeX](papers/noise-stability-under-bijective-recoding.tex) |
| C · A uniform gap above the single-row bound for permutations of the Boolean cube | The binary high-noise coefficient is strictly above the sharp single-output bound. A [23-bit permutation](checks/VI/orbits.txt) supplies a computer-assisted upper bound. | [Manuscript](papers/permutations-of-the-boolean-cube.pdf) · [TeX](papers/permutations-of-the-boolean-cube.tex) |

Each paper gives its own definitions and proof. B also treats a binary transition in dimensions three and four and classifies equality in dimensions seven and eight for $0 < r\le 1/5$. C improves on the seven-bit construction in higher dimension over that interval.

For a uniform sign input $X$ and its recoding $Y$, set $A_{ij}=\mathbb E[Y_iX_j]$ and $L=\max_\pi\sum_i \lvert A_{i,\pi(i)}\rvert$. Article C studies the infimum of $(n-\sum_i\lVert A_{i,\ast}\rVert_2^4)/(n-L)$ over bijections in all positive dimensions with $L < n$. Its bounds are

$$
1-\frac{4}{\pi^2}+10^{-41}\ \le\ \kappa_{\ast}
\ \le\ \frac{12168761462251888196801791}{16183614500398532130766848}.
$$

The tiny increment proves strict separation. The exact value, finite attainment and extremizers remain open.

## Evidence and scope

[Verification map](audit/VERIFICATION.md) · [Questions for reviewers](audit/REVIEW.md) · [Lean transcript](audit/lean.txt) · [Computation transcript](audit/python.txt)

Lean verifies the original existential theorem for symmetric positive definite transitions with strictly positive entries on prime alphabets. The directed characterization, effective estimates, noise limits and full binary argument rely on mathematical proofs in the papers. Selected implications have machine-checked proofs with the analytic hypotheses displayed. The finite classifications and 23-bit upper bound use exact computations. These drafts have undergone internal checks. External peer review and priority assessment remain open.

The manuscripts, software and checks were developed with substantial AI assistance, including adversarial review by additional agents. These working drafts are shared for independent review. AI assistance and internal checks do not constitute peer review. No priority claim is made.

## Reproduce the checks

Use a 64-bit Python 3.12 interpreter. From the repository root, enter `product-chain-rigidity` and run all checks there. Leave assertions enabled. The integrity check reads the shipped files, so run it before editing.

~~~sh
cd product-chain-rigidity
python -B verify.py hashes
python -B verify.py quick
~~~

The quick suite uses only the Python standard library. For full enumeration use an activated, clean Python 3.12 virtual environment and allow several GB of free memory. The largest tests materialize the 23-bit permutation or work with more than forty million candidate profiles.

~~~sh
python -m pip install -r checks/requirements.txt
python -B verify.py full
~~~

For the formal development, use Elan and Git with Lean 4.19.0. The normal first build downloads dependencies. Mathlib is pinned in [lakefile.toml](lean/lakefile.toml).

~~~sh
cd lean
lake update
lake exe cache get
lake build
cd ..
~~~

With dependencies prepared, `python verify.py lean` invokes `lake build`. The recorded local test used the independent compilation mode below. It needs an existing Mathlib checkout at the pinned Git revision, with its build artifacts and packages already available. It copies the project sources to an empty temporary directory, runs Lean directly and discards the temporary build. Replace both paths with local paths.

~~~sh
python -B verify.py lean --mathlib /path/to/mathlib4 --compiler /path/to/lean
~~~

To typeset all three articles use `python -B verify.py papers`. This calls pdfLaTeX three times per article, with shell escape disabled. A standard TeX installation with Latin Modern, AMS, geometry, microtype, xcolor and hyperref is needed. The results appear in `build/`. PDF metadata and rendering may vary with the TeX distribution. The manifest covers the PDFs supplied here.
