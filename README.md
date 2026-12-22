# Analytic rigidity of sets of prime-representing constants

Lean 4 formalization accompanying the [preprint](https://doi.org/10.5281/zenodo.25547180) by [Yuri Odagiri](https://orcid.org/0009-0001-2250-1784), 23 December 2026.

For a real base $c>1$, write $W_c$ for the set of real $x>1$ for which $\lfloor x^{c^n}\rfloor$ is prime for every positive integer $n$. We ask which real-analytic operations preserve these tests for every input.

**The result checked by Comparator.** Let $r\ge 1$, let all $c_i\ge 3$, and take any $d>1$. A real-analytic function $F$ on $(1,\infty)^r$ sends $\prod_i W_{c_i}$ into $W_d$ precisely in the following cases.

- The function is constant with value in $W_d$.
- For a single coordinate $i$ and integers $s,k$ with $s\ge 1$, $s+k\ge 1$ and $d=c_i^s$, one has $F(x)=x_i^{c_i^k}$ on the whole domain.

For $c=d=3$ the nonconstant maps are exactly the iterates of cubing, including the identity. The proof counts the possible prime labels at an output level, then counts the prime input labels in each inverse image. Together these bounds exclude output levels that stay away from both adjacent input levels. Analyticity then fixes the exponent and coordinate. The first permissible index depends on testing the entire input set.

This gives a rigidity question for prime-representing constants beyond the existence and dimension problems. The proof uses neither surjectivity nor any hypothesis on the distribution of a randomly chosen input. Priority has not been established.

## What to check

Read `RigidityReview/Solution.lean` first. Its statement spells out the indexing, the domain and the two alternatives. The main comparison is for real input bases at least three. The output base may be any real number greater than one.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 for all input bases at least 3 | `MillsCertificate.analytic_product` | No extra hypothesis |
| Corollary 1.2 | `MillsRigidity.millsMaps` | No extra hypothesis |
| Theorem 4.2 | `MillsRigidity.productClassification` | Takes a prime tree for each input base |
| Example after Lemma 4.1 | `MillsRigidity.Branches.backward_example` | Any number of initial tests can be lost on a rescaled test set |
| Root test in §4 | `MillsRigidity.root_mem_iff` | For any input in the set, the missing test is exactly primality of the integer part |
| Cube root on an open interval in §4 | `MillsRigidity.cubeRoot_local` | Nonempty sections and inclusion for all sufficiently large primes |
| Corollary 5.1 for all input bases at least 20/11 | `MillsRigidity.product_ge_twenty_elevenths` | Assumes `MillsRigidity.ExceptionalIntervals` |
| Lemma 6.1 | `MillsRigidity.shortCount` | No extra hypothesis |

The short-interval estimate in `MillsRigidity/Packing.lean` follows on paper from Järviniemi, [Theorem 3.2, (3.6)](https://arxiv.org/pdf/2212.10965v2#page=11). It remains an explicit argument in the wider Lean theorem. Inspect the type as well as the axiom list. Saito's general construction, the local observations about continuously differentiable maps and analytic maps on open domains, and the remark about weaker branching are outside the formalization.

## Reproduce with Lean 4.35.0

Unpack in a fresh directory on a system with Git and elan. Use the included `lean-toolchain` and `lake-manifest.json`. The dependency revisions are pinned. The first build needs network access for dependencies. Fetching the mathlib cache can reduce build time.

```bash
lake resolve-deps
lake exe cache get
lake build
lake build RigidityReview.Solution
lake env lean checks/Verify.lean > audit.txt
diff -u checks/axioms.txt audit.txt
```

An empty diff confirms that the printed results agree with the reference audit. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The optional comparison on a Linux system with bubblewrap uses the separate challenge.

```bash
lake build RigidityReview.Challenge
lake comparator
```

The challenge has one deliberate proof placeholder. Neither the main library nor the solution imports it. The comparison targets only `MillsCertificate.analytic_product`. The local replay in `checks/replay.txt` used separately exported modules, the Lean kernel and con-ron. The export hashes describe that run.

## Provenance

This problem arose during an attempt, directed by Yuri Odagiri, to have AI prove that every Mills number is irrational. The classification here concerns maps preserving the set of such numbers. It does not establish their irrationality.

OpenAI Codex (GPT-6) developed the Lean proofs from a supplied research proposal, adapted existing libraries, checked the results and drafted the English paper. The manuscript was revised using AI feedback from Claude Code (Opus 5.5) and comments attributed to Gemini. The author has checked and understood part of the work. No independent human peer review is claimed.

## Credits and distribution

See `third_party/README.md` for the adapted sieve and detector sources. The original notices and Apache 2.0 terms are included. The Lean project is distributed under the [Apache License 2.0](LICENSE). The separate preprint is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
