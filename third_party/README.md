# Third-party Lean sources

The four files in [MillsRigidity/Sieve](../MillsRigidity/Sieve) are ports of Abdulrahman Diaa's [Selberg sieve in Cslib Frontier](https://github.com/cslib-community/cslib-frontier/tree/3d94854f2eb15385c6d24ca9e00f36be3abea1c5/CslibFrontier/Foundations/NumberTheory/SelbergSieve). The original copyright notices are retained. Imports, coercions and tactic proofs were adapted for mathlib 4.35.0. See the [Apache 2.0 licence](../MillsRigidity/Sieve/LICENSE).

[Detector.lean](../MillsRigidity/Detector.lean) adapts Skyler Niedzielski's [PrimeIntervalScaled.lean](https://github.com/ChironTheCentaur/rh-lab-mills/blob/36de9012904ae207add5febbd9c120a1a64f20f5/MillsUncond/PrimeIntervalScaled.lean), building on Tomas Ortega's [Sidon library](https://github.com/TomasOrtega/Sidon/tree/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/Sidon/NumberTheory). We retain a lower bound for the contribution from primes and bound the contribution of each prime from above to count primes. See the [Apache 2.0 licence](Apache-2.0.txt) and the [upstream notices](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/THIRD_PARTY_NOTICES.md).

The exact revisions of the external build dependencies are in [lake-manifest.json](../lake-manifest.json).
