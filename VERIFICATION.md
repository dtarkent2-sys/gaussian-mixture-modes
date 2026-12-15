# Verification scope · 15 December 2026

The current paper contains three Lean theorems and a subsequent analytical extension. The original [proof snapshot](https://github.com/dtarkent2-sys/gaussian-mixture-modes/tree/4d077ad0ad6bd29992d42d04c264b3db383564f8) and the revised manuscript use the same Lean inputs. The historical replay and digests below cover Theorems 1.2–1.4 only.

| Manuscript | Evidence |
|---|---|
| Theorems 1.2–1.4 | Lean statements and solutions selected by [Comparator](comparator.json) |
| Corollary 1.5 | Direct arithmetic consequence |
| Theorem 1.6 and Lemma 5.1 | Analytical argument in Section 5, outside Lean |
| Section 5.1 | Explicit construction for four components, with rational checks of scalar inequalities |

### Checks for this revision

From the project root, run `python3 checks/verify.py` with Python 3.9 or later. It requires no extra packages. The script checks the lattice inequalities, counts for the first 100 values of $m$, the four-line scalar bounds and every pentagram disc in Table 2. For the latter it checks exact separation, a negative definite upper bound on the Hessian over the whole disc and the centre gradient bound needed for strict boundary drop.

The previous text rounded the maximum gradient norm down to a strict bound of $1.1$ times $10^{-6}$. The centre numbered 13 has norm about $1.10154$ times $10^{-6}$. The revised bound is $1.11$ times $10^{-6}$, still below the threshold $10^{-5}$. The Lean certificates are unchanged.

The finite checks do not certify the all-component extension. No new Lean or Comparator run is claimed for this manuscript revision.

---

# Local verification · 14 December 2026

Lean 4.35.0 on Linux built the statement and proof targets with the pinned
Mathlib cache. The default build completed successfully (9,088 jobs).
Warnings included the three intentional statement holes and style diagnostics.
The following excerpts come from the module version in this repository.

## Axiom audit

A file importing Main ran #print axioms on each theorem.

```text
'slab_lifting_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'gmm_modes_2d_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'gmm_modes_2d_pentagram_20' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparator replay

The command `lake comparator --paranoid` exited successfully.
NanoDa ran twice. These are local results and carry no registry verdict.

```text
nanoda kernel accepts the solution
Lean paranoid kernel accepts the solution
checked 30021 declarations
lean4lean kernel accepts the solution
nanoda kernel accepts the solution
con-leche: accepted 30024 declarations (--verified)
con-leche kernel accepts the solution
con-ron: accepted 30024 declarations (--verified)
con-ron kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

## SHA-256 of the verified inputs

All 40 Lean files, the Lake configuration, dependency manifest, toolchain and
Comparator configuration were checked against the files used for replay.

```text
2bee5d79f04041b97e56aeee05e9855c2b3d2b0ce842b37f5cd22cb489c58ef7  Challenge.lean
612ce06bb3d4d6d442cf45037aae9bfc9ae54363bcc524026061248e6235c895  Main.lean
e86fef34f84027f77aa3e5232f165d78b5ca483b39d66784b858ca5f32dca97f  Lemmas/DoubleTriangleAssembly.lean
9b17b7622e1605c35bfc765ef8b579522fbef23b50d916d595c03ea02bdc924f  Lemmas/DoubleTriangleCore.lean
0b94d0ee84fb368ee41b597c31174adb902658de46bbab682de59b0e8e2e5122  Lemmas/DoubleTriangleCoreCert.lean
33d7e33b1af84a3c37b7c619481ace16a6f3267de51f6c9939ddadc1f83f0046  Lemmas/DoubleTriangleFan.lean
a6e49ea537252d6d8d806976027a234da5e06009fca0197b63cd3bae185ed7fd  Lemmas/DoubleTriangleFanCert.lean
5459761299056eb39cdfc7437d662d7aeab696fcec073e7e953d469a91e91ab3  Lemmas/ExpBounds.lean
823b28cd6a93a15623a1a7da8c3ebc9776e8dd1746191e0c165612fed4456170  Lemmas/FanCounting.lean
4563707eb6bd774e9686d4536d0352a4031ec71a043c657edff74241532f1d54  Lemmas/GmmSlabFoundation.lean
90c28b08c7aa8a1217b9b4cc2fa3c3337aec1d16afd35e428c3540f9daadb908  Lemmas/PentaCert.lean
1076894ba9396d8959716933705497b9596f5bcda3752f3c9c44ce083012cdae  Lemmas/PentaD0.lean
34bb5c1893c7ef9e8cc9144315e6222213bd5f781affd8b5cacdff28307c6ee3  Lemmas/PentaD1.lean
340202453d77e3e6b19ededd8bec45b1411d0a9680fc515cbd978585ebe91f6b  Lemmas/PentaD10.lean
b0857e06d475040c33f219a68dec971b5a79ea9bcc0e3dd246bf915bb5c5f15c  Lemmas/PentaD11.lean
5bc76db076c4418542c423a06082f01f91e96be71ab71a1cd7fa78d82b64edc1  Lemmas/PentaD12.lean
b343f21fa5884453fa20c26c2142febb407ca625347b4a4f72be8c0c8502135b  Lemmas/PentaD13.lean
ebb55f5d63d29d33b0c94496eb8c120073a90cf7835177ab2ce10b0c9babc430  Lemmas/PentaD14.lean
80f4057ee32ae1628871578f8714f18d9d842f44f1cdab362f9824492ebd7f93  Lemmas/PentaD2.lean
cb7f118ac78e5b2211364e5355f2dad76d814b7d901b801f4ae9c4639419f3c7  Lemmas/PentaD3.lean
79b75842cbe1bf73259df444b5ae9077e73f983827dde8576dea60fb49004915  Lemmas/PentaD4.lean
eb3b50b32c55df7e7a61f1b9f5d31c1cbfa80279cb1a5c646866c1620869589c  Lemmas/PentaD5.lean
1d06c5e0acfe2553a20c523336a41b39790a093d9ac10a639b14f7bcf2179375  Lemmas/PentaD6.lean
6d6cf2dcf0fd90d5de7b66f66d1d5a1b64d3fb3a1d31e82f579786059ab9f0f4  Lemmas/PentaD7.lean
e8f422bf79a4a2806d16b397bed947e791864633b582c960740949b27c57f4ee  Lemmas/PentaD8.lean
3401a9733c8acfe32e07cf459f3da17938965811d2562d07d6173b1c550620f8  Lemmas/PentaD9.lean
f426b5553dcb4e3a516d18d6c9c8f668f4fd093a59a66ddd65c6e20bdab0ad4e  Lemmas/PentaData.lean
22936232d7e325b8c2a3d9f51cacbe2635727fb61079b1842f8ca444a342324f  Lemmas/PentaExp.lean
3b3ea8ae57a6d2ff4bc9943446f87ae9ff32ca629760b57d7277332843312ccd  Lemmas/Pentagram.lean
b6d16a3449a499117d84d185ef7b68cde1f4c391dca06e918482aaca85d1dfeb  Lemmas/PsiPhaseTail.lean
51d40e25784a8571929fb2c1128db920e160bec5532a6f661e9e914ee8a71fa7  Lemmas/PsiSqAnti.lean
51d40e25784a8571929fb2c1128db920e160bec5532a6f661e9e914ee8a71fa7  Lemmas/PsiSqMono.lean
cbd95452a9d45f351773ecd3349985bf0bbc9e8dd13f311c18180881dc4d2caa  Lemmas/QuadForm.lean
6809cdd844d2fbd3aa7cef7b80520d361c003c2bc7037a6a1323c8ec1666e675  Lemmas/SlabBoundaryDrop.lean
e97b1e27d82eb4d10992447d0bdb029d350257f1e364cd3b0762c17452e1e644  Lemmas/SlabCertEngine.lean
b3ea6fa3d35cccc1da4648a7a3eaecc28e41afa79818b62d156472b50c06f8ff  Lemmas/SlabConcavity.lean
5d770944b7be432ed1526831783898e5958e20851b20fd7d5a57f091520e3525  Lemmas/SlabDiskCert.lean
7a627b5211e36856a789b292e6a005633fb34aecbe3e0deac4c17ab569c06101  Lemmas/SlabFirstDeriv.lean
0d3dd788cf311f1a28717c7186c9a2ded2570d234ac78db319c33621baf9aa86  Lemmas/SlabSecondDeriv.lean
789c3033ab54192b4ad9a5ff71f773bc6dac7b802fe1ed28bdee889ebe6ed208  Lemmas/TaylorTangent.lean
dc882d861faa1a345b9bfc74dd7a803237cbba995884e0c9c00d1224053a3bc5  lake-manifest.json
ac34ac3739a85dbf3e0834e7f9bab246b07c82267f8ce20c9ab47b4085f3caf2  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
42baf69aa3493444a99c954a4f26aca5c3d5900adb45e4506e106ef04ad63535  comparator.json
```
