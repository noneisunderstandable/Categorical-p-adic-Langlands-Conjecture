# Spherical determinant obstruction in Lean 4

**Result and scope.** Lean verifies an incompatibility theorem for the spherical test category and a reduction from an abstract ambient category. The application to Emerton–Gee–Hellmann (EGH), Conjecture 6.1.15, uses the ordinary linear dual in §6.1.8 and the integral interpretation of clause (4). The actual p-adic derived categories and the comparison with these formal inputs have not been formalized here. This is a conditional formalization of the obstruction. The Tate-twisted conjecture and the fixed-central-character construction are outside its conclusion.

Read **LeanGuide.pdf** for the argument, exact comparison assumptions and primary references. **DualityObstruction.lean** is the entire proof in one file, with only `import Std`. It is sufficient to check the theorems. The diagnostic commands at the end are intentional.

## Running the verification

Use Lean 4.19.0, pinned by `lean-toolchain`. The project has no external package dependencies. Run in the extracted directory with that version installed.

```sh
lean -DwarningAsError=true DualityObstruction.lean
```

Alternatively run `lake build`. The main source can also be opened directly in the Lean editor. With a POSIX shell, run the stronger check including fresh kernel replay.

```sh
sh verify.sh
```

The script compiles to a temporary directory, treats warnings as errors, runs the diagnostic commands, and invokes Replay.lean. That driver uses the same version of Lean's kernel in a fresh environment with Std. It checks all 716 safe, non-partial declarations from the proof module, omitting the compiler's unsafe runtime helpers. It rejects added logical axioms and checks all transitive axiom dependencies against the whitelist `propext`, `Quot.sound`, `Classical.choice`. The driver is separate from the proof. The transcript in verification.txt was produced by this command. It records the exact theorem types and axiom checks. To verify the packaged bytes before building, use `sha256sum -c SHA256SUMS` from the extracted directory on a system with GNU coreutils.

## Where to look

All names in the table have prefix `EGH.`. The code uses level zero for reduction modulo p. Composition `C.comp f g` means g after f.

| Name | Meaning |
| --- | --- |
| Spherical.Candidate | Restricted full faithfulness, duality at the residual object, and integral pro-vanishing. |
| Spherical.no_untwisted_five | Nonexistence of this candidate for p = 5 and any nonempty coset action. |
| Spherical.no_untwisted | The same obstruction for all p ≥ 5 with the given label data. |
| Ambient.no_ambient_five | Conditional theorem with separate source, target, comparison hypotheses and proposed functor. |
| Ambient.no_ambient_functor | Ambient form with arbitrary p ≥ 5 and determinant input. |
| Spherical.no_supported_diagram | Alternative proof via a filtered colimit and natural determinant projectors for odd p ≥ 5. |
| Spherical.Intertwiner.linear | Additive intertwiners commute with compatible scalars in the inverse limit. |
| FourthRoot.exact_order_four, FourthRoot.labels | Construction of a compatible unit of order four over 5 and computation of the inverse label. |
| TameMatrix.tame5_labels | Determinants of inverse transpose and inverse-cyclotomic twist for 2 by 2 matrices modulo 5. |
| Control.incl_full, Control.incl_faithful, Control.incl_integral, Control.fails_duality | A fully faithful supported example once compatibility with duality is dropped. |

## Mathematical boundary

* The concrete source uses the prime coefficient ring ℤₚ through quotients modulo pⁿ. General coefficient extensions require extra scalar structure. The generic theorem Blocks.no_embedding is available for other categories once the appropriate hypotheses are supplied.
* The ambient comparison assumes a full and faithful inclusion of the spherical subcategory, the source formula EGH (6.1.7), the product decomposition over determinant labels with their ordinary inversion, and the crystalline determinant condition at the selected tame element. These inputs are exposed in the signature, structures and definitions. They are not declared as Lean axioms.
* The project proves the consequences of the integral support presentation on maps to constants. Identifying the completed lattice and passing from the actual stack and higher pro-category to this presentation remain external. Support after inverting p alone is insufficient.
* The matrix examples and the explicit ℤ₅ unit check the normalization. The argument does not construct local class field theory, the Emerton–Gee stack, or a derived dualizing complex.

The PDF source is self-contained and may be rebuilt with three passes of pdfLaTeX. The companion paper and its source from the revised edition are included unchanged in Companion/. The paper gives the original cofiber proof. The Lean file follows the alternative cancellation proof in LeanGuide.pdf.
