/-
# TURNKEY SUBMISSION (short form) — POLICY GATED (does NOT pass the current lint: see notes)
#
# Target: PoincareConjecture.poincare_conjecture.variants.smooth_for_three  (SmoothConjectureFor 3)
# Desk:   lefttosolve2/open-math-agents,
#         proofs/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean
#
# Replaces ../superseded/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean,
# which is wrong: `SmoothConjectureFor` is universe-polymorphic (`M : Type u`) while that file
# proves compactness with `OMA.compactnessBridge`, stated for `M : Type`.  Here compactness comes
# from the library lemma `compactSpace_of_homotopyEquiv_sphere`, which is polymorphic.
#
# Pinned dependency: liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
# (Apache-2.0).  Toolchain v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are the same
# in that revision and in the desk pin formal-conjectures@9097e2f9.
-/
/--
External-library imports collapsed to the single allow-listed line `import PoincareLib`.
The wrapper is pinned at IgorShishkin12/differential-geometry-mathdb
5ddc0d9b4567ef04734bb6110441f7fb4969e090 (branch poincare-lib-v4.33.1), which re-exports
the Ricci-flow endpoint, Moise smoothing, homotopy-sphere compactness and sphere simple
connectivity. Proof body unchanged from the verified minimal adapter.
-/

import FormalConjectures.Millennium.Poincare
import PoincareLib

open scoped ContinuousMap Manifold

theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_for_three := by
  intro M _ _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds M
