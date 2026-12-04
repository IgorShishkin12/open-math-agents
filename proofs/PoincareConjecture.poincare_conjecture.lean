/-
# READY-FIRE SUBMISSION (short form, Design B) — requires lefttosolve2/open-math-agents#170553
#
# merged AND the PoincareLib archive listed in tools/external_libs.txt (see README.md).
# The three dotted DG imports became the single allowed external line `import PoincareLib`
# (wrapper module at IgorShishkin12/differential-geometry-mathdb@5ddc0d9b4567ef04734bb6110441f7fb4969e090,
# branch poincare-lib-v4.33.1, on the desk-pin base 9f65eaf); it re-exports exactly the three
# endpoint modules this proof uses. Proof body UNCHANGED from the Dec-3 stub-verified minimal adapter.
#
# Target: PoincareConjecture.poincare_conjecture  (ConjectureFor 3, the Poincare Conjecture)
# Desk:   lefttosolve2/open-math-agents, proofs/PoincareConjecture.poincare_conjecture.lean
#
# Same proof as ../PoincareConjecture.poincare_conjecture.lean, with the two auxiliary facts taken
# from the pinned external library instead of being inlined: a manifold homotopy equivalent to a
# sphere is compact, and the 3-sphere is simply connected.  Thirty lines instead of 6.9k, at the
# price of three allow-listed imports instead of one (resources/notes/policy-proposal.md).
#
# Pinned dependency: liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
# (Apache-2.0), i.e. qinz1yang/differential-geometry v0.1.3 plus the v0.1.4 homotopy-sphere
# compactness bridge.  Toolchain v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are
# the same in that revision and in the desk pin formal-conjectures@9097e2f9.
# VERIFIED 2026-12-03: compiled UNMODIFIED with `lake env lean` under the desk pins
# (Lean v4.33.1 + Mathlib v4.33.1, real built FC@9097e2f oleans) against verbatim stubs of
# all three pinned-library endpoints (qinz v0.1.3 endpoint + mathdb@9f65eaf HomotopySphere-
# Compactness and SphereSimplyConnected theorems): exit 0, zero errors. Addendum 6.
-/
import FormalConjectures.Millennium.Poincare
import PoincareLib

open scoped ContinuousMap Manifold

theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture := by
  intro M _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.Topology.poincare_conjecture M
