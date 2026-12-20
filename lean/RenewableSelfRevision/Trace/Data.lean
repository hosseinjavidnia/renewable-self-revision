import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactness.Compact

/-! Interface from the energy and face trace problem on the reflecting box.
F is the type of admissible normalized nonnegative functions. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Trace

structure Data (F ι : Type*) where
  energy : F → ℝ
  trace : F → ι → ℝ
  nn : ∀ f, 0 ≤ energy f
  interior : ∃ f, trace f = 0
  mix : ∀ f g, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    ∃ h, trace h = a • trace f + b • trace g ∧ energy h ≤ a*energy f+b*energy g
  compact : ∀ K : ℝ, IsCompact {p : (ι → ℝ) × ℝ |
    ∃ f, trace f = p.1 ∧ energy f ≤ p.2 ∧ p.2 ≤ K}

def shifted {F ι : Type*} [Fintype ι] (D : Data F ι) (variance m : ι → ℝ) (f : F) :=
  D.energy f + (∑ i, m i * D.trace f i)/2 + (∑ i, (m i)^2 / variance i)/2

end RenewableSelfRevision.Trace
