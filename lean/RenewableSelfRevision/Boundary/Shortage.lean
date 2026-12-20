import RenewableSelfRevision.Boundary.Transfer
import RenewableSelfRevision.Boundary.Slack

noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Set

namespace Trial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Floors} {E : Events Ω} {u a b₀ b₁ : ℝ} {Y : Set Ω}

/-- Y records all invitations. E.offer records only payable invitations.
A payment refusal can have its own fallback, including no service. -/
theorem shortage (T : Trial F E μ 0) (hy : MeasurableSet Y) (hin : E.offer ⊆ Y)
    (hu : u ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (hf : F.u = u*a)
    (hi : μ.real (E.prepared ∩ Y) = μ.real E.prepared * u)
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁)
    (hd₀ : μ.real (E.prepared \ Y) * b₀ ≤ μ.real ((E.prepared \ Y) ∩ E.service))
    (hd₁ : μ.real ((E.prepared ∩ Y) \ E.offer) * b₁ ≤
      μ.real (((E.prepared ∩ Y) \ E.offer) ∩ E.service)) :
    F.G*((1-u)*b₀ + u*((1-a)*b₁ + a*F.s*F.tested)) ≤ μ.real E.service := by
  have he : E.prepared ∩ Y ∩ E.offer = E.prepared ∩ E.offer := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hin h.2⟩,h.2⟩⟩
  have ho := measureReal_inter_add_diff (μ:=μ) (s:=E.prepared) hy
  rw [hi] at ho
  have hm := measureReal_inter_add_diff (μ:=μ) (s:=E.prepared ∩ Y) E.mu
  rw [he,T.offer,hf,hi] at hm
  have hd : F.G*(1-u)*b₀ ≤ μ.real ((E.prepared \ Y) ∩ E.service) :=
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right T.prep (sub_nonneg.mpr hu.2)).trans_eq (by linarith)) h₀).trans hd₀
  have hs : F.G*u*(1-a)*b₁ ≤ μ.real (((E.prepared ∩ Y) \ E.offer) ∩ E.service) :=
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right T.prep hu.1)
        (sub_nonneg.mpr ha.2)).trans_eq (by linarith)) h₁).trans hd₁
  have hp := add_le_add hd hs
  rw [←measureReal_union (Set.disjoint_left.mpr fun _ h h' => h.1.2 h'.1.1.2)
    (((E.mp.inter hy).diff E.mu).inter E.ms)] at hp
  have hg : F.G*(1-u)*b₀ + F.G*u*(1-a)*b₁ ≤ μ.real E.direct := by
    refine hp.trans (measureReal_mono ?_)
    rintro x (h|h)
    · exact ⟨⟨h.1.1,fun hx => h.1.2 (hin hx)⟩,h.2⟩
    exact ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
  have hl := (mul_le_mul_of_nonneg_right T.live_bound F.test_nn).trans T.conditional
  rw [Floors.live,hf] at hl
  linarith [E.paid_mass μ]

end Trial

namespace Shortage

/-- All invitations arrive. One fair bit pays or refuses, and the other
is the fair guess on refusal. On a paid invitation service is certain. -/
def service (e paid guess : Bool) : ℝ := if paid || (guess == e) then 1 else 0
def success (e : Bool) := Slack.uniform.avg (fun a => Slack.uniform.avg (service e a))

theorem refusal (e : Bool) :
    Slack.uniform.avg (service e true) = 1 ∧ Slack.uniform.avg (service e false) = 1/2 ∧
    success e = 3/4 ∧ success e < 1 := by
  cases e <;> norm_num [success,Slack.uniform,service,Mass.avg]

end Shortage
end RenewableSelfRevision.Boundary
