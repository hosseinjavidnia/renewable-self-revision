import RenewableSelfRevision.Commit.Rates
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}

theorem headroom {w W : ℝ} (hw : 9/10*W ≤ w) (hW : 20 ≤ W) :
    85/100 < (w+1)/(W+2) := by
  rw [lt_div_iff₀ (by linarith : 0 < W+2)]
  linarith

theorem floor {I : Type*} [Fintype I] (μ v : I → ℝ) (A : Finset I)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (ha : ∀ i ∈ A, 85/100 ≤ v i) (hd : ∀ i ∉ A, v i = -1) :
    (1+85/100)*(∑ i ∈ A, μ i)-1 ≤ ∑ i, μ i*v i := by
  have he : ∑ i ∈ A, μ i = ∑ i, if i ∈ A then μ i else 0 := by
    rw [← Finset.sum_filter];simp
  rw [he,Finset.mul_sum,←hs,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    rw [hs]
    linarith [mul_le_mul_of_nonneg_left (ha i h) (hμ i)]
  rename_i h
  simp [hd i h]

def slack (p : Trial) := min (1/10) ((p.afterReport combined-p.afterReport replace)/3)

theorem slack_pos (hp : p.passes) : 0 < p.slack :=
  lt_min (by norm_num) (div_pos (sub_pos.mpr hp.2.2.2.1) (by norm_num))

structure Reading (p : Trial) (s : Act → ℝ) (f : Act → Four) (b : ℝ) : Prop where
  lower : ∀ a, s a ≤ p.afterReport a
  base : p.afterReport hold ≤ b
  over : b ≤ p.afterReport hold + p.slack
  under : p.afterReport combined - p.slack ≤ s combined
  rows : ∀ i, (1+85/100)*p.afterReport combined-1-p.slack ≤ f combined i

def menu := [hold,replace,combined]

theorem selected {s : Act → ℝ} {f : Act → Four} {b : ℝ} {paid : Act → Prop}
    (hp : p.passes) (hc : paid combined) (hs : Reading p s f b)
    [DecidablePred (gate paid s b f)] :
    chooseBundle (gate paid s b f) s menu = some combined := by
  have h1 := hp.2.1
  have h2 := hp.2.2.1
  have h3 := hp.2.2.2.1
  have he : p.slack ≤ (p.afterReport combined-p.afterReport replace)/3 :=
    min_le_right _ _
  have hx : p.slack ≤ 1/10 := min_le_left _ _
  have ok : gate paid s b f combined :=
    ⟨hc,by linarith [hs.over,hs.under], fun i => by linarith [hs.rows i]⟩
  have hw : combined ∈ menu := by simp [menu]
  have hv := chosen_spec (gate paid s b f) s menu
  cases h : chooseBundle (gate paid s b f) s menu with
  | none =>
    rw [h] at hv
    exact (hv _ hw ok).elim
  | some a =>
    rw [h] at hv
    have hh := hv.2.2 combined hw ok
    cases a
    · exfalso;linarith [hs.lower hold,hs.under]
    · exfalso;linarith [hs.lower replace,hs.under]
    rfl

end Trial
end RenewableSelfRevision.Commit
