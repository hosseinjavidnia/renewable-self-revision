import RenewableSelfRevision.Boundary.Onset

noncomputable section
namespace RenewableSelfRevision.Boundary.Exposure
open Set

structure Limit where
  deadline : ℝ
  work : ℝ
  overhead : ℝ
  perTime : ℝ
  time_nn : 0 ≤ deadline
  base_nn : 0 ≤ overhead
  cost_nn : 0 ≤ perTime

namespace Limit
variable (B : Limit) {H L k d t : ℝ}

def affordable (t : ℝ) :=
  0 ≤ t ∧ t ≤ B.deadline ∧ B.overhead+B.perTime*t ≤ B.work

def stop := if 0 < B.perTime then
  min B.deadline ((B.work-B.overhead)/B.perTime) else B.deadline

theorem down (t : ℝ) (ht : B.affordable t) (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    B.affordable u :=
  ⟨hu,hut.trans ht.2.1,(add_le_add_left
    (mul_le_mul_of_nonneg_left hut B.cost_nn) B.overhead).trans ht.2.2⟩

theorem infeasible (h : B.work < B.overhead) : ¬B.affordable t := by
  intro ht
  exact h.not_ge ((le_add_of_nonneg_right (mul_nonneg B.cost_nn ht.1)).trans ht.2.2)

theorem stop_iff (hb : B.overhead ≤ B.work) :
    B.affordable t ↔ t ∈ Icc 0 B.stop := by
  unfold stop
  split
  next h =>
    simp only [affordable,mem_Icc,le_min_iff,le_div_iff₀ h]
    rw [mul_comm t B.perTime]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,by linarith⟩
  next h =>
    have he := le_antisymm (not_lt.mp h) B.cost_nn
    simp [affordable,he,hb]

theorem stop_nn (hb : B.overhead ≤ B.work) : 0 ≤ B.stop :=
  ((B.stop_iff hb).mp (show B.affordable 0 from
    ⟨le_rfl,B.time_nn,by simpa using hb⟩)).2

theorem improves (hl : L < H) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    (∃ t, 0 < t ∧ B.affordable t ∧ (H+L)/2 < V H L k d t) ↔
      d*(H+L) < k*(H-L) ∧ (∃ t, 0 < t ∧ B.affordable t) :=
  onset hl hk hd B.down

theorem clipped (hb : B.overhead ≤ B.work) (hL : 0 ≤ L)
    (hl : L < H) (hk : 0 < k) (hd : 0 < d) :
    let τ := min B.stop (max 0 (peak H L k d))
    B.affordable τ ∧ ∀ t, B.affordable t → t ≠ τ → V H L k d t < V H L k d τ := by
  obtain ⟨hm,hv⟩ := optimum hL hl hk hd (B.stop_nn hb)
  exact ⟨(B.stop_iff hb).mpr hm,fun t ht => hv t ((B.stop_iff hb).mp ht)⟩

theorem zero_hazard (hb : B.overhead ≤ B.work) (hl : L < H) (hk : 0 < k) :
    B.affordable B.stop ∧ ∀ t, B.affordable t → t ≠ B.stop → V H L k 0 t < V H L k 0 B.stop :=
  ⟨(B.stop_iff hb).mpr (right_mem_Icc.mpr (B.stop_nn hb)),
    fun _ ht h => longest hl hk (((B.stop_iff hb).mp ht).2.lt_of_ne h)⟩

end Limit
end RenewableSelfRevision.Boundary.Exposure
