import RenewableSelfRevision.Ensemble.Channel
import RenewableSelfRevision.Formation.Races

open Real Set Finset RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Ensemble.Information

variable {H O : Type*} [Fintype O]

def osc (a b : O → ℝ) := ∑ o, |a o - b o| / 2

theorem overlap (a b : O → ℝ) (ha : ∑ o, a o = 1) (hb : ∑ o, b o = 1) :
    ∑ o, min (a o) (b o) = 1-osc a b := by
  have he (o : O) : min (a o) (b o) = a o/2+b o/2-|a o-b o|/2 := by
    rcases le_total (a o) (b o) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,←sum_div,←sum_div,ha,hb,osc];ring

def common (P Q : ℕ → H → O → ℝ) (next : H → O → H) : ℕ → H → ℝ
  | 0,_ => 1
  | n+1,h => ∑ o, min (P 0 h o) (Q 0 h o) * common (fun i => P (i+1)) (fun i => Q (i+1)) next n (next h o)

def answer (P : ℕ → H → O → ℝ) (next : H → O → H) (f : H → ℝ) : ℕ → H → ℝ
  | 0,h => f h
  | n+1,h => ∑ o, P 0 h o * answer (fun i => P (i+1)) next f n (next h o)

def law (P : H → O → ℝ) := ∀ h, (∀ o, 0 ≤ P h o) ∧ ∑ o, P h o = 1

variable {P Q : ℕ → H → O → ℝ} (next : H → O → H)

theorem product (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact mul_nonneg (h _ List.mem_cons_self)
      (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))

theorem coincidence (hp : ∀ i, law (P i)) (hq : ∀ i, law (Q i)) (h : H) (δ : List ℝ)
    (hd : ∀ i, ∀ hi : i < δ.length, δ[i] ≤ 1 ∧ ∀ h, osc (P i h) (Q i h) ≤ δ[i]) :
    (δ.map (1-·)).prod ≤ common P Q next δ.length h := by
  induction δ generalizing h P Q with
  | nil => simp [common]
  | cons d δ ih =>
    have hh := (hd 0 (by simp)).2 h
    simp only [List.getElem_cons_zero] at hh
    have hu (u) := ih (fun i => hp (i+1)) (fun i => hq (i+1)) u (fun i hi => by simpa using hd (i+1) (by simpa using hi))
    simp only [List.length_cons,List.map_cons,List.prod_cons,common]
    have h0 : 0 ≤ (δ.map (1-·)).prod := by
      refine product _ (fun z hz => ?_)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      exact sub_nonneg.mpr (by simpa using (hd (i+1) (by simpa using hi)).1)
    · refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1) h0) ?_
      rw [←overlap _ _ (hp 0 h).2 (hq 0 h).2,sum_mul]
      exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hu _)
        (le_min ((hp 0 h).1 _) ((hq 0 h).1 _))


end RenewableSelfRevision.Ensemble.Information

namespace RenewableSelfRevision.Ensemble.Information

variable {H O : Type*} [Fintype O]
    {P Q : ℕ → H → O → ℝ} (next : H → O → H)
    {f : H → ℝ}

theorem prob (hp : ∀ i, law (P i)) (hf : ∀ h, f h ∈ Icc (0:ℝ) 1) (n : ℕ) (h : H) :
    answer P next f n h ∈ Icc (0:ℝ) 1 := by
  induction n generalizing P h with
  | zero => exact hf h
  | succ n ih =>
    rw [answer]
    have he := ih (fun i => hp (i+1))
    exact ⟨sum_nonneg fun o _ => mul_nonneg ((hp 0 h).1 _) (he _).1,
      (sum_le_sum (fun o _ => mul_le_of_le_one_right ((hp 0 h).1 _) (he _).2)).trans_eq
        (hp 0 h).2⟩

theorem channel_gap (hp : ∀ i, law (P i)) (hq : ∀ i, law (Q i))
    (hf : ∀ h, f h ∈ Icc (0:ℝ) 1) (n : ℕ) (h : H) :
    answer P next f n h - answer Q next f n h ≤ 1 - common P Q next n h := by
  induction n generalizing P Q h with
  | zero => simp [answer,common]
  | succ n ih =>
    rw [answer,answer,common,← (hp 0 h).2,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_le_sum
    intro o _
    have hs := ih (fun i => hp (i+1)) (fun i => hq (i+1)) (next h o)
    have hl := (prob next (fun i => hp (i+1)) hf n (next h o)).2
    have hu := (prob next (fun i => hq (i+1)) hf n (next h o)).1
    let m := min (P 0 h o) (Q 0 h o)
    have he : 0 ≤ m := le_min ((hp 0 h).1 _) ((hq 0 h).1 _)
    have h₁ := mul_le_mul_of_nonneg_left hs he
    have h₂ := mul_le_mul_of_nonneg_left hl
      (sub_nonneg.mpr (min_le_left (P 0 h o) (Q 0 h o)))
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right (P 0 h o) (Q 0 h o)) hu
    unfold m at h₁
    linarith

theorem adaptive (hp : ∀ i, law (P i)) (hq : ∀ i, law (Q i))
    (h : H) (δ : List ℝ)
    (hd : ∀ i, ∀ hi : i < δ.length, δ[i] ≤ 1 ∧ ∀ h, osc (P i h) (Q i h) ≤ δ[i])
    (hf : ∀ h, f h ∈ Icc (0:ℝ) 1) :
    answer P next f δ.length h - answer Q next f δ.length h ≤ 1-(δ.map (1-·)).prod :=
  (channel_gap next hp hq hf _ _).trans (sub_le_sub_left (coincidence next hp hq h δ hd) _)

end RenewableSelfRevision.Ensemble.Information
