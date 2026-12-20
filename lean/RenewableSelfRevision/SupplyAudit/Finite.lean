import RenewableSelfRevision.SupplyAudit.History

/-! The finite-age price bound concerns all available rows including
transients. The cutoff is an absolute count and need not be positive. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X Y : Type} [Fintype X] [Fintype E] [Fintype A]
  [Fintype S] [Fintype J] {M : Menu S E A J}
  {L : M.UnitLaw X} {q : E → ℕ} {t d m : ℝ} {i : X} {h : S → ℝ} {θ : J → ℝ}

def normalizedPrice (θ : J → ℝ) (h : S → ℝ) (m : ℝ) : J ⊕ S ⊕ S → ℝ :=
  Sum.elim θ (Sum.elim (fun s => log (h s/m)) 0)

omit [Fintype E] [Fintype A] in
theorem normal (hm : 0 < m) (hh : ∀ s, m ≤ h s) (j : X) :
    L.potential (normalizedPrice θ h m) j =
    exp (∑ a, θ a * L.stock j a) * (h (L.mode j)/m) := by
  simp only [potential,charge,budget,normalizedPrice,Fintype.sum_sum_type,Sum.elim_inr,
    Sum.elim_inl,Pi.zero_apply,mul_ite,mul_one,mul_zero,zero_mul,sum_const_zero,add_zero]
  simp [exp_add,exp_log (div_pos (hm.trans_le (hh _)) hm)]

def tailAt (t k : ℝ) (c : ℕ) : ℝ :=
  if (t ≤ 0 ∧ c ≤ k) ∨ (0 ≤ t ∧ k ≤ c) then 1 else 0

theorem finite_price (hm : 0 < m) (hh : ∀ s, m ≤ h s) (hn : 0 ≤ θ)
    (hd : 0 ≤ d)
    (hb : ∀ s, (M.load q t).out (priced (M.load q t) Set.univ
      (M.tariff θ (log ∘ h))) s ≤ d)
    (u : Policy A X E Y) (y : Y) (n : ℕ) (k : ℝ) :
    L.paths q u n i y (tailAt t k) ≤
      exp (∑ a, θ a * L.stock i a) * (h (L.mode i)/m) * exp (-t*k) * d^n := by
  let w := normalizedPrice θ h m
  have hw : 0 ≤ w := by
    rintro (j|s|s)
    · exact hn j
    · exact log_nonneg ((one_le_div hm).mpr (hh s))
    exact le_rfl
  have hv (j) : 1 ≤ L.potential w j := by
    rw [show w = normalizedPrice θ h m from rfl,normal hm hh]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (sum_nonneg fun a _ =>
      mul_nonneg (hn a) (L.stocks j a))) ((one_le_div hm).mpr (hh _))
  have he : charge M.data w = M.tariff θ (log ∘ h) := by
    rw [M.charge_eq]
    ext e
    simp [tariff,w,normalizedPrice,log_div (hm.trans_le (hh _)).ne' hm.ne']
    ring
  have hu (j : X) (_ : reach L.graph i j) (a : A) :
      L.row q t j a (L.potential w) ≤ d * L.potential w j := by
    have ep : part Set.univ (L.potential w) = L.potential w := by ext; simp [part]
    have ht := local_price (i:=j) (L:=L) (v:=L.potential w)
      (C:=Set.univ) (D:=Set.univ) hw (fun _ _ _ _ => trivial) (fun _ _ => rfl) a q t
    rw [ep,he] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le)
  have hc (c : ℕ) : tailAt t k c ≤ exp (-t*k) * exp (t*c) := by
    rw [tailAt,←exp_add]
    split
    next ht =>
      rw [one_le_exp_iff]
      rcases ht with ⟨hl,hr⟩|⟨hl,hr⟩
      · linarith only [mul_le_mul_of_nonpos_left hr hl]
      · linarith only [mul_le_mul_of_nonneg_left hr hl]
    exact (exp_pos _).le
  refine (path_bound hd hv hu (exp_pos _).le hc .refl u y n).trans_eq ?_
  rw [show w = normalizedPrice θ h m from rfl,normal hm hh]
  ring

end RenewableSelfRevision.Supply.Menu.UnitLaw
