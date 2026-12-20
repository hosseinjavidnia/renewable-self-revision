import RenewableSelfRevision.Soft.Control
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real
variable {S A X : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)

def stationary (Q : Law S A) (R : Rule S A X) : Prop :=
  ∀ i x a j z r, R i x a j z r false → Q.dest i a = j

theorem compare {M : ℕ} {p ρ β : ℝ} (hd : stationary Q R) (hp : 0 ≤ p) (hρ : 0 < ρ)
    (hb : ∀ i j, p ≤ (1-miss Q j M i)*ρ)
    {n : ℕ} {i : S} {x : X} {v : ℝ} (h : valid Q R p β n i x v)
    (N : ℕ) (hN : n*(M+1) ≤ N)
    (F : List A → ℝ) (hf : ∀ w, 0 ≤ F w)
    (hcover : ∀ w t k, Extension Q R M n i x w t k →
      ∀ u, (w++u).length = N → ρ^k*exp (β*t) ≤ F (w++u)) :
    v ≤ Q.expect N i F := by
  induction n generalizing N i x v F with
  | zero =>
    rw [valid] at h
    refine h.trans ?_
    rw [← Q.expect_const N i (1:ℝ)]
    exact Q.expect_mono (fun w hw => by simpa using hcover _ _ _ (.nil i x) w hw)
  | succ n ih =>
    rw [Nat.succ_mul] at hN
    cases N with
    | zero => omega
    | succ N =>
    rw [expect_succ]
    rw [valid] at h
    simp only [smul_eq_mul]
    refine h (fun a => Q.expect N (Q.dest i a) (fun u => F (a::u)))
      (fun a => nonnegative Q N _ _ (fun u => hf _)) ?_
    intro a j z r c w he hw
    by_cases hw0 : w ≤ 0
    · have hq : 0 ≤ discount p c := by cases c <;> simp [discount,hp]
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq (exp_pos _).le) hw0).trans
        (nonnegative Q N _ _ (fun u => hf _))
    let l := ρ^c.toNat*exp (β*r)
    have hl : 0 < l := by unfold l; positivity
    have hc (d : List A) (hd' : bridge Q M i j a c d) :
        l*w ≤ Q.expect (N-d.length) j (fun u => F (a::(d++u))) := by
      have hlen := hd'.2.1
      have hf' (u : List A) : 0 ≤ F (a::(d++u))/l := div_nonneg (hf _) hl.le
      have h' := ih hw (N-d.length) (by omega) _ hf'
      simp only [Law.expect,smul_eq_mul,← mul_div_assoc,← sum_div] at h'
      rw [mul_comm,← le_div_iff₀ hl]
      apply h'
      intro b t k hE u hu
      rw [le_div_iff₀ hl]
      have h'' := hcover _ _ _ (.cons he hd' hE) u (by
        simp only [List.length_append,List.length_cons] at *
        omega)
      rw [List.cons_append,List.append_assoc,pow_add,mul_add,exp_add] at h''
      unfold l
      exact le_trans (by apply le_of_eq; ring) h''
    cases c with
    | false =>
      have h0 := hc [] ⟨hd _ _ _ _ _ _ he,by simp,fun _ => rfl⟩
      simpa [discount,l,hd _ _ _ _ _ _ he] using h0
    | true =>
      have h1 := detour Q (Q.dest i a) j M N (by omega) (fun u => F (a::u))
        (fun _ => hf _) (l*w) (fun d hd1 hd2 => hc d ⟨hd2,hd1,by simp⟩)
      simp only [l,Bool.toNat_true,pow_one] at h1
      refine le_trans ?_ h1
      rw [discount,if_pos rfl,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hb _ _) (exp_pos _).le) (le_of_not_ge hw0)

end RenewableSelfRevision.Soft
