import RenewableSelfRevision.Soft.Signals
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve
variable {S A X ι : Type*} [Fintype A] (Q : Law S A) {R : Rule S A X}
  {U : ι → S → A → ℝ} {K : ℝ} {y : ι → ℝ}

theorem head_step (U : ι → S → A → ℝ) (i : S) (a : A) (w : List A) (y : ι → ℝ) :
    Q.balances (single U) y i (a::w) =
      Q.balances (single U) (fun l => max 0 (y l + U l i a)) (Q.dest i a) w := by
  ext l
  simp [balances,single,book,run]

theorem growth (hk : 0 ≤ K) (h : ∀ l i a, U l i a ≤ K) (hy : 0 ≤ y)
    (i : S) (w : List A) (l : ι) :
    Q.balances (single U) y i w l ≤ y l + w.length*K := by
  induction w generalizing i y with
  | nil => simp [balances_nil]
  | cons a w ih =>
    rw [head_step,List.length_cons,Nat.cast_succ]
    have h' := ih (y:=fun j => max 0 (y j+U j i a)) (fun _ => le_max_left ..) (Q.dest i a)
    have h2 : max 0 (y l + U l i a) ≤ y l + K :=
      max_le (add_nonneg (hy l) hk) (add_le_add_left (h _ _ _) _)
    linarith

def near (G : Set (ι → ℝ)) (B d : ℝ) (z : ι → ℝ) : Prop :=
  ∃ g ∈ G, ∀ l, z l ≤ B * g l + d

theorem near.weaken {G : Set (ι → ℝ)} {B d e : ℝ} {z : ι → ℝ}
    (h : near G B d y) (h' : ∀ l, z l ≤ y l + e) : near G B (d+e) z := by
  obtain ⟨g,hg,hg'⟩ := h
  exact ⟨g,hg,fun l => by linarith [hg' l,h' l]⟩

theorem near.up {G : Set (ι → ℝ)} {B d e : ℝ}
    (h : near G B d y) (h' : d ≤ e) : near G B e y := by
  obtain ⟨g,hg,hg'⟩ := h
  exact ⟨g,hg,fun l => (hg' l).trans (add_le_add_left h' _)⟩

variable {Q} {G : Set (ι → ℝ)} {B : ℝ} {H : S → A → ℝ} {x : X → ι → ℝ}
    {M n : ℕ} {i : S} {z : X} {b : List A} {r : ℝ} {k : ℕ}

theorem Rules.prefix (s : Rules Q R G B K U H x) (h : Extension Q R M n i z b r k)
    {d : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y)
    (hx : ∀ l, y l ≤ x z l + d) (h0 : near G B d y) :
    Q.endpoints (single U) (near G B (d+(M+2:ℝ)*K*k)) y i b := by
  have hp := s.pos
  induction h generalizing d y with
  | nil =>
    intro a b e
    rw [(List.nil_eq_append_iff.mp e).1,balances_nil]
    simpa using h0
  | @cons n i z a j z' r c u w t k he hb _ ih =>
    let v := a::u
    let l := (M+2:ℝ)*K
    have hl : 0 ≤ l := by unfold l; positivity
    have e : Q.last i v = j := hb.1
    have hh : ∀ m, Q.balances (single U) y i v m ≤ x z' m + (d + l*c.toNat) := by
      intro m
      cases c with
      | false =>
        have hv : v = [a] := by simp [v,hb.2.2 rfl]
        rw [hv,head_step,balances_nil]
        simp only [Bool.toNat_false,Nat.cast_zero,mul_zero,add_zero]
        exact max_le (add_nonneg (s.nn _ _) hd)
          (by linarith [(s.ref _ _ _ _ _ _ he).2 m,hx m])
      | true =>
        have hu : (v.length:ℝ) ≤ M+1 := by exact_mod_cast Nat.succ_le_succ hb.2.1
        simp only [Bool.toNat_true,Nat.cast_one,mul_one,l]
        linarith [mul_le_mul_of_nonneg_right hu hp,(s.changed _ _ _ _ _ _ he).2 m,
          growth Q hp s.debit hy i v m,hx m]
    have hz : near G B (d+l*c.toNat) (Q.balances (single U) y i v) := by
      obtain ⟨g,hg,hg'⟩ := s.test _ _ _ _ _ _ _ he
      exact ⟨g,hg,fun m => by rw [← hg']; exact hh m⟩
    have hstep := ih (add_nonneg hd (mul_nonneg hl (Nat.cast_nonneg _)))
      (Q.balances_nn _ hy _ _) hh hz
    rw [show d+(M+2:ℝ)*K*↑(c.toNat+k) = d+l*c.toNat+(M+2:ℝ)*K*k by
        rw [Nat.cast_add]; unfold l; ring]
    intro a' b' eq
    change v++w = a'++b' at eq
    rcases List.append_eq_append_iff.mp eq with ⟨m,hm,hm'⟩|⟨m,hm,hm'⟩
    · rw [hm,balances_join,e]
      exact hstep m b' hm'
    · have hlen : a'.length ≤ v.length := by rw [hm,List.length_append]; omega
      refine near.up ?_ (le_add_of_nonneg_right (show 0 ≤ (M+2:ℝ)*K*k by positivity))
      cases c with
      | false =>
        have hv : v = [a] := by simp [v,hb.2.2 rfl]
        cases a' with
        | nil => simpa [balances_nil] using h0
        | cons a' w' =>
          rw [hv,List.cons_append] at hm
          have ht : a'::w' = v := by
            rw [hv,← (List.cons.inj hm).1,(List.nil_eq_append_iff.mp (List.cons.inj hm).2).1]
          rw [ht]
          exact hz
      | true =>
        have hv : (v.length:ℝ) ≤ M+1 := by exact_mod_cast Nat.succ_le_succ hb.2.1
        have ha : (a'.length:ℝ) ≤ v.length := by exact_mod_cast hlen
        apply h0.weaken
        intro m'
        simp only [Bool.toNat_true,Nat.cast_one,mul_one,l]
        linarith [growth Q hp s.debit hy i a' m',mul_le_mul_of_nonneg_right
          (show (a'.length:ℝ) ≤ M+2 by linarith) hp]

end RenewableSelfRevision.Soft
