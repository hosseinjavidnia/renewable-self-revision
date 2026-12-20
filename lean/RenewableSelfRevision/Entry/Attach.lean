import RenewableSelfRevision.Entry.Cycle

/-! Attach a chunk to its own visited component by a pair of short
connecting paths. Each positive bucket has a usable site, regardless
of reducibility within the support of the flow. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} {G : Graph S E} {i j z : S}

namespace Family

def wrap (A : G.Family i j) {v w : List E} (h : G.walk z i v) (k : G.walk j z w) :
    G.Family z z where
  members := A.members.image (fun a => v++a++w)
  nonempty := A.nonempty.image _
  n := v.length+A.n+w.length
  length := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    simp [A.length a ha,add_assoc]
  walks := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (h.join (A.walks a ha)).join k

theorem wrap_mass (A : G.Family i j) {v w : List E} (h : G.walk z i v) (k : G.walk j z w) :
    log (A.wrap h k).mass =
      log (product G.p v)+log A.mass+log (product G.p w) := by
  have hi : Function.Injective (fun a : List E => v++a++w) := fun _ _ he =>
    List.append_cancel_left (List.append_cancel_right he)
  have he : (A.wrap h k).mass = product G.p v * A.mass * product G.p w := by
    simp only [mass,wrap,sum_image hi.injOn,product_append,mul_sum,sum_mul]
  rw [he,log_mul (mul_pos (G.product_pos _) A.mass_pos).ne' (G.product_pos _).ne',
    log_mul (G.product_pos _).ne' A.mass_pos.ne']

theorem wrap_counts (A : G.Family i j) {v w : List E} (h : G.walk z i v) (k : G.walk j z w)
    {x : E → ℝ} (hx : A.includes x) : (A.wrap h k).includes x := by
  intro b hb e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  rw [count_append,count_append,Pi.add_apply,Pi.add_apply]
  exact (hx a ha e).trans ((le_add_of_nonneg_left (count_nn v e)).trans
    (le_add_of_nonneg_right (count_nn w e)))

end Family

variable [Fintype S] [Fintype E] {x : E → ℝ} {w : List E}

def penalty (G : Graph S E) := ∑ e, |log (G.p e)|
def allowance (G : Graph S E) [Fintype S] := Fintype.card S * G.penalty

theorem short_toll (G : Graph S E) (v : List E) (hv : v.length ≤ Fintype.card S) :
    -G.allowance ≤ log (product G.p v) := by
  rw [log_product G.p (fun e => (G.pos e).le) v (fun e _ => G.pos e),allowance,
    penalty,mul_sum,←sum_neg_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [neg_le,←abs_neg (log (G.p e))]
  have hh : count v e ≤ (Fintype.card S : ℝ) :=
    (count_bound v e).trans (Nat.cast_le.mpr hv)
  rw [←mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (count_nn v e)).trans
    (mul_le_mul_of_nonneg_right hh (abs_nonneg _))

theorem attach (h : G.Flow x) (hw : G.walk i j w)
    (hv : ∀ e, 0 < x e → G.visits i w (G.src e))
    {n : ℕ} (hn : 0 < n) (b : G.Positive x n) :
    ∃ k : ℕ, n ≤ k ∧ k ≤ n+2*Fintype.card S ∧
      (Family.single hw).Adds k (bucketCount b.val)
        (log (G.raw x b.val) - 2*G.allowance) := by
  let B : G.Family b.val.1 b.val.2.1 :=
    { members := G.fiber x b.val
      nonempty := (G.active x _).mp b.property
      n := n
      length := fun v h' => (G.mem_fiber x h _ v h').1
      walks := fun v h' => (G.mem_fiber x h _ v h').2.1 }
  have hb : B.includes (bucketCount b.val) := by
    intro v h' e
    rw [(G.mem_fiber x h _ v h').2.2.1]
  obtain ⟨v,hv'⟩ := B.nonempty
  obtain ⟨hl,hh,_,_,hp⟩ := G.mem_fiber x h b.val v hv'
  have hu : G.visits i w b.val.1 := by
    cases v with
    | nil => simp at hl; omega
    | cons e v =>
      have hs : G.src e = b.val.1 := hh.1.1
      exact hs ▸ hv e (hp e (by simp))
  obtain ⟨k,hk,h1,h2⟩ := hu
  have hr := G.returns_on_support h hh.1 hp
  rw [hh.2] at hr
  obtain ⟨u,hu,hu'⟩ := h1.short
  obtain ⟨r,hr,hr'⟩ := (hr.trans h2).short
  refine ⟨(B.wrap hu hr).n,?_,?_,(Family.single hw).anchored
    (B.wrap hu hr) (Family.single_seen hw hk) (B.wrap_counts hu hr hb) ?_⟩
  · change n ≤ u.length+n+r.length
    omega
  · change u.length+n+r.length ≤ _
    omega
  rw [B.wrap_mass hu hr]
  change log B.mass - _ ≤ _
  linarith [G.short_toll u hu',G.short_toll r hr']

end RenewableSelfRevision.Entry.Graph
