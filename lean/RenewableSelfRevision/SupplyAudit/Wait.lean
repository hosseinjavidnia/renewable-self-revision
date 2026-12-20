import RenewableSelfRevision.SupplyAudit.Service

noncomputable section
namespace RenewableSelfRevision.Supply.Lane
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] (D : Lane S)

def surplus (i : S) := (D.K *ᵥ 1) i + D.d 0 i - D.b

theorem first_wait (i : S) : D.greedy 1 0 i = D.b := by
  rw [rec_greedy,gain_zero]
  simp [greedy,fill]

theorem first_use (h : ℕ) (hh : 0 < h) (i : S) :
    D.greedy 1 h i = D.b + D.u * D.surplus i := by
  have he (k : ℕ) : D.fill (D.greedy 0) k = 1 := by ext; simp [fill,greedy]
  rw [rec_greedy,gain_eq _ hh,he,he,surplus]
  simp

theorem full_edge (hM : D.M = 1) (i : S) :
    D.fill (D.greedy 1) 1 i - D.fill (D.greedy 1) 0 i =
      (1-D.q)*D.u*D.surplus i := by
  simp only [fill,hM,show min 1 (1+1) = 1 by decide,zero_add,min_self,
    first_use _ 1 (by decide),first_wait]
  ring

def second_gain (b a d c u q : ℝ) :=
  b*(1-u)*(a-b)-u*b*d+q*u*c

theorem wait (hM : D.M = 1) (hd : D.d 1 = 0) (i : S) :
    D.gain 1 1 i = second_gain D.b ((D.K *ᵥ 1) i) (D.d 0 i)
      ((D.K *ᵥ D.surplus) i) D.u D.q := by
  have hl : D.fill (D.greedy 1) 0 =
      D.b • (1 : S → ℝ) + (D.q*D.u) • D.surplus := by
    ext j
    simp [fill,hM,first_wait,first_use _ 1 (by decide)]
    ring
  have hh : D.fill (D.greedy 1) 1 i = D.b+D.u*D.surplus i := by
    simp [fill,hM,first_use _ 1 (by decide)]
    ring
  rw [gain_eq _ (by decide : 0 < 1),tsub_self,hl,hh,mulVec_add,mulVec_smul,mulVec_smul,hd]
  simp only [Pi.zero_apply,mul_zero,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    second_gain]
  rw [show D.surplus i = (D.K *ᵥ 1) i + D.d 0 i - D.b from rfl]
  ring

theorem open_wait {b a d c : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (1,0), second_gain b a d c p.1 p.2 < 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => second_gain b a d c p.1 p.2) := by
    unfold second_gain
    fun_prop
  exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [second_gain] using mul_pos hb hd))

end RenewableSelfRevision.Supply.Lane
