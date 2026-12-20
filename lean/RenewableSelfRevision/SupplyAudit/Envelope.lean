import RenewableSelfRevision.Supply.Exponent

/-! Common upper prices on a finite installation. Work above every
stationary row radius, solve the affine equation for each selector and
pick the greatest total. A single further improvement is impossible. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Envelope
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype S] {K : Matrix S S ℝ} {d : ℝ}

def residual (K : Matrix S S ℝ) (d : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  d • LinearMap.id - K.mulVecLin

theorem reflects (hk : NN K) (hr : rho K < d) {x y : S → ℝ}
    (h : residual K d x ≤ residual K d y) : x ≤ y := by
  intro i
  by_contra! hi
  refine hr.not_ge (sub hk (w:=x-y) ⟨i,sub_pos.mpr hi⟩ ?_)
  have he : residual K d (x-y) ≤ 0 := by rw [map_sub]; exact sub_nonpos.mpr h
  exact sub_nonpos.mp (show d • (x-y) - K *ᵥ (x-y) ≤ 0 from he)

theorem solve (hk : NN K) (hr : rho K < d) :
    ∃ v, residual K d v = 1 ∧ ∀ i, 0 < v i := by
  have hi : Function.Injective (residual K d) := fun _ _ he =>
    le_antisymm (reflects hk hr he.le) (reflects hk hr he.ge)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi 1
  have hn : 0 ≤ v := reflects hk hr (by rw [map_zero,hv]; exact zero_le_one)
  refine ⟨v,hv,fun i => ?_⟩
  have he : d * v i - (K *ᵥ v) i = 1 := congrFun hv i
  have hb : 0 ≤ (K *ᵥ v) i := sum_nonneg fun j _ => mul_nonneg (hk i j) (hn j)
  exact lt_of_le_of_ne (hn i) (fun ez => by
    change 0 = v i at ez
    rw [←ez,mul_zero] at he
    linarith)

variable (P : S → A → S → ℝ)
def select (f : S → A) : Matrix S S ℝ := Matrix.of fun i => P i (f i)

variable [Fintype A] [Nonempty A] (hp : ∀ i a j, 0 ≤ P i a j)

def best (v : S → ℝ) (i : S) := univ.sup' univ_nonempty fun a => P i a ⬝ᵥ v

theorem choose_table (v : S → ℝ) : ∃ f, best P v = select P f *ᵥ v := by
  choose f _ hf using fun i => exists_mem_eq_sup' (s:=univ) univ_nonempty
    (fun a => P i a ⬝ᵥ v)
  exact ⟨f,funext hf⟩

theorem choice_le (f : S → A) (v : S → ℝ) : select P f *ᵥ v ≤ best P v :=
  fun i => le_sup' (fun a => P i a ⬝ᵥ v) (mem_univ (f i))

include hp

omit [Fintype S] [Fintype A] [Nonempty A] in
theorem nn (f : S → A) : NN (select P f) := fun i j => hp i (f i) j

theorem common (hr : ∀ f, rho (select P f) < d) :
    ∃ v, (∀ i, 0 < v i) ∧ best P v ≤ d • v := by
  choose v he hv using fun f => solve (nn P hp f) (hr f)
  obtain ⟨f,_,hf⟩ := exists_max_image univ (fun f => ∑ i, v f i) univ_nonempty
  obtain ⟨g,hg⟩ := choose_table P (v f)
  have hlo : v f ≤ v g := by
    apply reflects (nn P hp g) (hr g)
    rw [he g,← he f]
    exact sub_le_sub_left (hg ▸ choice_le P f (v f) :
      select P f *ᵥ v f ≤ select P g *ᵥ v f) (d • v f)
  have eq := le_antisymm (sum_le_sum (s:=univ) fun i _ => hlo i) (hf g (mem_univ g))
  have vv : v f = v g := funext fun i =>
    (sum_eq_sum_iff_of_le (fun j _ => hlo j)).mp eq i (mem_univ i)
  refine ⟨v f,hv f,?_⟩
  rw [hg,vv]
  exact sub_nonneg.mp (show 0 ≤ d • v g - select P g *ᵥ v g from
    (show 0 ≤ residual (select P g) d (v g) by rw [he g]; exact zero_le_one))

end RenewableSelfRevision.Supply.Envelope
