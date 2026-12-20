import RenewableSelfRevision.Response.Bias
import RenewableSelfRevision.Learning.Attainment

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {I D : Type*} [Fintype I] [Fintype D]
    {η h V M : ℝ} {n : ℕ}

def rowRadius (η p q n : ℝ) :=
  sqrt (log (4*p*q*n*(n+1)/η)/(2*n))

theorem row_radius (η p q n : ℝ) :
    radius (η/(p*q*2)) n = 2*rowRadius η p q n := by
  rw [rowRadius,radius,← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),
    ←Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]
  rw [show 2*n*(n+1)/(η/(p*q*2)) = 4*p*q*n*(n+1)/η by
    rw [div_div_eq_mul_div];ring]
  ring

def reading (T : Trials μ F) (V : ℝ) (k : ℕ) (ω : Ω) :=
  V * (rawScore T k ω/retained T k ω)
def center (T : Trials μ F) (V : ℝ) (k : ℕ) (ω : Ω) :=
  V * (meanScore T k ω/retained T k ω)

theorem read_bound (T : Trials μ F) (hv : 0 ≤ V) {p q : ℝ}
    {k : ℕ} {ω : Ω} (hs : ω ∉ ⋃ l, missed T (η/(p*q*2)) l)
    (hn : 0 < n) (hk : retained T k ω = n) :
    |reading T V k ω - center T V k ω| ≤ 2*V*rowRadius η p q n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh : |centeredScore T k ω| < (j+1:ℝ)*radius (η/(p*q*2)) (j+1) :=
    lt_of_not_ge (fun he => hs (mem_iUnion.mpr ⟨j,k,by simpa using hk,he⟩))
  rw [reading,center,←mul_sub,←sub_div,←score_eq,hk,abs_mul,abs_of_nonneg hv,
    abs_div,abs_of_pos (by positivity : 0 < ((j+1:ℕ):ℝ))]
  rw [row_radius] at hh
  push_cast
  rw [mul_assoc 2 V,mul_left_comm 2 V]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith)) hv

def signFailure (T : I × D × Bool → Trials μ F) (η : ℝ) :=
  ⋃ i, ⋃ l, missed (T i) (η/(Fintype.card I*Fintype.card D*2)) l

variable [IsProbabilityMeasure μ]

theorem sign_budget [Nonempty I] [Nonempty D] (T : I × D × Bool → Trials μ F)
    (he : η ∈ Ioc (0:ℝ) 1) : μ.real (signFailure T η) ≤ η := by
  let c := (Fintype.card I:ℝ)*Fintype.card D*2
  have hh : 1 ≤ c := by
    have hu : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 1 ≤ (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
    unfold c
    nlinarith
  have hp := zero_lt_one.trans_le hh
  have hu : η/c ≤ 1 := (div_le_one hp).mpr (he.2.trans hh)
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum
    (fun i _ => coverage (T i) (div_pos he.1 hp) hu)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc]
  exact mul_div_cancel_left₀ _ hp.ne'

omit [IsProbabilityMeasure μ] in
theorem signed_row (T : I × D × Bool → Trials μ F)
    {ω : Ω} (hs : ω ∉ signFailure T η) (i : I) (j : D)
    {f : ℝ → ℝ} (hf : Third f h M) (hh : 0 < h) (hv : 0 ≤ V)
    (hn : 0 < n) {k l : ℕ} (hk : retained (T (i,j,true)) k ω = n)
    (hl : retained (T (i,j,false)) l ω = n) {a b : ℝ}
    (hu : |center (T (i,j,true)) V k ω-f h| ≤ a)
    (hd : |center (T (i,j,false)) V l ω-f (-h)| ≤ b) :
    let r := rowRadius η (Fintype.card I) (Fintype.card D) n
    |(reading (T (i,j,true)) V k ω-reading (T (i,j,false)) V l ω)/(2*h)-deriv f 0| ≤
      2*V*r/h+(a+b)/(2*h)+M*h^2/6 :=
  hf.paid hh hu hd (read_bound _ hv (fun he => hs (mem_iUnion.mpr ⟨_,he⟩)) hn hk)
    (read_bound _ hv (fun he => hs (mem_iUnion.mpr ⟨_,he⟩)) hn hl)



theorem all_signs [Nonempty I] [Nonempty D] (T : I × D × Bool → Trials μ F)
    (he : η ∈ Ioc (0:ℝ) 1) :
    ∃ B : Set Ω, μ.real B ≤ η ∧ ∀ ω ∉ B, ∀ (i : I) (j : D)
      {f : ℝ → ℝ} {M h V : ℝ}, Third f h M → 0 < h → 0 ≤ V → ∀ {n : ℕ}, 0 < n →
      ∀ {k l : ℕ}, retained (T (i,j,true)) k ω = n → retained (T (i,j,false)) l ω = n →
      ∀ {a b : ℝ}, |center (T (i,j,true)) V k ω-f h| ≤ a →
      |center (T (i,j,false)) V l ω-f (-h)| ≤ b →
      |(reading (T (i,j,true)) V k ω-reading (T (i,j,false)) V l ω)/(2*h)-deriv f 0| ≤
        2*V*rowRadius η (Fintype.card I) (Fintype.card D) n/h+(a+b)/(2*h)+M*h^2/6 := by
  refine ⟨_,sign_budget T he,?_⟩
  intro ω hω i j f M h V hf hh hv n hn k l hk hl a b ha hb
  exact signed_row T hω i j hf hh hv hn hk hl ha hb


end RenewableSelfRevision.Response
