import RenewableSelfRevision.Placement.Cost

/-! Two ordinary independent streams with identical widths. An actual
switch of a Boolean role records a change in either slot. The second
slot can mark debits or receipts. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Line Finset Filter Real Topology
open scoped Classical

def recode (j : Bool) (w : Word) := if j then w.map Bool.not else w
def transfers (j : Bool) (x : History) := count x + switches false (recode j x.2)
def paired (b : ℕ) (j : Bool) (ε : ℝ) (n : ℕ) :=
  (observed b 0 false n).filter (fun x => |(transfers j x:ℝ) - n| ≤ n*ε)
def pPair (b : ℕ) (j : Bool) (ε : ℝ) (n : ℕ) := probability (paired b j ε n) n

theorem recode_twice (w : Word) : recode true (recode true w) = w := by
  induction w <;> simp_all [recode]
theorem recode_changes (w : Word) : changes (recode true w) + changes w = w.length := by
  induction w with
  | nil => simp [changes,recode]
  | cons a w ih => cases a <;> simp [changes,recode] at ih ⊢ <;> omega

theorem marginal (n : ℕ) (p : ℕ → Prop) :
    ((offered n).filter (fun x => p (transfers false x))).card =
    ((offered n).filter (fun x => p (transfers true x))).card := by
  let f := fun x : History => (x.1,recode true x.2)
  have he (x : History) : f (f x) = x := by simp [f,recode_twice]
  have hi : Function.Injective f := Function.LeftInverse.injective he
  rw [← card_image_of_injective _ hi]
  apply congrArg Finset.card
  ext x
  have hh (y : History) : f y ∈ offered n ↔ y ∈ offered n := by simp [offered,f,recode]
  have hs (y : History) : transfers true (f y) = transfers false y := by
    simp [transfers,f,recode_twice,count]
    rfl
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mem_filter,hh,hs]
    exact mem_filter.mp hy
  intro hx
  refine mem_image.mpr ⟨f x,mem_filter.mpr ⟨(hh x).mpr (mem_filter.mp hx).1,?_⟩,he x⟩
  rw [← hs,he]
  exact (mem_filter.mp hx).2

theorem pair_mem (b n : ℕ) (ε : ℝ) (j : Bool) (x : History) :
    x ∈ paired b j ε n ↔ x.1 ∈ live b full n ∧ x.2 ∈ live b full n ∧
      |(transfers j x:ℝ) - n| ≤ n*ε := by
  rw [paired,mem_filter,observation (Nat.zero_le _),mem_product,and_assoc]
  rfl

theorem sum_identity (n : ℕ) (x : History) (h : x.1.length=n) (h' : x.2.length=n) :
    (use x.1:ℝ) + use x.2 = 2*((transfers false x:ℝ)-n) := by
  simp [transfers,count,recode,counted,use,h,h']
  ring

theorem use_upper {b n : ℕ} {w : Word} (h : w ∈ live b full n) : (use w:ℝ) ≤ b := by
  have hh : finish full w ≤ b := terminal_valid ((live_mem ..).mp h).2
  rw [signed_balance full]
  push_cast
  have hz : (full:ℝ) = 0 := by simp [full]
  linarith [Nat.cast_nonneg (α:=ℝ) (lost full w),(Nat.cast_le (α:=ℝ)).mpr hh]

theorem sum_lower (b n : ℕ) (ε : ℝ) :
    mass (events b ε n) n * mass (events b ε n) n ≤ pPair b false ε n := by
  rw [← product,pPair,probability,probability]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h,h'⟩ := mem_product.mp hx
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h3,h4⟩ := mem_filter.mp h'
  refine (pair_mem ..).mpr ⟨h1,h3,?_⟩
  have he := sum_identity n x ((live_mem ..).mp h1).1 ((live_mem ..).mp h3).1
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith

theorem sum_upper (b n : ℕ) (ε : ℝ) (hn : (b:ℝ) ≤ n*ε) :
    pPair b false ε n ≤ mass (events b (3*ε) n) n * mass (events b (3*ε) n) n := by
  rw [← product,pPair,probability,probability]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h,h',hh⟩ := (pair_mem ..).mp hx
  have he := sum_identity n x ((live_mem ..).mp h).1 ((live_mem ..).mp h').1
  have ha := use_upper h
  have hb := use_upper h'
  rw [abs_le] at hh
  refine mem_product.mpr ⟨mem_filter.mpr ⟨h,?_⟩,mem_filter.mpr ⟨h',?_⟩⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

theorem sum_factor {b : ℕ} (hb : 0 < b) : Ordered (pPair b false) (d b ^ 2) := by
  rw [pow_two]
  have hl := Line.limit hb
  have hu := hl.scale (by norm_num : (0:ℝ) < 3)
  exact (squeeze (hl.mul hl) (hu.mul hu) (fun ε _ =>
    Eventually.of_forall fun n => sum_lower b n ε)
    (fun ε he => (Triangle.window he b).mono fun n hn => sum_upper b n ε hn)).ordered


/-- A popular debit count costs at most a polynomial loss. -/
theorem popular (b n : ℕ) :
    ∃ S : Finset Word, (live b full n).card ≤ (n+1)*S.card ∧
    S ⊆ live b full n ∧ ∀ u ∈ S, ∀ v ∈ S, changes u = changes v := by
  let I := range (n+1)
  let cell := fun z : ℕ => (live b full n).filter (fun w => changes w = z)
  have ne : I.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨z,_,hz⟩ := exists_max_image I (fun i => (cell i).card) ne
  have hf : Set.MapsTo changes (live b full n) I := by
    intro w hw
    have e := ((live_mem ..).mp hw).1
    exact mem_range.mpr (Nat.lt_succ_of_le ((List.count_le_length ..).trans_eq e))
  refine ⟨cell z,?_,filter_subset _ _,fun _ hu _ hv =>
    (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  rw [card_eq_sum_card_fiberwise hf]
  have hc : I.card = n+1 := card_range _
  exact (sum_le_card_nsmul I _ _ hz).trans_eq (by rw [smul_eq_mul,hc])

theorem diff_bounds (b n : ℕ) (ε : ℝ) (he : 0 < ε) :
    mass (live b full n) n ^ 2 / ((n:ℝ)+1)^2 ≤ pPair b true ε n ∧
    pPair b true ε n ≤ mass (live b full n) n ^ 2 := by
  obtain ⟨S,hc,hs,hh⟩ := popular b n
  have hi : S ×ˢ S ⊆ paired b true ε n := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_product.mp hx
    refine (pair_mem ..).mpr ⟨hs h,hs h',?_⟩
    have hn : transfers true x = n := by
      rw [transfers,count,counted,counted,hh _ h _ h',add_comm,recode_changes]
      exact ((live_mem ..).mp (hs h')).1
    rw [hn,sub_self,abs_zero]
    positivity
  have hu : paired b true ε n ⊆ live b full n ×ˢ live b full n := by
    intro x hx
    obtain ⟨h,h',_⟩ := (pair_mem ..).mp hx
    exact mem_product.mpr ⟨h,h'⟩
  rw [pow_two (mass ..),← product,pPair,probability,probability]
  refine ⟨?_,div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) (Nat.cast_nonneg _)⟩
  have hc' : (live b full n ×ˢ live b full n).card ≤ (n+1)^2*(paired b true ε n).card := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hi))
    rw [card_product,card_product,← sq,← sq,← mul_pow]
    exact Nat.pow_le_pow_left hc _
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast hc'

theorem poly :
    Limit (fun _ n => 1 / ((n:ℝ)+1)^2) 1 := by
  refine ⟨one_pos,fun _ _ => Eventually.of_forall fun _ => by positivity,?_⟩
  have ht := Triangle.log_term₂ 0 0
  rw [log_one]
  refine Tendsto.comp (f:=Prod.snd) (g:=fun n : ℕ => logRate (fun n => 1 / ((n:ℝ)+1)^2) n)
    ?_ (tendsto_snd.mono_left curry_le_prod)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Triangle.log_term₂ 0 (-(2*log 2))) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h := log_le_log (by positivity : 0 < (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [log_mul (by norm_num) (by linarith)] at h
    rw [logRate,one_div,log_inv,log_pow,zero_add]
    norm_num
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  filter_upwards with n
  rw [logRate,one_div,log_inv,log_pow]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by simp)))) (Nat.cast_nonneg _)

theorem difference_factor (b : ℕ) : Ordered (pPair b true) (r b ^ 2) := by
  have hw := (live_limit b).mul (live_limit b)
  have hl := hw.mul poly
  rw [mul_one] at hl
  rw [pow_two]
  refine (squeeze hl hw ?_ ?_).ordered
  · intro ε he
    exact Eventually.of_forall fun n => by
      simpa only [pow_two,div_eq_mul_inv,one_mul] using (diff_bounds b n ε he).1
  intro ε he
  exact Eventually.of_forall fun n => by simpa only [pow_two] using (diff_bounds b n ε he).2

end RenewableSelfRevision.Placement
