import RenewableSelfRevision.Probe.Response

/-! Stock before the probe is inherited from the quiet trajectory. All
trial payments for every response use the same physical history. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Markov Markov.Law Reserve
open scoped Classical
variable {ι S A E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K b : ℝ} {w : List A} {x : ι → ℝ} {i : S}

def ok (B : ℝ) (x : ι → ℝ) (i : S) (w : List A) :=
  ∀ j, funded B (B-B*x j) (Q.book (L j) i w)

def trial (T B : ℝ) (x : ι → ℝ) (i : S) :=
  Q.probability (horizon T B) i (ok Q L B x i)

omit [Fintype S] [Fintype ι] in
theorem upper_path (L : S → A → List ℝ)
    {x C : ℝ} (hB : 0 < B) (hx : 0 ≤ x)
    {v : Wiener.Time T → ℝ} (hv : Q.tracks (net L) i w B C v)
    (t : Wiener.Time T) (hb : BddBelow (Set.range (fun s : Set.Iic t => v s.val)))
    (hw : funded B (B-B*x) (Q.book L i w)) :
    reflected x (v t) (Set.range (fun s : Set.Iic t => v s.val)) ≤ 1 + 2*C/B := by
  have hn := mul_nonneg hB.le hx
  have he := (funded_iff hn _).mp hw
  have hlo : run (B*x) (Q.book L i (w.take (ticks B t))) ≤ B :=
    he _ (Q.book L (Q.last i (w.take (ticks B t))) (w.drop (ticks B t)))
      (by rw [← book_append,List.take_append_drop])
  have ht := abs_le.mp (hv t)
  rw [reflected_le_iff hb]
  constructor
  · have hu := ((run_le hn _ _).mp hlo).1
    rw [book_sum] at hu
    unfold partialSum at ht
    rw [← sub_le_iff_le_add',le_div_iff₀ hB]
    linarith
  rintro a ha
  have hh := Q.reflected_upper L hB hn hv t hb
  have ha' := ((reflected_le_iff hb).mp hh).2 a ha
  exact ha'.trans (add_le_add_right ((div_le_one hB).mpr hlo) _)

theorem upper_path_all (hB : 0 < B) (hx : 0 ≤ x)
    (hk : Q.Bounds o Y L ℓ K) (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hw : ok Q L B x i w) (T : ℝ) :
    Q.scaledPath (Q.correct o Y) i T B w ∈ shut ℓ T x (1+2*(K*K+2*K)/B) := by
  rw [test_iff]
  intro t j
  exact upper_path Q (L j) hB (hx j) (Q.tracks_all o Y L ℓ hk hB he i w T j) t
    (prefix_bounded (project (ContinuousLinearMap.pi ℓ) T (Q.scaledPath (Q.correct o Y) i T B w)) t j) (hw j)

theorem lower_path_all (hB : 0 < B) (hx : 0 ≤ x) (hT : 0 < T)
    (hk : Q.Bounds o Y L ℓ K) (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hb : B*b+5*K ≤ B) (hw : w.length = horizon T B)
    (hh : Q.scaledPath (Q.correct o Y) i T B w ∈ shut ℓ T x b) : ok Q L B x i w := by
  have hp := hk.pos
  have hi : Q.inherits o Y ℓ K B i (B • x) x := by
    intro j
    refine ⟨mul_nonneg hB.le (hx j),?_⟩
    rw [Pi.smul_apply,smul_eq_mul]
    linarith [(abs_le.mp (hk.pot j i)).2]
  have hf : envelope ℓ (Q.scaledPath (Q.correct o Y) i T B w) x (fun _ _ => b) :=
    (test_iff ℓ T x b _).mp hh
  have cut (u v : List A) (eq : w = u++v) :
      Q.inherits o Y ℓ K B (Q.last i u) (Q.balances L (B • x) i u) (fun _ => b) := by
    have hu : u.length ≤ w.length := by simp [eq]
    obtain ⟨t,htt⟩ := at_prefix hT.le hB hw hu
    have h := Q.inherits_cut o Y L ℓ hk he hB hi htt hu hf
    rw [show w.take u.length = u by rw [eq,List.take_left]] at h
    exact h
  have h : Q.everyStep L (fun v => ∀ j, v j ≤ B) (B • x) i w := by
    constructor
    · intro u v eq j
      linarith only [(cut u v eq j).2,(abs_le.mp (hk.pot j (Q.last i u))).1,hp,hb]
    intro u a v eq m j
    refine (covered_inside (L j) (cut u _ eq j) (hk.pot j) (hk.paid j) a (m j)).trans ?_
    linarith
  exact Q.everyStep_funded L (fun _ h => h) (fun j => mul_nonneg hB.le (hx j)) h

end RenewableSelfRevision.Probe
