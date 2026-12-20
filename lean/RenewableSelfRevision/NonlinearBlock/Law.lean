import RenewableSelfRevision.NonlinearBlock.Vector

/-! The nonlinear critical coefficient, including physical path weights,
with the actual finite service rules and the two orders of time bounds. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}


open Lower Reserve Coefficient Joint
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)
  (R : Book S A κ)
  (L : ι → S → A → List ℝ)
  {Z : Type*} [Fintype Z] [Nonempty Z]
  (M : Perron.Block Z A) (f : S → Z) (J : Z → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (service : ℝ → S → List A → Prop) (size : V → ℝ)
  {C : ℝ} {e : ℝ → ℝ}

structure Access (G : Set (κ → ℝ)) (e : ℝ → ℝ) : Prop where
  vanish : Tendsto e atTop (𝓝 0)
  outer : ∀ᶠ B in atTop, ∀ i w, Q.admissible i w → service B i w →
    possible Q R G B (e B) i w
  inner : ∀ d : ℝ, 0 < d → ∀ᶠ B in atTop, ∀ i w, Q.admissible i w →
    (∀ j, funded B B (Q.book (L j) i w)) → inside Q R G B d i 0 w → service B i w

def actual (G : Set (κ → ℝ)) (B : ℝ) (i : S) (w : List A) :=
  (∀ j, funded B B (Q.book (L j) i w)) ∧ visits Q R B i 0 w ⊆ G

omit [Fintype ι] [Fintype S] in
theorem actual_access (hg : Joint.Geometry G γ) :
    Access Q R L (actual Q R L G) G (fun _ => 0) := by
  refine ⟨tendsto_const_nhds,Eventually.of_forall fun _ _ _ _ h =>
    ⟨0,le_rfl,fun x hx => ⟨x,h.2 hx,(dist_self _).le⟩⟩,?_⟩
  intro d hd
  refine Eventually.of_forall fun B i w _ h1 h2 => ⟨h1,fun y hy => ?_⟩
  exact hg.down _ (h2 y hy) y (visits_nn Q R B i le_rfl w y hy)
    (fun j => le_add_of_nonneg_right hd.le)

theorem bounds
    (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
    (hu : Nonlinear.Nonexpansive b) (hg : Joint.Geometry G γ)
    (hj : Function.Surjective (fun u => (X (lawMap Q o Y u),P (lawMap Q o Y u))))
    (hR : Tracks Q o Y X R b) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (Law.net (L j))) < 0)
    (hl : Joint.lift Q Y P M f J t r) (hk : Gauge size C)
    (ht : Access Q R L service G e) :
    Upper.Bounds (physical M f) (counted Q Y P service size) (basePrice M J t r)
      (minRate (lawMap Q o Y) X b G (priceMap P)) := by
  obtain ⟨_,hu',hp⟩ := bounded_weights Q Y P M f J t r service size hl hk
  obtain ⟨hs,hm⟩ := joint_rank _ X P hj
  refine ⟨fun _ _ => M.weight_nn _ _,tolerance Q Y P service size,fun _ h => ?_,fun _ h => ?_⟩
  · obtain ⟨z,hz⟩ := (minimum _ X (priceMap P) hs hm hb ho (domain hg)).1
    obtain ⟨_,hD⟩ := all_prices Q Y P service size hk z
    apply upper Q o Y X R hb ho (domain hg) hg.nn hR hy hs _ ht.vanish hu' hD _ (hz.trans_lt h)
    filter_upwards [ht.outer] with B hB
    exact fun _ _ i w ha hf => hB i w ha hf.1
  · apply lower Q o Y X P hb ho hu hg R L hj hR hy hL hp _ h
    intro d hd
    filter_upwards [ht.inner d hd] with B hB
    exact fun _ _ i w ha hv h1 h2 => ⟨hB i w ha h1 h2,(hk.small _).trans hv⟩

theorem inverse_square
    (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
    (hu : Nonlinear.Nonexpansive b) (hg : Joint.Geometry G γ)
    (hj : Function.Surjective (fun u => (X (lawMap Q o Y u),P (lawMap Q o Y u))))
    (hR : Tracks Q o Y X R b) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (Law.net (L j))) < 0)
    (hl : Joint.lift Q Y P M f J t r) (hk : Gauge size C)
    (ht : Access Q R L service G e) (k : κ) (j : ℝ → S) :
    let p := physical M f
    let F := counted Q Y P service size
    let a := basePrice M J t r
    let W := lawMap Q o Y
    let χ := -minRate W X b G (priceMap P)
    let d := fun B => a - (Upper.gammaSup p F (j B) B).toReal
    0 < χ ∧
    IsGreatest (range fun z => loss (X.comp W) (plus b (X (drift W (priceMap P z)))) G -
        (energy W (priceMap P z):ℝ)/2) χ ∧
    (∀ᶠ B in atTop, ∀ i, Upper.finiteRate (Upper.gammaSup p F i B) ∧
      Upper.finiteRate (Upper.gammaInf p F i B)) ∧
    Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(a-(Upper.gammaInf p F (j B) B).toReal)) atTop (𝓝 χ) ∧
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4)) := by
  have h := bounds Q o Y X P R L M f J t r service size hb ho hu hg hj hR hy hL hl hk ht
  obtain ⟨hs,hm⟩ := joint_rank _ X P hj
  have hn := rate_negative _ X (priceMap P) hs hm hb ho (domain hg) k
  exact ⟨neg_pos.mpr hn,Nonlinear.formula _ X (priceMap P) hs hm hb ho (domain hg),
    h.finite,(h.capacity j).1,(h.capacity j).2,h.doubling hn j⟩

end RenewableSelfRevision.NonlinearBlock
