module

public import DesignThresholds.MixedDamage

@[expose] public section

/-! Uniform historical damage bounds on the ordinary and partite reserve samples. -/
noncomputable section
namespace DesignThresholds.ReservePattern
open Damage Pattern Cascade Filter Topology

/-- A prefix of damage triggers through good ridges with the local degree
bounds of §7. The recorded state at time i precedes that trigger. -/
structure DamagePrefix {V : Type*} [DecidableEq V] (Q : Finset (Finset V))
    (k n : ℕ) (κ η χ ζ : ℝ) where
  defects : Finset (Finset V)
  ridges : List (Finset V)
  badAt : Fin ridges.length → Finset (Finset V)
  records : ℕ → Finset (Finset V)
  retired : ℕ → Finset (Finset V)
  persist : Monotone records
  lower : ∀ B ∈ records ridges.length, B.card ≤ k
  rank : ∀ B ∈ ridges, B.card = k
  live : ∀ i, Survives (records i.val) (ridges.get i)
  through : ∀ i, ∀ e ∈ badAt i, ridges.get i ⊆ e ∧ e ∈ Q
  many : ∀ i, η*n ≤ ((badAt i).card:ℝ)
  retirement : ∀ i : Fin ridges.length, ∀ B, B.card = k → Survives (records i.val) B →
    (((retired i.val).filter (B ⊆ ·)).card:ℝ) ≤ χ*n
  defect : ∀ i : Fin ridges.length, ∀ B, B.card = k → Survives (records i.val) B →
    ((defects.filter (B ⊆ ·)).card:ℝ) ≤ ζ*n
  finalLoad : ∀ B : Finset V,
    (((records ridges.length).filter (fun C => C.card=B.card+1 ∧ B ⊆ C)).card:ℝ) ≤ 2*κ*n

/-- The named root count on the actual surviving physical reserve when time i
is tested. In particular this test allows e itself to lie outside the reserve. -/
def damagedAt {V : Type*} [DecidableEq V] {Q : Finset (Finset V)} {k n q : ℕ}
    {κ η χ ζ : ℝ} (hist : DamagePrefix Q k n κ η χ ζ) (H : Finset (Finset V))
    (i : Fin hist.ridges.length) (R : Finset (Fin q)) (a : ↥(fixed R) ↪ V)
    (alphabet : ↥(free R (k+1)) → Finset V) (p : ℝ) : Prop :=
  let r := k+1
  let d := q.choose r
  (count (rootedPool R r a alphabet) (rootedFaces R r a)
    (survivingReserve H (hist.records i.val) (hist.retired i.val) hist.defects):ℝ) ≤
    p^(d*(d-1))*(n:ℝ)^((q-r)*d)/2

/-- A bad ordinary sample admits a prefix with too many distinct ridges. Each
physical root has one fixed ordering throughout the prefix. -/
def ordinaryDamageFailure (q k n : ℕ) (κ η χ ζ ξ p : ℝ) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ hist : DamagePrefix (ordinary n (k+1)) k n κ η χ ζ, ∃ R ∈ ordinary q (k+1),
    ∃ a : Finset (Fin n) → ↥(fixed R) ↪ Fin n,
      (∀ i, ∀ e ∈ hist.badAt i, Finset.univ.map (a e) = e ∧
        damagedAt hist H i R (a e) (ordinaryAlphabet R (k+1) n) p) ∧
        ξ*(n:ℝ)^k ≤ hist.ridges.toFinset.card

/-- Mixed partite root types are allowed at every trigger. The root ordering
is uniquely determined by the physical vertex parts. -/
def partiteDamageFailure (q k n : ℕ) (κ η χ ζ ξ p : ℝ) (H : Finset (Finset (Fin q × Fin n))) : Prop :=
  ∃ hn : 0 < n, ∃ hist : DamagePrefix (partite q n (k+1)) k n κ η χ ζ,
    (∀ i, ∀ e ∈ hist.badAt i, let R := e.image Prod.fst
      damagedAt hist H i R (partiteRootOrder hn R e) (partiteAlphabet R (k+1) n) p) ∧
      ξ*(n:ℝ)^k ≤ hist.ridges.toFinset.card

/-- Choose κ before the fixed positive sampled density D. After D is fixed,
choose a common upper bound on the retirement and defect densities, before
the arbitrary little-o tolerance and the order. -/
private theorem damage_uniform_parameters (k u l B : ℕ) (hu : 0 < u) {η a f : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hf : 0 < f) :
    ∃ κ > (0:ℝ), ∀ D > (0:ℝ), ∃ τ > (0:ℝ), ∀ ξ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (∀ χ ζ : ℝ, 0 ≤ χ+ζ → χ+ζ ≤ τ → l*(a*n)^(u-1)*(χ*n+ζ*n) ≤ D*(n:ℝ)^u/12) ∧
      (∀ count : ℕ, ∀ b : ℕ, b ≤ B →
        (η/f/4-2*κ*b*(k:ℝ)^k*a^u)*D*(n:ℝ)^(u+1)*count ≤ f*(b*(a*n)^(((k+u+1:ℕ):ℝ)-1/4)) →
        (count:ℝ) < ξ*(n:ℝ)^k) := by
  have eta := div_pos hη hf
  obtain ⟨κ,hκ,coeff⟩ := choose_damage_tolerance k u B eta ha.le
  refine ⟨κ,hκ,?_⟩
  intro D hD
  let L := (l:ℝ)*a^(u-1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let τ := D/(12*(1+L))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨τ,hτ,?_⟩
  intro ξ hξ
  filter_upwards [few_damaged_ridges k u (B := f*B) eta hD ha hξ] with n rate
  constructor
  · intro χ ζ hsum hs
    apply small_local_losses (ambient := a) l u hu (Nat.cast_nonneg n) (by positivity) hsum le_rfl
    have hl : L*(χ+ζ) ≤ L*τ := mul_le_mul_of_nonneg_left hs hL
    apply hl.trans
    rw [show L*τ = (L/(1+L))*(D/12) by dsimp [τ]; field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  · intro count b hb charged
    apply rate (coeff b hb)
    apply charged.trans
    rw [← mul_assoc]
    gcongr

/-- The common partite mask needs the deterministic count implication from
Lemma 10, with the cascade tolerance decreased before selecting its density. -/
theorem partite_damage_of_counts {q k : ℕ} (hrq : k+1<q) {η : ℝ} (hη : 0<η) :
    ∃ κ₀ > (0:ℝ), ∀ {p : ℝ}, 0<p → ∃ τ > (0:ℝ), ∀ {ξ : ℝ}, 0<ξ →
      ∀ᶠ n : ℕ in atTop, ∀ κ χ ζ : ℝ, κ≤κ₀ → 0≤χ → 0≤ζ → χ+ζ≤τ →
      ∀ H : Finset (Finset (Fin q × Fin n)),
        ¬patternCountFailure q (k+1) n (q*n) (fun R => partiteAlphabet R (k+1) n)
          (fun _ a=>∀ i,(a i).1=i.val.1) (fun R=>partitePool R (k+1) n) p
          (p^(q.choose (k+1)*(q.choose (k+1)-1))/6) H →
        ¬partiteDamageFailure q k n κ η χ ζ ξ p H := by
  let r := k+1
  let d := q.choose r
  let l := d*(d-1)
  let u := (q-r)*d
  let B := positionBound (r+u)
  have hd : 0 < d := Nat.choose_pos hrq.le
  have hu : 0 < u := Nat.mul_pos (Nat.sub_pos_of_lt hrq) hd
  obtain ⟨κ,hκ,choose⟩ := damage_uniform_parameters k u l B hu hη
    (show 0 < (q:ℝ) by exact_mod_cast Nat.zero_lt_of_lt hrq) (Nat.cast_pos.mpr hd)
  refine ⟨κ,hκ,?_⟩
  intro p hp
  let D := p^l
  have hD : 0 < D := pow_pos hp l
  obtain ⟨τ,hτ,norm⟩ := choose D hD
  refine ⟨τ,hτ,?_⟩
  intro ξ hξ
  filter_upwards [norm ξ hξ] with n numeric
  intro κ' χ ζ le hχ hζ small H noFailure bad
  obtain ⟨hn,hist,dmg,many⟩ := bad
  have inequality := partite_damage_charge hrq.le hn H hist.defects hist.ridges hist.badAt hist.records hist.retired
    hp.le hκ.le hχ hζ noFailure hist.persist hist.lower hist.rank hist.live hist.through hist.many hist.retirement
    hist.defect (fun S=>(hist.finalLoad S).trans (by gcongr)) (le_refl _) (numeric.1 χ ζ (add_nonneg hχ hζ) small) dmg
  apply (not_lt_of_ge many) (numeric.2 hist.ridges.toFinset.card B (le_refl _) ?_)
  simpa only [show k+u+1 = r+u by dsimp only [r]; omega] using inequality

/-- Lemma 10 in the partite model. After κ is fixed every positive reserve
density admits sparse retirement and defect tolerances. Arbitrarily long
adaptive prefixes are tested on the same sample. -/
theorem uniform_partite_damage {q k : ℕ} (hrq : k+1 < q) {η : ℝ} (hη : 0 < η) :
    ∃ κ > (0:ℝ), ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∃ τ > (0:ℝ), ∀ {ξ δ : ℝ}, 0 < ξ → 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ χ ζ : ℝ, 0 ≤ χ → 0 ≤ ζ → χ+ζ ≤ τ →
        Bernoulli.prob (partite q n (k+1)) p (partiteDamageFailure q k n κ η χ ζ ξ p) ≤ δ := by
  obtain ⟨κ,hκ,choose⟩ := partite_damage_of_counts hrq hη
  refine ⟨κ,hκ,?_⟩
  intro p hp hp'
  obtain ⟨τ,hτ,bound⟩ := choose hp
  refine ⟨τ,hτ,?_⟩
  intro ξ δ hξ hδ
  let D := p^(q.choose (k+1)*(q.choose (k+1)-1))
  have dpos : 0<D/6 := by dsimp [D];positivity
  have test := uniform_pattern_counts hrq (Nat.le_add_left 1 k) dpos hδ
  filter_upwards [test,bound hξ] with n counts good
  intro χ ζ hχ hζ small
  apply (Bernoulli.prob_mono_event hp.le hp' ?_).trans (counts p hp.le hp').2
  intro H _ bad
  exact Classical.byContradiction (fun ok=>good κ χ ζ le_rfl hχ hζ small H ok bad)

private theorem full_ordinary {q : ℕ} (R : Finset (Fin q)) (r n : ℕ) :
    fullPool (R := R) (r := r) (fun _ => (Finset.univ : Finset (Fin n))) = ordinaryPool R r n := by
  ext w
  simp [fullPool,ordinaryPool]

/-- A single root ordering for every ordinary physical face exists whenever the
host has at least r vertices. Choosing it requires no factorial loss. -/
theorem ordinary_root_orders {q r n : ℕ} (R : Finset (Fin q)) (hR : R.card = r) (hn : r ≤ n) :
    ∃ a : Finset (Fin n) → ↥(fixed R) ↪ Fin n,
      ∀ e ∈ ordinary n r, Finset.univ.map (a e) = e := by
  classical
  have sz : Fintype.card ↥(fixed R) = r := by simp [card_fixed,hR]
  let fallback := (Fintype.equivFinOfCardEq sz).toEmbedding.trans (Fin.castLEOrderEmb hn).toEmbedding
  let order (e : Finset (Fin n)) (he : e ∈ ordinary n r) : ↥(fixed R) ≃ ↥e :=
    Fintype.equivOfCardEq (by rw [sz,Fintype.card_coe,mem_ordinary.mp he])
  let a (e : Finset (Fin n)) := if he : e ∈ ordinary n r then
    (order e he).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩ else fallback
  refine ⟨a,?_⟩
  intro e he
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    simpa only [a,dite_eq_left he,Function.Embedding.trans_apply] using! (order e he j).prop
  · intro hv
    refine Finset.mem_map.mpr ⟨(order e he).symm ⟨v,hv⟩,Finset.mem_univ _,?_⟩
    simp only [a,dite_eq_left he,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply]
    rfl

/-- Deterministic damage control from the same reserve counts as the common mask.
A smaller cascade tolerance may be selected before the reserve density is fixed. -/
theorem ordinary_damage_of_counts {q k : ℕ} (hrq : k+1<q) {η : ℝ} (hη : 0<η) :
    ∃ κ₀ > (0:ℝ), ∀ {p : ℝ}, 0<p → ∃ τ > (0:ℝ), ∀ {ξ : ℝ}, 0<ξ →
      ∀ᶠ n : ℕ in atTop, ∀ κ χ ζ : ℝ, κ≤κ₀ → 0≤χ → 0≤ζ → χ+ζ≤τ →
      ∀ H : Finset (Finset (Fin n)),
        ¬patternCountFailure q (k+1) n n (fun R => ordinaryAlphabet R (k+1) n)
          (fun _ _ => True) (fun R => ordinaryPool R (k+1) n) p (p^(q.choose (k+1)*(q.choose (k+1)-1))/6) H →
        ¬ordinaryDamageFailure q k n κ η χ ζ ξ p H := by
  let r := k+1
  let d := q.choose r
  let l := d*(d-1)
  let u := (q-r)*d
  let B := positionBound (r+u)
  have hu : 0 < u := Nat.mul_pos (Nat.sub_pos_of_lt hrq) (Nat.choose_pos hrq.le)
  obtain ⟨κ,hκ,choose⟩ := damage_uniform_parameters k u l B hu hη zero_lt_one zero_lt_one
  refine ⟨κ,hκ,?_⟩
  intro p hp
  let D := p^l
  have hD : 0<D := pow_pos hp l
  obtain ⟨τ,hτ,norm⟩ := choose D hD
  refine ⟨τ,hτ,?_⟩
  intro ξ hξ
  filter_upwards [norm ξ hξ] with n numeric
  intro κ' χ ζ le hχ hζ small H noFailure bad
  obtain ⟨hist,R,hR,a,dmg,many⟩ := bad
  have sz := mem_ordinary.mp hR
  let alpha (S : Finset (Fin q)) (_ : ↥(domain S r)) := (Finset.univ : Finset (Fin n))
  have good : ¬ patternCountFailure q r n n
      (fun S i => alpha S (newPos i)) (fun S b => ∀ j, b j ∈ alpha S (oldPos j))
      (fun S => fullPool (alpha S)) p (D/6) H := by
    simpa only [alpha,Finset.mem_univ,implies_true,full_ordinary] using! noFailure
  have inequality := fixed_type_damage R k sz alpha a H hist.defects hist.ridges hist.badAt
    hist.records hist.retired n n hp.le hκ.le hχ hζ (ambient := 1) (by simp) good
    hist.persist hist.lower hist.rank hist.live
    (fun i e he => ⟨(hist.through i e he).1,(dmg i e he).1,fun _ => Finset.mem_univ _⟩) hist.many
    hist.retirement hist.defect (fun S => (hist.finalLoad S).trans (by gcongr)) (le_refl _)
    (by simpa only [Fintype.card_fin,one_mul] using numeric.1 χ ζ (add_nonneg hχ hζ) small)
    (fun i e he => (dmg i e he).2)
  apply (not_lt_of_ge many) (numeric.2 hist.ridges.toFinset.card _ (bound_positions sz) ?_)
  simpa only [div_one,one_mul,show k+u+1 = r+u by dsimp only [r]; omega] using inequality


/-- Lemma 10 in the ordinary model, simultaneously over every choice of fixed
root orderings and every history meeting the recorded local degree bounds. -/
theorem uniform_ordinary_damage {q k : ℕ} (hrq : k+1 < q) {η : ℝ} (hη : 0 < η) :
    ∃ κ > (0:ℝ), ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∃ τ > (0:ℝ), ∀ {ξ δ : ℝ}, 0 < ξ → 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ χ ζ : ℝ, 0 ≤ χ → 0 ≤ ζ → χ+ζ ≤ τ →
        Bernoulli.prob (ordinary n (k+1)) p (ordinaryDamageFailure q k n κ η χ ζ ξ p) ≤ δ := by
  obtain ⟨κ,hκ,choose⟩ := ordinary_damage_of_counts hrq hη
  refine ⟨κ,hκ,?_⟩
  intro p hp hp'
  obtain ⟨τ,hτ,pointwise⟩ := choose hp
  refine ⟨τ,hτ,?_⟩
  intro ξ δ hξ hδ
  have count := uniform_pattern_counts hrq (Nat.le_add_left 1 k)
    (show 0<p^(q.choose (k+1)*(q.choose (k+1)-1))/6 by positivity) hδ
  filter_upwards [count,pointwise hξ] with n counts valid
  intro χ ζ hχ hζ small
  exact (Bernoulli.prob_mono_event hp.le hp' (fun H _ => fun bad => Classical.byContradiction (fun ok => valid κ χ ζ (le_refl _) hχ hζ small H ok bad))).trans (counts p hp.le hp').1

end DesignThresholds.ReservePattern
