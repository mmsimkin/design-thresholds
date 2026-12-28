module

public import DesignThresholds.DynamicStart
public import DesignThresholds.PartiteStaticTemplate
public import DesignThresholds.SwitchActivation

@[expose] public section

/-! Proposition 5 for an arbitrary allowed complex and a forbidden face
family. The output lists each candidate physical block just once. -/
noncomputable section
namespace DesignThresholds.Template
open Finset Filter Shared TopPlacement PartiteLift
open scoped Classical

structure CleanTemplate {V : Type} [DecidableEq V] (q r n B : ℕ) (C ε : ℝ)
    (Q F : Finset (Finset V)) (good : Set (Finset V)) (ban X A P : Finset (Finset V))
    (accept : Finset (Finset V)→Prop) : Prop where
  legal : A⊆F
  allowed : ∀ e∈A,Robust.GoodFace good e ∧ e∉ban
  apart : Disjoint A X
  blocks : P⊆Q
  support : ∀ t∈P,t.powersetCard r⊆A∪X
  ridge : ∀ I : Finset V,I.card=r-1 → (degree A I:ℝ)≤C*ε*n ∧ (degree P I:ℝ)≤C*ε*n
  sharing : ∀ e : Finset V,e.card=r → degree P e≤B
  serve : ∀ L⊆X,accept L → ∃ T⊆P,RefinedAbsorption.IsDecomposition q r (A∪L) T

private theorem clean_of_tickets {V : Type} [DecidableEq V] {q h n B : ℕ} {C ε : ℝ}
    {Q F ban X A : Finset (Finset V)} {good : Set (Finset V)} {accept : Finset (Finset V)→Prop}
    (T : Finset (Finset V × Bool × Finset V))
    (pack : PhysicalPacking q (h+1) B X A T accept)
    (rank : A⊆F) (allowed : ∀ e∈A,Robust.GoodFace good e ∧ e∉ban)
    (block : ∀t∈T,t.2.2∈Q)
    (load : ∀I : Finset V,I.card=h → (degree (A∪X) I:ℝ)≤C*ε*n ∧
      ((T.filter (fun t=>I⊆t.2.2)).card:ℝ)≤C*ε*n) :
    ∃ P,CleanTemplate q (h+1) n B C ε Q F good ban X A P accept := by
  let π (i : Finset V × Bool × Finset V) := i.2.2
  have cap (I : Finset V) : degree (T.image π) I≤(T.filter (fun i=>I⊆π i)).card := by
    have eq : (T.image π).filter (I⊆·)=(T.filter (fun i=>I⊆π i)).image π := by
      ext v
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,iv⟩
        exact ⟨i,⟨hi,iv⟩,rfl⟩
      · rintro ⟨i,⟨hi,iv⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,iv⟩
    rw [degree,eq]
    exact card_image_le
  refine ⟨T.image π,rank,allowed,pack.disjoint,?_,?_,?_,fun f hf=>(cap f).trans (pack.face_load f hf),?_⟩
  · rintro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact block i hi
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact pack.supported i hi
  · intro I sz
    have pair := load I (by omega)
    exact ⟨(Nat.cast_le.mpr (degree_mono subset_union_left I)).trans pair.1,(Nat.cast_le.mpr (cap I)).trans pair.2⟩
  intro L inc ok
  obtain ⟨sel,sub,matching,total⟩ := pack.leftovers L inc ok
  refine ⟨sel.image π,image_subset_image sub,Switch.RoleHistory.decomp_of_matching _ _ ?_ ?_ ?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact pack.uniform i (sub hi)
  · intro a ha b hb f af bf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact congrArg π (matching hi hj af bf)
  · change (sel.image π).biUnion (powersetCard (h+1))=A∪L
    rw [←total]
    ext e
    simp only [covered,mem_biUnion,mem_image,exists_exists_and_eq_and,π]

/-- In the ordinary setting the input ridge budget is exactly εn. -/
theorem ordinary_physical_template (q h : ℕ) (rq : h+1<q) :
    ∃ (B : ℕ) (C δ₀ : ℝ),0<C ∧ 0<δ₀ ∧ ∀ ε : ℝ,0<ε → ε≤δ₀ → ∀ᶠ n : ℕ in atTop,
    ∀ (good : Set (Site n)),∅∈good → (∀ S∈good,∀ T⊆S,T∈good) → ∀ δ : ℝ,δ≤δ₀ →
    (∀ I∈good,I.card<h → ((univ.filter (fun x=>x∉I ∧ insert x I∉good)).card:ℝ)≤δ*n) →
    ∀ X ban : Finset (Site n),X⊆ordinary n (h+1) → Disjoint X ban →
      (∀ e∈X,Robust.GoodFace good e) →
      (∀ I : Site n,I.card=h → (degree X I:ℝ)≤ε*n) →
      (∀ I∈good,I.card=h → (degree ban I:ℝ)≤δ*n) →
      ∃ A P,CleanTemplate q (h+1) n B C ε (ordinary n q) (ordinary n (h+1)) good ban X A P
        (fun L=>Robust.OrdinaryDivisible q (h+1) n (fun f=>if f∈L then 1 else 0)) := by
  obtain ⟨b,_,p,δ₀,dp,_,work⟩ := ordinary_dynamic_service q h rq
  let B := 2*max 1 b
  let C := p.cap h+(B:ℝ)*p.cap h
  have Cpos : 0<C := add_pos_of_pos_of_nonneg (p.capPos h) (mul_nonneg (Nat.cast_nonneg _) (p.capPos h).le)
  refine ⟨B,C,δ₀,Cpos,dp,?_⟩
  intro ε ep es
  filter_upwards [work ε ep es] with n ready
  intro good empty down δ ds miss X ban rank dis legal ridge fee
  obtain ⟨Y,blocks,⟨st⟩⟩ := ready.2.2 (·∈good) empty down δ ds (fun I hi gi=>miss I gi hi) X ban rank dis
    (fun S hs T sub sz=>legal S hs T (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq=>by rw [eq,mem_ordinary.mp (rank hs)] at sz;omega⟩))
    ridge (fun I hi gi=>fee I gi hi)
  obtain ⟨pack,allowed,loads⟩ := st.current rq.le
  refine ⟨_,clean_of_tickets st.tickets
    ⟨pack.disjoint,pack.uniform,pack.supported,pack.face_load,pack.lower_load,pack.leftovers⟩
    (fun f hf=>mem_ordinary.mpr (allowed f hf).1) (fun f hf=>⟨?_,(allowed f hf).2.1⟩)
    (fun t ht=>mem_ordinary.mpr (pack.uniform t ht)) ?_⟩
  · intro I sub
    exact (allowed f hf).2.2 I sub.1 (by have lt := card_lt_card sub;rw [(allowed f hf).1] at lt;omega)
  · intro I sz
    have pair := loads I sz.le
    simp only [sz,show h+1-h=1 by omega,pow_one] at pair
    have nonneg : 0≤(B:ℝ)*p.cap h := mul_nonneg (Nat.cast_nonneg _) (p.capPos h).le
    exact ⟨pair.1.trans (by dsimp [C];gcongr; exact le_add_of_nonneg_right nonneg),
      pair.2.trans (by change (B:ℝ)*(p.cap h*ε*n)≤C*ε*n;rw [←mul_assoc,←mul_assoc];gcongr; exact le_add_of_nonneg_left (p.capPos h).le)⟩

/-- In the partite setting the initial tolerance τ is selected after ε
and before the order, the family of holes, and every eligible reserve. -/
theorem partite_clean_template (q h : ℕ) (rq : h+1<q) :
    ∃ (B : ℕ) (C δ₀ : ℝ),0<C ∧ 0<δ₀ ∧ ∀ ε : ℝ,0<ε → ε≤δ₀ → ∃ τ : ℝ,0<τ ∧ τ≤ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ (good : Set (Physical q n)) (δ : ℝ),δ≤δ₀ → LowerHost q (h+1) n δ good →
    ∀ X ban : Finset (Physical q n),X⊆partite q n (h+1) → Disjoint X ban →
      (∀ e∈X,Robust.GoodFace good e) →
      (∀ I∈partite q n h,(degree X I:ℝ)≤τ*n) →
      (∀ I∈good,I.card=h → (degree ban I:ℝ)≤δ*n) →
      ∃ A P,CleanTemplate q (h+1) n B C ε (partite q n q) (partite q n (h+1)) good ban X A P
        (fun L=>Robust.Balanced q (h+1) n (fun f=>if f∈L then 1 else 0)) := by
  obtain ⟨p⟩ := placement_plan q h 240 rq
  let B := 2*max 1 240
  let K := p.A+p.absL h
  have kn : 0≤K := add_nonneg p.a0 (p.absorbers.placement.positive h).le
  let C := 1+K+(B:ℝ)*K
  have bn : 0≤(B:ℝ)*K := mul_nonneg (Nat.cast_nonneg _) kn
  have cp : 0<C := by dsimp [C];linarith only [kn,bn]
  refine ⟨B,C,min p.δ p.ε,cp,lt_min p.δpos p.εpos,?_⟩
  intro ε ep es
  obtain ⟨allow,ap,work⟩ := PartiteList.partite_template q h rq ε ep
  refine ⟨min allow ε,lt_min ap ep,min_le_right ..,?_⟩
  filter_upwards [work,eventually_ge_atTop p.N,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/ε)] with n select large scale
  intro G δ ds host X ban xr _dis good ridge fee
  have W (I) (hi : I∈partite q n h) := ridge I hi
  obtain ⟨Y,blocks,both,apart,capY,capP,pl,supp,face,run⟩ := select X xr (fun I hi=>(W I hi).trans (by gcongr;exact min_le_left ..))
  have geo : StaticGeometry q h n 240 X Y blocks ε :=
    ⟨xr,subset_union_left.trans both,pl,apart.symm,fun Q hQ=>by simpa only [union_comm] using supp Q hQ,
      fun I hi=>(W I hi).trans (by gcongr;exact min_le_right ..),capY,capP,face⟩
  have sc : 1≤ε*n := ((div_le_iff₀ ep).mp scale).trans_eq (mul_comm ..)
  obtain ⟨st⟩ := p.start X Y blocks ban G geo rq large ep sc (ds.trans (min_le_left ..)) (es.trans (min_le_right ..)) host good fee
  have play : ∀ L⊆X,Flat.admissible q (h+1) n L → ∃ chosen⊆blocks,
      Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y := by
    intro L sub bal
    obtain ⟨z,zsub,dec⟩ := run L sub bal
    have full := decomp_matching dec
    exact ⟨z,zsub,full.1,full.2.trans (union_comm ..)⟩
  obtain ⟨pack,blocksOK,ranks,allowed⟩ := st.current rq.le play
  refine ⟨st.auxiliary,clean_of_tickets st.tickets pack ranks allowed blocksOK ?_⟩
  intro I sz
  have sr := st.support_degree rq large ep sc I sz.le
  have tr := st.ticket_degree rq large ep sc play I sz.le
  simp only [sz,show h+1-h=1 by omega,pow_one] at sr tr
  exact ⟨sr.trans (by change K*ε*n≤C*ε*n;gcongr;dsimp [C];linarith only [bn]),
    tr.trans (by change (B:ℝ)*(K*ε*n)≤C*ε*n;rw [←mul_assoc,←mul_assoc];gcongr;dsimp [C];linarith only [kn])⟩

end DesignThresholds.Template
