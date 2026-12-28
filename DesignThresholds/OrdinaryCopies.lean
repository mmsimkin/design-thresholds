module

public import DesignThresholds.TopPlacement
public import DesignThresholds.NamedCopies
public import DesignThresholds.PhysicalHierarchy

@[expose] public section

/-! Simultaneous sparse physical signed copies for the ordinary template. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed

/-- A level of actual disjoint physical r-graphs, with a compatible signed
row for every site and the actual fixed faces on X. -/
structure CopySystem {n : ℕ} (q h w : ℕ) (X Y forbidden : Finset (Site n)) (good : Site n→Prop)
    (P : Site n→Weights (Fin n)) (J : Site n→Finset (Site n)) (row : Site n→Weights (Fin n))
    (B : ℕ→ℝ) (ε : ℝ) : Prop where
  identity : ∀ S∈X, J S={S}
  units : ∀ S∈X, row S=unitRow S
  distinct : ∀ S∈X∪Y, ∀ T∈X∪Y, S≠T → Disjoint (J S) (J T)
  allowed : ∀ S∈X∪Y, ∀ R∈J S, R.card=h+1 ∧ R∉forbidden ∧ ∀ C⊆R, C.card≤h → good C
  bounded : ∀ S∈X∪Y, (J S).card≤w
  projected : ∀ S∈X∪Y, ∀ C : Site n, C.card<h+1 → project Finset.univ (h+1) (row S) C=subfaceSum P S C.card C
  congruent : ∀ S∈X∪Y, Divisible Finset.univ q (h+1) (fun T => Copies.indicator (J S) T-row S T)
  sparse : ∀ C : Site n, C.card≤h → (degree ((X∪Y).biUnion J) C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card)

/-- The simple physical piece belonging to each abstract candidate satisfies
all ordinary inclusion congruences in the common vertex set. -/
theorem CopySystem.piece_divisible {n q h w : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop}
    {P : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {row : Site n→Weights (Fin n)}
    {B : ℕ→ℝ} {ε : ℝ} (sys : CopySystem q h w X Y forbidden good P J row B ε)
    (t : Site n) (sz : t.card=q) (covered : t.powersetCard (h+1)⊆X∪Y) :
    Divisible Finset.univ q (h+1) (Copies.indicator ((t.powersetCard (h+1)).biUnion J)) := by
  classical
  let T := t.powersetCard (h+1)
  intro I hi small
  have union := Copies.indicator_union T J (fun S hs S' hs' => sys.distinct S (covered hs) S' (covered hs'))
  have total : project Finset.univ (h+1) (Copies.indicator (T.biUnion J)) I =
      ∑ S∈T, project Finset.univ (h+1) (Copies.indicator (J S)) I := by
    unfold project
    simp_rw [← union]
    rw [Finset.sum_comm]
  rw [total]
  have change (S) (hs:S∈T) := sys.congruent S (covered hs) I hi small
  simp only [project_sub] at change
  have diffs := Finset.dvd_sum (s:=T) (fun S hS => change S hS)
  rw [Finset.sum_sub_distrib] at diffs
  have second : (((q-I.card).choose (h+1-I.card):ℕ):ℤ) ∣ ∑ S∈T, project Finset.univ (h+1) (row S) I := by
    rw [Finset.sum_congr rfl (fun S hs => sys.projected S (covered hs) I small)]
    change _ ∣ ∑ S∈t.powersetCard (h+1), ∑ U∈S.powersetCard I.card, P U I
    rw [sum_subfaces t small.le,sz]
    exact dvd_mul_right ..
  simpa only [sub_add_cancel] using dvd_add diffs second

/-- Uniform construction at the last rank. The width, all degree ceilings,
and the goodness tolerance precede the extra forbidden ridge coefficient F. -/
theorem ordinary_top_copies (q h M : ℕ) (rq : h+1≤q) (K R A : ℝ) (hK : 0≤K) (hR : 0≤R) (hA : 0≤A) :
    ∃ w : ℕ, ∃ B : ℕ→ℝ, (∀ j, 0<B j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∃ n₀ : ℕ, ∀ F : ℝ, 0≤F →
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ n≥n₀, ∀ δ ε : ℝ, δ≤δ₀ → 0<ε → ε≤ε₀ → 1≤ε*n →
    ∀ X Y forbidden : Finset (Site n), X⊆ordinary n (h+1) → Y⊆ordinary n (h+1) → Disjoint X Y →
    Disjoint X forbidden →
    (∀ C : Site n, C.card=h → (degree X C:ℝ)≤A*ε*n) →
    (∀ C : Site n, C.card=h → (degree Y C:ℝ)≤R*ε*n) →
    ∀ (good : Site n→Prop) [DecidablePred good],
    (∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*n) →
    (∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n) →
    (∀ S∈X, ∀ C⊆S, C.card≤h → good C) →
    ∀ (P : Site n→Weights (Fin n)) (lowerFresh : Site n→Site n), PhysicalHierarchy n h M K good P lowerFresh →
    ∃ (J : Site n→Finset (Site n)) (row : Site n→Weights (Fin n)), CopySystem q h w X Y forbidden good P J row B ε := by
  classical
  obtain ⟨L,prepare⟩ := record_pattern_uniform.{0,0} h M
  let labels := ((h+1)*M)*h+((h+1)+h)+L*(q*(2^q+1))
  let w := max 1 (L*(q.choose (h+1))^2)
  obtain ⟨B,δ₀,dp,εbase,_,nCal,cal₀⟩ := choose_placement_constants (h+1) (w*2^(h+1)) labels w
    (A+K*R*w) 0 (by positivity) (le_refl _)
  refine ⟨w,B,cal₀.positive,δ₀,dp,max nCal labels,?_⟩
  intro F hF
  obtain ⟨ε₀,ep,cal⟩ := cal₀.extra_forbidden F hF
  refine ⟨ε₀,ep,?_⟩
  intro n hn δ ε hδ hε εsmall scale X Y forbidden rankX rankY sepXY sepXF ridgeX ridgeY good _ missing avoid fixedGood P lowerFresh prior
  let U := (Finset.univ : Site n)
  let O := fun S => boundaryGround U h S P
  have prepared (S) (hs : S∈Y) := prepare U S P (mem_ordinary.mp (rankY hs))
    (fun T ht => by
        have sz := (Finset.mem_powersetCard.mp ht).2
        simpa only [sz] using prior.mass_le T sz.le)
    (fun I _ small T ht => by
        have sz := (Finset.mem_powersetCard.mp ht).2
        simpa only [sz] using prior.projection T sz.le I (small.trans_le sz.ge))
  have raw (S) (hs : S∈Y) : ∃ W : Site n, ∃ z : Weights (Fin n),
      Disjoint (O S) W ∧ (O S).card+W.card≤((h+1)*M)*h+((h+1)+h) ∧
      OldFilling (O S) W (h+1) h (subfaceSum P S h) z ∧ mass (O S∪W) (h+1) z≤L := by
    obtain ⟨inc,sz,_,supply⟩ := prepared S hs
    have sizeO : (O S).card≤((h+1)*M)*h := sz
    have room : labels≤n := (le_max_right ..).trans hn
    have enough : (h+1)+h≤(U \ O S).card := by
      rw [Finset.card_sdiff_of_subset inc,show U.card=n by simp [U]]
      dsimp [labels] at room
      omega
    obtain ⟨W,sub,size⟩ := Finset.exists_subset_card_eq enough
    have dis : Disjoint (O S) W := Finset.disjoint_left.mpr fun _ ho hw => (Finset.mem_sdiff.mp (sub hw)).2 ho
    obtain ⟨z,fill,short⟩ := supply W dis size
    exact ⟨W,z,dis,by omega,fill,short⟩
  choose! W z sep rawLabels filled short using raw
  obtain ⟨root,_,rsz⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin q)))
    (n:=h+1) (by simpa using rq)
  have rank : root∈ordinary q (h+1) := mem_ordinary.mpr rsz
  let Ids := fun S : Site n => Copies.CopyIds q (h+1) (O S) (W S) (z S)
  let pat := fun S : Site n => if hy:S∈Y then Copies.signedPattern (O S) (W S) (z S) root (sep S hy) rank else ∅
  have patEq (S) (hy:S∈Y) : pat S=Copies.signedPattern (O S) (W S) (z S) root (sep S hy) rank := dite_eq_left hy
  have width (S) (hy:S∈Y) : (pat S).card≤w := by
    rw [patEq S hy]
    exact (Copies.signedPattern_bound ..).trans ((Nat.mul_le_mul_right _ (short S hy)).trans (le_max_right ..))
  have data (S) (hy:S∈Y) : PatternData (h:=h) S (O S) (pat S) P := by
    have rows (t) (ht:t∈pat S) := Copies.signedPattern_parent (O S) (W S) (z S) root S P (sep S hy) rank (filled S hy) ((patEq S hy) ▸ ht)
    refine ⟨fun t ht => (rows t ht).2.2.1,fun t ht => (rows t ht).1,?_⟩
    intro t ht
    obtain ⟨T,tt,I,ii,nz,inc⟩ := (rows t ht).2.2.2.2
    exact ⟨T,tt,I,mem_ordinary.mpr (Finset.mem_powersetCard.mp ii).2,nz,inc⟩
  have labelCap (S) (hy:S∈Y) : (O S).card+Fintype.card (Ids S)≤labels := by
    dsimp [Ids]
    rw [Copies.ids_card]
    rw [← Nat.add_assoc]
    exact Nat.add_le_add (rawLabels S hy) (Nat.mul_le_mul_right _ (short S hy))
  have start := (le_max_left ..).trans hn
  let σ₀ : ∀ S, Ids S→Fin n := fun _ _ => ⟨0,(cal.large n start).1⟩
  have base : Stage (h:=h) (w:=w) X ∅ forbidden O P pat good B ε σ₀ (fun _ _ => 0) (fun _ => ∅) := by
    refine ⟨by simp,by simp,?_⟩
    intro C _
    simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
    have pos := cal.positive C.card
    positivity
  obtain ⟨σ,v,fresh,stage,_,sparse⟩ := refill_top (Ids:=Ids) X Y ∅ forbidden (Finset.empty_subset _) rankX O P pat good
    (fun S hs => data S (Finset.mem_sdiff.mp hs).1)
    (fun _ _ T ht I _ nz => (prior.valid T (Finset.mem_powersetCard.mp ht).2.le I nz).2)
    (fun S hs => labelCap S (Finset.mem_sdiff.mp hs).1) width hK hR hA hF cal start hε hδ εsmall scale missing avoid
    ridgeX (fun T ht => ridgeY T (mem_ordinary.mp ht)) (prior.degrees h (le_refl _)) σ₀ _ _ base
  let J := fun S => if S∈X then {S} else packing (pat S) (σ S)
  have atX (S) (hs:S∈X) : J S={S} := ite_eq_left hs
  have atY (S) (hs:S∈Y) : J S=packing (pat S) (σ S) := ite_eq_right (fun hx => Finset.disjoint_left.mp sepXY hx hs)
  have physical (S) (hs:S∈Y) : ∃ row : Weights (Fin n),
      (∀ I : Site n, I.card<h+1 → project U (h+1) row I=subfaceSum P S I.card I) ∧
      Divisible U q (h+1) (fun I => Copies.indicator (J S) I-row I) := by
    have recd := stage.records S hs
    obtain ⟨row,proj,_,congr⟩ := Copies.realized_signed_record U (O S) (W S) (z S) root S P (mem_ordinary.mp (rankY hs))
      (sep S hs) rank (Finset.subset_univ _) (σ S) recd.injective recd.off (fun _ => Finset.mem_univ _)
      (fun I _ small T ht => by
        have sz := (Finset.mem_powersetCard.mp ht).2
        simpa only [sz] using prior.projection T sz.le I (small.trans_le sz.ge))
      (prepared S hs).2.2.1 (filled S hs)
    exact ⟨row,fun I small => proj I (Finset.subset_univ _) small,by simpa only [atY S hs,packing,patEq S hs] using congr⟩
  choose! placed projected congruent using physical
  let row := fun S => if S∈X then unitRow S else placed S
  have rowX (S) (hs:S∈X) : row S=unitRow S := ite_eq_left hs
  have rowY (S) (hs:S∈Y) : row S=placed S := ite_eq_right (fun hx => Finset.disjoint_left.mp sepXY hx hs)
  refine ⟨J,row,⟨atX,rowX,?_,?_,?_,?_,?_,?_⟩⟩
  · intro S hs T ht ne
    rcases Finset.mem_union.mp hs with sx|sy <;> rcases Finset.mem_union.mp ht with tx|ty
    · simp [atX S sx,atX T tx,ne]
    · rw [atX S sx,atY T ty,Finset.disjoint_singleton_left]
      exact fun mem => ((stage.records T ty).faces S mem).2.1 sx
    · rw [atY S sy,atX T tx,Finset.disjoint_singleton_right]
      exact fun mem => ((stage.records S sy).faces T mem).2.1 tx
    · rw [atY S sy,atY T ty]
      exact stage.distinct S sy T ty ne
  · intro S hs I hi
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [atX S sx,Finset.mem_singleton] at hi
      subst I
      exact ⟨mem_ordinary.mp (rankX sx),Finset.disjoint_left.mp sepXF sx,fixedGood S sx⟩
    · rw [atY S sy] at hi
      have face := (stage.records S sy).faces I hi
      exact ⟨face.1,face.2.2.1,face.2.2.2.2⟩
  · intro S hs
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [atX S sx,Finset.card_singleton]
      exact le_max_left ..
    · rw [atY S sy]
      exact Finset.card_image_le.trans (width S sy)
  · intro S hs I small
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [rowX S sx]
      exact unit_projections S (mem_ordinary.mp (rankX sx)) P (fun T st => by
        have ts := Finset.card_lt_card st
        rw [mem_ordinary.mp (rankX sx)] at ts
        exact prior.identity T (by omega) (fixedGood S sx T st.subset (by omega))) I small
    · rw [rowY S sy]
      exact projected S sy I small
  · intro S hs
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [rowX S sx,atX S sx]
      intro I _ _
      simp [project,Copies.indicator,unitRow]
    · rw [rowY S sy]
      exact congruent S sy
  · have eq : (X∪Y).biUnion J=X∪Y.biUnion (fun S => packing (pat S) (σ S)) := by
      rw [Finset.union_biUnion]
      congr 1
      · ext I
        exact ⟨fun m => by obtain ⟨S,sx,mem⟩ := Finset.mem_biUnion.mp m
                           simp only [atX S sx,Finset.mem_singleton] at mem
                           exact mem ▸ sx,
          fun m => Finset.mem_biUnion.mpr ⟨I,m,by simp [atX I m]⟩⟩
      · exact Finset.biUnion_congr rfl atY
    rw [eq]
    exact sparse

end DesignThresholds.Template.TopPlacement
