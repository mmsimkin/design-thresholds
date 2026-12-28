module

public import DesignThresholds.CopyPattern

@[expose] public section

/-! Signed top-rank fillings turned into disjoint private-copy patterns. -/
noncomputable section
namespace DesignThresholds.Template.Copies
open Signed ReservePattern

variable {V : Type*} [DecidableEq V]

def copySign (w : ℤ) : Bool := decide (0 < w)

theorem mem_occurrences {U B : Finset V} {r j : ℕ} {z : Weights V} :
    (B,j) ∈ occurrences U r z ↔ B∈U.powersetCard r ∧ j<(z B).natAbs := by
  simp [occurrences]

theorem card_occurrences (D : Finset V) (r : ℕ) (z : Weights V) :
    (occurrences D r z).card = mass D r z := by
  simpa [mass] using count_occurrences D r z (fun _ => True)

/-- Reassembling the signed unit tokens gives each raw coefficient exactly. -/
theorem signed_tokens (D : Finset V) (r : ℕ) (z : Weights V) (X : Finset V→ℤ) :
    (∑ i : ↥(occurrences D r z), (if copySign (z i.val.1) then (1:ℤ) else -1)*X i.val.1) =
    ∑ B ∈ D.powersetCard r, z B*X B := by
  classical
  rw [Finset.sum_coe_sort (occurrences D r z) (fun i => (if copySign (z i.1) then (1:ℤ) else -1)*X i.1)]
  unfold occurrences
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro B _
    rw [Finset.sum_image (Function.Injective.injOn (fun i j (h : (B,i)=(B,j)) => (Prod.mk.inj h).2))]
    change (∑ _j ∈ Finset.range (z B).natAbs, (if copySign (z B) then (1:ℤ) else -1)*X B) = _
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [←mul_assoc]
    congr 1
    by_cases pos : 0<z B
    · simp [copySign,pos,abs_of_pos pos]
    · simp [copySign,pos,abs_of_nonpos (le_of_not_gt pos)]
  · intro A _ B _ ne
    apply Finset.disjoint_left.mpr
    intro t ha hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hb
    exact ne (congrArg Prod.fst eq).symm

theorem relocated_tokens (D : Finset V) (r : ℕ) (z : Weights V) (f : V→V)
    (inj : Set.InjOn f D) (T : Finset V) :
    (∑ i : ↥(occurrences D r z), (if copySign (z i.val.1) then (1:ℤ) else -1)*
      indicator {i.val.1.image f} T) = trim (D.image f) r (relabel D f z) T := by
  classical
  rw [signed_tokens D r z (fun B => indicator {B.image f} T)]
  by_cases inside : T∈(D.image f).powersetCard r
  · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp (powerset_relabel inj r ▸ inside)
    rw [trim,ite_eq_left inside,relabel_image f z inj (Finset.mem_powersetCard.mp hB).1,
      Finset.sum_eq_single_of_mem B hB]
    · simp [indicator]
    · intro E hE ne
      have notEq : B.image f ≠ E.image f := fun eq => ne (localInjective inj r hB hE eq).symm
      simp [indicator,notEq]
  · rw [trim,ite_eq_right inside]
    apply Finset.sum_eq_zero
    intro B hB
    have notEq : T ≠ B.image f := fun eq => inside (eq ▸ (powerset_relabel inj r ▸ Finset.mem_image_of_mem _ hB))
    simp [indicator,notEq]

abbrev CopyIds (q r : ℕ) (O W : Finset V) (z : Weights V) :=
  Named.Vars (↥W) (↥(occurrences (O∪W) r z)) q

theorem ids_card (q r : ℕ) (O W : Finset V) (z : Weights V) :
    Fintype.card (CopyIds q r O W z) =
    W.card + mass (O∪W) r z * (q*(2^q+1)) := by
  classical
  simp [CopyIds,Named.Vars,Position,Fintype.card_finset,card_occurrences]

def rawRow (O W B : Finset V) : Finset (↥O ⊕ ↥W) :=
  (Finset.univ.filter (fun o : ↥O => o.val∈B)).disjSum
    (Finset.univ.filter (fun w : ↥W => w.val∈B))

private theorem old_map (O B : Finset V) :
    (Finset.univ.filter (fun o : ↥O => o.val∈B)).map (Function.Embedding.subtype _) = B∩O := by
  ext x
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  exact ⟨fun ⟨o,ho,eq⟩ => eq ▸ ⟨ho,o.property⟩,fun ⟨hb,ho⟩ => ⟨⟨x,ho⟩,hb,rfl⟩⟩

theorem raw_card {O W B : Finset V} (dis : Disjoint O W) (inside : B⊆O∪W) :
    (rawRow O W B).card=B.card := by
  have card (A : Finset V) :
      (Finset.univ.filter (fun o : ↥A => o.val∈B)).card=(B∩A).card := by
    rw [←old_map,Finset.card_map]
  rw [rawRow,Finset.card_disjSum,card,card,←Finset.card_union_of_disjoint,←Finset.inter_union_distrib_left,
    Finset.inter_eq_left.mpr inside]
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right dis)

variable {q r : ℕ} (O W : Finset V) (z : Weights V) (root : Finset (Fin q))

abbrev Token := ↥(occurrences (O∪W) r z)
def tokenRow (i : Token O W z (r:=r)) := rawRow O W i.val.1
def tokenPos (i : Token O W z (r:=r)) := copySign (z i.val.1)

def rootEquiv (dis : Disjoint O W) (rank : root∈ordinary q r) (i : Token O W z (r:=r)) :
    fixed root ≃ tokenRow O W z i := by
  have h := (Finset.mem_powersetCard.mp (mem_occurrences.mp i.property).1)
  apply Finset.equivOfCardEq
  rw [card_fixed,mem_ordinary.mp rank,tokenRow,raw_card dis h.1,h.2]

def signedPattern (dis : Disjoint O W) (rank : root∈ordinary q r) :
    Finset (Replacement.NamedSet (CopyIds q r O W z) V) :=
  Named.pattern (r:=r) root (tokenRow O W z) (rootEquiv O W z root dis rank)
    (Function.Embedding.subtype _) Finset.univ (tokenPos O W z)

theorem signedPattern_bound (dis : Disjoint O W) (rank : root∈ordinary q r) :
    (signedPattern O W z root dis rank).card ≤ mass (O∪W) r z*(q.choose r)^2 := by
  simpa only [Finset.card_univ,Fintype.card_coe,card_occurrences] using!
    Named.pattern_bound root (tokenRow O W z) (rootEquiv O W z root dis rank)
      (Function.Embedding.subtype _) Finset.univ (tokenPos O W z) rank

/-- Every copied face has a private label, and each fixed subset belongs to
one nonzero ingredient row in the signed filling. -/
theorem signedPattern_rows (dis : Disjoint O W) (rank : root∈ordinary q r)
    {t} (ht : t∈signedPattern O W z root dis rank) :
    Replacement.arity t=r ∧ t.2.Nonempty ∧
      ∃ B∈(O∪W).powersetCard r, z B≠0 ∧ t.1⊆B∩O := by
  obtain ⟨sz,fr,i,_,old⟩ := Named.pattern_rows root (tokenRow O W z) (rootEquiv O W z root dis rank)
    (Function.Embedding.subtype _) Finset.univ (tokenPos O W z) rank ht
  obtain ⟨i,hi⟩ := i
  obtain ⟨hi,less⟩ := mem_occurrences.mp hi
  refine ⟨sz,fr,i.1,hi,(fun zero => by simp [zero] at less),?_⟩
  intro x hx
  obtain ⟨o,eq,mem⟩ := old x hx
  have raw : o.val ∈ i.1 := by simpa [tokenRow,rawRow] using mem
  exact eq ▸ Finset.mem_inter.mpr ⟨raw,o.property⟩

theorem signedPattern_parent {A : Type*} [DecidableEq A] {k : ℕ} (S : Finset A) (P : Finset A→Weights V)
    (dis : Disjoint O W) (rank : root∈ordinary q (k+1))
    (filled : OldFilling O W (k+1) k (subfaceSum P S k) z)
    {t} (ht : t∈signedPattern O W z root dis rank) :
    Replacement.arity t=k+1 ∧ t.2.Nonempty ∧ t.1⊆O ∧ t.1.card≤k ∧
      ∃ T∈S.powersetCard k, ∃ J∈O.powersetCard k, P T J≠0 ∧ t.1⊆J := by
  obtain ⟨sz,fresh,B,hB,nonzero,sub⟩ := signedPattern_rows O W z root dis rank ht
  obtain ⟨J,hJ,active,inside⟩ := filled.2 B hB nonzero
  obtain ⟨T,hT,coef⟩ := Finset.exists_ne_zero_of_sum_ne_zero active
  have bounded := sub.trans inside
  exact ⟨sz,fresh,sub.trans Finset.inter_subset_right,
    (Finset.card_le_card bounded).trans_eq (Finset.mem_powersetCard.mp hJ).2,T,hT,J,hJ,coef,bounded⟩

private theorem realized_row {I : Type*} (B : Finset V) (sub : B⊆O∪W) (dis : Disjoint O W)
    (σ : Named.Vars (↥W) I q → V) (inj : Function.Injective σ) (off : ∀ i, σ i∉O) :
    ((rawRow O W B).map (Named.seed (I:=I) (q:=q))).map
      (Named.evaluation (Function.Embedding.subtype _) σ inj (fun i o eq => off i (eq ▸ o.property))) =
      B.image (relocate W (fun w => σ (Sum.inl w))) := by
  rw [←realize_namedSupport dis (fun w => σ (Sum.inl w)) sub,Finset.map_map]
  ext x
  constructor
  · intro hx
    obtain ⟨o|w,hw,rfl⟩ := Finset.mem_map.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by simpa [rawRow] using! hw,o.property⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨w,by simpa [rawRow,namedSupport] using hw,rfl⟩
  · intro hx
    rcases Finset.mem_union.mp hx with old|var
    · obtain ⟨mem,inO⟩ := Finset.mem_inter.mp old
      exact Finset.mem_map.mpr ⟨Sum.inl ⟨x,inO⟩,by simpa [rawRow] using mem,rfl⟩
    · obtain ⟨w,mem,rfl⟩ := Finset.mem_image.mp var
      exact Finset.mem_map.mpr ⟨Sum.inr w,by simpa [rawRow,namedSupport] using mem,rfl⟩

private theorem image_pattern (dis : Disjoint O W) (rank : root∈ordinary q r)
    (σ : CopyIds q r O W z → V) (inj : Function.Injective σ) (off : ∀ i, σ i∉O) :
    (signedPattern O W z root dis rank).image (Replacement.realize σ) =
      familyMap (Named.evaluation (Function.Embedding.subtype _) σ inj (fun i o eq => off i (eq ▸ o.property)))
        (Named.family (r:=r) root (tokenRow O W z) (rootEquiv O W z root dis rank) Finset.univ (tokenPos O W z)) := by
  classical
  ext t
  simp only [signedPattern,Named.pattern,Finset.mem_image,familyMap,Finset.mem_map]
  constructor
  · rintro ⟨s,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,(Named.realize_decode (Function.Embedding.subtype _) b σ inj
      (fun i o eq => off i (eq ▸ o.property))).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,⟨b,hb,rfl⟩,Named.realize_decode (Function.Embedding.subtype _) b σ inj
      (fun i o eq => off i (eq ▸ o.property))⟩

/-- Under a single injective off-old assignment, the actual copied family
differs from the physically moved signed array by a divisible array. -/
theorem realized_pattern_divisible (U : Finset V) (dis : Disjoint O W) (rank : root∈ordinary q r)
    (old : O⊆U) (σ : CopyIds q r O W z → V) (inj : Function.Injective σ)
    (off : ∀ i, σ i∉O) (inU : ∀ i, σ i∈U) :
    let f := relocate W (fun w => σ (Sum.inl w))
    let v := trim ((O∪W).image f) r (relabel (O∪W) f z)
    Divisible U q r (fun t => indicator ((signedPattern O W z root dis rank).image (Replacement.realize σ)) t-v t) := by
  classical
  let φ := Named.evaluation (Function.Embedding.subtype (fun x => x∈O)) σ inj (fun i o eq => off i (eq ▸ o.property))
  let g := rootEquiv O W z root dis rank
  have imageIn (b : ↥O ⊕ CopyIds q r O W z) : φ b∈U := by
    cases b with
    | inl o => exact old o.property
    | inr i => exact inU i
  have checks (i : Token O W z (r:=r)) (_ : i∈(Finset.univ : Finset _)) (B) (_ : B∈ordinary q r) :
      (block root B).map ((Named.atom root (tokenRow O W z) g i).trans φ) ⊆ U := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hx
    exact imageIn _
  have signed := Named.family_divisible root (tokenRow O W z) g Finset.univ (tokenPos O W z) φ U rank checks
  have moveInj := relocate_inj (W₀:=W) (fun w => σ (Sum.inl w)) (inj.comp Sum.inl_injective)
    (fun w => off (Sum.inl w))
  let f := relocate W (fun w => σ (Sum.inl w))
  have sum (T : Finset V) :
      (∑ i : Token O W z (r:=r), (if tokenPos O W z i then (1:ℤ) else -1)*
        indicator {((tokenRow O W z i).map Named.seed).map φ} T) =
      trim ((O∪W).image f) r (relabel (O∪W) f z) T := by
    rw [←relocated_tokens (O∪W) r z f moveInj T]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ((tokenRow O W z i).map Named.seed).map φ = i.val.1.image f from
      realized_row O W i.val.1 (Finset.mem_powersetCard.mp (mem_occurrences.mp i.property).1).1 dis σ inj off]
    rfl
  dsimp only
  rw [image_pattern O W z root dis rank σ inj off]
  simpa only [sum] using signed

/-- Construct the signed physical coefficient array and the simple copied
family for the *same* chosen values of every variable. -/
theorem realized_signed_record {A : Type*} [DecidableEq A] {q k : ℕ} (U O W : Finset V)
    (z : Weights V) (root : Finset (Fin q)) (S : Finset A) (P : Finset A→Weights V)
    (size : S.card=k+1) (dis : Disjoint O W) (rank : root∈ordinary q (k+1)) (old : O⊆U)
    (σ : CopyIds q (k+1) O W z → V) (inj : Function.Injective σ)
    (off : ∀ i, σ i∉O) (inU : ∀ i, σ i∈U)
    (prior : ∀ I⊆U, I.card<k → ∀ T∈S.powersetCard k, project U k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ I∈U.powersetCard k, subfaceSum P S k I≠0 → I⊆O)
    (filled : OldFilling O W (k+1) k (subfaceSum P S k) z) :
    ∃ v : Weights V, (∀ I⊆U, I.card<k+1 → project U (k+1) v I=subfaceSum P S I.card I) ∧
      mass U (k+1) v=mass (O∪W) (k+1) z ∧ Divisible U q (k+1) (fun t =>
        indicator ((signedPattern O W z root dis rank).image (Replacement.realize σ)) t-v t) := by
  classical
  let f := relocate W (fun w => σ (Sum.inl w))
  have fixed : O.image f=O := by
    simpa using (Finset.image_congr (s:=O) (g:=id) (relocate_old dis (fun w => σ (Sum.inl w))))
  have localU : (O∪W).image f = O∪W.image f := by rw [Finset.image_union,fixed]
  obtain ⟨v,eq,proj,total,_⟩ := placed_record_exact U O W S P size dis old
    (fun w => σ (Sum.inl w)) (inj.comp Sum.inl_injective) (fun w => off (Sum.inl w))
    (fun w => inU (Sum.inl w)) prior olds z filled
  refine ⟨v,proj,total,?_⟩
  have h := realized_pattern_divisible O W z root U dis rank old σ inj off inU
  dsimp only at h
  change Divisible U q (k+1) (fun t => _ - trim ((O∪W).image f) (k+1) (relabel (O∪W) f z) t) at h
  rwa [eq,←localU]

end DesignThresholds.Template.Copies
