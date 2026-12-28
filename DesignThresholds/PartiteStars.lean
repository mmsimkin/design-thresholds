module

public import DesignThresholds.Isolation
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Enumeration of transversal faces and their stars for the partite lower bound. -/

namespace DesignThresholds

private def graph {q n : ℕ} (S : Finset (Fin q)) (f : S → Fin n) :
    Finset (Fin q × Fin n) :=
  Finset.univ.map ⟨fun i : S => (i.val, f i), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

private theorem mem_graph {q n : ℕ} {S : Finset (Fin q)} {f : S → Fin n} {i : Fin q} {j : Fin n} :
    (i,j) ∈ graph S f ↔ ∃ hi : i ∈ S, f ⟨i,hi⟩ = j := by
  constructor
  · intro h
    obtain ⟨⟨i',hi'⟩, _, hij⟩ := Finset.mem_map.mp h
    change (i', f ⟨i',hi'⟩) = (i,j) at hij
    cases hij
    exact ⟨hi', rfl⟩
  · rintro ⟨hi, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩, Finset.mem_univ _, rfl⟩

private theorem graph_parts {q n : ℕ} (S : Finset (Fin q)) (f : S → Fin n) :
    (graph S f).image Prod.fst = S := by
  ext i
  constructor
  · intro h
    obtain ⟨⟨j,v⟩, hj, rfl⟩ := Finset.mem_image.mp h
    exact (mem_graph.mp hj).choose
  · intro hi
    exact Finset.mem_image.mpr ⟨(i, f ⟨i,hi⟩), mem_graph.mpr ⟨hi,rfl⟩, rfl⟩

private theorem graph_ext {q n : ℕ} {S : Finset (Fin q)} {f g : S → Fin n}
    (h : graph S f = graph S g) : f = g := by
  funext i
  have hi : (i.val, f i) ∈ graph S f := mem_graph.mpr ⟨i.prop, rfl⟩
  rw [h] at hi
  exact (mem_graph.mp hi).choose_spec.symm

/-- A prescribed set of parts carries exactly one transversal for each
assignment of a vertex to each part. This includes the empty part set. -/
theorem card_partite_fixed_parts {q n : ℕ} (S : Finset (Fin q)) :
    ((partite q n S.card).filter (fun t => t.image Prod.fst = S)).card = n ^ S.card := by
  classical
  have hcard : (Finset.univ : Finset (S → Fin n)).card = n ^ S.card := by simp
  rw [← hcard]
  symm
  apply Finset.card_bij (fun f _ => graph S f)
  · intro f _
    exact Finset.mem_filter.mpr ⟨mem_partite.mpr ⟨by simp [graph], by rw [graph_parts]⟩,
      graph_parts S f⟩
  · intro f _ g _ h
    exact graph_ext h
  · intro t ht
    obtain ⟨ht, hproj⟩ := Finset.mem_filter.mp ht
    obtain ⟨htcard, hjcard⟩ := mem_partite.mp ht
    have hinj : Set.InjOn Prod.fst (t : Set (Fin q × Fin n)) := Finset.injOn_of_card_image_eq (hjcard.trans htcard.symm)
    have hex : ∀ i : S, ∃ x : Fin n, (i.val, x) ∈ t := by
      intro i
      have hi : i.val ∈ t.image Prod.fst := (Finset.ext_iff.mp hproj i.val).mpr i.prop
      obtain ⟨⟨i',x⟩, hx, heq⟩ := Finset.mem_image.mp hi
      exact ⟨x, heq ▸ hx⟩
    choose f hf using hex
    refine ⟨f, Finset.mem_univ _, ?_⟩
    ext ⟨i,j⟩
    rw [mem_graph]
    constructor
    · rintro ⟨hi, rfl⟩
      exact hf ⟨i,hi⟩
    · intro h
      have hi : i ∈ S := hproj ▸ Finset.mem_image.mpr ⟨(i,j), h, rfl⟩
      exact ⟨hi, congrArg Prod.snd (hinj (hf ⟨i,hi⟩) h rfl)⟩

/-- All r-types are counted, including when the part size is zero. -/
theorem card_partite (q n r : ℕ) : (partite q n r).card = q.choose r * n ^ r := by
  let types := (Finset.univ : Finset (Fin q)).powersetCard r
  have hto : ∀ t ∈ partite q n r, t.image Prod.fst ∈ types :=
    fun _ ht => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_partite.mp ht).2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Finset (Fin q × Fin n) => t.image Prod.fst) (s := partite q n r) (t := types) hto]
  calc
    ∑ S ∈ types, ((partite q n r).filter (fun t => t.image Prod.fst = S)).card =
        types.card * n ^ r := Finset.sum_const_nat fun S hS => by
          rw [← (Finset.mem_powersetCard.mp hS).2, card_partite_fixed_parts]
    _ = _ := by simp [types]

private theorem full_parts_iff {q n : ℕ} {t : Finset (Fin q × Fin n)} :
    t ∈ partite q n q ↔ t.image Prod.fst = Finset.univ ∧ Set.InjOn Prod.fst (t : Set (Fin q × Fin n)) := by
  rw [mem_partite]
  constructor
  · rintro ⟨ht, him⟩
    exact ⟨Finset.eq_univ_of_card _ (by simpa using him),
      Finset.injOn_of_card_image_eq (him.trans ht.symm)⟩
  · rintro ⟨ht, hi⟩
    have hcard : (t.image Prod.fst).card = q := by simp [ht]
    exact ⟨(Finset.card_image_of_injOn hi).symm.trans hcard, hcard⟩


private theorem fixed_parts_iff {q n : ℕ} {S : Finset (Fin q)} {t : Finset (Fin q × Fin n)} :
    t ∈ (partite q n S.card).filter (fun b => b.image Prod.fst = S) ↔
      t.image Prod.fst = S ∧ Set.InjOn Prod.fst (t : Set (Fin q × Fin n)) := by
  rw [Finset.mem_filter, mem_partite]
  constructor
  · rintro ⟨⟨hcard, hproj⟩, hS⟩
    exact ⟨hS, Finset.injOn_of_card_image_eq (hproj.trans hcard.symm)⟩
  · rintro ⟨hS, hinj⟩
    have hcard := Finset.card_image_of_injOn hinj
    rw [hS] at hcard
    exact ⟨⟨hcard.symm, congrArg Finset.card hS⟩, hS⟩

/-- Prescribing compatible vertices fixes one coordinate in every occupied
part. The remaining coordinates can be chosen independently. -/
theorem card_partite_star_fixed_parts {q n : ℕ} (S : Finset (Fin q)) (e : Finset (Fin q × Fin n))
    (hs : e.image Prod.fst ⊆ S)
    (hinj : Set.InjOn Prod.fst (e : Set (Fin q × Fin n))) :
    (star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) e).card = n ^ (S.card - e.card) := by
  let missing := S \ e.image Prod.fst
  have hmiss : missing.card = S.card - e.card := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_image_of_injOn hinj]
  rw [← hmiss, ← card_partite_fixed_parts (n := n) missing]
  apply Finset.card_bij' (fun t _ => t \ e) (fun b _ => e ∪ b)
  · intro t ht
    obtain ⟨ht, hsub⟩ := Finset.mem_filter.mp ht
    obtain ⟨hproj, hi⟩ := fixed_parts_iff.mp ht
    have hd : (t \ e).image Prod.fst = missing := by
      rw [Finset.image_sdiff_of_injOn hi hsub, hproj]
    have hcard := Finset.card_image_of_injOn (s := t \ e) (hi.mono (by
      intro x hx
      exact (Finset.mem_sdiff.mp hx).1))
    rw [hd] at hcard
    exact Finset.mem_filter.mpr ⟨mem_partite.mpr ⟨hcard.symm, congrArg Finset.card hd⟩, hd⟩
  · intro b hb
    obtain ⟨hb, hparts⟩ := Finset.mem_filter.mp hb
    have hsep : ∀ x ∈ e, ∀ y ∈ b, x.1 ≠ y.1 := by
      intro x hx y hy hxy
      have hm := Finset.mem_image_of_mem Prod.fst hy
      rw [hparts] at hm
      exact (Finset.mem_sdiff.mp hm).2 (hxy ▸ Finset.mem_image_of_mem Prod.fst hx)
    have hib := Finset.injOn_of_card_image_eq ((mem_partite.mp hb).2.trans (mem_partite.mp hb).1.symm)
    refine Finset.mem_filter.mpr ⟨fixed_parts_iff.mpr ⟨?_, ?_⟩, Finset.subset_union_left⟩
    · rw [Finset.image_union, hparts]
      exact Finset.union_sdiff_of_subset hs
    · intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hinj hx hy hxy
      · exact False.elim (hsep x hx y hy hxy)
      · exact False.elim (hsep y hy x hx hxy.symm)
      · exact hib hx hy hxy
  · intro t ht
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp ht).2
  · intro b hb
    apply Finset.union_sdiff_cancel_left
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hm := Finset.mem_image_of_mem Prod.fst hy
    rw [(Finset.mem_filter.mp hb).2] at hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem Prod.fst hx)

/-- A face extends to a full block by choosing one vertex from each missing part. -/
theorem card_partite_star_of_injOn {q n : ℕ} (e : Finset (Fin q × Fin n))
    (hinj : Set.InjOn Prod.fst (e : Set (Fin q × Fin n))) :
    (star (partite q n q) e).card = n ^ (q - e.card) := by
  have hfull : ((partite q n q).filter (fun t => t.image Prod.fst = Finset.univ)) =
      partite q n q := Finset.filter_true_of_mem fun _ ht => (full_parts_iff.mp ht).1
  simpa only [Finset.card_univ, Fintype.card_fin, hfull] using
    card_partite_star_fixed_parts Finset.univ e (Finset.subset_univ _) hinj

/-- An inconsistent prescription of two vertices in one part has an empty
star. In particular this decides the codegree when two faces are superposed. -/
theorem card_partite_star {q n : ℕ} (e : Finset (Fin q × Fin n)) :
    (star (partite q n q) e).card =
      if (e.image Prod.fst).card = e.card then n ^ (q-e.card) else 0 := by
  split_ifs with h
  · exact card_partite_star_of_injOn e (Finset.injOn_of_card_image_eq h)
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    exact h (Finset.card_image_of_injOn ((full_parts_iff.mp ht).2.mono he))

theorem card_partite_face_star {q n r : ℕ} {e : Finset (Fin q × Fin n)} (he : e ∈ partite q n r) :
    (star (partite q n q) e).card = n ^ (q-r) := by
  obtain ⟨hcard, hproj⟩ := mem_partite.mp he
  simp [card_partite_star, hcard, hproj]

/-- The exact codegree allows overlapping compatible faces and incompatible
faces. The two stars count physical blocks of the same host. -/
theorem card_partite_codegree {q n : ℕ} (e f : Finset (Fin q × Fin n)) :
    (star (partite q n q) e ∩ star (partite q n q) f).card =
      if ((e ∪ f).image Prod.fst).card = (e ∪ f).card then n ^ (q-(e ∪ f).card) else 0 := by
  rw [star_inter, card_partite_star]

theorem card_partite_codegree_le {q n r : ℕ} {e f : Finset (Fin q × Fin n)}
    (he : e ∈ partite q n r) (hf : f ∈ partite q n r) (hne : e ≠ f) :
    (star (partite q n q) e ∩ star (partite q n q) f).card ≤ n ^ (q-r-1) := by
  have hec := (mem_partite.mp he).1
  have hfc := (mem_partite.mp hf).1
  have hlt : r < (e ∪ f).card := by
    by_contra! h
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (h.trans_eq hec.symm)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (h.trans_eq hfc.symm)).symm)
  rw [card_partite_codegree]
  split_ifs
  · cases n with
    | zero =>
      have hempty : ∀ t : Finset (Fin q × Fin 0), t = ∅ := fun t =>
        Finset.eq_empty_iff_forall_notMem.mpr (fun x _ => Fin.elim0 x.2)
      exact False.elim (hne ((hempty e).trans (hempty f).symm))
    | succ n => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  · exact Nat.zero_le _

/-- Different faces of one fixed part type have disjoint stars. -/
theorem disjoint_partite_stars_of_same_parts {q n r : ℕ} {e f : Finset (Fin q × Fin n)}
    (he : e ∈ partite q n r) (hf : f ∈ partite q n r)
    (hparts : e.image Prod.fst = f.image Prod.fst) (hne : e ≠ f) :
    Disjoint (star (partite q n q) e) (star (partite q n q) f) := by
  apply Finset.disjoint_left.mpr
  intro t hte htf
  obtain ⟨ht, het⟩ := Finset.mem_filter.mp hte
  have hft := (Finset.mem_filter.mp htf).2
  have hinj := (full_parts_iff.mp ht).2
  apply hne
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq ((mem_partite.mp hf).1.trans (mem_partite.mp he).1.symm))
  intro x hx
  have hxparts := Finset.mem_image_of_mem Prod.fst hx
  rw [hparts] at hxparts
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxparts
  exact hinj (hft hy) (het hx) hyx ▸ hy

end DesignThresholds
