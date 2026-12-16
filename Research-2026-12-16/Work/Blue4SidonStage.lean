import Mathlib
open Finset
open scoped Classical
namespace SidonBlue4
def sid (S : Finset ℕ) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x+y=z+w → (x=z ∧ y=w) ∨ (x=w ∧ y=z)
def edge (A D E : Finset ℕ) := E ⊆ D ∧ E.Nonempty ∧ E.card ≤ 3 ∧
      ∃ P ⊆ A, sid P ∧ ¬ sid (P ∪ E)
def pack (F : Finset (Finset ℕ)) := ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y
def triple (B : ℕ) (A D E : Finset ℕ) :=
    E ⊆ D ∧ (∀ x ∈ E, 2*B < x) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y → x+B < y) ∧
    ∃ a ∈ A, ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+y = z+a
lemma cover (B : ℕ) (D : Finset ℕ) (hD : sid D) :
    ∃ U : Finset ℕ, U.card ≤ 3*B+2 ∧
      (∀ x ∈ D, x ∉ U → 2*B < x) ∧
      (∀ x ∈ D, ∀ y ∈ D, y ∉ U → x < y → x+B < y) := by
  classical
  let P := fun d y => y ∈ D ∧ ∃ x ∈ D, x < y ∧ y-x = d
  have h : ∀ d, ∃ y, (∃ z, P d z) → P d y := by
    intro d
    by_cases he : ∃ z, P d z
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose f hf using h
  refine ⟨range (2*B+1) ∪ (range (B+1)).image f, ?_, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have hh : ((range (B+1)).image f).card ≤ (range (B+1)).card := card_image_le
    rw [card_range] at hh
    rw [card_range]
    omega
  · intro x _ hx
    have : x ∉ range (2*B+1) := fun h => hx (mem_union_left _ h)
    rw [mem_range] at this
    omega
  intro x hx y hy hnu hxy
  by_contra hno
  obtain ⟨hz,w,hw,hlt,heq⟩ := hf (y-x) ⟨y,hy,x,hx,hxy,rfl⟩
  have hs := hD y hy w hw (f (y-x)) hz x hx (by omega)
  apply hnu
  exact mem_union_right _ (mem_image.mpr ⟨y-x,mem_range.mpr (by omega),by omega⟩)

lemma ordered {S : Finset ℕ} (h : ¬ sid S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b ≤ c ∧ c < d ∧ a+d=b+c := by
  unfold sid at h
  push Not at h
  obtain ⟨x,hx,y,hy,z,hz,w,hw,he,hne⟩ := h
  rcases le_total x y with hxy|hxy <;> rcases le_total z w with hzw|hzw
  · rcases lt_or_ge x z with h|h
    · exact ⟨x,hx,z,hz,w,hw,y,hy,by omega⟩
    · exact ⟨z,hz,x,hx,y,hy,w,hw,by omega⟩
  · rcases lt_or_ge x w with h|h
    · exact ⟨x,hx,w,hw,z,hz,y,hy,by omega⟩
    · exact ⟨w,hw,x,hx,y,hy,z,hz,by omega⟩
  · rcases lt_or_ge y z with h|h
    · exact ⟨y,hy,z,hz,w,hw,x,hx,by omega⟩
    · exact ⟨z,hz,y,hy,x,hx,w,hw,by omega⟩
  · rcases lt_or_ge y w with h|h
    · exact ⟨y,hy,w,hw,z,hz,x,hx,by omega⟩
    · exact ⟨w,hw,y,hy,x,hx,z,hz,by omega⟩

lemma classified {B : ℕ} {A D E : Finset ℕ} (hD : sid D)
    (hA : ∀ x ∈ A, x ≤ B) (he : edge A D E)
    (hb : ∀ x ∈ E, 2*B < x) (hs : ∀ x ∈ E, ∀ y ∈ E, x < y → x+B < y) :
    triple B A D E := by
  obtain ⟨hsub,_,_,P,hP,hps,hbad⟩ := he
  obtain ⟨a,ha,b,hh,c,hc,d,hd,hab,hbc,hcd,heq⟩ := ordered hbad
  have small : ∀ x ∈ P ∪ E, x ≤ B → x ∈ P := by
    intro x hx h
    rcases mem_union.mp hx with hp|hp
    · exact hp
    · have := hb x hp; omega
  have large : ∀ x ∈ P ∪ E, B < x → x ∈ E := by
    intro x hx h
    rcases mem_union.mp hx with hp|hp
    · have := hA x (hP hp); omega
    · exact hp
  have hda : B < d := by
    by_contra! hn
    have := hps a (small a ha (by omega)) d (small d hd hn) b (small b hh (by omega))
      c (small c hc (by omega)) heq
    omega
  have hde := large d hd hda
  have hdc := hb d hde
  have hce := large c hc (by omega)
  have hgap := hs c hce d hde hcd
  have hbe := large b hh (by omega)
  have hap : a ∈ P := by
    by_contra hn
    have hae := (mem_union.mp ha).resolve_left hn
    have := hD a (hsub hae) d (hsub hde) b (hsub hbe) c (hsub hce) heq
    omega
  exact ⟨hsub,hb,hs,a,hP hap,b,hbe,c,hce,d,hde,by omega⟩

theorem clear (B b : ℕ) (A D : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ B) (hD : sid D)
    (h : ∀ F : Finset (Finset ℕ), (∀ E ∈ F, triple B A D E) → pack F → F.card ≤ b) :
    ∀ F : Finset (Finset ℕ), (∀ E ∈ F, edge A D E) → pack F → F.card ≤ b + (3*B+2) := by
  classical
  intro F he hp
  obtain ⟨U,hu,hb,hs⟩ := cover B D hD
  let G := F.filter (fun E => Disjoint E U)
  have hg : G.card ≤ b := by
    apply h G
    · intro E hE
      obtain ⟨h1,h2⟩ := mem_filter.mp hE
      have hd := he E h1
      exact classified hD hA hd (fun x hx => hb x (hd.1 hx) (Finset.disjoint_left.mp h2 hx))
        (fun x hx y hy => hs x (hd.1 hx) y (hd.1 hy) (Finset.disjoint_left.mp h2 hy))
    · exact fun X hx Y hy => hp X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1
  have hw : ∀ E ∈ F \ G, ∃ x, x ∈ E ∧ x ∈ U := by
    intro E hE
    obtain ⟨he1,he2⟩ := mem_sdiff.mp hE
    exact Finset.not_disjoint_iff.mp (fun hn => he2 (mem_filter.mpr ⟨he1,hn⟩))
  choose! f hf hfu using hw
  have hs' : (F \ G).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn f
    · intro E hE
      exact hfu E hE
    · intro X hx Y hy hxy
      by_contra hne
      exact Finset.disjoint_left.mp (hp X (mem_sdiff.mp hx).1 Y (mem_sdiff.mp hy).1 hne)
        (hf X hx) (hxy.symm ▸ hf Y hy)
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hs'
  change F.card - G.card ≤ U.card at hs'
  omega
end SidonBlue4
theorem closed : (let sid := (fun (S : Finset ℕ) => ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x+y=z+w → (x=z ∧ y=w) ∨ (x=w ∧ y=z))
let edge := (fun (A D E : Finset ℕ) => E ⊆ D ∧ E.Nonempty ∧ E.card ≤ 3 ∧
      ∃ P ⊆ A, sid P ∧ ¬ sid (P ∪ E))
let pack := (fun (F : Finset (Finset ℕ)) => ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y)
let triple := (fun (B : ℕ) (A D E : Finset ℕ) =>
    E ⊆ D ∧ (∀ x ∈ E, 2*B < x) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y → x+B < y) ∧
    ∃ a ∈ A, ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+y = z+a)
∀ (B b : ℕ) (A D : Finset ℕ), (∀ a ∈ A, a ≤ B) → sid D →
    (∀ F : Finset (Finset ℕ), (∀ E ∈ F, triple B A D E) → pack F → F.card ≤ b) →
    ∀ F : Finset (Finset ℕ), (∀ E ∈ F, edge A D E) → pack F → F.card ≤ b + (3*B+2)) := by exact SidonBlue4.clear
#print axioms closed
theorem assembly (blue329_clean : (let sid := (fun (S : Finset ℕ) => ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x+y=z+w → (x=z ∧ y=w) ∨ (x=w ∧ y=z))
let edge := (fun (A D E : Finset ℕ) => E ⊆ D ∧ E.Nonempty ∧ E.card ≤ 3 ∧
      ∃ P ⊆ A, sid P ∧ ¬ sid (P ∪ E))
let pack := (fun (F : Finset (Finset ℕ)) => ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y)
let triple := (fun (B : ℕ) (A D E : Finset ℕ) =>
    E ⊆ D ∧ (∀ x ∈ E, 2*B < x) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y → x+B < y) ∧
    ∃ a ∈ A, ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+y = z+a)
∀ (B b : ℕ) (A D : Finset ℕ), (∀ a ∈ A, a ≤ B) → sid D →
    (∀ F : Finset (Finset ℕ), (∀ E ∈ F, triple B A D E) → pack F → F.card ≤ b) →
    ∀ F : Finset (Finset ℕ), (∀ E ∈ F, edge A D E) → pack F → F.card ≤ b + (3*B+2))) (blue329_sparse_triples : (let sid := (fun (S : Finset ℕ) => ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x+y=z+w → (x=z ∧ y=w) ∨ (x=w ∧ y=z))
let pack := (fun (F : Finset (Finset ℕ)) => ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y)
let triple := (fun (B : ℕ) (A D E : Finset ℕ) =>
    E ⊆ D ∧ (∀ x ∈ E, 2*B < x) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y → x+B < y) ∧
    ∃ a ∈ A, ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+y = z+a)
(∀ c : ℝ, 0 < c → c < 1 → ∀ M : ℕ,
        ∃ S : Finset ℕ, ∃ n : ℕ, M ≤ n ∧
          (∀ i₁ ∈ (S : Set ℕ), ∀ j₁ ∈ (S : Set ℕ),
            ∀ i₂ ∈ (S : Set ℕ), ∀ j₂ ∈ (S : Set ℕ),
              i₁ + i₂ = j₁ + j₂ →
                (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ∧
          (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧
          c ^ 2 * (n : ℝ) ≤ (S.card : ℝ) ^ 2) →
  ∃ (D : ℕ → Finset ℕ) (N b : ℕ → ℕ), ∀ j : ℕ,
    j ≤ N j ∧ (∀ i ≤ j, ∀ x ∈ D i, 1 ≤ x ∧ x ≤ N j) ∧ sid (D j) ∧
    (((j+1 : ℕ):ℝ)/((j+2 : ℕ):ℝ))^2 * (N j:ℝ) ≤ (((D j).card-3*(b j + (3*(((Finset.range j).biUnion D).sup id)+2)) : ℕ):ℝ)^2 ∧
    ∀ F : Finset (Finset ℕ), (∀ E ∈ F, triple (((Finset.range j).biUnion D).sup id) ((Finset.range j).biUnion D) (D j) E) →
      pack F → F.card ≤ b j)) : (let sid := (fun (S : Finset ℕ) => ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x+y=z+w → (x=z ∧ y=w) ∨ (x=w ∧ y=z))
let edge := (fun (A D E : Finset ℕ) => E ⊆ D ∧ E.Nonempty ∧ E.card ≤ 3 ∧
      ∃ P ⊆ A, sid P ∧ ¬ sid (P ∪ E))
let pack := (fun (F : Finset (Finset ℕ)) => ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y)
(∀ c : ℝ, 0 < c → c < 1 → ∀ M : ℕ,
        ∃ S : Finset ℕ, ∃ n : ℕ, M ≤ n ∧
          (∀ i₁ ∈ (S : Set ℕ), ∀ j₁ ∈ (S : Set ℕ),
            ∀ i₂ ∈ (S : Set ℕ), ∀ j₂ ∈ (S : Set ℕ),
              i₁ + i₂ = j₁ + j₂ →
                (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ∧
          (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧
          c ^ 2 * (n : ℝ) ≤ (S.card : ℝ) ^ 2) →
  ∃ (D : ℕ → Finset ℕ) (N b : ℕ → ℕ), ∀ j : ℕ,
    j ≤ N j ∧ (∀ i ≤ j, ∀ x ∈ D i, 1 ≤ x ∧ x ≤ N j) ∧ sid (D j) ∧
    (((j+1 : ℕ):ℝ)/((j+2 : ℕ):ℝ))^2 * (N j:ℝ) ≤ (((D j).card-3*b j : ℕ):ℝ)^2 ∧
    ∀ F : Finset (Finset ℕ), (∀ E ∈ F, edge ((Finset.range j).biUnion D) (D j) E) →
      pack F → F.card ≤ b j) := by
  intro sid edge pack h
  obtain ⟨D,N,b,hs⟩ := blue329_sparse_triples h
  refine ⟨D,N,fun j => b j + (3*(((Finset.range j).biUnion D).sup id)+2), ?_⟩
  intro j
  obtain ⟨hn,hm,hd,hden,htr⟩ := hs j
  exact ⟨hn,hm,hd,hden,blue329_clean _ (b j) ((Finset.range j).biUnion D) (D j)
    (fun a ha => Finset.le_sup (f:=id) ha) hd htr⟩
#print axioms assembly
