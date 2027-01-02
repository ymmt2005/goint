/-!
# Values of GointML

The files in this folder are the definition of what a model means. docs/gointml.md has the grammar, the rules and the way from Go to the trees of Syntax.lean, and explains the rest. Nothing is shared, and `==` of Go is the equality of Lean.
-/

namespace Goint.Model

inductive Value where
  | bool (b : Bool)
  /-- An `int` of Go has 64 bits, see `int64`. -/
  | int (n : Int)
  | string (s : String)
  /-- The fields are in the order of the declaration. -/
  | struct (fields : List (String × Value))
  | list (elems : List Value)
  /-- Each element is there once, in the order of `code`. -/
  | set (elems : List Value)
  /-- Each key is there once, in the order of `code`. -/
  | map (entries : List (Value × Value))
  /-- An interface that nothing has set. -/
  | nil
  /-- An interface with a value of one of its cases, which are types with these names. -/
  | case (type : String) (v : Value)
deriving Repr, Inhabited

/-- The types that a model can use. A named type is the same as the type that it stands for. -/
inductive Ty where
  | bool | int | string
  | struct (fields : List (String × Ty))
  | list (elem : Ty)
  | set (elem : Ty)
  | map (key elem : Ty)
  /-- An interface, with the name and the type of each case. -/
  | interface (cases : List (String × Ty))

/-- The value of a variable that nothing has set. -/
def Ty.zero : Ty → Value
  | bool => .bool false
  | int => .int 0
  | string => .string ""
  | struct fs => .struct (fields fs)
  | list _ => .list []
  | set _ => .set []
  | map _ _ => .map []
  | interface _ => .nil
where fields : List (String × Ty) → List (String × Value)
  | [] => []
  | (f, t) :: rest => (f, t.zero) :: fields rest

namespace Value

/-- An integer that fits in an `int`. For others there is no value: goint gives no answer where Go goes on with a wrong number. -/
def int64 (n : Int) : Option Value := if -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 then some (int n) else none

/-!
## The order of values

It makes two sets with the same elements the same value, and two maps with the same entries. A loop over a set follows it, so a model can see it: false is before true, numbers go up, strings are as for `<` of Go, structs go by their first field that differs, and lists by their first element that does. A list is after its own beginning. Sets and maps are as the lists of their elements and entries. In an interface, nil is the first, and then its cases go by the name of their type.
-/

/-- Go compares the bytes of two strings. In UTF-8, this is the same as comparing the characters. -/
def text (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int) + 1) ++ [0]

/-- Numbers for a value. No two values have the same. The order of values is that of these lists. -/
def code : Value → List Int
  | bool b => [0, b.toNat]
  | int n => [1, n]
  | string s => 2 :: text s
  | struct fs => 3 :: fields fs
  | set vs => 4 :: elems vs
  | map es => 5 :: entries es
  | list vs => 6 :: elems vs
  | nil => [7]
  | case t v => 8 :: (text t ++ v.code)
where
  fields : List (String × Value) → List Int
    | [] => [0]
    | (f, v) :: rest => 1 :: (text f ++ (v.code ++ fields rest))
  elems : List Value → List Int
    | [] => [0]
    | v :: rest => 1 :: (v.code ++ elems rest)
  entries : List (Value × Value) → List Int
    | [] => [0]
    | (k, v) :: rest => 1 :: (k.code ++ (v.code ++ entries rest))

private theorem chars_inj : ∀ (a b : List Char) {r s : List Int},
    a.map (fun c => (c.toNat : Int) + 1) ++ 0 :: r = b.map (fun c => (c.toNat : Int) + 1) ++ 0 :: s → a = b ∧ r = s
  | [], [], _, _, h => by simpa using h
  | [], c :: _, _, _, h => by simp at h; omega
  | c :: _, [], _, _, h => by simp at h; omega
  | c :: a, d :: b, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hr, hs⟩ := chars_inj a b h.2
    exact ⟨by rw [hr, Char.toNat_inj.mp (show c.toNat = d.toNat by omega)], hs⟩

private theorem text_inj {a b : String} {r s : List Int} (h : text a ++ r = text b ++ s) : a = b ∧ r = s := by
  simp only [text, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := chars_inj _ _ h
  exact ⟨String.toList_inj.mp h1, h2⟩

mutual
theorem code_inj : ∀ (a b : Value) {r s : List Int}, a.code ++ r = b.code ++ s → a = b ∧ r = s
  | bool a, b, _, _, h => by
    cases b with
    | bool b => cases a <;> cases b <;> simp_all [code]
    | _ => simp [code] at h
  | int a, b, _, _, h => by
    cases b with
    | int b => simpa [code] using h
    | _ => simp [code] at h
  | string a, b, _, _, h => by
    cases b with
    | string b => simp only [code, List.cons_append, List.cons.injEq, true_and] at h; simpa using text_inj h
    | _ => simp [code] at h
  | struct a, b, _, _, h => by
    cases b with
    | struct b => simp only [code, List.cons_append, List.cons.injEq, true_and] at h; simpa using fields_inj a b h
    | _ => simp [code] at h
  | set a, b, _, _, h => by
    cases b with
    | set b => simp only [code, List.cons_append, List.cons.injEq, true_and] at h; simpa using elems_inj a b h
    | _ => simp [code] at h
  | map a, b, _, _, h => by
    cases b with
    | map b => simp only [code, List.cons_append, List.cons.injEq, true_and] at h; simpa using entries_inj a b h
    | _ => simp [code] at h
  | list a, b, _, _, h => by
    cases b with
    | list b => simp only [code, List.cons_append, List.cons.injEq, true_and] at h; simpa using elems_inj a b h
    | _ => simp [code] at h
  | nil, b, _, _, h => by
    cases b with
    | nil => simpa [code] using h
    | _ => simp [code] at h
  | case t a, b, _, _, h => by
    cases b with
    | case u b =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨ht, h⟩ := text_inj h
      obtain ⟨hv, h⟩ := code_inj a b h
      exact ⟨by rw [ht, hv], h⟩
    | _ => simp [code] at h
theorem fields_inj : ∀ (a b : List (String × Value)) {r s : List Int}, code.fields a ++ r = code.fields b ++ s → a = b ∧ r = s
  | [], b, _, _, h => by cases b <;> simp_all [code.fields]
  | (f, v) :: a, b, _, _, h => by
    match b with
    | [] => simp [code.fields] at h
    | (g, w) :: b =>
      simp only [code.fields, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hf, h⟩ := text_inj h
      obtain ⟨hv, h⟩ := code_inj v w h
      obtain ⟨hr, h⟩ := fields_inj a b h
      exact ⟨by rw [hf, hv, hr], h⟩
theorem elems_inj : ∀ (a b : List Value) {r s : List Int}, code.elems a ++ r = code.elems b ++ s → a = b ∧ r = s
  | [], b, _, _, h => by cases b <;> simp_all [code.elems]
  | v :: a, b, _, _, h => by
    match b with
    | [] => simp [code.elems] at h
    | w :: b =>
      simp only [code.elems, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hv, h⟩ := code_inj v w h
      obtain ⟨hr, h⟩ := elems_inj a b h
      exact ⟨by rw [hv, hr], h⟩
theorem entries_inj : ∀ (a b : List (Value × Value)) {r s : List Int}, code.entries a ++ r = code.entries b ++ s → a = b ∧ r = s
  | [], b, _, _, h => by cases b <;> simp_all [code.entries]
  | (k, v) :: a, b, _, _, h => by
    match b with
    | [] => simp [code.entries] at h
    | (l, w) :: b =>
      simp only [code.entries, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hk, h⟩ := code_inj k l h
      obtain ⟨hv, h⟩ := code_inj v w h
      obtain ⟨hr, h⟩ := entries_inj a b h
      exact ⟨by rw [hk, hv, hr], h⟩
end

theorem eq_of_code {a b : Value} (h : a.code = b.code) : a = b := (code_inj a b (r := []) (s := []) (by simpa using h)).1

instance : DecidableEq Value := fun a b => decidable_of_iff (a.code = b.code) ⟨eq_of_code, fun h => h ▸ rfl⟩

/-! ## Sets -/

def insert (v : Value) : List Value → List Value
  | [] => [v]
  | w :: rest => if v = w then w :: rest else if v.code < w.code then v :: w :: rest else w :: insert v rest

def ofList (vs : List Value) : List Value := vs.foldr insert []

theorem mem_insert {v x : Value} {s : List Value} : x ∈ insert v s ↔ x = v ∨ x ∈ s := by
  induction s with
  | nil => simp [insert]
  | cons w s ih => unfold insert; grind

theorem mem_ofList {x : Value} {vs : List Value} : x ∈ ofList vs ↔ x ∈ vs := by
  induction vs with
  | nil => simp [ofList]
  | cons v vs ih => rw [ofList, List.foldr_cons, mem_insert, List.mem_cons]; exact or_congr_right ih

def Sorted (s : List Value) : Prop := s.Pairwise fun a b => a.code < b.code

theorem sorted_insert {v : Value} {s : List Value} (h : Sorted s) : Sorted (insert v s) := by
  induction s with
  | nil => simp [insert, Sorted]
  | cons w s ih =>
    unfold Sorted at *
    rw [List.pairwise_cons] at h
    unfold insert; split
    · exact List.pairwise_cons.mpr h
    · next hne =>
      split
      · next hlt =>
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt
        · exact List.lt_trans hlt (h.1 x hx)
      · next hge =>
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h.2⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact (List.le_iff_lt_or_eq.mp (List.not_lt.mp hge)).resolve_right fun e => hne (eq_of_code e.symm)
        · exact h.1 x hx

theorem sorted_ofList (vs : List Value) : Sorted (ofList vs) := by
  induction vs with
  | nil => simp [ofList, Sorted]
  | cons v vs ih => exact sorted_insert ih

/-- Two sets with the same elements are the same value. -/
theorem set_ext {s t : List Value} (hs : Sorted s) (ht : Sorted t) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons b t => simpa using h b
  | cons a s ih =>
    cases t with
    | nil => simpa using h a
    | cons b t =>
      unfold Sorted at *
      rw [List.pairwise_cons] at hs ht
      have irr := fun (l : List Int) => List.lt_irrefl l
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (by simp)) with e | ha
        · exact e
        rcases List.mem_cons.mp ((h b).mpr (by simp)) with e | hb
        · exact e.symm
        exact absurd (List.lt_trans (ht.1 a ha) (hs.1 b hb)) (irr _)
      subst hab
      congr 1
      refine ih hs.2 ht.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · exact (List.mem_cons.mp ((h x).mp (by simp [hx]))).resolve_left fun e => irr _ (e ▸ hs.1 x hx)
      · exact (List.mem_cons.mp ((h x).mpr (by simp [hx]))).resolve_left fun e => irr _ (e ▸ ht.1 x hx)

/-! ## Maps, structs and variables -/

/-- Sets the value of a key of a map, which may be new. -/
def put (k v : Value) : List (Value × Value) → List (Value × Value)
  | [] => [(k, v)]
  | (l, w) :: rest => if k = l then (k, v) :: rest else if k.code < l.code then (k, v) :: (l, w) :: rest else (l, w) :: put k v rest

theorem lookup_put (k l v : Value) (es : List (Value × Value)) : (put k v es).lookup l = if l = k then some v else es.lookup l := by
  induction es with
  | nil => simp only [put, List.lookup]; grind
  | cons e es ih => obtain ⟨m, w⟩ := e; unfold put; grind [List.lookup]

theorem mem_put {k v : Value} {es : List (Value × Value)} {e : Value × Value} (h : e ∈ put k v es) : e = (k, v) ∨ e ∈ es := by
  induction es with
  | nil => simpa [put] using h
  | cons e es ih => obtain ⟨m, w⟩ := e; unfold put at h; grind

theorem keys_put (k v : Value) (es : List (Value × Value)) : (put k v es).map (·.1) = insert k (es.map (·.1)) := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨m, w⟩ := e; simp only [put, insert, List.map_cons]; grind

/-- Sets a field of a struct or a variable by its name. -/
def update (x : String) (v : β) : List (String × β) → List (String × β)
  | [] => [(x, v)]
  | (y, w) :: rest => if x = y then (x, v) :: rest else (y, w) :: update x v rest

theorem lookup_update (x y : String) (v : β) (l : List (String × β)) : (update x v l).lookup y = if y = x then some v else l.lookup y := by
  induction l with
  | nil => simp only [update, List.lookup]; grind
  | cons e l ih => obtain ⟨z, w⟩ := e; unfold update; grind [List.lookup]

/-! ## The normal form

`==` compares values as they are here. So each set and each map in a value must have the order of `code`, and must have nothing twice. Semantics.lean proves that no operator makes another one.
-/

def Normal : Value → Prop
  | bool _ | int _ | string _ | nil => True
  | case _ v => v.Normal
  | struct fs => fields fs
  | list vs => elems vs
  | set vs => Sorted vs ∧ elems vs
  | map es => Sorted (es.map (·.1)) ∧ entries es
where
  fields : List (String × Value) → Prop
    | [] => True
    | (_, v) :: rest => v.Normal ∧ fields rest
  elems : List Value → Prop
    | [] => True
    | v :: rest => v.Normal ∧ elems rest
  entries : List (Value × Value) → Prop
    | [] => True
    | (k, v) :: rest => (k.Normal ∧ v.Normal) ∧ entries rest

theorem normal_elems {vs : List Value} : Normal.elems vs ↔ ∀ v ∈ vs, v.Normal := by
  induction vs with
  | nil => simp [Normal.elems]
  | cons v vs ih => simp [Normal.elems, ih]

theorem normal_entries {es : List (Value × Value)} : Normal.entries es ↔ ∀ e ∈ es, e.1.Normal ∧ e.2.Normal := by
  induction es with
  | nil => simp [Normal.entries]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Normal.entries, ih]

theorem mem_of_lookup {k v : Value} {es : List (Value × Value)} (h : es.lookup k = some v) : (k, v) ∈ es := by
  induction es with
  | nil => simp at h
  | cons e es ih => obtain ⟨l, w⟩ := e; grind [List.lookup]

theorem lookup_of_mem {k v : Value} {es : List (Value × Value)} (hs : Sorted (es.map (·.1))) (h : (k, v) ∈ es) : es.lookup k = some v := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨l, w⟩ := e
    unfold Sorted at *
    rw [List.map_cons, List.pairwise_cons] at hs
    rcases List.mem_cons.mp h with e | h
    · cases e; simp [List.lookup]
    · have : k ≠ l := fun e => List.lt_irrefl _ (e ▸ hs.1 k (List.mem_map.mpr ⟨_, h, rfl⟩))
      have hb : (k == l) = false := by simpa using this
      simp only [List.lookup, hb]; exact ih hs.2 h

/-- Two maps that have the same value for each key are the same value. -/
theorem map_ext {es fs : List (Value × Value)} (he : Sorted (es.map (·.1))) (hf : Sorted (fs.map (·.1))) (h : ∀ k, es.lookup k = fs.lookup k) : es = fs := by
  have mem : ∀ e, e ∈ es ↔ e ∈ fs := fun ⟨k, v⟩ =>
    ⟨fun m => mem_of_lookup (h k ▸ lookup_of_mem he m), fun m => mem_of_lookup ((h k).symm ▸ lookup_of_mem hf m)⟩
  have keys : es.map (·.1) = fs.map (·.1) := set_ext he hf fun k => by simp [mem]
  have pairs : ∀ gs : List (Value × Value), Sorted (gs.map (·.1)) → gs = (gs.map (·.1)).map fun k => (k, (gs.lookup k).getD (.list [])) := by
    intro gs hg
    rw [List.map_map]
    refine (List.map_id gs).symm.trans (List.map_congr_left fun e he => ?_)
    obtain ⟨k, v⟩ := e
    simp [lookup_of_mem hg he]
  rw [pairs es he, pairs fs hf, keys]
  simp [h]

end Value
end Goint.Model
