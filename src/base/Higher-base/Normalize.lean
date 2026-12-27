import Capacity
import Normal
namespace Higher
open SnakeCut SnakeOneCrossing SnakePairPacking SnakeJointNormal SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p g 51 0 rfl
  refine ⟨w,d,g,nw,nd,?_,?_,sz,by rw [←show d.length = crossings p from sz]; exact len,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

def act (f : Word 6 → Word 6) (x : Nat) := pack (f (decode x))
def movePath (f : Word 6 → Word 6) (p : Path) : Path := fun i => ((p i).1,f (p i).2)
variable {f : Word 6 → Word 6} {p : Path}
theorem moved (iso : Isometry f) (ord : Good p) : Good (movePath f p) := by
  constructor
  · intro i j ij
    have a := congrArg Prod.fst ij
    have b := congrArg Prod.snd ij
    exact ord.1 (Prod.ext a (iso.1 b))
  intro i j
  rw [←ord.2]
  simp only [productAdj,movePath,iso.2,iso.1.eq_iff]
theorem movedDouble {x} (h : Double p x) : Double (movePath f p) (act f x) := by
  obtain ⟨i,j,a,b,c,s⟩ := h
  have e (t : Fin 52) : col (movePath f p) t = act f (col p t) := by
    change pack (f (p t).2) = pack (f (decode (pack (p t).2)))
    rw [decode_packed]
  exact ⟨i,j,a,by rw [e,b],by rw [e,c],s⟩

theorem invariant (iso : Isometry f) (u v : Word 6) :
    (odd6 (pack (f u)) ^^ odd6 (pack u)) = (odd6 (pack (f v)) ^^ odd6 (pack v)) := by
  let z (n : Nat) : Word 6 := fun j => if j.val < n then v j else u j
  let c (x : Word 6) := odd6 (pack (f x)) ^^ odd6 (pack x)
  have aux (n : Nat) (hn : n ≤ 6) : c u = c (z n) := by
    induction n with
    | zero => rw [show z 0 = u by funext j; simp [z]]
    | succ n ih =>
      rw [ih (by omega)]
      let i : Fin 6 := ⟨n,by omega⟩
      have same (j : Fin 6) (ne : j ≠ i) : z n j = z (n+1) j := by
        have a : j.val ≠ n := fun eq => ne (Fin.ext eq)
        simp only [z]; split <;> split <;> first | rfl | omega
      by_cases e : z n i = z (n+1) i
      · have eq : z n = z (n+1) := by funext j; by_cases h : j=i; exact h ▸ e; exact same j h
        rw [eq]
      have a : wordAdj (z n) (z (n+1)) := ⟨i,e,same⟩
      have b := flip _ _ (pack_lt _) ((adj_pack _ _).mpr a)
      have d := flip _ _ (pack_lt _) ((adj_pack _ _).mpr ((iso.2 _ _).mpr a))
      exact (show ∀ x y s t : Bool, (x != y) → (s != t) → (s ^^ x) = (t ^^ y) by decide) _ _ _ _ b d
  simpa [c,show z 6 = v by funext j; exact if_pos j.isLt] using aux 6 (by decide)

def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
theorem transfer {k : Nat} {s t : List Nat} (iso : Isometry f) (sub : t ⊆ s.map (act f))
    (ban : Banned k t) : Banned k s := by
  intro p g e h
  apply ban _ (moved iso g) e
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (sub hx)
  exact movedDouble (h y hy)

theorem majority (d : List Nat) (n : Nat) (en : n*2 ≤ d.length+1) :
    ∃ b : Bool, ∃ s : List Nat, s ⊆ d ∧ s.length = n ∧ (d.Nodup → s.Nodup) ∧
      ∀ x ∈ s, odd6 x = b := by
  have sum (l : List Nat) : (l.filter (shade true)).length + (l.filter (shade false)).length = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases a : odd6 x <;> simp [shade,a] at ih ⊢ <;> omega
  obtain ⟨b,hb⟩ : ∃ b, n ≤ (d.filter (shade b)).length := by
    have := sum d
    by_cases h : n ≤ (d.filter (shade true)).length
    · exact ⟨true,h⟩
    exact ⟨false,by omega⟩
  refine ⟨b,(d.filter (shade b)).take n,?_,by simp [Nat.min_eq_left hb],?_,?_⟩
  · exact fun _ hx => (List.mem_filter.mp (List.take_subset _ _ hx)).1
  · intro nd
    exact (nd.sublist List.filter_sublist).sublist (List.take_sublist _ _)
  intro x hx
  exact beq_iff_eq.mp (List.mem_filter.mp (List.take_subset _ _ hx)).2
#print axioms invariant
#print axioms transfer
theorem normalize (s : List Nat) (size : s.length = 3 ∨ s.length = 4) (h : ∀ x ∈ s, Double p x) :
    ∃ f, Isometry f ∧ s.map (act f) ∈ ((Census.rows 6 0).map Census.readRow).filterMap
      (fun r => if s.length = 3 ∧ r[3]? ≠ some 0 then none else some (r.take s.length)) := by
  match s with
  | [a,b,c] =>
    obtain ⟨f,i,m⟩ := Census.normal (decode a) (decode b) (decode c) (decode a)
    have z : pack (f (decode a)) = 0 := by
      obtain ⟨l,_,e⟩ := List.mem_map.mp m
      exact (List.cons.inj e).1.symm
    exact ⟨f,i,List.mem_filterMap.mpr ⟨_,m,by simp [act,z]⟩⟩
  | [a,b,c,d] =>
    obtain ⟨f,i,m⟩ := Census.normal (decode a) (decode b) (decode c) (decode d)
    exact ⟨f,i,List.mem_filterMap.mpr ⟨_,m,by rfl⟩⟩
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp at size

theorem routed (s : List Nat) (nd : s.Nodup) (h : ∀ x ∈ s, Double p x)
    (iso : Isometry f) (b : Bool) (mono : ∀ x ∈ s, odd6 x = b) :
    (s.map (act f)).Nodup ∧ ∃ c : Bool, ∀ x ∈ s.map (act f), odd6 x = c := by
  have pk (x) (hx : x ∈ s) : pack (decode x) = x := by
    obtain ⟨i,_,_,rfl,_⟩ := h x hx
    change pack (decode (pack (p i).2)) = _
    rw [decode_packed]; rfl
  constructor
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp nd).imp_of_mem
    intro x y hx hy ne eq
    exact ne ((pk x hx).symm.trans ((congrArg pack (iso.1 (pack_injective eq))).trans (pk y hy)))
  · let z : Word 6 := fun _ => false
    refine ⟨(odd6 (pack (f z)) ^^ odd6 (pack z)) ^^ b,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [←invariant iso (decode y) z,pk y hy,mono y hy]
    simp [act]
