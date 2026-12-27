import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s41611 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1056895) (lf 747687701452734500) (lf 1106053)) (node (lf 1400995) (lf 1080958479508570156) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 9150512902146787754038) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 9002704737087451774984) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 13624369291) (lf 3326247) (lf 1044926380263669798) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 1144050655733727352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1319041) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 6272532573176966791180) (lf 2105565) (lf 2105565))) (node (node (lf 82208726765350394861289480) (lf 3359067) (lf 9076689904751377694788) (lf 82208726765350394861289480)) (node (lf 1450033) (lf 9371765730346996776988) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 1157560353694859278) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925323) (lf 1098955282677858316) (lf 1925323) (lf 1925323))) (node (node (lf 3959676955) (lf 783715955024183312) (lf 3959676955) (lf 3959676955)) (node (lf 3825639449) (lf 8043564137036567134252) (lf 3825639449) (lf 3825639449)) (node (lf 16242131156) (lf 1157559257807093828) (lf 16242131156) (lf 16242131156)) (node (lf 9298276040563618513108) (lf 1107963581578444814) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 1098968476816916516) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 981883685752750132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564833) (lf 8855419042361449857082) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3277107) (lf 882798992701292586) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 7527055287578597376016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1098966828892192776) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 693631315676971020) (lf 1892515) (lf 1892515))) (node (node (lf 10537345157) (lf 3178857) (lf 111063962566726) (lf 10537345157)) (node (lf 11879686289) (lf 7379481342685233922078) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 10335821850) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734799) (lf 6125057700878335901710) (lf 17114734799) (lf 17114734799))) (node (node (lf 981886983952629915) (lf 918823944382414872) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064422427) (lf 8855274919476792344620) (lf 33539064422427) (lf 33539064422427)) (node (lf 2007253) (lf 141302814310504) (lf 2007253) (lf 2007253)) (node (lf 13798732086116386258998) (lf 7305658335394219212826) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1188989885655154697) (lf 3408145) (lf 1044925280752042020) (lf 1188989885655154697)) (node (lf 127005875364007) (lf 1080966176089964602) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459212463857270853) (lf 9372026963314640552008) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 909801896485994504) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3506497) (lf 127554758180906) (lf 43433863553039)) (node (lf 103915460059301) (lf 7379400274593406222360) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 882794047046451212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023655) (lf 765688905822715916) (lf 2023655) (lf 2023655))) (node (node (lf 12282224793) (lf 3195253) (lf 13556875338) (lf 12282224793)) (node (lf 33538661834789) (lf 7527046293573482151976) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 1157518573862993958) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188794928) (lf 7231889366900686536718) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12684861581) (lf 783715955963707422) (lf 12684861581) (lf 12684861581)) (node (lf 4094124061) (lf 9298276000423524368428) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 6124949611188743929864) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445145505848) (lf 1044919782925025306) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 110512261177481) (lf 3522845) (lf 91266713272358) (lf 110512261177481)) (node (lf 89464347826477860678565896) (lf 1135019267223158860) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1026937276964839556) (lf 9372062998708729348180) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111))) (node (node (lf 113811198697607) (lf 3457353) (lf 1098987168514752562) (lf 113811198697607)) (node (lf 11142112670088899641358) (lf 9372026936926361485336) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1053962173398221003) (lf 1157515273717448718) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835899561) (lf 8560172032700990390284) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10330573028833030774792) (lf 3375485) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 65424633258023) (lf 7896107275837910876200) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 11408850977) (lf 14027448521) (lf 14027448521)) (node (lf 68727329415253) (lf 9002893891570336563214) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 122606218076303) (lf 954855490918711336) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 7305550239107557474312) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498824900668) (lf 108861986488346) (lf 14020102025498824900668) (lf 14020102025498824900668))))) (node (node (node (node (lf 1335431) (lf 2105599) (lf 7231889378995314442276) (lf 1335431)) (node (lf 1315079681447624741) (lf 837765199141748782) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819226783) (lf 9150666024534118629430) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 6272631650169745866760) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 24740957921293) (lf 3506473) (lf 11140956198) (lf 24740957921293)) (node (lf 8560118009301034107016) (lf 9371648630159615164432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 1157503178686709768) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 7453124193896525578252) (lf 1777825) (lf 1777825))) (node (node (lf 79724190736521) (lf 3408225) (lf 9002920942854914785348) (lf 79724190736521)) (node (lf 7583703087) (lf 9371846795140289593372) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 1157516374034399258) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 134149814779916) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87421711769739) (lf 900809545336029200) (lf 87421711769739) (lf 87421711769739)) (node (lf 8120639513) (lf 7527082324569524437036) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045637) (lf 1157552660871446598) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298262528114529304756) (lf 6125057707475405668378) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 8560172045895129923620) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 837769597188259894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548449) (lf 9372026955618059157562) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 9002758780282980319240) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479126669) (lf 3391797) (lf 7453376411968333201450) (lf 112710479126669)) (node (lf 26941055131685) (lf 7379535378184181071888) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906183) (lf 725157614727577612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1089999768121016482) (lf 7231862344203410636812) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14295441541) (lf 3178861) (lf 1098987168515063878) (lf 14295441541)) (node (lf 16174686353) (lf 9371765731446508404766) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 90163309215777) (lf 14027448523) (lf 14027448523)) (node (lf 15503843503) (lf 7305649321597894688782) (lf 15503843503) (lf 15503843503))) (node (node (lf 33537051025421) (lf 756694358065217564) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 9371846803936382615596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16443416773) (lf 17248878696) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421687) (lf 9002758790178584969242) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 92918464454791) (lf 3522833) (lf 11006738468) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 918844286085726280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 9371900864724097204300) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1107960283043086344) (lf 6376054863) (lf 6376054863))) (node (node (lf 1216014783430656015) (lf 3195205) (lf 134151828045866) (lf 1216014783430656015)) (node (lf 103915460010125) (lf 6862963498122637312024) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1044923633632083980) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927))) (node (node (lf 14429905049) (lf 3211639) (lf 1108013059601694824) (lf 14429905049)) (node (lf 11363464596172608782372) (lf 9150368779262130241576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1712209) (lf 1157533967026012198) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 9002776797980024717326) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302559) (lf 918823944785068062) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 8043618181331607306286) (lf 8389107765) (lf 8389107765)) (node (lf 2023639) (lf 7305541231908302716936) (lf 2023639) (lf 2023639)) (node (lf 136905775456473) (lf 10335174682) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7379454313395251101828) (lf 3473695) (lf 7453367402570055188518) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 1144027565989544014) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 9372081014206750490710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 9076707886164538376200) (lf 778329) (lf 778329))) (node (node (lf 7600842263877932630150) (lf 3244363) (lf 111057922768946) (lf 7600842263877932630150)) (node (lf 11879702695) (lf 7379409283991684235292) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173398212746) (lf 88520215904270) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789159081) (lf 7453376395475658784780) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1777817) (lf 3506557) (lf 1777817) (lf 1777817)) (node (lf 16577405111) (lf 9150503887250951602216) (lf 16577405111) (lf 16577405111)) (node (lf 16174948557) (lf 141300800766002) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 8560181040999756775438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140627843104910) (lf 1116985077504344104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 9002650693891923230728) (lf 14564384981) (lf 14564384981)) (node (lf 140754468896988) (lf 111061009776666) (lf 140754468896988) (lf 140754468896988))))) (node (node (node (node (lf 1122437) (lf 3187075) (lf 765702103854563364) (lf 1122437)) (node (lf 1315079681447624741) (lf 981880387217866798) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516153) (lf 7527172404258653405242) (lf 516153) (lf 516153)) (node (lf 999920078253801626) (lf 7453223270889304653832) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1206988891270283277) (lf 3244331) (lf 891806189405749290) (lf 1206988891270283277)) (node (lf 1342104577880981547) (lf 8855193839290336739344) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166948361) (lf 882794046778015752) (lf 48933166948361) (lf 48933166948361)) (node (lf 942187) (lf 6051225687487578062860) (lf 942187) (lf 942187))) (node (node (lf 97316510998665) (lf 3514795) (lf 127556503011396) (lf 97316510998665)) (node (lf 3288670225) (lf 9371927859933582409756) (lf 3288670225) (lf 3288670225)) (node (lf 936861435992506508) (lf 1044923634571608090) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 693632411296284686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 120407060603019) (lf 981874338628845584) (lf 120407060603019) (lf 120407060603019)) (node (lf 16711622839) (lf 7527091331768779194412) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 17248600134) (lf 14564368581) (lf 14564368581)) (node (lf 66528440377431) (lf 7453223280784909303834) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 1368199) (lf 3244301) (lf 8560181053094384680996) (lf 1368199)) (node (lf 1324087980348211239) (lf 1116992774085738550) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105529) (lf 9150503904843137646664) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 7305676339897124077576) (lf 14832804045) (lf 14832804045))) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 108863060230186) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 7600959357463881646096) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 1157515273583230988) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 738667311950757900) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295670941) (lf 3285391) (lf 134153707094086) (lf 14295670941)) (node (lf 3959857203) (lf 9150485867354883948574) (lf 3959857203) (lf 3959857203)) (node (lf 14027448463) (lf 1157533966891794468) (lf 14027448463) (lf 14027448463)) (node (lf 1080992568866095278) (lf 90169483231246) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10478164998020239958042) (lf 918823944650850332) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 104466222637226) (lf 9298077842039919706156) (lf 104466222637226) (lf 104466222637226)) (node (lf 12618104422856315822150) (lf 1157560360539963508) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957968232630) (lf 7305676349792728727578) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 110512261111943) (lf 3473689) (lf 765703199473877030) (lf 110512261111943)) (node (lf 22542605918217) (lf 981894680869027912) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 9150666036628746534988) (lf 125907571875973) (lf 125907571875973)) (node (lf 6375989279) (lf 882780301003620360) (lf 6375989279) (lf 6375989279))) (node (node (lf 113809185431691) (lf 3342661) (lf 1044942872669356082) (lf 113809185431691)) (node (lf 846773498580123788) (lf 7379517368183718068248) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1486237360290627659) (lf 1107974028415385612) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 882782497342373900) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100066162573446) (lf 3375481) (lf 16375513196) (lf 100066162573446)) (node (lf 12416622757) (lf 9150404808059149271080) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 1098969579348983846) (lf 5436465169) (lf 5436465169)) (node (lf 7986913395) (lf 891790796242960398) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960966121102983182) (lf 774711505823563816) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 16577650887) (lf 9076428662987640897544) (lf 16577650887) (lf 16577650887)) (node (lf 136905641107641) (lf 9002893898167406329882) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9597722763) (lf 3195173) (lf 7453376409769309945894) (lf 9597722763)) (node (lf 128105521160359) (lf 1135024764781297750) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211393167559) (lf 9372063014101892137072) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 9076842994153359736840) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3359055) (lf 127550597431346) (lf 1187857)) (node (lf 105015105904783) (lf 9371702679952213475356) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458688581) (lf 1044923633766301710) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855486620552901755048) (lf 108861046964236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14563877001) (lf 3473791) (lf 14563877001) (lf 14563877001)) (node (lf 16577388711) (lf 9150548923247225389096) (lf 16577388711) (lf 16577388711)) (node (lf 16174948497) (lf 141303753916466) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781667380) (lf 108861181181966) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 270361) (lf 819749701120606252) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 8043618185729653817398) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 6125012661583527231496) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 127553684439066) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 11074117765) (lf 3350935) (lf 882795691481907236) (lf 11074117765)) (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788214909369626001440) (lf 9298059835337991585850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 90169080578056) (lf 8389369947) (lf 8389369947))) (node (node (lf 95117487743115) (lf 3457327) (lf 1098971775351799850) (lf 95117487743115)) (node (lf 102816082665643) (lf 8855211853688846254096) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877768) (lf 909815644542287880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 7231817308207136849932) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3228003) (lf 134153572876356) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 7379454321087469649950) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 1157559254988521498) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 693632415188598798) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 120409073901723) (lf 810737553325326360) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 7527109346167288709164) (lf 12416524441) (lf 12416524441)) (node (lf 16443482325) (lf 1107996566926999585) (lf 16443482325) (lf 16443482325)) (node (lf 69826975031351) (lf 9076536759274302636058) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 22541666230281) (lf 3244303) (lf 909817291930681380) (lf 22541666230281)) (node (lf 100617059377319) (lf 927843788759089210) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 8855401035659521736776) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 9002776794681489833992) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582788) (lf 3375425) (lf 9076707904856236048426) (lf 7527046286980976582788)) (node (lf 90673421238059478307651596) (lf 9371864802941729341456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 76969169657868) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 7453232280287582666764) (lf 1908967) (lf 1908967))) (node (node (lf 116560313417880) (lf 3482023) (lf 9076843030437243453514) (lf 116560313417880)) (node (lf 7717969971) (lf 9372026940224896368670) (lf 7717969971) (lf 7717969971)) (node (lf 14966972619) (lf 1157560355171254308) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 8560036925811680657422) (lf 1974385) (lf 1974385))) (node (node (lf 12684861595) (lf 981874339434151964) (lf 12684861595) (lf 12684861595)) (node (lf 104466155389082) (lf 9150539918246993887276) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804250415303) (lf 17248993398) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 9002776804577094483994) (lf 2039929) (lf 2039929)))) (node (node (node (lf 92919001325701) (lf 3391773) (lf 93469628776486) (lf 92919001325701)) (node (lf 57727112241161) (lf 1144024267454660680) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 9372081008709192351820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355))) (node (node (lf 113810124972175) (lf 3260743) (lf 13153894450) (lf 113810124972175)) (node (lf 26941189349391) (lf 7600959361861928157208) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410416455883) (lf 17248124940) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 76973062111244) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 117659959279750) (lf 3473785) (lf 117659959279750) (lf 117659959279750)) (node (lf 1098981675520925860) (lf 8855274917277769089064) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965257) (lf 891806195512819754) (lf 7583965257) (lf 7583965257)) (node (lf 2007283) (lf 1098956382189010958) (lf 2007283) (lf 2007283))) (node (node (lf 10671579279) (lf 837761900606865448) (lf 10671579279) (lf 10671579279)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 6124958618387998687240) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 8560181047596826542106) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 10403045515) (lf 3326245) (lf 909818391442309158) (lf 10403045515)) (node (lf 101716168319113) (lf 1117024659922944112) (lf 101716168319113) (lf 101716168319113)) (node (lf 963883583378350214) (lf 141302814277665) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105567) (lf 134149546344456) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854089) (lf 3473749) (lf 884786) (lf 26939175854089)) (node (lf 12819226791) (lf 9371720694350722990108) (lf 12819226791) (lf 12819226791)) (node (lf 59929625468997) (lf 78073983500302) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 9076707888363561631756) (lf 1925227) (lf 1925227))) (node (node (lf 50029859676187) (lf 734172510832263184) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825655849) (lf 9372062974519473537064) (lf 3825655849) (lf 3825655849)) (node (lf 16309248213) (lf 1157533969039278148) (lf 16309248213) (lf 16309248213)) (node (lf 136905641205973) (lf 111060204470286) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319065) (lf 927836092177694764) (lf 1319065) (lf 1319065)) (node (lf 8523341855) (lf 9150485880549023481910) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 7305604282303086018568) (lf 14564270233) (lf 14564270233)) (node (lf 17114783967) (lf 9076897047244492931098) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 1138821) (lf 1056893) (lf 7231871364596804927524) (lf 1138821)) (node (lf 1351717) (lf 1116987276527599660) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371873831031705026614) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154291458074) (lf 9076491713382424199176) (lf 1558297154291458074) (lf 1558297154291458074))) (node (node (lf 13624500363) (lf 3375401) (lf 9076843010646034153510) (lf 13624500363)) (node (lf 8560081976655523119240) (lf 1144052854756982908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 725156514947497992) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 639588116256112652) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072140) (lf 3539291) (lf 108864805060676) (lf 82209907429036952849072140)) (node (lf 3288719405) (lf 8043618171436002656284) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 10805690382) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925291) (lf 1107962482066817036) (lf 1925291) (lf 1925291))) (node (node (lf 6107160603) (lf 810737552788455440) (lf 6107160603) (lf 6107160603)) (node (lf 8120639541) (lf 8855220876281263800364) (lf 8120639541) (lf 8120639541)) (node (lf 16242131158) (lf 1157560357318737988) (lf 16242131158) (lf 16242131158)) (node (lf 9298276040563618513076) (lf 9530343438) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1107975676205875236) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 1080962877555081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2105535) (lf 9150566947541339553850) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 7453232278088559411208) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743109) (lf 3309875) (lf 9002893906963499352106) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 7379508356586416799760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 1157559253780561928) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 9076491715581447454732) (lf 1990891) (lf 1990891))) (node (node (lf 12147990681) (lf 3211625) (lf 1044943972449714246) (lf 12147990681)) (node (lf 16174686381) (lf 7379517371482252951582) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720623630) (lf 17248239642) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734767) (lf 6272631653468280750094) (lf 17114734767) (lf 17114734767))) (node (node (lf 981886983818403978) (lf 927831143637172248) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576115755) (lf 9150422824656682041388) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368581) (lf 1099005863232700520) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 7453232287984164061210) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1188989886728896521) (lf 3440913) (lf 9076843009546522525732) (lf 1188989886728896521)) (node (lf 8486322024707362447522) (lf 1116994973108994106) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 178125984563269) (lf 9372062992111659581512) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087631) (lf 1044909887320375304) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863667727) (lf 3522881) (lf 1098971775352274986) (lf 43433863667727)) (node (lf 95119232770189) (lf 7379409281792660979736) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1157532865769537548) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892551) (lf 7231889365801174908940) (lf 1892551) (lf 1892551))) (node (node (lf 14429708441) (lf 3277173) (lf 134153975529546) (lf 14429708441)) (node (lf 64325524299827) (lf 8855211866882985787432) (lf 64325524299827) (lf 64325524299827)) (node (lf 13893165199) (lf 141298384650278) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161131920359472) (lf 7305676343195658960910) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14832345229) (lf 819744752982736926) (lf 14832345229) (lf 14832345229)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 6272523563778688778248) (lf 1827031) (lf 1827031)) (node (lf 113643749955257345633878072) (lf 84669643505690) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 1098969576328544294) (lf 110512261243017)) (node (lf 97318121824421) (lf 1144026466477916236) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 8560199052099731406856) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198828687) (lf 3539273) (lf 1107994367903711282) (lf 113811198828687)) (node (lf 97318524510375) (lf 9372062965723380514840) (lf 97318524510375) (lf 97318524510375)) (node (lf 981897982156300426) (lf 747686058359308302) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108474212521) (lf 882782500026875916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573028833030774792) (lf 3391869) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11437512784544570728498) (lf 9150485872852442087464) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16174948559) (lf 17248370730) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 9076680867865308987406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 122608365592731) (lf 963862690173468712) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 7453124191697502322696) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 8560199061995336056858) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 1335435) (lf 2105597) (lf 7305676355290286866468) (lf 1335435)) (node (lf 160531650773029) (lf 900815593925050414) (lf 160531650773029) (lf 160531650773029)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 14967070923) (lf 738665109035188232) (lf 14967070923) (lf 14967070923))) (node (node (lf 42333143965709) (lf 3522857) (lf 134151559610406) (lf 42333143965709)) (node (lf 1400875) (lf 7379409277394614468624) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 725164211529007112) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105553) (lf 8559928838321111941132) (lf 2105553) (lf 2105553))) (node (node (lf 114908697059469) (lf 3440993) (lf 9076707919149887209540) (lf 114908697059469)) (node (lf 3288703017) (lf 7600977378459460927516) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 141297579343898) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 6051225688587089690638) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 102815008792731) (lf 918823943845543952) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 1531274456747122756) (lf 141300532609094) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 9298276040562678857908) (lf 6272631660065350516762) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1171591) (lf 3293449) (lf 882795694166409252) (lf 1171591)) (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 9372062984415078187066) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 91268592222216) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552868493) (lf 3424565) (lf 8560181056392919564330) (lf 112711552868493)) (node (lf 59926672416811) (lf 8043618164838932889616) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125705) (lf 1157503178955145228) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 7305649320498383061004) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295670937) (lf 3244397) (lf 1107994367904022598) (lf 14295670937)) (node (lf 32439284441139) (lf 8043618172535514284062) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 90168610930724) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114456239) (lf 7453223274187839537166) (lf 17114456239) (lf 17114456239))) (node (node (lf 51129237069837) (lf 774708756574732316) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 8043699245025388494892) (lf 103916399583387) (lf 103916399583387)) (node (lf 1761367) (lf 141303619682412) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 91269800181786) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 110510650499207) (lf 3375385) (lf 9076897052742051069988) (lf 110510650499207)) (node (lf 1384489) (lf 927851485340483656) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 9371909871923351961676) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 9127215112) (lf 8523604055) (lf 8523604055))) (node (node (lf 1216014783430770703) (lf 3227973) (lf 135251339690026) (lf 1216014783430770703)) (node (lf 6936768500368374268044) (lf 7527046284777389129752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033081294923) (lf 1157552656979132428) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 9002776796880513089548) (lf 15503777959) (lf 15503777959))) (node (node (lf 14429708423) (lf 3252619) (lf 15570141288) (lf 14429708423)) (node (lf 93091568025198314593337380) (lf 6863008542915004121128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 909818394999078950) (lf 5436465229) (lf 5436465229)) (node (lf 16174948529) (lf 9076563774274997141518) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696870927) (lf 927831144039825438) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094009373) (lf 8855274920576303972398) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 8559919828922833928200) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456441) (lf 7305793443383040573466) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7379454317793297612932) (lf 3490079) (lf 8560172046994641551398) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 1117009266760155220) (lf 97318121824393) (lf 97318121824393)) (node (lf 179225630408775) (lf 9372026973210245202010) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 111059801817096) (lf 761945) (lf 761945))) (node (node (lf 7600842271574581174410) (lf 3293515) (lf 1098989367538040882) (lf 7600842271574581174410)) (node (lf 11879702671) (lf 8043492070646436053020) (lf 11879702671) (lf 11879702671)) (node (lf 1679437) (lf 1157532865903755278) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 8560181039900245147660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14563877001) (lf 3359103) (lf 14563877001) (lf 14563877001)) (node (lf 12819292327) (lf 9298077839840896450600) (lf 12819292327) (lf 12819292327)) (node (lf 14027432081) (lf 141302814277682) (lf 14027432081) (lf 14027432081)) (node (lf 13724936103172250681428) (lf 891790798793261070) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1318945) (lf 1134999476013858856) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9372026952319524274228) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 9076437670186895654920) (lf 14564384969) (lf 14564384969)) (node (lf 140754468896956) (lf 1044919783193903130) (lf 140754468896956) (lf 140754468896956))))) (node (node (node (node (lf 11074084997) (lf 3219847) (lf 9002776810074652622884) (lf 11074084997)) (node (lf 99517413531813) (lf 819754099167117364) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 8560027915313891016712) (lf 1810525) (lf 1810525))) (node (node (lf 1207006484530069517) (lf 3309867) (lf 909820588183666730) (lf 1207006484530069517)) (node (lf 1342130966160048171) (lf 6862963493724590800912) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 57729259970569) (lf 1157532865501102088) (lf 57729259970569) (lf 57729259970569)) (node (lf 23757471850) (lf 6125012663782550487052) (lf 23757471850) (lf 23757471850))) (node (node (lf 114910844559497) (lf 3539297) (lf 1098986069003436100) (lf 114910844559497)) (node (lf 7583703081) (lf 9372026939125384740892) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769868) (lf 1157552657918656538) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930605) (lf 7231817309306648477710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120409073885339) (lf 1144003925214478352) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 8855256905078282829868) (lf 12416622761) (lf 12416622761)) (node (lf 16443449557) (lf 1044946175029739594) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 8560027925209495666714) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1630343) (lf 3293453) (lf 891802893421166628) (lf 1630343)) (node (lf 161631296618535) (lf 1144014371850010678) (lf 161631296618535) (lf 161631296618535)) (node (lf 1450145) (lf 9298077857433082495048) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 7453250292487068925960) (lf 16980353237) (lf 16980353237))) (node (node (lf 7526974222789667537028) (lf 3473723) (lf 8560199070791429079082) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 7822320286348798918672) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 747686058225090572) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295670917) (lf 3408241) (lf 135253218738246) (lf 14295670917)) (node (lf 7717953587) (lf 7600977379558972555294) (lf 7717953587) (lf 7717953587)) (node (lf 122609439695047) (lf 1157552658589745188) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262452601006) (lf 747675606824828942) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 85837127663781805736280076) (lf 927831143905607708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466222637210) (lf 9371864818334892130348) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384967) (lf 16375881844) (lf 14564384967) (lf 14564384967)) (node (lf 9150697582724241866934) (lf 7453250302382673575962) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 84122371432581) (lf 3490073) (lf 7231889380094826070054) (lf 84122371432581)) (node (lf 57727112241189) (lf 1080973872671359048) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 9372026965513663807564) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 9002893888271801679880) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3162439) (lf 107759387836466) (lf 96216999387271)) (node (lf 846771849111306380) (lf 7527091320773662916632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1486246156383649867) (lf 1107962482805096460) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129453998121) (lf 891789696731332620) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117658348617862) (lf 3408249) (lf 16509747308) (lf 117658348617862)) (node (lf 12685058213) (lf 9371765736944066543656) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 1157559255793827878) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 909805195020877838) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613844549658) (lf 783718705078321192) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 76974940848136) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 9076680874462378754074) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10403029131) (lf 3227941) (lf 891803992932794406) (lf 10403029131)) (node (lf 128104447402121) (lf 1144031964036055126) (lf 128104447402121) (lf 128104447402121)) (node (lf 113812943986823) (lf 9372081028500401651824) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3457359) (lf 15570108466) (lf 9346855575561)) (node (lf 12819226795) (lf 6862963500321660567580) (lf 12819226795) (lf 12819226795)) (node (lf 59928551710789) (lf 1157552657113350158) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 8560199054298754662412) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 1107989974287311014) (lf 9298239969427482083368) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8855378520966094717072) (lf 1318962) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 134706483601589) (lf 8560199055398266290190) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 270353) (lf 837764099630121004) (lf 270353) (lf 270353)) (node (lf 8523341879) (lf 8855274924974350483510) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 6272586614173472079880) (lf 16711885013) (lf 16711885013)) (node (lf 1720445434923499614) (lf 1098962979259252762) (lf 1720445434923499614) (lf 1720445434923499614))))) (node (node (node (node (lf 13221601413) (lf 3416479) (lf 909817289648783396) (lf 13221601413)) (node (lf 125906229469349) (lf 927840490224205876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564861) (lf 9150503897146556252218) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 6272640657369000624136) (lf 6241869853) (lf 6241869853))) (node (node (lf 112709673787531) (lf 3522863) (lf 1107978974740758570) (lf 112709673787531)) (node (lf 102816082649227) (lf 9371720687753653223440) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485861384) (lf 1044923633363648520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 7305604284502109274124) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252850312) (lf 3260771) (lf 135253084520516) (lf 7674638256168252850312)) (node (lf 11879702673) (lf 6420241643651337650206) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139655) (lf 1157560354500165658) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749316948012) (lf 9002704740385986658318) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 120409073868939) (lf 819744752580083736) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622825) (lf 7822257251347178405932) (lf 16711622825) (lf 16711622825)) (node (lf 1810645) (lf 1107996569813041226) (lf 1810645) (lf 1810645)) (node (lf 13798732086666477846614) (lf 90170288537626) (lf 13798732086666477846614) (lf 13798732086666477846614)))) (node (node (node (lf 40133852274697) (lf 3293455) (lf 9002920925262728740900) (lf 40133852274697)) (node (lf 96218610196615) (lf 954865386523361338) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 93467615510536) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3408193) (lf 111062083518506) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 9372026932528314974224) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 88520081686540) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 8560036924712169029644) (lf 16577798375) (lf 16577798375))) (node (node (lf 116560313385092) (lf 3506545) (lf 127556905664586) (lf 116560313385092)) (node (lf 7718002739) (lf 9372062969021915398174) (lf 7718002739) (lf 7718002739)) (node (lf 122609439694991) (lf 11007172644) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695729) (lf 747675610717143054) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14832345243) (lf 1134996726765027356) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 9298113870836938735660) (lf 1548349) (lf 1548349)) (node (lf 14564384967) (lf 5239505895649074839560) (lf 14564384967) (lf 14564384967)) (node (lf 66528440393833) (lf 9076563780872066908186) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 110512261111941) (lf 3440925) (lf 882796790993535014) (lf 110512261111941)) (node (lf 57727112224777) (lf 927853684363739212) (lf 57727112224777) (lf 57727112224777)) (node (lf 954875284611965060) (lf 9372026966613175435342) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070879) (lf 8560181037701221892104) (lf 14967070879) (lf 14967070879))) (node (node (lf 113811198713999) (lf 3293511) (lf 909835981346619442) (lf 113811198713999)) (node (lf 26941189316623) (lf 8043681219631762702360) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813212455051) (lf 725164211931660302) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621357445551554600) (lf 1098955282677383180) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9150422822457658785832) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 909820591874850858) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 1107963581577969678) (lf 2023667) (lf 2023667))) (node (node (lf 12819095707) (lf 900812295390167080) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 6272532570977943535624) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 891797395863027738) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11476787339) (lf 3162407) (lf 9002920926362240368678) (lf 11476787339)) (node (lf 128105521160357) (lf 1135039058432458864) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035941177416278150) (lf 17247862817) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1826977) (lf 135249057988616) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898505) (lf 3539285) (lf 16375513138) (lf 44531361898505)) (node (lf 11745419407) (lf 6862972507520915324956) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 141296774512654) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 111060070252556) (lf 7315742795) (lf 7315742795))) (node (node (lf 3959660571) (lf 734173610343907344) (lf 3959660571) (lf 3959660571)) (node (lf 3825655833) (lf 9372080988917983051816) (lf 3825655833) (lf 3825655833)) (node (lf 16309248215) (lf 1044942876494856260) (lf 16309248215) (lf 16309248215)) (node (lf 136905641074869) (lf 9076842997451894620174) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319057) (lf 954857689941966892) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 7453178234893030866952) (lf 16711884953) (lf 16711884953)) (node (lf 17114783935) (lf 134150754304026) (lf 17114783935) (lf 17114783935)))))) (node (node (node (node (node (lf 1335429) (lf 1056889) (lf 91270471270436) (lf 1335429)) (node (lf 29140078370853) (lf 1135001675037114412) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 9371900852629469298742) (lf 12819292319) (lf 12819292319)) (node (lf 14832853195) (lf 84671522357256) (lf 14832853195) (lf 14832853195))) (node (node (lf 7453250302387237781643) (lf 3424553) (lf 127554489745446) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 7379382255796850196496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 1157502079175065608) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 7231763265011608305676) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 8560199085085080240196) (lf 82209907429036952849072136)) (node (lf 3288719401) (lf 9371783744745506291740) (lf 3288719401) (lf 3288719401)) (node (lf 112713566560397) (lf 17248141326) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 9396125708) (lf 15772246187) (lf 15772246187))) (node (node (lf 50031738740763) (lf 819744752043212816) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825541145) (lf 9297942734051098345516) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 17248583748) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 134149948997646) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1122439) (lf 3383707) (lf 11006263332) (lf 1122439)) (node (lf 8412490009117514285188) (lf 1116991674574110772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548473) (lf 9298140900131284402234) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3326259) (lf 9076680883258471776298) (lf 112709673787525)) (node (lf 8633913991695749628042) (lf 7379517363785671557136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035271) (lf 1157560353292206088) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 84671790792716) (lf 1925283) (lf 1925283))) (node (node (lf 14295474329) (lf 3309929) (lf 9076843028238220197958) (lf 14295474329)) (node (lf 11879653521) (lf 7527091324072197799966) (lf 11879653521) (lf 11879653521)) (node (lf 12322848423588720590862) (lf 1157516374705487908) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 738668407570071566) (lf 16174932143) (lf 16174932143))) (node (node (lf 981886983952621706) (lf 981874339165716504) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576050203) (lf 9297996777246626889772) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804037) (lf 1157559260223012968) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672183) (lf 8560036932408750424090) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1188989886728962057) (lf 3457297) (lf 127554355527716) (lf 1188989886728962057)) (node (lf 8486285992611741450374) (lf 1135009371618508858) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 178126521434181) (lf 9372081006510169096264) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604059) (lf 74774038855688) (lf 8523604059) (lf 8523604059))) (node (node (lf 1215997190170869775) (lf 3547567) (lf 1107978974741233706) (lf 1215997190170869775)) (node (lf 103915460059277) (lf 7379454317788934766616) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769480) (lf 891801246301208588) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892519) (lf 7305676342096147333132) (lf 1892519) (lf 1892519))) (node (node (lf 12282175623) (lf 3309941) (lf 135253487173706) (lf 12282175623)) (node (lf 64324987412517) (lf 7379481348182792060968) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966972559) (lf 1157532867514368038) (lf 14966972559) (lf 14966972559)) (node (lf 111225898279994892218925104) (lf 7453250295785603809294) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14832607389) (lf 837759151492251678) (lf 14832607389) (lf 14832607389)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 630578717978099720) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 1098962979258777626) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 6198790635083801870468) (lf 3408159) (lf 1107976775717503014) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 981897979403911246) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 909801898767892488) (lf 14966972575) (lf 14966972575))) (node (node (lf 6420178585566483398790) (lf 3162443) (lf 13288128562) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 9372080980121890029592) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053955576194228362) (lf 1157516373229092878) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136905372803273) (lf 9002893890470824935436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1253513) (lf 3416479) (lf 1253513) (lf 1253513)) (node (lf 12416639143) (lf 9371846801737359360040) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 141300398063666) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 107761669537806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819095695) (lf 981877088682983464) (lf 12819095695) (lf 12819095695)) (node (lf 9298010295745849426076) (lf 8043618184630142189620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498287898684) (lf 9002920919765170602010) (lf 14020102025498287898684) (lf 14020102025498287898684))))) (node (node (node (node (lf 89069703970948) (lf 2105593) (lf 7453250307880231714852) (lf 89069703970948)) (node (lf 160532187643941) (lf 918829992434565166) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325151) (lf 9372062982216054931510) (lf 17114325151) (lf 17114325151)) (node (lf 14967070875) (lf 7231862342004387381256) (lf 14967070875) (lf 14967070875))) (node (node (lf 42334217707533) (lf 3162411) (lf 135251071254566) (lf 42334217707533)) (node (lf 32438747504683) (lf 7526983229984559317008) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745223) (lf 1157516372826439688) (lf 57730333745223) (lf 57730333745223)) (node (lf 1712289) (lf 639588120148426764) (lf 1712289) (lf 1712289))) (node (node (lf 114908697059465) (lf 3473761) (lf 111063828348996) (lf 114908697059465)) (node (lf 3288702993) (lf 9371864809538799108124) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769924) (lf 891801247240732698) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792478765) (lf 6125012664882062114830) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 120407194837147) (lf 927831143100301328) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639145) (lf 9150395803058917769260) (lf 12416639145) (lf 12416639145)) (node (lf 1531287651155116117) (lf 1157559257941311558) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2023543) (lf 7231862351899992031258) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 107763145932836) (lf 11208351879)) (node (lf 30239724216359) (lf 963870386754863158) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 9372080998813587701818) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 765686706799460360) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552835717) (lf 3473717) (lf 891806191956049962) (lf 112711552835717)) (node (lf 33538124898341) (lf 9150422809263519252496) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 725164211797442572) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 7453223273088327909388) (lf 15638241477) (lf 15638241477))) (node (node (lf 12147990661) (lf 3309933) (lf 13288439878) (lf 12147990661)) (node (lf 3691421747) (lf 9371783745845017919518) (lf 3691421747) (lf 3691421747)) (node (lf 14027448519) (lf 141298250432548) (lf 14027448519) (lf 14027448519)) (node (lf 1144046262452797646) (lf 8560027918612425900046) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 10478020867438799962124) (lf 783715955829489692) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105015911211163) (lf 8855355984270085161004) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907527) (lf 141303753916524) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968363734) (lf 765696602404110362) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 92919001325703) (lf 3408153) (lf 134151425392676) (lf 92919001325703)) (node (lf 26940786663461) (lf 954873083104755784) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 8855419052257054507084) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 7453367386077380771848) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365067) (lf 3260741) (lf 891820483057057842) (lf 87420906365067)) (node (lf 846773498580123812) (lf 8855211858086892765208) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 58829174317131) (lf 141296640294924) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 9076563773175485513740) (lf 1908841) (lf 1908841))) (node (node (lf 14429905055) (lf 3277175) (lf 134155988795496) (lf 14429905055)) (node (lf 11363716799950966136882) (lf 7379517376979811090472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 1157552658723962918) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 93468018163726) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 52228882915343) (lf 963859941058854942) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107757) (lf 9297996778346138517550) (lf 8389107757) (lf 8389107757)) (node (lf 14967038151) (lf 630578721870413832) (lf 14967038151) (lf 14967038151)) (node (lf 136905775325369) (lf 8560172040397571784730) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7379454317793767399558) (lf 3522847) (lf 9002893904764476096550) (lf 7379454317793767399558)) (node (lf 128104984289447) (lf 1135023665269669972) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167279687) (lf 9372081016405773746266) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 1044909887589253128) (lf 761937) (lf 761937))) (node (node (lf 7600842271574581174406) (lf 3342667) (lf 1107996566926999602) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 9371657643955939688476) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921925) (lf 891801246435426318) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 891789699281633292) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14564139161) (lf 3383707) (lf 14564139161) (lf 14564139161)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948553) (lf 17247862834) (lf 16174948553) (lf 16174948553)) (node (lf 13724936103172250681396) (lf 9002902898769591320590) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 270367) (lf 1144006675268616232) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 78074452492296) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204125884) (lf 9003056027753991962650) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 13221568645) (lf 3252619) (lf 9076563786369625047076) (lf 13221568645)) (node (lf 95119098552453) (lf 837768497676632116) (lf 95119098552453) (lf 95119098552453)) (node (lf 499769) (lf 8855337977568157040698) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 738665112927502344) (lf 6241869909) (lf 6241869909))) (node (node (lf 1207006484530167821) (lf 3326251) (lf 1044928579018047530) (lf 1207006484530167821)) (node (lf 1342130966965354539) (lf 7379472327789397770256) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729796874249) (lf 891801246032773128) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 6272586616372495335436) (lf 1892581) (lf 1892581))) (node (node (lf 6493974569610265067656) (lf 3162467) (lf 13154222148) (lf 6493974569610265067656)) (node (lf 7583703057) (lf 9372062967922403770396) (lf 7583703057) (lf 7583703057)) (node (lf 990904631520952460) (lf 84669643366426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 7305604285601620901902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 102815008776331) (lf 756694357796782104) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622745) (lf 9371765739143089799212) (lf 12416622745) (lf 12416622745)) (node (lf 1777877) (lf 1157552661139882058) (lf 1777877) (lf 1777877)) (node (lf 69827109511223) (lf 738675008532152346) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 108862657576996) (lf 13356032135)) (node (lf 161631833489447) (lf 900822190994817082) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105521) (lf 9371864833728054919240) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 8560054936911655288840) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046280383705464964) (lf 3506491) (lf 909820590465564714) (lf 7527046280383705464964)) (node (lf 59926672416781) (lf 9150485859658302554128) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 1157516373094875148) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 98966516727940) (lf 3441009) (lf 1044946171472969802) (lf 98966516727940)) (node (lf 3959873587) (lf 9371864810638310735902) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 141298250907684) (lf 13893198023) (lf 13893198023)) (node (lf 1144046262184165550) (lf 7305658328797149446158) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10478164998020239958028) (lf 954852741669879836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 855787295844155546) (lf 8855364991469339918380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577667287) (lf 17248977012) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957162926262) (lf 8560054946807259938842) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 92918464454789) (lf 3522841) (lf 7305676356389798494246) (lf 92918464454789)) (node (lf 26940786663433) (lf 1117002669690388552) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 9298276018015710412876) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 9076680864566774104072) (lf 14967070935) (lf 14967070935))) (node (node (lf 113809185431687) (lf 3211591) (lf 1098986069003108402) (lf 113809185431687)) (node (lf 846773498580074636) (lf 9371765728147973521432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486246157188956235) (lf 1157560353560641548) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66527500509225) (lf 909804095509250060) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117659959279768) (lf 3424633) (lf 135256305746036) (lf 117659959279768)) (node (lf 16443220149) (lf 7379535391378320605224) (lf 16443220149) (lf 16443220149)) (node (lf 7583965261) (lf 17248337958) (lf 7583965261) (lf 7583965261)) (node (lf 7986896947) (lf 1044913185855258638) (lf 7986896947) (lf 7986896947))) (node (node (lf 86441664369572614550798350) (lf 810740302842593320) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107357) (lf 9150548926545760272430) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 5682236760618164142088) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 107762474844186) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11476770955) (lf 3260709) (lf 9002902911963730853926) (lf 11476770955)) (node (lf 97318121808009) (lf 1080983768276009050) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 9372081032898448162936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 1098953083654602760) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3391829) (lf 134148204101682) (lf 26939175854093)) (node (lf 11745452175) (lf 7379472334386467536924) (lf 11745452175) (lf 11745452175)) (node (lf 42336231399437) (lf 78072573599758) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 909804097791148044) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2080612379) (lf 3539327) (lf 2080612379) (lf 2080612379)) (node (lf 1515577) (lf 9372026945722454507560) (lf 1515577) (lf 1515577)) (node (lf 14698602709) (lf 2105394) (lf 14698602709) (lf 14698602709)) (node (lf 139104933028053) (lf 909805197302775822) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319071) (lf 900814494413422636) (lf 1319071) (lf 1319071)) (node (lf 4228243487) (lf 9150422830154240180278) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 693629112761401352) (lf 14564368537) (lf 14564368537)) (node (lf 1720445434923302974) (lf 1107970178648211482) (lf 1720445434923302974) (lf 1720445434923302974))))) (node (node (node (node (lf 1351813) (lf 3449251) (lf 1044925280483164196) (lf 1351813)) (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 747672308289945608) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3162419) (lf 11408916522) (lf 95118293049483)) (node (lf 6862972516324592599178) (lf 6862972500923845558288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 1157552656710696968) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 7453178237092054122508) (lf 1925351) (lf 1925351))) (node (node (lf 7674638256168252833928) (lf 3309923) (lf 8560199086184591867974) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 6862963501421172195358) (lf 16174686383) (lf 16174686383)) (node (lf 44535523106831) (lf 10335035418) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845393964) (lf 9076491716680959082510) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 837756402579759242) (lf 837759151089598488) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16711622809) (lf 7896044227642150830124) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1107996567665557578) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086666477846582) (lf 6272640667264605274138) (lf 13798732086666477846582) (lf 13798732086666477846582)))) (node (node (node (lf 40134926016521) (lf 3326223) (lf 9076707901557701165092) (lf 40134926016521)) (node (lf 127004935774343) (lf 963872585778118714) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 9371909869724328706120) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 882780298319118344) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 25840603766799) (lf 3440961) (lf 1044928579286925354) (lf 25840603766799)) (node (lf 97318390292645) (lf 9372062961325334003728) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 76974471397388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 747674511205515276) (lf 15638257863) (lf 15638257863))) (node (node (lf 116560313417860) (lf 3539313) (lf 1098989367538319434) (lf 116560313417860)) (node (lf 11289920815357227335731) (lf 9372080983420424912926) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 13893197967) (lf 17248321572) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132188991568) (lf 91268994875406) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 103914386186381) (lf 756694358199435294) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124085) (lf 9298239971626505338924) (lf 4094124085) (lf 4094124085)) (node (lf 16577667287) (lf 5682227753418909384712) (lf 16577667287) (lf 16577667287)) (node (lf 66528306077753) (lf 93468823470106) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 909818389160411174) (lf 92919001391241)) (node (lf 89464347826477860678582308) (lf 981896879892283468) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1026932878649892996) (lf 9372081009808703979598) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967038159) (lf 891787500258377736) (lf 14967038159) (lf 14967038159))) (node (node (lf 96217938911371) (lf 3342663) (lf 1044943972181000242) (lf 96217938911371)) (node (lf 25841409253391) (lf 9371846792941266337816) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410282221707) (lf 1157509776159227918) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 9395650572) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1261038684137005064) (lf 3187075) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 31339772796967) (lf 7527172394363048755240) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965201) (lf 1157552658992398378) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 9529868302) (lf 2007157) (lf 2007157))) (node (node (lf 14966579355) (lf 918826693899681832) (lf 14966579355) (lf 14966579355)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 639585917232857096) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 9002902905366661087258) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13624270987) (lf 3211559) (lf 9076707902657212792870) (lf 13624270987)) (node (lf 128104447385737) (lf 1144046257687216240) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789254) (lf 141303619682337) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810649) (lf 5682236762817187397644) (lf 1810649) (lf 1810649))) (node (node (lf 26939175837705) (lf 3424599) (lf 16509747250) (lf 26939175837705)) (node (lf 12819226767) (lf 7379481341585722294300) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 1098966829294845966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 1044912086612508684) (lf 7315742763) (lf 7315742763))) (node (node (lf 6107144219) (lf 756694357259911184) (lf 6107144219) (lf 6107144219)) (node (lf 8120639543) (lf 6862972516317008347180) (lf 8120639543) (lf 8120639543)) (node (lf 14631485652) (lf 1157552660737228868) (lf 14631485652) (lf 14631485652)) (node (lf 139104664330421) (lf 127552879132686) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 963864889196724268) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 9298077847537477845046) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 8559982879317617229832) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061708849987774) (lf 135250265948186) (lf 1153061708849987774) (lf 1153061708849987774)))))) (node (node (node (node (node (lf 1138823) (lf 1056881) (lf 765702099962249252) (lf 1138823)) (node (lf 1315079681447624741) (lf 810743601377476654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 14832853147) (lf 6125057697579801018376) (lf 14832853147) (lf 14832853147))) (node (node (lf 1155085) (lf 3457321) (lf 1098969576329019430) (lf 1155085)) (node (lf 8560118009301034123400) (lf 7379400270195359711248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 725157614459142152) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 7305550241306580729868) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 909834884116725828) (lf 82209907429036952849055752)) (node (lf 3288719377) (lf 7527172387765978988572) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849485) (lf 738678859909857306) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930667) (lf 9076897039547911536652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6107389979) (lf 837759150552727568) (lf 6107389979) (lf 6107389979)) (node (lf 8120639529) (lf 6862999537914772619308) (lf 8120639529) (lf 8120639529)) (node (lf 64327403610181) (lf 1044943976006484038) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150688575524852891828) (lf 135249460641806) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 7453367401470543560740) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 1135006073083625524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548465) (lf 9371927876426256826426) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 747672312182259720) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 3375413) (lf 107763548586026) (lf 95118293082253)) (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 17248092168) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 738667308058443788) (lf 1990819) (lf 1990819))) (node (node (lf 12147957893) (lf 3342697) (lf 127556637229126) (lf 12147957893)) (node (lf 16174686377) (lf 9150404802561591132190) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 1157518573728776228) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772278959) (lf 7231862345302922264590) (lf 15772278959) (lf 15772278959))) (node (node (lf 1286173) (lf 734173611149213724) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 7527172396562072010796) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443482325) (lf 1157560359734657128) (lf 16443482325) (lf 16443482325)) (node (lf 136905775308983) (lf 747682207786909722) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 84122371432583) (lf 3490065) (lf 1098968476817391652) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 1144016570873266234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 178126521466949) (lf 8043708269816829296716) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 1098953083654127624) (lf 6376087583) (lf 6376087583))) (node (node (lf 1216014782356914191) (lf 3178821) (lf 11409391658) (lf 1216014782356914191)) (node (lf 97318390243469) (lf 9371702677753190219800) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 1157533965281181708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 7453250294686092181516) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429659271) (lf 3342709) (lf 1099005860212736104) (lf 14429659271)) (node (lf 64325524299813) (lf 8855220874082240544808) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 891803996489564198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 765690009226657806) (lf 16175145169) (lf 16175145169))) (node (node (lf 8117414157133615939724) (lf 900809546275553310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 9150404811357684154414) (lf 4094074909) (lf 4094074909)) (node (lf 1761479) (lf 7231754255613330292744) (lf 1761479) (lf 1761479)) (node (lf 136905775554777) (lf 1107970178647736346) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 7379382255801213173892) (lf 3440927) (lf 11140481062) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 1135020366734786638) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 9372026971011221946454) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587295) (lf 9002920909869565952008) (lf 17114587295) (lf 17114587295))) (node (node (lf 7600770206283894702214) (lf 3195211) (lf 1044946171204288562) (lf 7600770206283894702214)) (node (lf 11879702699) (lf 6862900449926877265948) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173263995018) (lf 1157518572252381198) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1515673) (lf 3441021) (lf 1515673) (lf 1515673)) (node (lf 135802102669479) (lf 8855355982071061905448) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 141300532297778) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 7453376396575170412558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14966579343) (lf 1080956280485314600) (lf 14966579343) (lf 14966579343)) (node (lf 4228341815) (lf 7527172400960118521908) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 639585921125171208) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 9076707896060143026202) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 9463472261) (lf 2105585) (lf 8560054952304818077732) (lf 9463472261)) (node (lf 160532187676709) (lf 927837191689322542) (lf 160532187676709) (lf 160532187676709)) (node (lf 516157) (lf 9372080996614564446262) (lf 516157) (lf 516157)) (node (lf 14698504347) (lf 7305649318299359805448) (lf 14698504347) (lf 14698504347))) (node (node (lf 42334217805837) (lf 3195179) (lf 882798990016790570) (lf 42334217805837)) (node (lf 58827831877675) (lf 7379454313390888255504) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259986953) (lf 141296371384328) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 78074720927756) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114910844559503) (lf 3490145) (lf 9076843027138708570180) (lf 114910844559503)) (node (lf 7583703085) (lf 9298140883638609985564) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 1157533966220705818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930564993069) (lf 6272586617472006963214) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 102814874558603) (lf 963859940119330832) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416639129) (lf 9297969755648862617644) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262711230532) (lf 1107994370789785670) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511283) (lf 7305649328194964455450) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 7453376408669798318116) (lf 13355835527)) (node (lf 1324087980348211239) (lf 981884785264377910) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 8855355999663247949896) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 7231889363602151653384) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552966797) (lf 3359031) (lf 9002902914162754109482) (lf 112711552966797)) (node (lf 24741897609229) (lf 7527172381168909221904) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 738678858970333196) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295474309) (lf 3342701) (lf 9076897071433748742214) (lf 14295474309)) (node (lf 63225610018867) (lf 7600959365160463040542) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858267791) (lf 891802896977936420) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262452797614) (lf 738668411462385678) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 10478164982626875817996) (lf 900809546141335580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 855787295844155546) (lf 9150503889449974857772) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1540295950055702615) (lf 2105452) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 9372063017957968363702) (lf 7231889373497756303386) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 135250937036836) (lf 110511187370119)) (node (lf 31338833174565) (lf 963880282359513160) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 9298140910026889052236) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604047) (lf 8560172030501967134728) (lf 8523604047) (lf 8523604047))) (node (node (lf 96216999387275) (lf 3293509) (lf 909834881834975282) (lf 96216999387275)) (node (lf 792728653582860428) (lf 7379481339386699038744) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175328519692063703115) (lf 1157559254048997388) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 66528037642313) (lf 93467883945996) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429905031) (lf 3309943) (lf 135255500439656) (lf 14429905031)) (node (lf 11363716799950966136868) (lf 8855256902879259574312) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 141298385125414) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 882783596854001678) (lf 1990771) (lf 1990771))) (node (node (lf 52231030431771) (lf 981874339568369694) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 16577716439) (lf 9002641686692668473352) (lf 16577716439) (lf 16577716439)) (node (lf 136905641238745) (lf 882790196608270362) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7379454317793767399556) (lf 3178789) (lf 107763280150566) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 1117010366271782998) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167328839) (lf 9298276037806919712880) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 9003056017858387312648) (lf 729169) (lf 729169))) (node (node (lf 7600842271574514024582) (lf 3391821) (lf 13556596786) (lf 7600842271574514024582)) (node (lf 11745452199) (lf 7379454319987958022172) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162635) (lf 1157533965415399438) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063144) (lf 9002902897670079692812) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12416393353) (lf 3441023) (lf 12416393353) (lf 12416393353)) (node (lf 16577454263) (lf 8855401018067335692328) (lf 16577454263) (lf 16577454263)) (node (lf 14027399313) (lf 141303619682354) (lf 14027399313) (lf 14027399313)) (node (lf 13724918087124272185396) (lf 9076689875064563744782) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 270365) (lf 810742501865848876) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 7527109351664846848054) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 6051225685288554807304) (lf 14564384921) (lf 14564384921)) (node (lf 140754468700348) (lf 9076843004048964386842) (lf 140754468700348) (lf 140754468700348))))) (node (node (node (node (lf 1155205) (lf 3318163) (lf 93469494558756) (lf 1155205)) (node (lf 125905692598437) (lf 900818892459933748) (lf 125905692598437) (lf 125905692598437)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 9076536749378697986056) (lf 6241869901) (lf 6241869901))) (node (node (lf 86321394720907) (lf 3391789) (lf 93465736527914) (lf 86321394720907)) (node (lf 1342130966965370923) (lf 7527046280379342618640) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 99135754527527676485877828) (lf 1157533965012746248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 693631311784656908) (lf 1925349) (lf 1925349))) (node (node (lf 7674566190327676371080) (lf 3195235) (lf 9076897070334237114436) (lf 7674566190327676371080)) (node (lf 11879702701) (lf 9372080982320913285148) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989720716) (lf 141297579819034) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792233005) (lf 8559982882616152113166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 120407194820747) (lf 783715955561054232) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622837) (lf 7379535393577343860780) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 141300801044554) (lf 14832804037) (lf 14832804037)) (node (lf 66528440148023) (lf 9002749782979330211866) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1122313) (lf 3211535) (lf 8560199067492894195748) (lf 1122313)) (node (lf 161631833538599) (lf 918836589504331834) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105505) (lf 9371900862525073948744) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 765686710691774472) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 9002920928561263624234) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 7600977371862391160848) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1157518572118163468) (lf 128106595131529) (lf 128106595131529)) (node (lf 1099005867796758692) (lf 7231871351402665394188) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 116558702772356) (lf 3457393) (lf 9003056054142271029322) (lf 116558702772356)) (node (lf 63225878470707) (lf 9371927861033094037534) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813078204559) (lf 1157559255659610148) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144042963649282222) (lf 7453232281387094294542) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 10537361549) (lf 963859940924637212) (lf 10537361549) (lf 10537361549)) (node (lf 103366643761306) (lf 9298086849239174463532) (lf 103366643761306) (lf 103366643761306)) (node (lf 1777879) (lf 16510099574) (lf 1777879) (lf 1777879)) (node (lf 9372058511608756486326) (lf 765696606296424474) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 110510650499205) (lf 3375389) (lf 765703203366191142) (lf 110510650499205)) (node (lf 31338833174537) (lf 1135017068199903304) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377182341) (lf 9372062994310682837068) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070927) (lf 107761266884616) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3227975) (lf 1107993268392067122) (lf 96217938927759)) (node (lf 1433647) (lf 8043618169236979400728) (lf 1433647) (lf 1433647)) (node (lf 1486246157188972619) (lf 10805673996) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068098120) (lf 1044912086343630860) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117659959230598) (lf 3449251) (lf 117659959230598) (lf 117659959230598)) (node (lf 16443154597) (lf 8043618178033072422952) (lf 16443154597) (lf 16443154597)) (node (lf 5436448785) (lf 1157532867782803498) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 78072573739022) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613844549646) (lf 819747502097350696) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091067) (lf 9371909855430677545006) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 6051171642093026263048) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360888) (lf 7453376403172240179226) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13624254603) (lf 3309861) (lf 108862791794726) (lf 13624254603)) (node (lf 128104984289445) (lf 1135026963804553306) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575865450695) (lf 88520082333708) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827025) (lf 9127690248) (lf 1827025) (lf 1827025))) (node (node (lf 44531361898509) (lf 3424597) (lf 135247849947186) (lf 44531361898509)) (node (lf 105015105872015) (lf 8855211860285916020764) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 88520216379406) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 9002920912068589207564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 32437673631771) (lf 734170311808974864) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655861) (lf 9298275998224501112872) (lf 3825655861) (lf 3825655861)) (node (lf 16309215445) (lf 891820489163980868) (lf 16309215445) (lf 16309215445)) (node (lf 139104933028021) (lf 9002920913168100835342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319069) (lf 918828892922937388) (lf 1319069) (lf 1319069)) (node (lf 8523341871) (lf 8855337975369133785142) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 7231817306008113594376) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 10335649818) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 1613957) (lf 3482023) (lf 90167201644580) (lf 1613957)) (node (lf 125906229502117) (lf 963869287243235380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564849) (lf 8043735281518988918842) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 7231871349203642138632) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093899) (lf 3195187) (lf 7453367404769078444074) (lf 112710479093899)) (node (lf 8633913991695816810658) (lf 7379481334988652527632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119310502125765) (lf 141296371859464) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 8559982881516640485388) (lf 1990887) (lf 1990887))) (node (node (lf 417819) (lf 3342691) (lf 9002920943954426413126) (lf 417819)) (node (lf 11879686313) (lf 7527046288075924013086) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 10805788698) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175161519) (lf 84671925010446) (lf 16175161519) (lf 16175161519))) (node (node (lf 981871590655615114) (lf 900809545872900120) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 1745093) (lf 17248632906) (lf 1745093) (lf 1745093)) (node (lf 13798705064518622036022) (lf 7231871359099246788634) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 40134926082057) (lf 3375377) (lf 111061680865316) (lf 40134926082057)) (node (lf 100617059360903) (lf 981886984287633466) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459212463857270853) (lf 9298239987019668127816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 891787497708077064) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3473729) (lf 9076843012845057409066) (lf 43432789811215)) (node (lf 97318390292621) (lf 9372080975723843518480) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 141296639819788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671562887) (lf 3178869) (lf 1107996566927278154) (lf 10671562887)) (node (lf 1482805) (lf 6862963506918730334248) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 765703206922960934) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132188991536) (lf 765690005334343694) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 121506572230797) (lf 774708756708950046) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 6051162634893771505672) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445950812216) (lf 891797393312727066) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 1044926379994791974) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 1080976071694614604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1026937276696404100) (lf 9372026969911710318676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587351) (lf 9076689871766028861448) (lf 17114587351) (lf 17114587351))) (node (node (lf 113810124955787) (lf 3375433) (lf 108858899480626) (lf 113810124955787)) (node (lf 34637770711055) (lf 9371864807339775852568) (lf 34637770711055) (lf 34637770711055)) (node (lf 120410416439435) (lf 738678859104550926) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108608430249) (lf 7305793435686459179020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261056277933719577) (lf 3219847) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 34638307680295) (lf 7600959370658021179432) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 141298653560874) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867123) (lf 8560172033800502018062) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014032031887) (lf 927833893154439208) (lf 105014032031887) (lf 105014032031887)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 7231763262812585050120) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 9076689881661633511450) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11476885643) (lf 3309863) (lf 111061815083046) (lf 11476885643)) (node (lf 6789194545579406164104) (lf 1135043456478969976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575865442438) (lf 2105377) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1810641) (lf 6051171644292049518604) (lf 1810641) (lf 1810641))) (node (node (lf 44533509398537) (lf 3473751) (lf 9002902928456405270596) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 9150404801462079504412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 1157559254183215118) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891))) (node (node (lf 50031738724379) (lf 774708755769425936) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 7527055302971760164908) (lf 3825639465) (lf 3825639465)) (node (lf 16242098388) (lf 141300398391364) (lf 16242098388) (lf 16242098388)) (node (lf 134705544077493) (lf 1098956382189486094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368227) (lf 981879287706239020) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 9371864823832450269238) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 693629116653715464) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 6272640672762163413028) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p41611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x584963473f9012203c60587ff0e7d4b4e189831516a6018455352d19012203c605880b181e11245ff8711193e12dc6d052cf8aba041a966c84d02bd4b2e1e786270f861f9c4a992c992ca258a8b4d16905294b1e0958ad4a5871a2c21b843525854b168d986eea58702ac08e52398ec6177c30f87c30b1a48e44a952c1a576111a95fc6b90ddd4af6408886f041d4aee46892b9a39e083a95bc759234d4ad68f98234a3d721dc467c905119d21e66998d7d041221e48f58446a567202c4048c0f101a303460287631b694ac64118854a55f084c14052ad80f2460a955c5a90f014aa6601865116514a9e31381b4a54b110c951c693118e4a864ae89148e6b357c66682af1a691cce39a869d0e654a7e03f800ca53b10ac21183b2a53701e40d252998d821cb294bc6c308fd4a560ec819ea4a7203c40688090d82494c396529380e600328cec4f523394a463688b40a51f1a2c343801b001e131a946c23323c3010c43d882792ba209a440c88123c211b2945c435084600d401782fea51310d4211803100560bfa943c5c708fd4a16019847ea50701e4006528186ae1e0a93fc8090cc61a3a93ec62f0322071a93dc3ff032a07a293cc61b0c8249ca928d24d24a149de18f821304fd49d640285d90c8219c21f7c5d9100a0df41f7879708321f0492088bca4cb159c9325273a47e06d2919c287050a0c7c91952478cf220249235271884619e40f4418f831e0032937c6ad08c125ae03980b4920f19c4906896b120d498e0fb862f24c549b6454834ea4d707dc1ea83fb0871456e216841d22b549a63578226a4cf0c5c1685265889212fa931c6570d1d492e2b0865724b6492c34784d90be211823a6c80f0ada1d32930c23b04fd497e6608cc308714976407874ca4b718a43158460a4b313642a352578e061cba92ac8bb0831459e34991670525494e35187aca4971584925868e979f18442be4b2f965e030405f8b20965f2cbc05e8bcea4a309fc14486bf0491493e1098288a49b07f40ff827e916b217c1d488211169492e24f8546a49311cc00652478a8e1ed6380872e8f631ec434f87b4a48b01cc05852439046244a920c81d12a948fe338885912ca24226a0cd41035948f64b2889686930f9c1a4523b83ee18e405781c6a473259447a490f9042243c33852378cea151a919c6b3045125ae4b6896a86930ef41bb832b083248cc1a45235850e00d426252339152259445d44158bbe18842c788f511ee206c40e895310b61f0c20a81b4a46300d425f522f8d5a117a916c5df0b1d48ae2d48358a4531bac3ee5227863e0f641098caf996232bc21c4d3b9a7634f421c5225836a0d3c42d89571155488e109922187b20d6290fc6b50a19350642f84191042230269fcd3f1a8210e290ec0350019486e0fe835104ca089a90cc4d32333466414a52178dfa40e241bc83712be239a8dec693237a08ca41cc0cb1072235a90ad15f11cd482e1e7920aa4271c0c36086a89073252c41c52118e0a13a23fbc8010c961fda458c96d1161483e400864f0fed483640087f6a417200c3138419036a22ec904c96510b1481e2cf8580a40b259449952038ce224044b68906a403128423b51ff80ea0b0c05851fd92da23c28fdc88d1253257449451f986ae08a28fbc6c10f6547663458681004a003400a800f0a2d2d6e21a842b0042006c16a4b598d1610dc21a80ab02312d56407880d16b62d543678b58a30f1d6c8c348dba3b211aa448c90511b5205640a8890a3eb0b7414b51f3a35e21ea8f8c165026d47be2cf857e98cb01c48dc4895901e20346324819903222528f6c895088647ae40c88d0a3d31bfc26b9199052d479e8ca846aa3cb206444051df8e9e477a8f1c88108de478640c88dca3bf1b048c34d7192be20da68dcd1b1ae147762e3803302b1346e08f8d1aa3a3147c8e851db901e203437686ef0902092c235823323b3236c482887ea3af1ae43764d0f823e343a8eac01d00193026407880d0da61b546044c658da61b5463251d3802a45f28e8c6fb2343468434948e9929623a28e7c81910f1473600d850508c1472e10791c9a35e22328e3c13300194716012800ca387023466651c189421bb28dfc693237b21f44af8916a377094c10651b9803600328c3c80d1012461a8dbc01d027946d627b91a8a3671a54407880d0d161a1c35e84bf0ded46c68af889ea35f257443751ad92ba20ba8d5c01f0b3e04f28d4c6fb102f205c26a5165a2ca23a28d3c80d101616843c048a1926222828d2c04b0235468e084802300e203a25efc79917bd468648e8bdb91d6135a5c2c80f10162f6c5c2519f89e6467626a919ba31e110a8ccc89311d72414475481791d61a4c40b891c8463204c43e8230a32f11bc8cad17311cd464e279919189aa111c8c7c8e5231b2574463518b901a20242e287aca313092c1194bdb901e202c38a871717b5461e2e487ac970b2e143888b82a30b223c409887d0465460e015800ca303003c352917f80e245f6011800ca2f701c4006517989e6111a8bbc2b1041d45d648b917392be2352448c891052945c63499167052d45be4a5889092332464349516d856613dc5d5516b8b8e160a8b4c69322cf22448b2c94b1231458e11b9161911e457e4af887ca2bb203c40482ef0e5d456e0ff820105fd456611c8280a2af1a2c34384710979) (q (ReplayFast.packedGroup 6 0x2bc5538b0125a60e1c1c4838316a62b545f1800d009a00c493b473f8d021a2c404880b181e203c605844117f6112c5ff8517010e143403b880d181a1b3c5198435086236843898b95015602b40578aa716024b4c1c3838907062d4c56a8be304260a24026800c8dc7203c406880b0d561e0434f86ec88971c4421e8d7e888320244068c0d101e302c4058c0f0d161a1c39f803708822ffc388844b180a1d8c6d584fd098e1aac96b44fd8d62113e00f8460889720244078c0b08822ffc2aa880b181e1c44311873f006e203460687ff0d161a1c225843b0dc61314366844f18062a9c18a87451266206c47784fd01162c0409885a917c61d946d54c039012203c39f803716531a2c21b84350236034c06a8732889f1a2c39f80370d0e1b8c26286cd0896113c21d8809101e302c2208bff0aaa202c60787110c4628cc3ff8437086a2ca404384fd11de206c4998745062a2a9c632811a8dc7112c227843b1012203c605880b181e11045ff871118f61554311873f006e20346068a330ffe10d421884a1006636843688b53050e1b2c1248b29010e1b8c27e8c0711de206c48489330ce2300c55383150e81300e404868b086e10d408d80db01ae4aa2594c80908822ffc39f80370d1610dc21a811d25d22a9a225c809101e302c4058c0f08822ffc388873f006e1a2c3438437086a12fc019844b023a3334553808b25d204bc580444b8e7e00dc343868b097e112c371c0331012203c605880b181e11045ff87110e7e00dc3458437086a01cc0389271023633ec5948aa7017e300c23881588897005c39f80370d0e1a2c25f8033101228cc00644418e7e00dc4048a330d161a1c340844108924994286851700ee005c22644419012203c605880d181a11045a986d1070e1cfc01b880b181e28cc3ff868b0d0e1a0460287630bbe187c3e18953103623d42258713172a163c21d850d0a2e12fc03b80ad089b00cc006444b90162024607880d181a30143b1880f181611045a986d11b4236ac35592e088831cfc01b880d10161a2c34384350862113490e8dab08821b3426382890892112c1ab878a8883113490e8dab0d161a046d086e325c211242208516a5c3203440592d78eb21e02220c44d049613ac39f803709021a2c34386810b0a11249328d7f0a1a110403b88c711922044409887b10524b5c4048a3325bf005c00652d78e7e1204404802f006a11cc0218cfb1a9e300c060822ea43b1cfc01b8809101a30344058c0f14661a2c3438681086e10d421887630eca30145f1844924ca04c42868517002e01dc006802f006a046c93b80b0889b1cfc01b8809101a30344078c0b1016303c519868b0d0e1a04218871325c22e549618aa7089a143428b84c7097e01dc04380ad015e1b345808c0725661d945f1921d24ed301e404880d181a28cc2ec8c0708ea0032959c80b1012303c1e78627101e302c2ae831503e6203460687ff086e4aca969c80b1012303c1e78627101e302c2ae831503e6203460687ff086e1d8c2ef92b38f86254c4aa881b103a2164421890b0366040c3388173039a02ec9388b28889b20244058c0f25c2203460687ff0876112460287630bbe187c22686cd0f86254c40d88f50b1d11364058809181e11344078c0b0e7e00dc3898b9514661a2c3438435086210ac2628287006a1b2c12482ef25be0b4239fc809101a30344078c0b1016303c3458687086a10c439f86cd0da22d4c9598c9f098e0a2438987110d6a2e545ff821308922f8c3c5876519454ace404880f18162034606873f0da22d4c96992d700c60144030805b15aa2a9c0f885e70aba4acc5ff92e725d320244078c0b1016303c3888a330d0210dc21a842b199a022c0468b01172a071c94f82d0a56720244078c0b101a303439f86d116a60184553806315aa016c02892d725a628cc3458681086e10ac97485170a26112422592eb25662e540448b0125df071c976c08100194ace404880f1816203460686d116a6202c21a842b05aa4acc109878aa5d7202c4048c0f101a30346028763101e302c21a842b199a333c389878b172a084c16a52e99012203c605855d101a30342f381f125cf021c972c10725c7210c96ac81d25a3213c0b0473f9012203c605880b181e1a2c340873f0e261c445ca8bff25c24b549688517010e02ac0578aa7160207cc18a8627079e4b3c420881b10b206d2970c809101e302c4058c0f0e222ffc3898b95101a30345198435086210ac1c3838907064b5c5a98ad517c6084c93b812705aa00c496fc0a100194b56404880d181a30142ef880b181e1d8c4078c0b0e7e1c445ff8713172a1ffc21a842b0f86255440e884325aa32749618ca3154e1aac18a878b0f024b3c34f82d504261bba96ac809101a303460285df1016303c3b187ff0f86256440f888712aa2074421880f18161cfc3888bff0e262e543458681086a10ac96992cf0a2e0b5422584b704063694130878b04262d4a967c08701562a9c0f992ce8e7f20244068c0d101e302c4058c0f0ffe327c969873f126a20744aa92d725aa30143b185df0f854b56404880d181a327c96b8da1095a12dc6bf8d8b0902161496a85d925bb11b496dc44525b3463446952d7870e0e245a9806315a94b5664f8809101e302c969873f126a20744aa884f18f62034606880b181e1ffc3e1876517c6) (ReplayFast.packedGroup 6 0x84c5f48383181b07bc9124b35869600644048a63101631644078c53014e2ecc3898dab11571acc8fc41cb9012202c62c880f18a6072c1098bb30e260d5c6d541cb901e2024629855d062a07cc1a580870406203462b880b18b21ffc5f483c9070621f456f834f115222ac40d881d108222ec42d81030832072c9538b0c839702ec406880b101210dc0db812524e21e1459a81cb1a3121f6406880918ae179c1c1880b18b20f240f98203069e22a440d92cc8697080c406880918ae203c629843508560d2c36786d1186a2db443e8ab9181a07cc90e82d104262fa4406880918ae0e0c4058c590792203c62986d116da1b3c61a834f1152206c4269277006e018c56f92a98bce058a93bc6cd0d161a1c21a8431098a0a1c365915d8e06457291ac68b0d0e10d42188051246948766068809101e314c531880b18b22ecc3898dab18fb1acc1ab801d04513036404880d18ae203c629834b0d9e30d43688b6d10fa2ae44058c590eca1d8c5f48c49042608645d9893502622c3243ec68b086e10d4030811c869720344048c57101631644078c5306962fa46068c7d042621f45d98b0d0e2636ac0988763189131f66d4866b10121abc4068c57101631644078c530dee1bbc24086bb18fa1d8c624843108460dcc2208d75243a353c1b08daca43b1d7c3b187070d26245440888c7087e354c8b2c59f1a89354e1b08db898fb36a440786af101a1bbc60688d51add3036404834b06ae2fa243ec80906962fa46d4880b18b2203c629868b086e10d4109821904fa2ecc08e8935157119ae357880f101a1afc13486ee869736a4357880d1012315c4058c59101e10c4211833f0eca0d2c6d587831ada1a7c3ab86ef1b5a09a41f7c87d1a9d0d2e40688091016316419f8da90d5e203c629843108461c1c1a587830d3e1d3c3ab86ef0dda09a41b984410d26120419f880b101a1e142c289151022231c21f832d0b5235921a5c809101631644068c5707060f243b282030ffe0fbc1a588a91156206c40e895312ce1f0c33587e287df36a4406880918ae202c62c8765101e314c38388d507de1a4c3aa91871b61235621884230d7e1aec6a98db110fb0dcc409c36108810fbe48b881311aa21f448a8811118e20344048c57101631643b28c7d079236a4357880f18a61a2c21b84350dde1bb4125827d04d2120408e8d53157208cc11a831508860fbc6c0846d09423632605c76517d1301e6b5811f1a253016349916509a5300e016800c97f7110c5f1d1eb04152e56406880918ae202c62c87650ec62fa4624813102562c3456f81ef0c4e0f3c0da85e70712058c4b2c85912ca21325a9c81f126d2c06016811a95ab179c965421d886a10ac56a821d001e0b5256ac68b086e10d4215800d154e084c0348099023201ec1684aa7886a10ac16a8075059924d60d382a70e26022405c8ccc91df203c40686ef00c61bb237bc6f70d2a1bd23c5cc971926121c64e47858f161a643c248798032003239fc021002a0a2239ec43508620a04143801322f91106404880f181611045fd8559101a3034367880b181e1cf45ca87130ffe0c3c3a28935103a213c4778ad5071207c42f1815e8e7b20244778ad50e7e203c605880d181a11045fd86cf1016303c519868b086e10d4218842b10f21d945f18aa717fe1c446d08b01059a0b54099813100ea1cf400680b3006e00fc08d8b53005a49da580c80f101a087c10986f68e7b20244078c0b1016303c388880d181a11045fd86cf11de2b541c485e30ab21ffc39e81f125aa24d2553c809101a30344778ad5071207c42208bfb0bc6203c6058b01180602ac553831525c64b3a601cb0110122034606880b181e21e43b28be311de2b541c4880f181611045fd86cf0bc615643458681086a10ac28b82d50876080c109849b16a6238c189826112ab208c44548799012203460688ef15aa0e2443c880f181611045fd86cf0bc615644058c0f0ffe1a2c3408dab0f861c444ac8bff103e2384580849b12aa10ec28b4b01901223bc56a844117f600dc01d92c3154d23be39f8809101e302c4068c0d08822fec36785e31016303c3ff843508563014601812b024a2f8c58083c907061f0c477895305aa206c101926c98071cfc404880d181a202c6018c0e980b21e439f8809101e302c4068c0d1016303c5ca87131b56300e3b2812b17c521e639f8809101e302c4068c0d08822fec36785591016303c3ff875d10f21aac376869f0f06300c5ca830f0e260f343a289331036258c3f3862702622c02601c8790d562034405880f08821bb434f87830d7e1bdc3ae873f101210d4218842b24ee084c01b82d5258e25560438809101e302c4068c0d08822fec36785e30ab21ffc1c487c312aa207447781f110862c040538aa7062a041a477c0871012203c605880d181a11045fd86cf0bc6202c60787ff25964acc3888aa701562ffa43cc75d0e7e1614404880f18162034606844117f61b3c2f1880b181e1a2c3408da10e261c445ca8bff11de145c04380ab015e2a9c58092b3070e0e0c5a98be3042621e2477c5a90e7f20244078c0b101a30342208bfb0d9e202c6078c050ec61cfc00f845f245e1ac46d2473f90162024607880d181a30143b1880f181611045fd86cf14661a2c340843108962ffc286851700ee021c39f86e31b561c4c5ca80ab015a))) (q (ReplayFast.packedGroup 6 0x20244068c75101e31cc3458687097e1d145718c4495e32034405880918ea1e5c6344abd901a202c43ec78302621e02225c02508951f8638a8bc28897112c27e80090002203c406880b0d161a1c21a84310fc20d5c3598783044e00cc018869f050e12fc37647e1800e000402887e101661b8a3f0c809101e2ca2371c80b1012203c639868b086e10d4215811d05aa2afc5e1808d0e2a3332225c4fd00021d74028880f101a20243458687086e10d421887e1026e04f40188357004a09fc019802b028e051425f811b08821b8c5788c711886112c63047e189fa000402887e1026a009443e41cb901e20240e5487d80620024000880f101a202c3458687086e10d4019802b028e051425f811b08822af4355887c957b1a1c34584bf0eba2034404843124662bc46218b79157a00f43c54af18d0e1a2c25f880f10120df4578878b15c62dd401e8aba95e3203c40487ff18822d945848c3d0e221b442ec92ca8fc313f43ae805106ae1dfc095802500621f82571c6cf0f1635f456ac4891b112b1e407880d0d0e1a2c25f86f71012310c5718b79007e1e2a3f0c80f101a1a2c3438435086209fc3f092c5098d1f86218843504fe203c40688090dee11d438887e118862b8c5bc86d305751f86218843504fe11d4407880d0dee20243ff87e116ca2c2456e83870da22b523f0c431086a09fc40487ff0bc61b3c6998d4d193a09445788ac707124b2a23ac80f101a1bdc4048c7115c22dd462086d5057700fc64e41cb8e221c5c5df4051901e2034405880918a6316453181cb05761f8455c8c0b0e262ecc55384750d5613f400680510dee1bbc34f91b30f061e040258131016501463458687086a10c458080b30e8a0144918827e8e8b1aac407880d10161b8c37681310e8930d6407880d0d161a1c21a843104fe12fc35f86ec89fb16a427e4be990a6057a580c68b086e10d42188049160209fa23ac80f1012314c4058c5918161c4c15d86cd0396203462b87ff086210ac1ac8be90eca0e0c69b8475049648e4624859f1b022f8c22348d586e21ec23c8c031001911d6406880918ae202c62c81cb086210ac1ac8be90eca35bc15d88d5101e314c605871317662a9c3f08a630dee1bbc356879108ea00323c8c809039610c4215835917d2203462b880b18b21d9440782bb0dee12046298c0b1ade235437786ad1b02110c4638811122a1a6438387ad189636c43c8869288eb1a2c3438475004a12fa605c1cb101a202462b880b18b210c42158c3506b2302c6d54c35986a092c15d880f101a1aac377869f234d30d60e58d35057620244068c571016316461a8c490ec636ac3c284fd0dc60cfc6bf848118f72c342214c35839634d4404880d18ae202c62c8585186a35fc5b687650b4236aa61ac1cb101a202462b880b18b230d45f487650b5236aa61ac431085648aa5cac4b708b92db62238b0da3d6083256fc80f101a1afc13986ee95731f840e5880914c6202c62c880f18a61a0421b843508560b545d987130e6a2b7c55c8935161a071c03f800d004a1f840e5880f1012314c4058c59085610d416a8bb30e261cd4340843715be2ae449a8b0d038e01fc531800d199a34d42188c9f01e633ec016827f1a9e09445b64adf8396203c4048c5310163164215843505aa2ecc38987350fc2298c3458437023a0464424c07b22f91f860e58809101631644078c53086a10ac3f0801705aa2ecc3898011193d210641188488fc3005c01b8431086a072c40487e116da09fc001800114c6202c62c880f18a61a2c340843708560b5408e8bb315721c4c39a8ccd011203cc5868cfb038e0bb414e818b01c91f8601b81cb1012202c62c880f18a61a2c21b84350856005c16a811d17662ae43898d35199a08140448be9025a2c3215dc1cb101a202462b880f18a610d421582bb05aa1f845b686d110824a3c00780a3186a327401e8ab8908320344048c57101e314c3f08b6d0da2072c69982bb154e298c00680311a9a09440128c9c8fc3072c15d8aa7085610d416a880914c610c41448281004e0d2e007800c8577072c4048a63101a315c4058c59101e314c3408437086a10c42158bb30e26368436786d1186a2db491a8289006e018402d8ab9126a2c3415d8735253e071a15dc80f1012314c55c855d101631645d9871318f60f3418787ff010e2e5408388411036258c3f041cb9012298c4068c57101631644078c53069600640e58b6d0da20aec5d982250e261abc6d04897a2ea1a4a15dc80d1012315c4078c5303962db43688da9101a0aec10f880f03964afa15dc80d1012315c4078c5303962db4368834b0032298c4058c5917d2089c3b286b30d5e36920e5c34b010e080c404880d18ae202c62c880f18a61ffc0e58c350bc6156436782bb1766084c5f4876507920e0c3e18953103649b243ec6ed0e8b1a7c3c142bb861e1c4c1e682bb0e8a481444b41cb8696021c1018809101631644078c53039600dc0308ab903e60c542ae81071082206c44b887d17d2084c5d98713079a0aea43ec8090396018c56f80611572203462b880b18b21d9443e41cb86960064404880d18ae202c62c81cb0eca1d8c5f48c4904262cd609880b98d1610dc21a80b9016e01c408d41cb869600640438203101a202462b880b18b21a2c21b843503962ae408d8071166a2c3405b8627079e) (q (ReplayFast.packedGroup 6 0x27c40d8b13026e189c2d48c569b432034405859d25ad362e4ab884e9b071a2c21b843501b6046a6b7c101101e202453e8d6990264b7a6afcb130c4e1f844b2815e9a6f22f420c4813886e01c44094c5b8202203c4048a7d002e00344078809086e10d4211807500e201cc69b82ff24e22f7459c80bd1576026c04c80510266357c62d8d4e9a6f01c46824d358d5a1bb266ec80f10121b0c92b4c5b901e202421a842301760b7417f8bdc82030404015868b086e10d4012811a82030094080423d901e202434592470e650406080880f0d1610d4218803319ba00ac68c8287047608f49238c5a9a33203c4068809086a10c435c86ed0d2e1abc930872e99bb00ac407810100661a1c34584bf246a1b7c00380010cf210d4218842318b6151c923850504760bfc05a82c304fd316e0808809101e1ccc2abc80f101210d4211823b05fe11d6381872c820320244078abb000e000407f8ae103e2021c53e8b7500720c44012847519ba207442181070202154405d8c5b2492155a66ec039101220344078c710712179c0f892d0997f07c49724be9909e255c421482183e2256c4108be8904b317c0988bea8aaf2024407868b086a10dc08d8abb0d0e19e42a8855b0aae316c62080510a8e141425f40ff810e202c404880f18e6203463887ff0d1610dc21a8825027e00940a281470056337459c84410f62319c08d8b1303da0df41f885d90c9a1e5c55d8627079e482c93980ff194920960438017101e202453e880b18e62034638868b0d0210dc006807500e201cc03b8cbf24e22c4c59c81ef0c4e1f8442d881d11ee31ac4128d19088202e40a4850d18ce10ec2d485d90b1e317a635c80b1012203c639880d18e21d8c3b28c5f02562faa412c80b1012203c63983cf0c4e07bc340867907e234d40d98857104a218c0e986470c2231aa69ac809101e10ac2118d34915f25b44574d199012203c21b9271167210ac2118d191a6b05dc1d78c2899bb202c404880f18e6203463881251766317c3b18809101a203c6388145028e11043d88c670f2e36c265fc80b1012203c639880d18e2027c04e805101722efc092871718be1d8c6d54c9f8e2e36aa649d23f0365318640788090d161a0421b84350856143c26e807d0102136c6358119038e49c462d8abb16262ce405f817919b9315e345868110b21f84043851698a7256c625c91110a5300e03e8c0296531b4c5944c0b83fa00323f0c3cf03691e2e3f0878b1af2123c6be4b65901e202460586cf16c9302e40788091816310261ec4350862493a61bc681086e10ac97781369753213c4ab890a903f207c42249039046240a4b1c96d10c520be068800c90232394408882f01291d16041800c88970594572430f803e49ba05cc051101e203440588090ffe1a2c343875d089613f405c80110b421e141ab92b70d561d146bf8da1187a362c25e8487186e3104622861d0aaa0c3c15d8ba8861f0c3c1e687e712c6206c4998740987b4adc34c85a115ab171c2bf47458b42202c406878506ae13f405c801108961d140284ac782c625940da494992be2522553c4370492054406e8aa6957b10dc23f815301be2a9e0c49270902701cc938474582660aee21a842b154e0b34100800c839705940ab40b980a202e410382bb0fc21a1c34584bf0396081c406880b086a10c456387448fc31e2c2498ad4857702e410386870d1612fc0288c931af235f424781cb1afd081e343868b097e203c406880b0d561bdc3768c350d3e4a020e5c80f101620246228711188102e62258051101e203440584350862108c15d86ab0d7a1bbc376924d0902312c05c82070f061d5c6c181cb0cd60dcc4098d44839735fc0998431086a49340e5420780a2112c15d86ab0d7a203c40686ef0dda12042188435249a02e46bf813306ae072e6298017187904ce407880b1012072c3f08c72817310c421a924d04961aac2258051101a202c404868b086e1d643c18781157a0cfc1ab85850266003455380b9023a314c69a8ccd040e023c0468a8898a710d421582d503961b8a625cd65089601446b684fb09e632fc6b48c49802e2b8e03b800c840f081c20ad1eb08890fbe6b68dad0862108c1f742bb88961d74028880d101620243ff868b0d0e131c15d8bb315c61d146258357024e04ac624871118ea311458b86e318c61b3c0f78087087a1052625c80d101620243c28129160231243888715150630f45e14c49901e202c4048c7314fa072c61ecaa700191d163458687098e203c40688090e8a36846388c4116cb1b545ba4b0183fa1acc1134ae3886a10c4406880b158f0a241ab85a10f090aee3408437086a10c421582bb249a0a241ab801d0d6608a40068135013a0b4403f81c685771a2c34384c7101a202c40484750e8a1c4463a8c4515ca2dec36782ba8e8b1a2c34384c7101a20246d08d7f193e124c6058c4288970144404868b0d0e10d421884fd089600945808745098e2ecc5638035050e11d43888da11afe327c6a7825909262d92563c4fd004a1d142258bb31602014421a8431158e00c41434ac78d161a1c263880908ea2b1c3888ae31b42302e3688b6497672034405812502461e12594c03d19391d1627e844b004a1a2c3438745006612fa580c03316012c264058809101a31d44078c730d161a1c2638c450d9e00ec64e4b019016) (ReplayFast.packedGroup 6 0x4cc093430d82fe05dc59b412d886a10ac1684127901210d42158ccd05a2049c544808f1535049e045808d15f103fe6a68da706c235aa025c42b01fe1a0421b8809101e012c589812d0172049c00881c714fa1a2c186800d0102144a186c025024d04b60938025085603fc34084371012203c0258b13024e00441a781c714fa00340a28daa824f0d3c07f8127061a333a093c12701fe1a04405880d0d1604b43c284118b52145a096c809101e012c58980ff0d0204b45d9812714fa1a2c0988411006630dc2894411901e202407f868100962c4c0988c5f18ae04b44068c7117662b841c485e7024e0d3c3ff868b0d0e145c21d86b10b1e117c47a84c510361b344a987c2825b2034405812d025e1e12186c1271012203c3458435086e03fc08e8abb069e1a0465180f319fe0c3400f8516861b2024407843701fe1a04215804b1626071c03c8a7d2305049e07f84371012203c05c834f199e1a2c21a811d1576328c0798cff061a049a1a7c809101e012c589880b18e6203463887630eca2092186c68101fe10ac21b8809101e012c58981c700f229f421a82d5003a460a093c05101fe203c4048bbf0266470a080c133199903e605f8cfa81eb10ac21a82cb00a204cc39a404b81ea206c42c8101024e202440780ff085610d402582d5177e1a0434580f90a2629f421b808905660adc55d8d27023a020c8ec41279012203c07f842b086a012c16a8bbf0d021a2c07c851314fa10dc66687350112020c55d91d9023903e602580ff101e202421a842b00a20b545df8133011e3332025c12701ea206c47a880b1012203c639862701fe2034638868b0d02012c28b843b0892317c3b1922c80972024407880b18e603e409380f51036014400988590c4e07bc07f8a7d0d1610dc21a842b0fc2022c0478abb177e046402582d100f60032093c0f9002603d440d88f5101620244078c730c4e03fc4068c710d161a0462085e3024e317c3b1829b0a2e014421e858e85371ad422f41458d161a0421a842b00fe0204168851302660142093c0f90026080c07a881b115221644058809101e31cc1e7862703de03fc53e880d18e21a2c21b84350856108c3f081b102e605145f5812715760464011829b04ce09f439e807b019a0ebc5638b38853704ac03541b580fa0032093c80f101203c40448127177d05163b28383069d049e0098213025601ba07cc80f101203d440d80f918be2164404880f0d1610d421b80ff023a2aec4058c730c4e07bc34087e101162ae42cf851681f32024407868b086a10dc07f811d157623d442c880b18e6189c0f7880d18e21a043b185df0fc2163c045843b01f10406404880f101631cc07dc3cf0c4e03da07cc517157103de0f781b481eb202440781ef101a31c442680f515c2179c1c4815e81eb03fc404880f0d1610dc21a80f51576059408e40f5901220344078c710202319c2ec890910ca202c639862703de03fc3ff80f508220df4220814102ca2ce4326867103ae03ec07b8c8481eb254c404880f01ea2fac4068c710202319c2ec80f9121222ec432880b18e60f3c31381ef01fe29f43ff842b084610646358165024e1efc3cb84410282051459c800d0c9a0fd41f5867117ba30a414d83af02e630340e880fb19090c0e0cb800c81f3203c404841706220c345ba8bbf101220344078c710ffe31ac0b280f90f850406404880f01ea2fac4a988bb101631cc1e781ef01fe203463887ff0d1610dc21a814302922ce4220837d07e2106463581650256047462f8abb0bbe0c4418687c316ea2efc07cc6cd187903d645d8865109a202c404880f18e60f3c0f780ff101a31c43ff868b086e10d41c1810115c20c0c33485d918ce050c0a48b3908820fc420c81d70176046455d80f501f1316e0a3800c81eb203c404841301ea075c0a18b3881f32024407880d18e20c0c2f18c410bb2319c334884d02022b841c188bb10ca202c63983cf03de03fc3ff814302922ce422083f10832075c18880f916ea018c6424c0d921221944058809101e31cc31381ef01fe203463887ff0d1610dc21a87970882050459c864d0ce2074405d80f702322aea181c809101a203c6388383101631cc3b287ff12a61f0c426810115c20c0c3668809101a203c638833f034e03fc53e868b086e10d42188165023a2aec0458ab9181a2d941438289006200748db800d0b3e3182606c68b0d0e131c00f844902790c0e3668809101a203c6388383101631cc3b283cf0c4e03fc21a8431181a05941018c850512096c5ba4101870607bc2f3815e81ff202c404880f18e62034638808701fe2b840f885e70712357c404880f002e040453e800d101620244078c73101a31c41818beb0eca027404f8bbf00a202e464f4ac782ee30a2443c8511272221a40ec1f1158d0c0e404880f060620745ba4c57901620244078c730c4e187c589813118bd207600b8809101e35bc59c8101101a31c407f8ae10712179c0f88a7d101631cc3ff842b0846057c006884f00ea01cc40e83af117a30a41e183eb08320c441858abb01322efa181c809101e35bc59c8c5b0202203463880ff15c20e242f381f1101631cc3ff843118ae488c5df83cd02be05444278239103a2f7445e83f50606106262bc0b9002e0404404880d101e31c407f8ae10712179c0f88a7d101631cc0af800d109a)))) (q (q (ReplayFast.packedGroup 6 0x1a2c21a843700ae046c55f804b0cf201dc04e809f0a8e2f0c62c8c5d0e2a03e202bc80b1012203463a804b006e015c36786d1188a2dec0e6806300c22b9455f81f10712179c2ae92e51012202c025880d18ea015c3678c450da22dec0308abf00c6016c34586870d9a12f40e6803708e602e4043804b0aba202c404880d18ea2b942f3838903e22a0c3ff816310a6244449d8741028a2c5c47a808b1786316410984490275051621b86810856071c0a2800c8173021c02588091016203463a80570d9e31143688b7b00c22afc2ae806315ca179c1c481f100b61a2c34386cd097a073401b8473150610dc34086790856058c42789571086041405c800d026e30dc0e3854703122ae462e40b9810e202c4048a83086e1a0421a842b08923164045808d162e2f0c0e3929f0595015e4058809101a31d40b080b902c2073422584b70cda20244058057157e07cc01b82071222211c083866f127a23144458853101a31d424c8b7b00c64aa4572466f80961ffc3a14499810e202c404868b0d0210d421582610406145c16a8c59011a2f0a103c1610cda073402587ff15c1015e0b0803708e6202c404880d18ea10dc345843500ae0464030805f16f62b941c388091016081c62c880d18ea179c0438a83001a025c04c8b171786189424c42079016202454182068cdb00dc4058809101a31d402584370d1610d4337866d0aba155455f8c590232018402f80ab0152021c5bd8ae517862c5c1c3849987962072225c161039a012c40588090ffe10dc34586870cf210d425e844b0e8615742a78555157e317462c81190a0a151a225c0371016202449b89390896214463c880b1012203463a831387124aa20e6c04b10162024189831516f6018455f416190162024225880b101220342398a83101e056c0b086f704e6217a0b0c80b1012203463a87ff071231142f1803703e20584025855910aa2314471849912262a0c21b868b0cf2108c67988630ce207342908b3d18ba07a42a380810c1e1c048ec84e6839b33cc40588090d1619e43288647039a31746368d130c1e151a431c04b101620246228559006e203463a85e303e20e240b08855118a238c24d815b08e62a0c21b868b086a0044033800d0232026c03b8c5909e2365242fc01100ce00343458435086e046440788090cf2108c03b80750ee7151c17f873288eb3384239880b10122a0c00682bb178633ec15b82b1195601d46734473804a00cc025880b1012203463a8473188a1b3c345867908ea33cc6c487731b2a151c28f8c5c88eb11cc23a47739012202c3458435086e046c55f804b101a31d42398c450d9e00046798c9d15361e2c07986b508ba14146654475901e203468c86f688e7203c40588090d161a1c33c8773157e11d428c84730a8e009426286b9248e0b5c3b9880f101a1a2c34384350862108c26284bf0d5a1bbc11d827f05fe217c43188ab23b632340798cb49157325c0798cc690c7000400382c30a0a02d242fccef23b6339223ac809101e1a2c34380250066131442292890d7211d2422c809101e1cca41fc93b0fc324444234773886e1a2c21a91a48eaf0c542ae81028cd307c40b04411901a202435d87ac840f026c00640b9870e0e245bd806315c902be405880915061a2c34080b9015e4adc34a86970d321ac43348c490a1902be057880b10122a0c00088ab0822203421b868b086a00ac012803302362afc54d86ab2556081a208c80f101a202c40484370d1610d4218869f0d3200cc01580250062046c13f8abf0dde2a6a057c0af01721a2c3408411015e1f8497046df80220032057c0b9101620245418017014202bc006440f8eae1aac0d7c6bb0d5102be05c840f0a0a012c404880b01562afc2ae8315015e2c5c00b8087101a31d4541843508561b7c264804b0aba07cc4058809101a31d409f8b3d0ee6317426c8c6d0c3605e40d78861118a244c93a814718d11dce025855d062a07cc05f8651020620fc4b688f10a451b7e5728135026e0e242f383570efe1dcc65f82cd006e00e401d870516122dec62286df0d51103e0258809101602e40558abf0aba0c540578b170142005c043875d101a31d454187ff15f2217c0b992df15761b34355802b081e31740d68b3d027e2134572440f901e203434586790a8e1ae423986ec835b07cc05f8651020620fc422896d1272218c42e81d5081e06b242fc85f158d2be6406880b0d161a041ab850d0b521e1242fc80b10122be46368a83086e19e421186cd001a217c59e802b03d12be634086790c21217e025855d062a07cc3ff861b02f206bc42f8aed92222b8649d8742958f202c4048a83001a2aee019802515352ae605f8b3c9537012c40588090d161a1c21a8431051213145bd8b2918892a26353800c94fb171c0a941018202014247ac04b101620243898089162d22ee00a84a308b922a6340851690cb1ac46d0485983fa4752426c1f10712179c0af8c530f851f9e31383cf0fce06c44b488259222217a411c6bd098d206e407880d0d7a1bba22ac4550a2d19a634586810cd21aa2186c30d16222c140c28aec861b0c345968179184d1f8621a842b0d660b52334c6b10a2d163e3ac916a882f348c6b183a71ae90d3e411886c81a301ec03e868b0d0210dc21a851300a2049c099811d01a2365c666847b09ea128c6bf412780a2) (q (ReplayFast.packedGroup 6 0x10ac211807900f60ebc6898d5d074e30b2050c057101620244068c751506012c21a843108560a245bd86d11a66007c0068c6500f6332c1658d5d055e2f0a02bc80b1012203463a804b086a10c402b80a101f202bc0a28cf30d9e1b446228b7b09460a220a2c80f101a1af4099c4a11a6902be07c8057015e202c404880d18ea10dc3458435017219bc0a28abf023612b409940b98d8e02e20a2c0f90142051423a8585014203e46708ceb101620240088017025204bc6448cab15ca2c5c01d80390112081e5f18444828b02bc07c8cff0142202c404880d18ea10c42158c630ece0d645f640f980ae11cc40588091506203421b868b0cf210d421180f9028a12b408d8abf040e0aec0f481430282303c3d88af1194a03cc66a8411802e4a4a15dc0a100ae03e40a284ad094210dc404880b0d1610d408d8abf08e62a0c3408423167a02f405f8be118ba0aec17f85350a1a316437183ef802e0c4e03a800c8577202c4048b3d01f2015c3458435086e0514256811b157e02fc62e847118d219344068c750bb202842508431040e11cc0ac80bd17c2012c2ae81f3015e2a0c3ff8681085608e41ac881b17da1a642bf8129024a003415d8b170b062f0c1e384df011249cc286862518b1081e4058809101a31d457285e70712015c07c8145095a012c3458435086e046c55f855d062a07cc36687ff02be2bb44294195802e04ea0a2c0f9101620244068c75009606543688b7b009611cc050843508620a2402d8057094620244058061157e07343368037101a31d40318ae50bce0e2465f81450ffe07cc0b1849910a5065605080af1b4a34cc4058809086210ac1ac8d6b068a2fb2099c0570d7a11cc2e3847c814303e4225815b0626015c057880b1012203463a880f0902065405086bd0d5e1284377824b040e33fc6758045105a22dc4688443088a1d9c5f682130b8e104409983ee840f203c05086af101a015c35e86ef09420654240844b02b611cc40588091506007400683130d1610d421b820702362afc101842301e620744098075167a0bfc05e8be0903b092c057880b1012203463a84310846330c6678045105a22dc4688443088a13ac3b38101244e2fb2050c195089611cc40588091506007400683130d1610d421b820702362afc4068c7500961a1c21884c7050e1ad45bd8227044a1b440958cf308c203cc0508cca832b112c239880b10122a0c00e800d0626012c3458435086e081c08d8abf0aba07cc02b80af101a31d43ff86870cf2108c33584c7103a11c463485d9108a07a40c481950282065c58b8c2d0f6231b41e0866f01e649e2422c6b50cd6112c239880b10122a0c00e800d06261a2c21a8437040e046c55f80af101a31d40258b3d02b20dc433780f3017a2f8411c8b7b044e0894368812b19960284230481d8cd6015c365844b1012202c3458435086e081c08d8abf08e602bc4068c7518ba11fc0a185d1167a02fc337ccff19e61eec680444b88e6202c4048a83003a0034189868b086a10dc103811b157e015c33c842315ca00ec01c8c4516f6112c365826916122074238884504720544553866e903b1a2c21a8437023619e42118153157a19be0f48813026e04d403f8449187a049a225c80910161a2c21a8437040e046c55f81f3101a31d42f3838902be214c488893b062600e45bd804b0aba0c543ff8431050e1b343a14313840e015c189866b0626171c40588090862108c2088ca515e20dcc60744118eb61042189c0af1946202c404880d18ea012c21a8431193a1b443dd8b7b194a0a1c2e888d4840f080c4058809101a31d4025803701f20734189806100be2dec57286d1070e081c0f885e7110e058a189c0f900ae128c33681cd006e0074239880b1012203463a804b0ffe2afc0f983130da22dec0318ae50712179c2254499922224ec3a0444b82c632fc429891112761d040a2c08710162024541868b0d02051428b8b1701163162189c80910162afc0f980f90cda073401b8203101a31d402587ff0e8624dc49e8939118a2144445820716f6018c1898ae4840f0e1c13041ad80fe216207cc05708e603e4361847c81f3171c02b40b98eb6462a02bc0f91012202c3458435086e015c08d8abf101e20340d68a9b0d5a081c35f86ed101e2024405868b086a10dc02b811b157e06b454d80f90d5a203410386bf0dde1b3421d80b90096157418a81f318ea1ffc343842b047a45743a18239059624dc6078bc312720df407a895910a223e49328c630bbe1f0c3b38bed02be162c572862102462c5a103c0f91012202c3458435086e015c08d8abf15361ab4407880d086209fc95f41ad835a2024405868b086a015c2398a83101e1a1c33c8423040e131433586b9047a0bfc381872d0e8a151a103c0b91012202c3458435086e015c08d8abf101a31d40258c450d9e081c6798c9d01e6332a103c0f90d6a203c40691d681f302e4404880b0d16015c407880d0d0e12fc07c8c450f161abc8eb41ad8172015c00f8161803a03e6345880b10121a0428b86e318b102e6239880b10122a0c05c8d69167902e6239880b10122a0c00b8ae31016202405c8b17010e012c3458435086e015c08d8abf0aba0c5434086790a8e31740d6817302f2184463640b988e6202c4048a8301f22cf405c92de81f311cc4058809150635a205cc8091016) (ReplayFast.packedGroup 6 0x19e440788090f1a1ccc2a386a1054a10ac21183b30c1e139c6a68d4908620dcc15086811542245c55e88f10f2a2cb40a5800d16b602b428b4b2d8d3e160442780bb16b2203455a848722c92a86215842315420eca463c78d084610c41b9806f0d3e1a7494e860f1542160427385ab0b0a13ac48b8b1f1b1211bc469895d118e167c2238d7c963f23c458dc3611ae92c5e237879f11b22536498894c96270034094815296231e644784b0b80520032584c02700192a364068a8c960b092c8de4ab79aa635d2546ca8d156e2d243678b4495f301bc350843508620a0447c8286912b203444a8af895f7357416e8d4c95730ac414a48a989e646a23c5c0110f1522564068ab9112a22a255acb3117a602f455a484f8d8a213a57ccab918761b445b04af1841e21be34992a110dd236e46d823688ab1a2c340845495db457c4644ae5a546111a427c6c1109d2b8612c8ca6954f343c6b34a8d901e2034553421184a6084249ac02b1519213e2118d05109e01bc350869d08560bd415283b3084610c41b9806f0d4210dc3458435005607640a8800d126a039255cc80f15712b1e28c8abf85ae1cca55ec8f511a9218e407880d1016218a55dc89108dd2ae65b78895187123d6406880900962d9447a86d318852ade36886d317a52a9e5ec8b470daa2f42550c69f153b183c2c14a8d83b20562427c84f1a09246e48d8692926b005c029811c91e3203c406893518122fdc3688bf8909f1b1436084310856108c1d8837311e21b1421186c108620dcc21583b10d72105c6038a8d109e2a6e684811f1a852a3636286b900de1a84407880d17e62fd4368873d16952a0e03080e6909f1b0c36086c50d7201bc350802b001a1cf44278b5504a6096454183611a5a004c6474a839a72004c65249379a46047c6ba4935901e20345a78b510d9e2d3248fc6c30d72245e03786a10d161a1c25e84c5002a4712481d1bf046923e600991c491e300ac47848f5901a20245b28b7891e3076403786a1001a067409081508dc7203440486e311e21e543c98bc491e3202440686e308821e5c5eb48e18056076407748d58862108c1b980ff088122ae8f1823691531b3c5b8488ba37e08da443c91f0d2521b648b869290cb16ac237486398de2dcc36a8c3e909f01bc350868b0d0e12f48e984c4908b003c8e2481380361172096c6ff243101be09680bb108a358c001869d101e202c21b868b0d0210d421584230d8a204c037872900ee020426d84df0232071c16883b5109e217c16e886317962bec5e689351539218e09688450176204c040841690bf32d41598d4e909f10dc05d92711aaa0b745bf8b8116362df45c281851a2d04b6427812d10ca3412096c8450992204c038807901be21146b1885f108a04b2427c84f10c6219603e8d9e90c7211434e806e90a7121c221484f909e214c03c8071101e21146b188090e66037442fc42b08460ed442a84c90d0219e4308868b0a2633646918daf22da0acc5cc8185163d215666c84f71b5d214e26488451025213e42284c9086a10ac409807105a1212e4328db4908f2a8455b80c31519211603d807f010601d434586790d86151c68286810a26184421b92711b3e1a042158437038e33646918d911b5e147c27b8c47161605e4599481d989e31343898baa90371a4c8ba846a90271a74345867900de1b0c2a347e598662e9c3898c2e8efb2cbc558406f901e202421a84230e661cb436282fe80db01bc000806c82c707bc1c281628e870c8408c46e3978e2f7c5ea44c38ae20ca408d44c189821a14261466f87c61fba336c55f24b118962b3862b0d1d176e40387428b1715bc08c44a386121d0224cc77d0c661fb224bc29924cd11d61e787e488e7258c425444b802a1ab45ca42bb8ce619dc28941cd8bd619742b0868e835700ac072416183a6180c481886c8203176c0af40f5803a49a2057c7590b421602050c3890bce19c45d4815e80af015c050802301ea01ec405880915061b7a050c0570056202440580af01ea01ec0508a8302c20032057c05701ea01ec40588091506005c05740f580ae00ac07a801700ae01c408040f583560044340868b014203d4287805700fa06ac011810190162024541800c81eb015c0d580231016202454184370d0210d42158c5905a22f0c08080f5011e004c58b9283038d06ae4058809086e1a2c21a842b023a2afc0d582d11012202c62c8bc3011a04020d5c68b115202863408057003e06ac03c842b086e01c40e3868b086a028403d807d039a04743458681086a10ac1688513024d073635684b70a2611720d5c05710162024541918281a3220411a40a18142202c4048a83003e02be006802b00ad028605080570176202c404880d18ea012c21b868b0d0e1a04215807100f2071c58b81ef015e1b3c3688c4516f613140308037039a018c55f8ae50aba0e242f392e30209028621d8057101620244068c751506012c21b86810856118c01780d1188a156436785e3092e238449c88f9014231940068ccb00f2344c0e38b170356167c2c58c628143005401080a081f30bb415240d180ae00bc4058809101a31d4541804b086e1a0421a84310856128c050802101f21b445bd82870d963194006807900f6071c16880d081f3015c01784a30142008402b802f10162024541800d015f35ac02b880b1012))) (q (ReplayFast.packedGroup 6 0x2f36124824705ae092c1498bcba392082a5e3c2d7178b1ce43984bc390ee224c5ca4bbf89e62ece8cd84d2975320645cac20b05262e1612582d704892e0603991b88e7721b44a4879e85571cec155871a96f7243c4b94b798d6a11825bac6b50042118255ec033129707f44a54aa18a32134a4b6c51f08da4654269495f89a61204275845c92bb01cc0db81a292af13dc269494b80324a4a4a1c033252524fe28f846e927306dc00b813c92631d045a9890a82c307b40b041ef83de3502495c081154102860f880a08fcf07bc3f3491180de491a482c06f23b523160408abc82c717840b144a3900e128a426c805109904060f8810088eb200c23a455780de155a45bc80d24511f0e40287c28f8320143e041b383de06ca0d8c1ef03611fd640087f48fe720043f947bf900a1efa083c1f3020d040e0f9810282bf07c40af415d83e205723f1c8030fc51d0640387409137231444d4861918a2182435c91110d5229645b88a4906b22dc41a482d916e20b2419c905106520ae482882a91e724e447948999272226247ec95711f923de4ab88f6920325b448049239262250a490c94b125520c64a58830923b257c491482992be20a2489c95d127d24364ae89208d2724743494671922619c2485c90d0ce1242648586709183242433844199182106245fc8bf08312dc6407806f10121cb20e8c1ed03a1074e0f681d283ab07b40ea410583e604120ebc1ed03ad19b632b866c8933202c24c466f901619ba3a1c1fb0e85162e0fd858a8537008414d40f583fa03d224bc3d3092d1d5e0f9875691df01bc4774b6f80664a1a11ec06f04792d96037918a96c317c49324b5983ee49f25aac1f524f52d3e00c91fe9697007490d411d83f6047208bc1fb022d04560fd8114823707ec08d411983f604620e3c1f7038d0a7e100829e853b080414e4b498dfe1352122c1ff04891f7640687dc848f07fc123424983fe0922121c1ff04851f6e40687da8fb320343ec47d7901a1f5a3eac80d0fa908960fe8224844f07f4113422183fa0882111c1fd044508a60fe822883d307d40f442a384020a8a152c20105490a8610082a08ffb20243fe47ef90161fba3f6c80b0fd91fae40587ea8fd3202c3f444c383f6130a5a3ccdd01fd2d161ef923a967b020c90848bd8d8a45720e5c0250395097e12f8419117a22164ab888491871064338924311852cee1589166917310641d488b111712ce645c8418966f106446288c2966707640734b318d86150c017847e964f01c408480b4963f0a54198820e9637094c11a48e180f2238258ac4f308852bfe2c28444909308044244adf8cd601bc407880d0dde2b7c61a4afb8eb21aa257cd17310e12ade437820a922b24543494aa7803e003207cc20100f603e2550c4e9033203ba54ec5ff23412a6e96c846c951b0154072491fa32a135a48bc03102b123d610082ed005a092246ac2531a752256243884fa5b611aa37ad2d908851b8e0ec929a8883003c94940ff81fe10fe037918681ff01bc8ae80ff1aa910de243843e81ff03fc345880900de203c381872d0cf21cbc17a854701060b5c28c915d040210dc6c8806f23b61abc30786e309cd10de6c887030d162024037880f0e5a19e439782f50a8e03fc21b8699088216ac54e444180de202440787030e5e0b5c3968519156e22aa21bc68b101201bc40787030e5a19e439782f50a8e020c07f860f09ce0804354875922ba108c218837305ae14646ba8db91b5236d41b087bb11b63024406843508622d448ec828681ff01bc8ae8a9b01fe01bc404880f0e061cbc16b872d0a322a9c8ed869900de457407f82010d16202440787030e5a19e439782f50a8e1aa435786ad0dea10d4041929d054610ac42282d481ff01bc8c380fe84130d1410440ff80de45746aa8aa71a362254037915d1012203c381872f180e1a2c396867905ea151c0418201253a0a8c211843106e610dc93886870d0210d4215884f0b5611040e382c311aa0a0407f4441a53a203447a84410f262fd45938aff02ee348a47ad29d101a20241b087990f2e342c58a8c2b02ee2cea46ac6990a0a47342bc84e6912b346c03782010d16202440787030e5a19e439782f50a8e1aa48ae8c0701064a74151842308620dcc343884f0b56225435a821701fd22563458687086a10c414091ef01ff12f407f484f80de202440787030e5e0b5c3968519163622aa41ec8b7107920ee482883a8deb01bc407880d0d161a1c21a843104fe12fc37a46e3886a10c437191d904fd1ca600891c48dc701bc407880d0d161a1c37a86ef0d5a476425f40ff912a23d2037c6c50d722be403740ad802209fa037c6c500de02b436184350846213c05d82ff101e202421886b90d821ccc5988d4d15f6362407f83730a3222ac2d586e2815b1b0c037884f01761b34211843505fe245c5468d6305ba3552037c6c51aaa1b046dc869d109e108c05686c30d821ae439482d700de20342188373123e362446a80ff1542147c6ca8abd180d2a8655088aa923f108c360843106e6247c58f4b118f761e7a47fc8f3127223fa44acb11112902b60568b318d8236e2596c25904692af630784e8815b1ae40564aa18f263002478c1490271231e1618516815b1b0c037869d0d420a9442780bb101e202434586790e6614642a388c700de1a74345884f0176) (q (ReplayFast.packedGroup 6 0x482c95d405989021b3436786d510c6477c01a806f043a4acc12391db00ba016416b88bd085610d416687190d9a1b3c36a88630bc61a2c34092bb02e64b0c0c792450a262a6439ac73515ee349c1598cb095ef0ac415b8cb69533012c322880f10161ffc5de8a9915ee2eb430c81f30ab60f3c0458c92a58710ac21a82cd101e10c42118daf1a7635d46b192c505620a4c5c98ba122de0cdc48c52bb885610d4166880f0862108c1d78daf1a76358c20b82b117414ace24091df006a01bc0a4847c843b099c0098225043a089a937c0272565477e8ef86cd0d9e1b54431848100de2034404868b0d0236bc6cf922b1b224b142478ca7002a117427585130eb61aa43d685ab186a49ba8efc4810d9a48ac6dc92bb0f7616a46da47198d9e012c38c878f1b72477c38c52b38026099c035529b80264a6a431c80f086a10c40fe81ff0502279a38ccdaf0d9e120436692c52566218c48a89290e3213ac95492c6a5674b1436a86cf09021b3496184eb0e2e4acc96352a7910e1a4c40c88eb254d4b1e6cf84f31b094b1637d8d9ea587205c6cf52bb8d161a0422f84590036144a959c80f08ba2d6c9548b428aaf08f42a38556a55700cc23d52a98e7e1172953c80f10120a4c56384d6a543244c48a529f84260b3239fc43508621cfa94ec25304652dde240880d1016218c36986cf16ed4a6e1338224a51f008400652878ea21a4a940d18d1119459e37f916699131bfc64451f384a6082c8f98232924f47944934d978496365a644cc8909a50d2e014834aa4fb01bc4078809086a108c17f853d0e5949ee243881a8f371eec3cd5279a576110a93bc06f101e202429a872ca4eb22442354b118ea22c4256ac58515a91b7e01486dea4e7004442452718ea62452934d2691b692d965b28db8a4d31d44934526fa3023412936d26524d302e46dc52658eaa35d25e5cbcb052949860ec80e4a4b34b244605257a54611125edcbdb1125493e27591eea433134c4759218a48f174423f412d878604b2921c6ff180948fe95a820aa47721b448e86dca473053407651e7a3ce134a91ac82d11b948ce0ff802d18c925c65a98970a463099c9134843820a0e242f388431b1619a20cdc19b001948b62758c048ebf45bc3af8918a45736446c284871b5148a62d58cc2a44f009c122522591e625c2911c2af156d31be63782328e7b00b439e521b890e486a90ed2d908d5486e37a846aa4331d3c349521187221f6a905c31b0232110408d5205800e000c08c8117064a01aa901c1c707b604ea8ffc6290c2103768ec80e301ba13928fcc1e9005606d28f7c02108b947ae1ef82d0a3b700d412451d9881207a28ebc5f10bd211da36cc7bb0db1475620191d3871e0dca8e6c0ef01ce471618d811c8f3f1ee43cf51c381e2024a8dcc83511d946ce16e8b0482ff13540bf8094a3530acc8b451a786c208d28d2c5ab233716142bf5197823602d28c5c66503d131061538c40a30f17fc0574d1389e6344a675c4f319d545f678b811f1ea945d61ec8317087145b600e8224a2cb1b0c23d515d8f761b7263ec1fd18f91db63dd876c9b4f46241124b05960a369a6d6c56924b9369e11282a722cd369627b84f31da1368627b84f31d6d365e19f82269b2b246434988e9112221ca6a6c6bf1a99362678984891ba935f67a784891bb935be0b2813a9ad7480c3014d6986b608d26b3c51f09a5357e2448dfc9aa7158c23d4d4d84d209126a4c4931629350e15980929a830dcc0a84c89991223b269cc69508f531d625b8c7497a713cc5e94c9f8b8e327a69ac00f00d534ce1c887d89a5b14b4252847a92bf1b1412286e90e6121ce28f895e902b20544394d2385622f624afc95f08d5346e2798d1992321a4c47488cf1a271354684c5ff1a11343e2cf922e9a1716ac2364d098b0234062c2844699f7167422f4cf38c8e0582677c6ad094211725e9cc670d2614644678bd299d7134c28c8b6e99cf166c2c04be189022f82672c6f10dda33761cd87d899ab24a448a4ccf8bd615fa665d1af18f1331e2ce857e84e31afc1384abb8d26147c55d427184e20d941234cc3912211b265ac6bf05d209b412241bf833e07dc0df868e99571f643774bd992322f6448a4ca58496328e0188244993f00d46354c9d8886024c64bc83511a1323e23f847d191b14642408bb2991320641494c85893a11ea3d0c3610f4131e6128820a98eb00549174c6b8d7a31aa639c86b083131c62ff84d698df45841494c6d85ba08da485c8f3121531ae250847c98d3225c2364c6789e63012631d2a3162931862f687d898bf0d141074c5d8d5a1aa262cc165002201aa62bd18f09a5314e1b9838f02a5313e48c82dd22de0a4a626c48708d9312616e8292988f1e7c3cd880107e62dee5bd87f4988b05940354c43891e11b261dc0210d6a0a9c61d8c418496089261ec35b0496091a61dc4eb0e2a117424086da9873124c6fc4c378f761dba61ac51f232e134a616c48108d930ae03c8c2983b206aa613c5191809303e27b8c04981b15ac08d4c098bf604ea603c353045130063b4871c97f31b14174826304892fde285846097eb13dc5f9c0f301252fb61588bdc97d70cfc3c34be3891211b25efc56317bd2f86550847a97bf0c9c92e4bdd84b6082a5ecd16f235e2e525ebc83311252f5617d824497a711ec5e8c4810885) (ReplayFast.packedGroup 6 0x202c40e473d90aa10ac21a8b0505aa037434586810a26202434b806f101e1cb428c880d101610c42118b271b5e34ec66c86fb056e134c5d88baf0e7a2392593c727085610d458282d501ba1a2c3408513101e203421884230d9a36bc69d8cd9164e0adc45e8bad175e0a049484b058d6a2b845828b278d2e203c404806f0e5e0b5c39685191b5e358c66c8b1d85663222582c6b515c21acc404869700de203c396851901fe49a46d78af78df63012570c435086210ac2118ae109ee497c2798ae19afe13d46664acd89e62fea564c07501692a860078b269533082c26988eb10ed2a46437820c92db20344058c550e262eba488c4f518091f0e1c387c291ab243448a4879919e1112417c073102706dc05b47f389e61e2e22188cf0df61a4a3afd27701fd1cfe66a871c889b005c34d844c8e7b1d9495e405792421c6a025c04b0e22015a393cda90d5636d2311c0232505137e12880d088ab020430784e688a3020c151416181060a9206ec69701ba2dc2093c0770a0a139206ec69b101e202c34586810cf210d4215842301ba171c07f872707621144006808100fa01dc26d84df082e24440f4811924ce071c09381610e6a1ad407f87350d5e455c915845682c32e645d28af3173e2c74311864502f20fe40b0445181ba171c34b800308a215d4273801708a9114607f84510856108c1d88699101e203440584350862160430784d9082e1cf435586af06b20b3439f8b9b170e2e845d18b99174a1d9c3888daa8e7f03fc00b87348e7b455c3c5845781fe105c21584230762203c4058c15183230443888d17023e35b2228c42b08460ec434c880f0d1610d435a86ad08ae006c228873f16b600542c0811d0e6a183c20b8b9717422a4c5948b3e81bb1a6c34c85830afe137c393800d08ae03721c1c5a10afd037634d86990b06137c4068727001a1364307857f0d2e203c34586870cf210d42158423238e2c4c00e8011002e04a409781e901ba0b5408e8537054212fc1da8735082e2e1c5798b9d15922e845d18b9915262e5c5be83830bae0c242ac808b007632fa393c697101e1a2c019802b006203fc93e891088cf1c9c366880f101203fc6cf8daf0df6119c39e875f00363644409873305ae20bc27587f31ac6341428f846b11a6235c486916f052630ec09648638a3e206a417c6fb105e3414425c51f23cd20be404806f101e1cb4351873305ae1bec07f880d05f6358c6aa882f0ea236e492987af0b560d6c8c08ae101a120be21a84310856108c58288d52379204e6c8875f08ce367c6d786fb0e4e1b3434586790a32151c3f984eb23cd1fce038801b01fe1a2c3438435085611742628023021202d460582cc8ebf1cf46d78d9f0e4e1a2c34085130ebe14646c886fb23ce13dc66c475f901e202439982d710aa03fc66c843508560b4437d880d0fe6358c1598baf0ebe0a4a3f9c43508560b444058bb10566358a39ed2b71b69119e6cf8daf0df64adc39386cd00de2034404868b0d0e1a0428684bd08ce16ac39e8d8109e6014461887931b62494c3d6851924311cf634586810a1a1a1c36684bd01fe4b1c3f944678e4e36bc34586810a1a1a1c36684bd256e367c07f873d0fe613cc6bc8d57105e204c233482f901e202c41748138ea63592233c6fb10da4a9c8b984cb08cd1fce407880d101610d42158c2f186630c440987650da22e9c3f98be68e7b1a1c34586cd097a1bec07f880f101a10d42158d8d1b0213cc6178c311492204c4b686d1174e33fc5ae82cd05a201c439e8878847b4a2411e482f8e2a1c5c61f4813901e202c617871318651fce94f8b5c8e4f1c6424086cd0d161a046cf922b1b22154c2478ca7002a1174289801501fe358c6d786fb1b22203c4048d750e4e2464602916f0a32147c3998b711a0a0b5c3528023052e4a4c20b47278ea6212a38cc4811b5e367c37d8553017302e46dc8d750eaa24644748aa100de2dba2a9cd9f1b5e13ac963881310a9125601a847c843b0b0c00c822480b336bc02c91df0d9e012c38c864509021b343ff843508624b1463f926d1aaa12541438ca716ee186410e44959b3e01bc01482d9184e11ea16cc4eb11764b1a10ec88723ca178c36a8495121e46f411a897307ee2a620c7c01100d104b621a84310856108c6d78d3b0562358a02cd1df0d9e012c38c86450bc61b5424086cd00de203c3ff8435086210ac01a847b00b222f40968289059a2ddc1228b430c320f346c18a9103e6156c460890f259225cc3f187bb0fe504b602c91df090201bc01a847b0a321b3436786d510c604b439386a91b5e4b146cf874f0902329c2498c05249e3612096c06f23be00d41228059090211ec28c86cd101e202439786f91b3e49b46538493180a361427592a880b322f402c84810d9a1b3c36a886323be00d4037821d08f6146402587190c8a178c407880b0ffe10d4218842b08460b340c7801100ce154c0848daf1b3e31fc69d8d631a0a0ac45de8b83159a18641fb82d907121fd44b98975121e2cdc277812c8aa710d4345882f0231063e24086cd0d9e1b5443191df006a08742158435059a016402587190c8a178c407880b0ffe1a2c340818f001e144c39a8bbd16862b345d68619047207c42a9890f172625cc1f98a998f2a48320c7c05909021b3436786d510c6477c01a806f043a11ec345806701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1646b186fd110e2064025806f101e20242828cd905660a4c16b87b481ff01646b18daf0dfa016c44391cf025a03fc6d4412d81ba01bc407880d0d161a1c37786ed049612fc13e80b881ff361402d8d911b5e01646b186fd0d26233c448868b0d0e1b3424384bd08da16ac0258443088a13ac2c2857d0c1e115a05ccd3d025a082a02dc04b0e0249dc025405980961c143af404b9b3e36bc02d804b09d61bec05c404b80b6012c02c8d9f10aa2af449b404b80b601641df81451b5e36a406e855309020b64653804b1b3e1bec21a84311a7a0a2439a80ff17ba21c48d7891d0dba245402d874f0f1e2d9207fc80f1016217a02cc05b24da105c02c8daf01fe36143c58d9e882f1c6407f84811b0a36bc6cf86fb00b649b495240ff80b6037440684350862051445d8da9194e241407f8d55050e09645b440ff9b5e016c406890511de1a040fe8423086a10ac45e82d1128603fc20b8c1a920b016c340842301ba051423088bb1b5e10d42188905054e08a41128287117a358c1598b3519b1241602d926d1b5e05146d48d9f0df6203c404891512521c6c3688693110e23ac8f28819120a358c1498ac709a524165a388bd05ae08cc6aa46819b5e016c0a280dd1176367c37d806f101e202c21a8431085634f4144873516ce2dac4ee871304162d048d782cd122a1c0c3a786a88847108c00f8d84884710d4218842b08461a0400e8d3a8d03005c66c89051b5e016c40784350856080c15b82d50d022eb402c8bfb174e256436884ad1b51016606e806f101e203424080590dda36a24acc0dd00de203c406824b0dde1cd2482cd9f077e006c42a48ef901e20344b6485f8e2e1c545b9481d93d6279c38989d08fff194c1fc89068ee70fe43fa471980b60374406871918611cd66d48ca704b634f2340cdaf101e20343458681086a10ac28982d512d91c9e05f80bd191119e638887131711014640f885c8097012c02845578712179c3e084678bb62d4c4ac43ed84b208ca189c7030d5108f6100831281ff08f4215842325260ed202dc0dd08ce36a439a805b0aae0374037880f101a202434086790dde1bb4393824b090218441f682d701fe146439686a31b2208cc43f889108da1cf62d5858287db203c40483ed01ff367c39a805b01ba203c037880d0dda120407f86ff0d161a1c377827d097e07f411e8d9108d6235c47484d318ca215207fc0ff1ac51cd62ab822b01fe203c404868b0cf210d4211877280b703fc2158435059a155c11580dd08ce367c037880f101a1a2c34084310176016c39e86ef0dda207413f8037096e14345508ae10e6a2dfc54b8bad0612157430cc5db107e04121f6c5190e65016e2ab80dd08ce0b5c02d8da901ba24146c8405b9012155c115843501fe108c037880f0a321cb435280dd08ce08f440686810cf210c421583b11b521bbc37683ed04fe184402d928287db03fc2158435059a155c1158d9f01ba01bc407880d10161ffc345868108621bbc376881d04fe23bc25b850d15422b8439a8a9715962eac0288b99175e2ec45d681f30aa20c542f383890c8618641f683c31185207606e806f101e203421a84310dde1bb4030827e8e4f01e40fe823d01ba01bc407880d0d161a1c37786ed04fa4a3c25f45578e4e2034407806f01ba1cf4377824b0d1619e42ab85470a3203fc11e8d9f1aaa358c0ff866b15be1bfc69e8c6510aa2a62393c73d0d1619e42ab854701fe08f46cf8435086210ac211881d1a7e217c3938acd803201c4605481d81fe03740ff866b15be319439a45578aae1cf606e84671b51155e2ab8d548e4f353c06e880f00de203437684810dde092c21a84311a4a09fc15884b7159a35122abc0dd101e01bc40686ef01fe2024335873316e20b5c17d82390df2358c07f812d01fe10ac21a82cd1b3e155c407880b19122ed45db87111b5d155e6cf823d00de2f34698851f19c108f6019802b101a203c03780dd047a1bbc34586790aad08f611e80dd006603fc2338d5c847b00ac019828b04790aae03c8b3281c330940bb8b0e81bb03746cf873d01c2005c15540e1903a1cf407080750d2e203c404806f0e5a146406e8435086210ac21182a31b5e34ec15386fb160a1c9c6d486ad077e361426988e5235e4634494820f1802111a582cdaf0df61a5c407880900de1cbc07088bd1aaa207421a84310856108c69d80ff05ae1cb428c80dd04a64a748de887f24d223ac35883bf09a50aae40e8697101e2024037872f01c222f407f82d701ba1a2c3408435086210ac21182ab0a1a1ab43588d551b5e49a46d48d3b04a61bec8de481d8e7a038403a80dd0d2e1a2c340921f00320b0c15182ab8e7a038403a80ff0d2e203c404806f0e5e1cb434d829915922c2c6c140e18d2e203c404806f0e5e0b5c396851901ba1a2c3408d6301c213ac90f881c81c3358c34b880900de203c39685190e5e0b5c15580e1103b04b464440e18d32038439e80dd077e006c58292068557358c070873d01ba1ad435986af00322c1415583bfa58e36ba155c6ff0d2e2024037880f0e5a146439782d7101a1ffc64484d300a20a9c47288ed1252206414b83bf07da36bc63f8da91b6a0aac40e86450fea25d459b87bd12db25b46284b0581ba1a6c340867925261842070c697101e2024037872f0e5a03743458679251603842a3481d901e) (q (ReplayFast.packedGroup 6 0x2b400f8cc1003a00040fb81f9067e04e42c28299166a111214cc421086610bc2148caf03f6092c12d8cc90d7e09141028a9505320b2a561c33d0eaa0dc46684a8782f2007c660842f03f607dc2148433084207e446988d9231a2284561824b150a01b45438c83015a329c57e801d195e096c2228cc90b0a1afc09c833f06b232ec355833d0de61d543e28cd0958745cc00f8cc1158310bc2148433084200745778cae950b07ec0fc824b007201b4641417983f202b46538ad106e205e20f7c001000607ec0fa8519017e039c654417983f207dc56081f515862bf40fd8a85015a329c5688adb159e08e45628311197605e463b8001084233443aa81530b562edc56e85c707f2331423688d911420cf408f83c706fe07ba57ec00303ea07dc1cf8177033a32b2577c1f703f221c44648aee815b007c6608001085e07ec0fa8429086610840fc8cb3015a01b4641801d195e09445478b1915b632c457e822e996307dc0fc887f10f6233c8d78aef888a08342c2833f02712b6e000800303f607d4577417983f207d4561800303ee067c56d81791959329e00081f503f22bf61ad815095df0b5c05e80e5195102b62178433003a02b2574c037085e07ec0fb843303f22a1c560803915de2ba457e8239003a09fa57ec1f903ea00040a84ae983ee07d457481fb150e000400180e515fa02f46544c9d8926121c64a4c3b87260e2c12340ed89261eec2228c3b0db903ae075800701d91d0e256802908f50b4e032806b0ade1d0a167c2cf084e0b4a649c4f519393226216842507160b441104c7f80d601942f5856f0771319618a855d0bb52fa63348be90209315e1c6831904720a1a62ac5f10bd211f2628c5bf08fd30fe16382c9076d12661ee84989877233c4924c3380fa14dc272474d8e9a354c92e4bd5805a1b145ea4c318e0214f42724c2f80620dac1244c27822a2fe413183210002089228ac6c5004e004c133929b24622fe411382f90a2a012a612c56f0235306e1338013004e1abc35f8d4d044e4a6c60cc24708060e2c0254515804e004c6088395071e14541134c1580ea0b0c1514c1180ca162c9374c0b898e11f2600c40d0cce07a25f3c62d0fdd0866000821904892f7e1508003000e2f7c12248b78d8a22da5efc69504492f5e15e82c10d7e09a435782991a9a090c00083fb044e0e2c1db4b7d85862df25dec5630e4a0a8415e925c96fb0a84151843f16f92ede32c87fc976b1c14205840102c12ec6382840307f605825d6c3d705452eae3318ba5880e1ff25d1c4010ff92e863968737063a49725cec655077217ac2f4829a96f3008435a8b7909ce47bc2f886570c5215841dc442b8caa10aa5cdc4f508852e6633091d896fb0064161821d16d62df41144b93a4b21f8a5c4c2d705412df61e88b7c970f1c0c1504b8389ea315c2234b7f8e0a114415083fd16fb0c641db4b7784520e4c1124b73802609e41134b718926110a5b5c2c3003208741c9822896d303cc0214b678026099c5a34b65805a1b1417d8248966b2cd40214b5da1ba12248684b5b8c620ee25aac3530d1d2d1e11283d9044d2d0e01a847e9683020c27245158d2a091a288c5150cfe144259fc7af0f6e17b43ee4b35905a2342599c48908852ca61cc8150964f1b2c8ed4905920a1b72587c6570cba160a563c07b05da00b438186c5158e03e2586c2a507a60a82585c2e3064e0c8c122800705412c16139922695eb1c0c362873695c318141dc442b8bd610aa56fc6cb006a091455f82a4958f091455fc2a107f60e3454b4a99854a2a5c15048ef8e060bbc3628aa111de0ffc5aa82a1006209241228365152d23be38182ef0d8a2a8447782a5080a2a62550c6650cce1cda54cc07f03d111463828450952f0c7c1e983b692ab00b44aa496d88e2151a4b2c1fb03f2009c009826700c925660fd81f512ab0bb407246878d8e1a1a4a3c3b10339250e665887a926f007c09b4927890e1b6c235890591222492477c2ef0d8a0a940038248917b009494948bb8cba0ee245bc72f0e6e2f7c122485f800245cc414915f08da011411a85ab02b60d6c0ab485589e6134a40ad15f22e611b43cb8234901f1cb406d872e901b1e9c699480b8bda1f6a404c5c90eb615fa3dac39b116d09764aa8b3706be09723d5c65f080e1eac3fe43ef84020fba3c7c6fd05251e2e3c5808b011e2a523c5caf5011a2a1a3afc32902391cd612c86dd124e08d238cc5eb0bf2055a347c1c10d17005c09a46878066491a340c96502bd19ae3308b548c4b0acc6a18bd70525154e2fd87dc88af1a8434d86ee887f01d415083fd054510e631586310b0110d605b80b30642046a218c70100ee141c272404b809645d20dfc04b037d10ae0258624839b012c0e644238096492a20bc04b24c50efe025926a8773012c34743b7809610e216cc3b708360ee20a2c4eb025b146427240ff803a4ab206ec39f054902e610087050d5101be40a820e80b71dc495c89468097012c21f92651b7101665868444809736bc02c8d630dfa0374037880f101a016c6c888870d26473c8f28891009636a437786ed04961204235851901fe355433580b881ff203c4048abf0465012e07f805b1b2236bc02c8d630dfa1a4c4488887239e012c096814509021c045b8851908d505166d780dd08ba47bc00a8d3d17da329a096c0ff1b5e) (ReplayFast.packedGroup 6 0x21c443a91731142248c237833d0ede16ac1ad8d1f8f721eca682c6990d2e1a5468284e709d6111c46488cd22e6248c237876f0b561ee43d64d058d321a546818605077216d43e487ac99f7146434c86951236221c3498923239e22443b7820d08de11ac3dc824b0b5612043d687210ded33362c28808998f122412880588a0f141c1dc4cc19e52337c56d4cb789d62b94644cf4d0dfa3e0a640c31d05fd2b6e03b86970d2a14d42e2847709ca10c4274856715b5319e2378145088d312e15f82e705412b6e3608ada84bb0de412e4c378dfe46ca608c267182119ae335829e883307cc20c4c278df6319a0dfc073037d22be1f388ae8a2b309c4b2851496ff020c5bf4adf95be2c9a5bccb7909c91db63a8876c98471d4461b40a1900a0282610c759198d11d618a8474983f0e346444b9d83fa2e7245ec00f1179215637d88548fcf200c3f341cf8d76073a0f7c62703dd30760168ccc850b1ac400f8cfa85070a142168282952b1c0c54a4add89662b72017c07d005d20be00b882e958f2b1c5b2495980f6256260dc2b30f1d23be0fa88ee92ab01ec4aa4af585de2bd2609c6ff09a52fc63618d2c96071c145814ad780622b5a5f2c5f319812276019889c96871b2c5a147438d7a1d0a591c40d1645125636584949793259460d4553873a154a406c5ed10191d7e2b8875e976f10045db41618e0a05825cfc6b523dd09c601882708cdf18ec3374b93890e2d5e40a86dc8e7b17fc39e4b2b89261112581c08309cd2bae0ff86cb0d512b9e1778f4888eb1574081883f08e919ae150807b000e05940e5866b02a12b5e364837104912aae2f186cf0f8124c618b82fe91fb0c242ed48af877a0ddc45f48858632100c11c82fe8fff157423a47d983ee07e42c281388f8b07d40fc800102a51ed603b84e68ef71ae462e477380f632da19ad15f066a08da3a0c75b0b92160a2f0c75b0b8a160a23ac3150e81106618a855d12610c362ce82998eb216020f5c27d0449073e35587c50dd903860fa81f70342038468f4163904a06c2070c163030e03820b1c0e103ea07dc0b1817d15cd058e0c180e183ea07dc4578b2b039e308407083f907ea0c343918bc881c307dc4578b0303ea2cac0e78c21053203841e7862703f22b5c0b18c230bce0e2464081fb155607ac20c830d0ca61fd44b98975121e2cdc2a88307183a1c945e4441983f62aac0fa8b2b03d61c8c3908bc9183a0c1c328855111850e163298772853310a434187ee839f07e44578ad702c6308c64081f7160607ec55581f5165607ac2148683039e1fbc07041cf862a179c1c483cf070a073c14c43858c4e15740504163990222bc0fc8ad703ee2c0c0fd8aab03ea2cac344842f03d610a43418d2502c60e141bd838116ae2fc45f28d0515d63084186855d0ca610643f687d90f6a03843c68c130c4e17943ff441983f22b5c0fb8b0303ea2cac0f5875d0ef61ddc60f80e10c4217845c94163915e34ec6928d3103f22b5c0fb8b0303f62aac0fa8b2b0d1210bc0f584290d0610cc20c92551a6e1f8462588fd259222146098d3516ae00e40b18c1f1a661fb43ee80e10d9a1b94313847504c23084101855d0e26041c5cf808705a934d64578d3b1a4a34c469a4d3b83ea2cac0fb83f907e20c345758bf09a4b07dc4578b0303ea2cac2148683078e0f3c5f28d2501c134d60fc8ad703ee2c0c0fd8aab03ea2cac34481eb0832495462592c911fa304c3da8d33183e17840af48fd9896179447e4d338eba1dd407086270fc534c60fd8aab06220c545ab8d051841349e3d187fc9a4b1ddc3f64aeb8cf610843d287fc91fb00ec33448af82f607d40fb818115d50d8e59c88af06c516be48488fd0b5d345e958815e9a0b1a3421986e724b933fe018824699c31d543a9904a99b70c5c16a4cd9855e082a605ccaf181533560b280250022160c67385c318fd33462438c68999b0bb41224ccb8e061cc2664c62f038d331608c8d3502352d063828b4099830e5c3bd87dc99770c8408e4ab98dfa2ae265bc70305ea0a92659d29708564592658c37116c932be23e856108fd01be348806e995b1c343b84ca989ce157c2744ca7802a116a641c62b0a2531de48e887097f71ad42cf844e97ef161409e4b9d84020b3c4fb4b3580064a52591c6670ff92c86315829b0ace2e7257ec8c50c1e0bc6351858285cb0bc417283b69047006c5fb44798cea19dc23f882308f12bbe1cf82a295d3110c266846a95bb16449174adb8eb6182c2e283b923ae15fa568c595159f16dc2be4ac38e0213a2560c00f22fd2ace35e84a10d5a1bc2552c2690de12a8e15b820a80db01b4033801305012a5636282ef0e6114de240824b0de500be017853701cd2a1e3078cda950b183c6864a7d891209445fd489d83ea07e453e468180121b043ad86a887972d2437f9198815b005c056429982be362c69b41ef879e1f8a0bcc7c50de502b60fd81f503de2a2c0568ca7164605e45428b1904722c84000800301ca32a4060801f19822b048b9800103ea07e41e541ef950e00040fa81f90022320c5748afd053207bc1e5c1530b5611a42e38cc4853300446418ae9194e02b400e8179000a000400181fb15520a6455191c7156618842f08cbb03f62a942108433085e10a46578ac3113e227441491af0086083c1c283cb0d0203da14cc0111906))) (q (ReplayFast.packedGroup 6 0x311603a843f002e312c15183d1076e0e5409b81b707651f662c286990b0218142bf86550d2e340c69d85b7077109b61588f4c840f3dc402d82071e620cfc23b8d45198e1c2c7ba8de704da1bfc7a38075102909b60078915235e463410684450496120440a80071889081e7988f3d1f0a016c19f8cc700ee1c2c40a8de680b7081c02d87d90b0a1a6400b857f027a06540e0843b0d6e00c434a82710292091c124826d05f20eda162c01703820b140584f258a1a10d2786c0b70ad602c26d4c3fb076d141e280850680b7081c6d4805a9baf129c0334cfd8d321a542d98c550afd016e103869b002e36ac0188791252601dc02d4cd5806205940b38149048e092418c828880b710ec35b8cd519fa11dc1a2805b023e3c6266ac6991e16375c2ff827319a93c2e79788a91e55375e7948f2f1e56375c631c6fb0912318a45dc4e9195222ea594c03106ca2ca41234db9804e091a6dac26f048d36c601384409a6b02cc1ef80b480b733a47bb805b1a6936be00b859b038604f26d5c1f91b5536a600b85c71b5136ae0fb81349b5300d434c86950afe2d0c65785830b36315432b8417077207e409a4d9f86e2091a6c8c31b0235363623887250ded36162d984a90929360e46884469b0318b43f44d7f8b921eca6bcc2ef161935d633b86109adf12246f24d6d802e01dc3c84d6585de09126b1c27300d532ce29a84e9196613926aec0170f231a6c3c84d5784a201126aac5c7099d35166a28f369aa716ac54e85829a7b12242224c5b806612a42dd847c95c321dc106444d8c5218c42734207889a1a641038ad50b0a005c09e81b71e2a047c7a8444d95c2081c2268c5a99ef1a6434a86b719ee2dbc01985c722d614b429f847d0afe18a425483b8889b171c2268695000e01d423e8481088a233c69e86929a9f1bfc26b4d4599d23cea69fc445231e135a69ecd1b19d21bfc7a34d1b9eea1bf47a24c5b9ece33a47b54ae1840e1a547b8853516dd21162db824f8b2a15fa103cf31049e081c4228ae10b0a1a6468d85851a7a34fc62d8075032a05946f186ff1bb534fe244825108da234c413804502b6065269ec5850d321a4c44888eb08da122421e85810bfe316c00184d51ade378a62dc6990afe1a6c00b8c5a9a4b1a642bf4ae18b0a349434b8d3b0d3215fc2c086550b6e2b8269dc0770a5214042724d3791a611b268dc5ab0afd337e0ad804498cf16dc2bf4c5b98b604ea422c585002e04f40db8f0d023e3cca3b5c48722b9081e7c28f3d040e2b6c3b5405b99d23d4c1a2805a8ed71a4c467844509121dac6f3869b117a3c6408f8f568ed733a468d8d34840f1a5c03b8f8718ce1dac40a8de7191212241288445040e2324153915f05420b5c11948158d3621123b5c76b119e34da3b5c0770d3621dc4a28d371192337c244825118f22054386876a9a6f01dc34d84450912337e3948dec98cf01dc34b869315ca319c27585ab09ca14a434b87b500ee139434d8699002e1ca421a857f0b2a105a666c25118f208cc5c4c2a71711319e34b8891119e319a256c5f30afd129631483b888ef3ddc6748f7e857300a4256847c849f10ec35b82b9049e11dc66684a50d3633a47b58f57023e3c64019841095df2bbc19e44a58d2a3d9c7bb8f371ea60d142528cb78ba2133e019847c894b1204256805904a2378a23bc43b0d6e1a647958f291e5e11dc2c285c50afd11de2e28f2509e61bec66f9179119623a423b811f1e1511de34c86950afe160c31485ff0c1a133c28c847723ae12941dc495395da111215cc24f05723ddc7bf8ccd19d10ae621d86b7049e32dc79e82b9199a254a62fc6fb0d260f3646788eb0df60f324a9c69b18be33a47a386ff0d26233c2228f57023e122478c88bd1bcd0ae666682b8879b1a6468942b98d9a34dc56d828b0f1a246c443869315ca248c8e788cf09e611142428f57068a1dc43b7820f041a0f341c387c1049a254c91e82b89a6f3dd47a98cad868a1c2e69a805b80b6111c46888cd239e248c656820e80b71c3c385805a9a6b246c4438ae51246473c3b88717041d346e1a28f52996f1a647958f2f0df6346a62fcf751e8a0ac437e888715ca473c62f8cb69a673cac6748f2e9a5b1bfc7a64cfd9ea63d5c674c6fb09e62b9265bcf5309e63d5a56dcf7908631bec7c1424f849e32dc674843115b5330608f8f1495b7330467e834500ee10ec34b86b71ee214d43a184e509d634b42c28d2515b534b62238b6d11a209448e78de722ee376a218ccfd198210ec21886b699fb3db467e8ada886333a465b8077068a34cc03b86990d2e16146928d35167a139421885010c1634b269ac529002e15fc2c0813d0b6a105a699c6971ee214d4272874319f713ac5b682511bd933a66748adb1ea132de6718adb1e69093e1278f851e6201dc21d86990d2e1adc644869311223d741a28cb70b0a34942bf85ab0b8216d4237851909ca10c428083b8996f01dc34b8cb719f61392698cd0b0afd2ae615891cb1571093e79e8ccd049d34b61dc85b50afd34960fc81f70271341634c8580849f3cc403b843b0d6e3d747c2828b0d2e0d1468284e509d6111c5728b6d11922344466824d049e457c8e78923041e1dc415388030e1a0f341508cf505720b5c91e823706be4952682c3450d321a5c34a85190a5214e4682872b054a0a841cf82a7041e) (q (ReplayFast.packedGroup 6 0x2e743898a5e8fa317b43e387d0a60713d426a5301836e02ca97fc1c30c791f463e885fb02ae054c97ec40506e54bee16c92f987620ffc0cf442b8856140c0e684e8a5ef11842158580a5eb07fc82c52f3942e286c2328a1e96b7117c22e85e916b5339634d86a119c94bc60ce865b03452c260ff8b0896030d5c58052c5836e303295bc08101063e2a26fc48909bd016e043805a9823009c608436d80320db2030c6c300c1106640384188c4b1bf4312434b8d960d2a909c2012425259601389648f9f1af43e7526580ea4ada7cbd2651f2d24ae380892a9baf00a46eb4d63804e358a590cb2116e91e6e3a8879a85db01ec1764db5804a36d27b6c6fd25892d9e00e8b66840f1b141034db1803a3db2162c075058935e60ff8db09a771c0c6bc4c4b80ea312a62dc6bd18b532de3808d3a85731af415c4ac78d8e32da4accac7005a2562977c00f0212008c0344d138df6344a975c1b703394ba61ca83588e8b08043a24f4385de1b141224bbd977a1cba173c2e7076d0bde3d588b685db1b2401682ed12b23d0c17b42238dfa39da10cc2230432089207cc02d12b203e2973c39f053930663578c189b731afc1398db896fb01d45be517f8d5e412260ec01122fd03e603d80f885ef307417682f71531300e0ff8c02a2ef121c9708891119e45da972c5e90f650db6113822904ca30fa17bc36d05ee0922971c6fd2259306635f8c18a5c321dc43f8b88a5bf448437f90b0a5b747945c452d78d7e09cc60e4179849605e296ac38d06e54b4e0358067064a0a02968c27320894b3e5b38b4b076d4b361258234a59709a411252c7a18e4b1637f9140a58713d415783caa57b0c8412f4d9b90fe08d23e7c4a90f9e1bb2603cd9b1df22df485c4beb8f722faa5b3c2c1180d25964b28b6695bf0bbc3818adea57748340eb834f869e25d2637c35718fa089c153824b18dd4a6e161822896cf2d9c91882672536091c1138317080630ec1db4c199a9a09a41138c1904494ae661d804aa56f1c0c5be52b38f121e041cb880a99671c046594c8f8df613cc64752b1874e405a8c9c6fb2325150e37e85429b6b0d946da4aff89022bfa954d1fb0e354a9e37f886190c22f0a5f0c2b1052523ee27986fb17c121862798be08a83218447d452f8a8214bc1dc523990ee2f8646788eb17c2110a825c41f05992e261298b88972b07e421481f7085e0d6409c454385622e5202bc057088d0d2e1a582b880c32cc42a182fb16ca2f54030904b24710186598854305f62d945ea923900c211ea94fc40305fd4a767e786b11fe54a561c887dc923f147c48f893ea52316ac49f528fa51e44dc3569108a51f1aac3589104a4fb40e4359913ca4d749ac35786b3226d411e93e9046a51742043559086a51342f435590c2a4fb1abc3599146a08f411c3559040a4ef44d4357903891ef23dc2c6526fa26a1aac89e526d906621da935d03b0d5640da934cfe50d563f8a91ed23d1f29499635986b11f19498e17a80e8a4b30acc8ed5255992e0252929d0f10d5643d2927c2b72571219628c8864a49713ec15b8094a3034604049524784a6336291ec6b51f9d3e5e7cb86b51fa148ae1b88bcca38f471c48a521f85f622da90cc0650b1601aa495c77305ea14f4495520b864649728f7c4fb10a5477e1778ad6907320e423551db8dfa0a528ebc2870441471e8c68852a333122479d518f8dfa41228c0c24b22ff03c40344bc385622f0a096c4eb025a11aa8bbc46b028a214a8bad0a71faa0e9c86c4b8984162e2494e516584920e3412251578ffa22da825c3251e69407608480649eef099c5ea4f6d84f20d441104f67874e0a527a1c36704912afe19f820c91eb1a5c34a8ba081f31a5c34a82ed11ea307455f80f89e7748745994f37890e384a79ac24504920e341444f2b8eaa413a794d01d04b24002786c48908d5329e2d184b5194d015e02b88ca9b1b12244274d6f86360eda699c48108b533ee28c884e99ef121c8d7918d121a082c42987150db5081e177824880b7081c02d80350d36005c208800d00ee1a6434a8b6f0b8e45ac2bf87438cae47fa1a5c0350e8609cc9138247101a363202dc05b0696081a56ac25304a237921a5c69915aa0d2a23bc1b7026d0d2e21d833f069634cc23b870b19ed0d2e19f80771e620d2c79e85350d2e33ec272434b8d360d2a6b6c4f31bcd35760f48152981b02c460680b684bf0f64166420780b6097c1034cf986b20f6c09b425f9aba01d403b8c450d2a001c61d80030d32097c2c2857f067e3cc448a91af041a092c123835907b633d60a4813697b34a8c59543a5890e35ba12fc33f1ada097c7948f671ed645e446891cf041e0ac47a180751ab9097e6b6843b0d6e1b34115833f0d2a11dc6ae800700e601d46228f310e1624544438cf919ea3c647a391af231a244c40c8bd9041a11143b782a9055a092c2448387048a097c16b83a5052d3c2e1ed83d91e1a109c1ed83d9023602c2696c20f0e1e2cca3ecc3d106b109b6125820c840f016c10385850fb209b47b38f2b1ed509b63ec826c9a370e5409b426d84da3c2a622cd2d1a3509b634c85850b0217fc2bf85ab067e1a5c56d89150d2646bc44888eb041e11b4153843d188a09b47ba8b491e8d3cce9228d038ad61432622cd0318893c2e34c85850b0217fc7854f2b8d3216046a2c5ff1151) (ReplayFast.packedGroup 6 0x1b444e81f503f202b4018906906e2054c0fd811f1a1a10a42108289128e368c0018ca08513343405d867b0d1a10848ca8a850a8e1ff457a41fb83f607d46768955051201e44a340ad913a01b464a842f0842351c0569363005633b421983730eb6169444f915f165a361c63682351ab2094490986af1a5d16969b18007113a01b46a380ad18ba363c0fa81f7023e34346d5819d067e11ce1cf833c886701b444e9363000e31740fa81f703f205549a781f503ee067c144c11f1a19085608f8a84815b01b40fa81f906b60d846bb815480db07d40fb81f91b6e02b4036934a837f15d40aa406d8e3e1a343448937113a12f40568289151606fc10a8031005619ec2a3811f085e10cc143842106b60dcc3c688090b0a168403684731af6364c2878cf088e711cc6488c99190e143e28f884e88e707ec0fa81f90a1e169412c8735151e2b1458c80d10f7a040405f864d08e607422d2cce31a95143e0fd81f915622b6401c8b5e851307ec0fc9358837f02b421084291b6e183c1d9868d126e1a0c0df8451118e07e40fa80ad042a001c380850f02aa07ec0fb82888a1f02b46508db6837f02b46db81f503ee07e49a58433084202b40df821500620bfc6db871f0d1a1a2449b889d097a2a2c38080070c1e19ec0fd81f70a1e1df426c828981660a22287c11f150d0a262178215006210841b988090e3e02b444e893715161a3434484bd08521a042d08dab06b2087c3c58cd6842b02b49a98db6837f07ec0fa802b00fa14f407340ad800631742d28db70d1a1a2449b889d0e3e12f40df860f00222a2c00e80ad085e07ec2198289023e2a1c6888c8b1a0e03cc12d8a8e837f227438f8937037e004454541bf98ba1b1444e868d0d1224dc38f84bd0d0602b4043850f0f162cbc10a81bf0f8b0bbc651478b83f607dc3c58b07155e02245d3471fa69a004444e89371b6e4d3462e80010f8a15d42bd868d00061afc0028689097e1c7c5ca86ab26b61aa238fc6bf0d5e3534354871f15494d366db81f503ee07e49a69350a5971abc965534d9b6e07d40fb81f9269a4d2a9adc7010e060ed29a6c0310012001c6db8d8f085e10841ad837310121aec3ad842f085216846d5833f06b21abc35487010df21a0c33d81f503ee18440ce839f067a228448d534ba69e05526dbc429084203846db83b2918f231c9a64d41885e07ec0fa842103f200ac4aa8d409b6f07d40fb819f00fe36da8cac1f503ee01fc0cf4db7885210846d1c3b101c124de0fb81f90b3e24da268c51f127e46542684d518b3e2022650c1f703f24d3a62ec42f03ea10840fc80010f8a4d840a84b6383fe1afc62e48218b3e0a6a036cd510d1210bc21981f90fba368c0368ca1050e123c12c8ac516c6179c1c488210f7d01b621781fb086607e4012806c9b6712849174d8f9b1e1d546db4d8f8ea620242d08db29aef22742e48d8e963b13dc16e8b1c95174d6c5458d76837f4d2c9b281bf26d300c442c53678dfe0a4a9b2c3b5000e4d8e21781f5084207e40a8815326c317241b94ce38a3e338a9afc7bb0e694d7627583caa6b72a2c6bd848f192145868b08c6c837f19ec214868308660b4499a81be876b251c1da5359804a019a118c231111d0ed633d84290d0610841da494783ea07dc2148421128d0ed61da861101c12f6e5ed8292a6af09fc378535585ba47ca9a9c1f503ee07e49a8c153269f15d409b534d885e07dc21481f91b5604dc2d08358993b020c64dc01116112cbe214843305a91df60fd81f50ef92a7e16e82329517327464d84891b0d1df6597877d153e030c545477d83f607d43be534b885210cc16645a583f607d401682fb01c906fe344867b03ea10a4346842101c206fc1da45a38b4616941dc534987364d1e18f8286836b008c0da53458cfe1312604c5f318114cfe00e86af267d4d0e24392dca68313d48c8531b84ee004c98d81eaa67f03d454b82288deb12245f184fb0de912b63ed880b09594cf62f785f50afd4cee13480f4a6730c9408e53378426085c3c441eb8d5e07aa319c5e90c660ee299ac07300ee1842999c40502ad47de0f4802b02ad0dde8fb87fc869b0ddc195834ca66300940a8452588ca14924b8c9710fe94cbe0c481e8a65b004431a532b933a00326b7c4031add4ca619082caa64f064400653258eb21e22991c9c500194c8638182a2a63f0804394429d80ea0b0c14e4275857a09d4112531d880a4b528f5c31f23d54c6e1908064924f1b2c4b248ad80ee1ca22ccc1650269128e2cc8298878b094c243921b124e4c6c235884f0aaa234c46e91af121a479410686dd046a08cc1e2837d0ece0cb41a688ad16a6128a98dd21b0e2a249a6d4c38b1b514c6617c8c2ea5534aa414953179056233c022844502b6161409d42d3804a00440b282d2a62b0dc467f4635826a04ec31a81c6a6271ab425786f085cf0bcc17353098e061b14585872ea0d300c40a84eb9a0f241a427d8eb8889b113498444d98c561364308531181061c14150421985c608625efc7370e661ae492e421984c60af45ef869d0d2e0862987c07f0539226e44d897497bf0af41718bdea61b1d642bf80010d624bda18ec403063a0eda21ac5f70fa90356059856501aa10d2985c69f0d3a139c2c085830c624c262f488baa60f18a42f4865507714c162b2847aa5ef4bdc22f4a6194c2)))) (q (q (ReplayFast.packedGroup 6 0xd14861402f81ee00ba0b1c16312d118260fe820107a60b2a2efc005001607f410083d310ba02cc19082cc897f152c2658522805f00bc002859b02790ca6318813c81f727ac3f389a8805f3434017408b801608041e892fa805f03dc66b80fb19c619fc002869b0016118431e80b7097e177c4fb8a05135627cc017808b12fe18243888a01065226b2304c201222a13d486390f9074e3fdc30491408367434c27a90e8805f03ec66b85df140a03dc4d584bf13e6001400580b7005e1d741e786130f86216c0b981b3104a25a43f1485b9dba0e9c75247c384023b3a372c1fd04021b941588ec309e63b1a372cea909e63ab22efc0f7000a002c07d80b703fa080437281fd04023c1464c9048897f335c07b8ce30c7a080430382d881ef338c3178d06805f338c353802f0c5e1602017c02f1a2207f46718005026e0e541ac842701f61a6c07b925b104627fc25f89910112177c78240f78d4e10e407b44bf8cfe12fa07bc1fd000a03ec0058201016e269c07b86e58bbe0adc15990168bbf07f41008eb505623b3a07bc9a701f6335c002800b016e00bc0fe8ce3026e0e541ac83bb084e19fc30989f7140a27ec3888a0124ba1b344d680f710b64904773843d13ea29d437289d11406177c3b187c2935b27dc04584fb09ee25fc08c867b2219269e07d8005001602dc01781fd19c604dc1ca8359084e19fc4d389f713f63c14045897f023a017c4fa843d2229269e07d8005001602dc671802f03fa04dc1ca8359084e19fc7828089011e262c25fc165023900be68881fd19c6001409b839506b2109c20d8cd701f61a6c00589ab137218ac92d80b7137600bc30384be805f05cc01744bf83fa080453b8f94805f26c40028137222a26d44d7802f19423c12017c9b10d4a30cc0b289a70cfe19f40ff8201023a12fc4bc802f011a0bfc74680bd135930ce33f867d0ce607a40b28c33097d344667185ff1a0f1a9c2c04ced9a360d6266bc62d19ad26d64da843d136129de53b82b7055e3eda53bcea105623a5253ac063249918ee044808b13ed03ee0fe820101f618dc31d8d0681f7338c07d85ff1a1a4bfc42e49cf8d4a1a8439840fb81f6273c31c862b1371273e42e81c319d903ee0d380fb14ee18ac676885d83fa080416740fb834e34441ec8673001607f410080fb10ba0b3c12f881f19da107c1908317064618ac4c88a1114ea1d5c1d880bb017a068c0f489ce9a2307f41008087059d242632085d511ee2422686c6a7087119a601b86689a0f33b41674cf187624caa676c005001607f410080b3257a02da671c62919af1a9c6734ca183fa080465082af196742d427a90a0994340ac27a903899330abc86349bb93761c5c4d844a7801200142534c959c4a39c41b08e42870f0e1c36887c099230c54082406d803e167c0364b2985de256447786c5054a2e1c1228c2f1652251a645c48924ad0c0e01881ff0eb60dc42e4880902ae05642c181290605321e3658b43195e195c1dc4099800e000c0b282d30132019263fc02b03b2054a62ec4890a3e34fa61fc2af041d30c60cf83d50761306635e803316de45ac2e38c5b0cae1d0c657860707712f5e375872b0f612e9e0b28152972b0d8411b91b1067909be135826f076d2e0e7378e13068a390a3a1c57f0e86160a5bfc7590b3a01b22d3c425072618d208dc66501b215940f4841b083a107c202811b0232072c2d380770b8e151a36fcf6d258e1bec85d45a78aca046c01281190dbe21642d346df8aca046408d81650022151c3808b7f15ea04dc2db84168b4f059400886df038604d409b85a706b12dfe22684e7015204da36fc165002200942dd86df0772129e35084a7260a375a5bec51f127e46842d585ff0af901b6036857e96f3478c1194b5f94921aa2036c06d25ed2d6e03692b8965f01b46b742e780da0b9a590c06d16b5168e03685a28c6701b4319431d80da0c72226c06d089922ee03688ba963301b49864b0780da4c2a57ac06d260d2b7e0368da8885701b42154ad980da4cfa1b6c06d06d92b1603692ce956301b460c4aaf80da2b7a552c06d24c92a660368b7c8a5f01b4297450780da141a54bc06d19652a3e0368c3e951701b463f42e580da0b92543c06d16412a160368bd692af01b454c495580da2dfa4a3c06d152d24de0368b78809701b402541cd80da0732211c06d0845231e036927e877301b41dc43b780da0eda3bcc1651ac51296019806d0d2a11fc32b8caf0afe33f425246e18d2a00c41b882470f661b841cd87790be61f7244ec4ff113a000c272489d893a13fc272845d000e34e2055c0ab1975220603c81e123991ef63488b828f17100c075477d8b8618342c1477b841e1c7e9368bf28d1b1af490046898d8e1eb2341c00700cd07ae00981ea8cf701f461845a58a3e49d2268c011026d10ce27a8b48885f472c62444298b0a4642210c2ef170d05d62408058812305d404843b591da304a148c87718f10a2637d8956846313d426841fb840207ea10ac25123c208d20fdc7030ef507e6128820c83ef020c98f41f5910208da070c2af04a208c4148406f855e01ba056d16123e901b66b9806d113a07ec21484210762038410a81f903ea02b4012815303f610a421083b101c215d40fb83b5000604da0fdc06d113a07e40fa80ad004a054c2e48d4119da4d8c08f8288815b) (q (ReplayFast.packedGroup 6 0x319441f899e97071a4461a43838eb20e0a259c4b3245d2d6e45e81e88203362c0804b1987d6075253fc02b002e45ea510c5c70af9284e32d81e8940f29dc7488f8b05663e524ebc6410b5d269659a92ac9347159c1dc40ab8ad602aa292c6490a4926863d18c60933f15746484967933e259c85682b71d89267e8198eab0566402a4b3c2b1055e3bb247bc7e311ee259a4cdc55f082d26661e883fd076d264e2018b5a932301fc5574479806a2fc46c283b90b7e14fc23c4937857a255411048af8b220ee23e5c7010a0a24da3a6c0010b2217e499e869908bd1bae2ce8b188c33159499c443d80f607940ec80e3054a2c341d943918d862dba01dc391073a170401d42cb8bee15841dc403b8076351c017869b0d420e6c1c8839d1b560ee41658009075f17240ab42559a96267c4bb403b9a5e00ec1cb839d075e09544cc86eb007e260c2b78a16875f0e741cd834900760024002869b00161a9435083970e9a286c1d7847b142e18642b8856b14461bc4272845d14321b4c7278e5b1cc610f497984cb143a15d45104619873a0e5c1cd83490e9a26641d78a170bca0e44509854900760dd44c186190622456c05d8be8875f0e741cb839b06921d341c88a130d0a152401d8d4700121a94350856f0ada260c51183110c320ebc39686cd0faa1e8c0ab46199306286c00481ff0016281c074822d018237621d7d15b017618621a4c009000a01942b7806a84ab00ec6a3800900161a940fe86a107360e441ce8425083a22bc4cd82d722b6275c240856f0ace15b407384e50e5a29fc3e584af075e094412a8349132240f41b0901a932307f4100832d2046401c81086ff0ea245c21a4c1fd065634a46958348875f1a9400584e503fe07f410092f5075e0cac8319065200241743a8820522cd0ebe352800b09ca07fc10089a10072363c4c3898b13260ebc0cc905d099626424d0c6a500161394004800503fe08044d1932b13420ebc0cc818b170626924c9c7f10d4a002c272800503fe08046c789871316264c1d7818b1707132c0598eb894ff15bc1ce8391073600ec4578009000a07fc00581fd0402109420e8d8706560ec44c380392655275e1ce8391073600ec45781ff03fa109420e8a2b1b0e0cac4eb4a2b8d361a843a386f093af08044eb803f076228d24ebc009000a002c1008cf093370e741c8839b007622bc004800503fe002c35281fd04021a84212841d0f9a1cc46c385710ada0cac6a58cf0915f266c51580390ade26123a6c00907220e740ab874d0cee107469347cd8d4a1a843a387308e9b351c0fe868500761a9c00480050d3607fc00586a504021a84212842d06c61f545c18d390f9a094c94c85710ad215b43a682cd09ca117405a8e111ade383453f8dbe8f9b38a41a28e0686c71a9435087470e5900ee6a3839b072e0e441ce89d5007636ac3ea8363115e34ba2e0cd1b1a210d8e6d5803b0736351c34d86a107220e746c982cb8d0a15842b186f10fa900ee01d839b073a2654004800503fa08041c88375084a10b43e683631b2615942b085630abe1524032897d13b6279c65f85e5062a0b2a1b1c3630f9a00bc1c8839d1a221e8c4eb85c10771275e352857125310d8e1cd89df0f9a1f2c01d839713aa351c0178009000a1a6c00586a503fa1a841c8839d00ca2e0c09d8d110f4636dc4db8661077215a42b684e513ba117423d89db1ade35dc2ba834513ca132c733403b87360e744ca81f1072e27541c889d706ea109420e8d2f19ca1e343e5803b0ade15b44be89e7062a201c6eb89d906560f9c1de83629baf08041d84db78d4a4a6201dc9951b52275c00480050d360804350847b13b600ec4be856b08ba2d7419583b113b133961cd839d132a34bc6d48dab072e27541c88d470faa22be366899503e2275c00486a504021a84212841d0e8e1cc44f38ce522b60544403856f03b225f41d7831518ca27645a988ae9a5f0e741c8800902ae36ac1ce83911a5d36ae1ce8009072217b40ab4da98aca15844be8da38076276a65fc9dd13ce25f4002800b016a274404687151b990b2e65f80870595364e0178009077219940a84993930a264c4c8832b176e261a6c7ca4b0ade26326c3cf2904a2096c82f499f807a267a6bdc2531c2134e60fe8d389aef38f42438e3e992b07fc64a4d7384a6387c2438e209adf383c79b8e0c9a7334e47054d63874e38ea6acc9df13b611944f14d4b807200fc4c44d47800a0e5c1ce85a1027534e60ff8d389a832d7471e8e3f090e390a5aecb5d1a7f123c24990cc9a7338741298e429457275c01f8a2a9a5f00bc1dc8d1b801219840a84d118012055a686c9f908ca27f24dbc00902a126be4d789b708ca26ca683c0db22b5338e193802f03fe07f42f7839907721d1c1404cd783fe4b52667c3fb23a53266005820105b20ff46184c8199021cb2501c6a7140530ce0b483b8973b00bc00486a108fa16ec2974a7f89ea2d7a536c5b70771093e353824e944f168c22f4a038be2333a4f5c52d077127a637d90c49377047c7dd49b9801207fc0a991d502b126d6353857f0caa1602375c1ff03fa00dc01d8039142e27543758282882b105410749ad8aca02ca4d4ca7f14da1d9c51349a793ce27a436789da92d34ccc0f4482587ae0ec23e1c5c9164518f60fe8201204a4ac47cd4613856e13dc5ce40f7a12e) (ReplayFast.packedGroup 6 0x123c106887122e620a448e846d008a010c36d86dd0bb20e240af87ff16a62142194c0ff08a6244c94787530efe34cc70791050d5e409c1a2886f041a083c15382b705620ca2707c4530d5a44ea489c0ff122636ae25284532241244e699845301fe1dfc34c8dab240e16042c191091d5616142d585c9122a21b4885891312923ada6d5c45301fe1a646d5857f0b3e44326d5c45301fe443407f801f0d6a15d42d586070c1a114c70785b70b920cfc1dc91450eaa1a4c448846d0902116c284903f15e20adc77d4d3388a603fc8a044538d32183c6d5858281ff03fc2298e290efe39bc34d8699003e481c2cf92ad0bfe15fc2d5891f1efe1d4c6994e6f8d6a1ab4264869b003e4ab48a58adb0a3e412434c8697003e167c2bf86df0b5601fc237879111224b848444e2981fe4452670c69311221a648d0873d08dd2c4e34d8b1296fb1a5465180310d3600440b292ad00ca48640898bac88a703fc252912c81ff2df467080ff08a621dc47591af003e1bec3bf8699094a481c2cf85ff0c1a181c2bf84d50b6e13ac27b83b908b615bc9388eef00e64c025becce101fe114c8d786fb16fa24543aa869b003e167c95688091f0d2df607f845310ee23ac43891730df61a6428f8b7d09ad338607f8453235e1bec3bf8eab12292c4e015807903b22c4a370c6990b921b8440440ff9c52338437d877f0d3239bc07f85c91012160c2ff860d0c0e3aac8e8881709d613dc745859507713aae3a9911881ff1bec6708e291cde1dfc34d869901fe445c00e8755255a1a4c7b0889123a22df639e893e81ff1bec6708e291cde1a6c34c8753122a1a4c4368913112225245be858501fe16ac2c185ff003a47449568f6481ff24fc23680ff091e3aac75bcb11065a308a755c69b1caa3d8c754c0790e5103fe357869b01fe3d7a5bec6fb19c238a43a98693112239bc34c85810afe2df42ff860d0c0e16dc40b83b909d613dc745cee71eca007403981b7021602ca737c4a5220538a68168ce18d6a33846d7c4a52069338634d801f255a1ad43bf8699240e167c2ff880919c2474479844a58b8e1292229c77f08a60cfc19983451b5e383e00f869b0d32481c2cf857f027a04ec0a393269b5f080c37d84c90d361a6435b8c1921fe36bc7078ee509ee245440b8c05235a17fc28f80951ec2069c4d24e0f8d36005c03988bd0f22394c63c906c9b5f0a9c15b8ee5002e06dc4178daf1e65114e264877f041e083415382b705620ca42294dd985c60eda194c6ad04061a6c6ec801700e622f40db882f255a4914606856b084e10b4286835906513766356869b0d2e3b0c03f82a305421ca41fe83ab1b8e094475b827105c6497a229c2030efe1a6435b8453240e167c6ec88090eaa1d4c7834dd984061adc12586fb1bb2096c2ff869b0d32007c22992ad0c1a181c00f859f0afe171c7078165004a2a2a707cdc923a236ea6ecc5ff0c1a181c6ec44538d36007c9568073117a06dc4178c0d08a6109c21683590279376634d8699003e167c956857f0b5616dc2e383b91bb23bac48f8e8a9bb314244174db78c0e339a6a2d2a10edd34ce3498817112213ac699846c902b0adc578477f9b6e38a437d8d45102a0e0c35885c70b92376488080af0efe1d542ff8e0f1dbd37661c185c91c52351440a8dd91b6e16ac35880af0efe17fc7378e858eaa446a737c6fb123e1a6c40b869309ee2244742846d00f2123c3948dc69c530e0c6a28dab102a1ac48864d45902a1ac45a6c11f1fa920566ec8db7070616ac08f8e29102a13cc71085c70b923f7c05787551a8920567148dd91b6e0e0c2d5811f0b8e20545a68d871fc12d361c185c90b8e38a46ec86ab0d661ac434d811f1cde3e3c7ef8e9b002e01dc00687290f22053c2608df905063e8412d849306c22d32737c3830b8638a46ec8db70b561acc34d8699023e121c23688d3231a11142c285810c0a3a947cd93351a6e1ca47024815870617242e38e291bb236dc2d586b3023e3f5c7c88fe71b0e34dc3aa8e9d1bf6334440a86fd00ea3eca714cdd91b6e0e0c2d58dab1c5239bc6c3877f1df539be71483831b56171c8904e299bb236dc1c185ab09e6317c3aa8e210b92171c8994e21890e2a6c4294e1da31a23ac6894dd99b6e0e0c35586b1023e37647e685c90efe02bc6d5910f1dc217fc88287552369383e27b88169bb31aac08f8dd91fe1381e90181369bb30e0c3558dab227616846db83830d561a642c085ff11521d542e4914e9baf4c9c09b42f785de0bdc1034db78d56452c1c185c7023e3fdc3588db72229330e349848f198536de89683831b56450424383830b5611b4469918d10a613d43bf8f049b571a6434b860f0102364e22685809b1f01fc3944d87890e2a6c8f74d378926096c67b8d368eff1a6c00b8411036e051c3bf4d4b8466351e06080428eff04dc3bf81349a73043407344a58d3212942c14d2f8cae0004336845b08c2158434c85470afe18140e64c2586363092695c3d107f60eca292c54d0a49226e906889b05c134a61cc827e9a4f01cc03881e89a370fc432881d6975b0c6c08c47eb87660b641fe82a087c31fac1f08bac9a23102c3fe4d059e7a147c83f4cf18b2e113c2cb8d0499cb341422c4c9189c2138c34b800308c10e6e3568db323822acc000839b18c231aa5f4c5eb0771267e1fd8946907f))) (q (ReplayFast.packedGroup 6 0x21fc4a2885f10f245148a1907f0ede331c3dc903f01fa1abc1ad8b2d227521e63bf845306821a642bf858500b603fc8a1907f1846331c89d86af207d217e34c857f0b0a14643bf84530682160c30686070b2a0ee402d86e1228a450c611913b0e8e2a5436f44d38d260f242448e6a89231d4c8a1434180b603fc34c849110be0d0443c85c910121b842c185850bfe2c4c47c84d301fe1dfc565848918ba0f247c287530d252b2e3bf8e791bda1d4c480c51f19c1134e252845309a6240442744d38a3e13346828ded18f6134a47cc69b004a1ca40cb8ba686831d5442f849100b6114c07f877f0d360d0445e8411005623e43498ce10792147c2448de691f31a6c2088031005622f434b92c7036e005c0398c4b00e60b0c5a88e772092363c84443418682338447c8901891239dc229869b0e5201fc96348f988d6234c8c68b9b1e090d0622986990a3e0d041e48693099a110c464917308da16ac2bf8b1315b50d0628f8453091223e427a83410d3624043948e76920301e403f8c4491f31a6c6e68ea91d1921e68a9885f81fe21363bf8c5f029e20363aa875322a91cd6249825b041a143e63b86dc89231dfc07f84a50702317c896442986c24d7a1c0c7532261053e37d86990b920e0440440fd8d321a546bf40f9a56a083202dc4a501fe1dfc196833301f203f402d814f1b5e0f861a29130829f12940a78c5f1dd9053e35784a50d3601cc45e8019001a00c462f912920e6448c43c8e5c80b703f407c8333065a03fc3bf869b00b61abc0a7848709120f8445e8c5f1cd90f8662f8efc829f053c62f8f04829f1a6c03988bd00320034018814e870313cc2c28583056b17fc8c8414f8d5e317c1e4887f0d261bfc0a7908900320cfc11a824b04420b0c71b87352179053e1019047210e2cb473a405b81fa03e4199833f01fe1dfc0a78345056a016c1c042b5856a0e0662f8f00856b122434d88bd18be39d20a7c0fd01f20ccc19f80ff0efe1a6c15a8489029e22f462f8e14856b016c0a7cc5f1d61016e34d8411127200ac2c2850f00b503f607c8333065a114c07f877f01fa053c15a8345207d0ad6229869b1dee40ec45e84111cce00c4244907b079209446cd414f88a61abc117814f228508be34d848709123bcc45e8e62829f114c1e4869302ba00743c8814e82bb01cc03f8ef50dfa3b1a0a7c3c910fe1abc229869b003a1ca4956907f1cd60cfc39a8235046e3bcc7b9824b05ba088416190b281fb03e419684a508a603fc3bf869b223e053c774801d0d5e01cc45e822e81f30cb4252845301fe1dfc34d80f901fa0574854911f029e01fc00e86af0e5208be3c8911d1cb221e4838415d81f20ccc196845301fe1dfc0ae8453045e0ad424383c90d261b7c03f914326d20e021e4c6991122233c0af846c87031a6c34986df00fe41fc39a88f91cd50ad63578453227508be229903e82bf16ac8cd844482bb0d148a1414fa23e0d1481740fd81f20ccc198845322821bf48d440f9866603fc27a80f901fa053c37f8340829f053c0ae8c5f20210576357815d238e317c85e415d894a317c856414f8df6431a07ec0f901fe13d41968331094a114c21d877f0d320d1407e85ab029e057c157815c82bf42bc710928882bb13d434c86ff25860a542ff88930b02233c680414f8406021c15b82cf0a221adc5c886cd101a05245d7884d159503f62c185ff2586432207cc0ff09ea0cb4198833f094a114c3bf86990d2e047c03f80f9000200ac012803101fa217c1a2814f0b56051c09d81350b0a069c22388c91196457c4188095054e081415082d7045e4a2c7109074829f15fc2c28447119223448af91cf2116333473c40fd80fe13d4043843b0df614441f080fd0b0615fc2ff842881fb13d42e185c9028e053c0a58bef164a2ff456983ad03da200c1e483810ffa2ffc32983f903a6219c4b18d8b167205740af80fd056a1244649485f89ea134e8bf8f83225a452c28f921a81f301fc07f84f50666129434c80f906821bec8bf8859206a4114269921b0b56147c2bf8b131e61134e81a8e2120890d0634c8d1881f303fc19984a50efe047c1a2834101f2217c27a869909a61604301c5ff102d134e27a8585088e4644465883111d20254269861b0c8606c442b89010c05217e37d915081f301fc34d800d0d2e0a9c1508205056e080c14584f508761a6c35b91290d9a1ca473a848908862324414885f00864a2c07980f915cd376603f82a305420eb41d58dd882eb05d40334e6f884e10b41ac41898022059409b813b037206241ac838b266138a636686b69c1f080c03988bd082220bc01582a716a2161420a4c7b8912094463d4b7d84e62df26c7c585198d351e28f8c269a671bec27991c6909713cc4254ced8912244e27d891296a306dc00b8b511271312e6258c0c96a33c2c6764913856e49e22f3c51909d6486a0a2c891119e11ac0a28442883321fc43d88911056233c486846b08da010c0228443088a1b7436d86490bce187420c412d90da471c8b9812c90f3124c39acb2d0e6a21fc3b3887890a316143854329905245cc2478d4708d503fe07f877f0d361a64229832910a21ab435a8913003e167c2bf86df1cd6450c2db85c900fe1f548a2800d0f22053c83f8283207e0d8489d87bb04b62d42489c4530d36363c36f485188a603fc886438984b6) (q (ReplayFast.packedGroup 6 0x2c4c57385ab091237bc700875310f11bde3bf8175040610ec35b82710dc231842db85c30902129402d8697023e16142cd857507721ed43a386f68f6b092c1398ae716261ed4383c4890e0e37ba3dacf8f16da13ac27d84f31d361ed47eb4b13962612247ee83451f1d2c4e6f783451c012bbe0d5861901dd0dae617836b081241a2573cfdb091237fa570c5ab0fe215fc2c28cfb0e592b4e0b28583174e033432d8968928b2514565c4871abd251661c8fd891f30d6c5774813897a15fa3bcc0110ef11c2e0128c5882eb1dfc101843b1c5205d237ac32d0419137e012801109a70594246434186b61ee407e4175894a080c02d877f0d32047c1a085ab0b8616dc2e488f902ea3f747ed8753068a1c2c62f85851fae16042458605128a32dc1dc417591f21bd41a085c90b6e170c2d581750406016c3bf86990d2e047c269802502ca122c2c2859b0aea0ee454584b90496019c2b5856509c2204c101805b0efe047c26f820d06660d147f98ce924d1137e02d811f10e246bc8af823506720d8448a8ff50df63f9a269c05b023e134c70282030912094426f83c9065a2b8237ac3410b9216ac252820300b6047c0088017128a3e547c78def0dea3a424a2c4a500b6047c26989451fb637e474d8fdf04a20adc1b0923e928b080c02d877f023e2b2c70089451ff12b2e08f805b04062b2c3a9834510f12b2e6ff8ff5128b0d8426f487990f23812269c4a50406016c3bf811f1f523e9c6f88fa10ea60d1443c4341894a080c02d877f023e0d04008801711f2134c7d48fa71be23e84749834519d9250627d8ae491f3016c42fc11f1f350d0634c857f0b2a160c314817500b6047c1a08f9b0d3215fc2c2820300b61dfc08f84d310273ea47d387718ea632b2269c05b0efe047c269870d868a3fea269c6990afe1614252820300b61dfc08f870d1fba134c7ed470d998e37fc383ce0109a71d4c3854341804a05945d3865b12d20ee408684b900cd05d625282030876016c3bf8699023e3fb47c98fa51fb20d141a085830afe18a42c28595198e37f4012801102ca2e9c246865b12d2092c1dc810d02e90d06252811f00b63f643bf8fed068a080c21d85ab0b6e17247f7836109be37f4012801102ca123412580f88407016c3bf86990d2a047c10183410d5a1ad47f68f93068a007c2cf857f1012122c7f78dfd097a3e940aec25102b912f60188cd5027604dc61d84d28683016c5a64203823e016c1018f97247a3f542528753023e1dfc02d86990d6a007c2cf8f8f0afe202424585ab1f3237bc247846d085245cc7c4886d0f221bec37e822fa56e3e42101c11f0efe016c117929d0ea60d1494e84a506823f2c10183891bed080e25282030d9a1a64012801102ca122c2c28595091a092c106887110ea457c4918c230ede3f4c3dc86e101fa35a47cf448d80d601942b784bc8917059400880250b0215fc09d81370b860f6c317835907262a2a1a0c4a50d320d0468a8fdb041a167c43888750afe20248b98949124616ac7fa846d08de1e6c611876d0f761234245864f0c3e311a117c11f0efe016c7fd86cd0efe080c35b811f00b61d4c1a28341045e35447fe434184061b3434d86990d2a092c12d8253068200c41238365003e167c2bf8cd50cf333e409d44d387b60d621a0cdf1003e481c2cf80250e52059409d813700ca0f6c04b8b58845f08344388875235e247449189150db21c1c3b6421784a605761b080f88227124c21440ff8d32160c2bf85ff0b0a464a02dc34100b6129422980ff0d361a6426980250e520594008807f022608bc2e185c9102616046738a8b049616140ae927724fa44fc3a98c230f762504491891d12361b7424392de82bb03fc0ae84fb0d36134c45e843b08a614441178165004a00442e186991026339c54585ab02261ca403f834100b612943bf84471192232c466918d22e620c44908923042e4d0c236926b09021d4c3b88067122a1c348e14217a23e0e04854902f0ee21bf41598217043619e438d48138d3615d46eb422f8d3223e42c1415d82261a6c2698729117a0d04252845301fe1dfc774815d1d5a3bdc3578753045e0f2434941138d36134c394807f00f200440b288bd004a0d0402d845301fe10ec3bf82030312161408986b716fa217c240806b0496204a42fc913082a0ac47634813887608345b6887109f63ae48af8ec7153e3a22089c77f0d36134c39482030312161403f80790022059445e80250682016c22980ff02262df485a8ef51eea41e415782dd041e1054438848122be4624035411380b603fc21d84a509a6009434d88bd02ca004439480790efe080c0c485950226092c2c280590682114c8908453090e44ea089c06b00ca486408984bc89a7134c1a084531cd5134e42f84d30b560d0422980ff0efe12244a2846d0792234c8c6844309d61244349914109f61b7c81f815d1df600741618812928b03fc42f84890682016c2298945079221dc107820d054e094412d926f0ea61a4c89d869720f24b1c1388dd8928b03fc42f848909a617242d5834100b6114c3bf869b1226251477c8073002e383c3c884eb18f641f24a2c0ff0eaa21e62448be30792234c43b8693231a34b242fc3411b55134e1a084a508a644843bf84530682124407f84d31cd61dfc229834109221a642bf858500b603fc24483c9109e) (ReplayFast.packedGroup 6 0x2ba423484d70b5617fc2228baf8b0a15f25d6c16526612e46692845e8f9701dc3e549eb8a7e27aa5bec63107711f162b287c482f31aec355817896db2d1c1684b599bf613cc6ff4b5196a238cc37e8e6496a31bfc37d8e36847f1a7c34c8247044e091411f8224813b31f41ab85a1013a46da59ccf0b06b10d9e5a58366965b19543084b1387f610140ce4b09933210240ce436d85f222dc203824886cf0db41a983b684871b2413283670485212e37d884a90cb23844328934960313dc61a4afd8a3e48b423043178d0a48da04dc27301350b3618b82cc95cf196c8ec4ae18d8e171456fc58315a715fc23f8caf0cae18a462a83b89327017c612494f87a22b7a4a3c2bd076e100420582a4924b0fec1148227071a251a47cc6b512c9112e2f992e481371afc9138027096e005422580690ad62c24067809b1759233620d842705fd1c7627d82b30e3921e628f846a90a71d6c2c0857f0c0a16d41dc442b8002001c2cf92070d461a64273842b08bd2136330866515f910ae22485810afa1a8c215481589f62cca3e2c0db1b211ed62b283b88f3b0c6413f841d05fd1e463a887bb24751dfe157936688a30e2c0b084511762012a120c38b06e6106c1ac423f847e09044c94779803a2c023b7c32502291c3e1b08b2c8e0f2ddc1738b868def0ce419980f88deb094c370c86d122a457c8d786f504691b5e16e8259230a47d2312c0f309ee189227cc03b06d21eca214c4f51765106636184ce851f1bec40a422f803e117422f855f0b45080e332815282eb04ec1c58678829f05a470340ff890e21fc43d88911056233c486846b08da011442986dd0a96192420c84f9014103f601984cf174e054c0b484c680b747640ac405980b2016c00e80fc80b70164357805b023e3fc207ec05b0406129402c86af023e03f44a281750efe1a5407f814f10fe24941178dfb1fca1d4c34986fd1f6610a47f386e1051e3e8a214c7bb08521b747d1824b0f8908be0ba884d0405053e1e483cd1fad03fe08f877f00b6080c25280590d5e03f44a281750992053c46783c9088a110c7ee8df90b0a13ec40480ff1fbe1e442148fa0829f1b5c08f805b094a05d434986fd045e053c7d846d780b61dfc2a1c11f082b1d4c7fd422f8406047c02d84a500b21abc07e8945079205d437e8fbd029f249443f811f0efe016c10184a500b21abc07e89450e8a00c47028fab1ff610a41478ffc81fb03f43aa878d00b2004c34d8025001a12940ba86af040610ec02d8699023e05940a785ab0b8616dc1178267043609e462f854302a2105469391f91d3a3f8c6c38fd6882b0164009869b004a003402d811f0829150e02c80130d360094006805b023e0dcc20ac41b265a01dc7f4414f802600942bf81cb174e1054202826704f20dca07ec059002600940ba86af0406016c34d8699023e03f47f785c9029e160c0e58ba70dae3f8a07ec20300b2004c25286af08761a6407e824b045e319c20ac595045d03f6101811f00b605d402c80130dee121c1e48925004a150c36e835b06721ee462f869301fa3f9c37e84148def0094252869b0d323f7c0b285c9029e055c0a985831fae1b5e1b7865b23f1150e02d80590026009425286af040610ec34a8487079221fc11a854304ce48c4117824708060bec0b286750b6e35722a1c05b09a7047c7d5417580b21abc101843b00b6047c7f584a5003a3f6c24383c910fe24940ba8ff50b92202437085951f4e0a3c6ff81cb045e0d061ad92cc851f096459683410db908be01284d282eb047c3bf805b0d321a5c34a80590d5e3fac7f98753040612947ed84870792253c49287bb0dba1b5c125873902ea2c44570879c82eb0d6c1b08cff1f4d0166101805b0efe047c25286f700b2005c11781751fba3e3c74d8345122505d6117811f0efe016c0ba86e10d321a6c101843b0d6e1c1c7cd8ffb023e1dfc02d828f04061a6465683450b0a15fc2d58878845f016400b8003023e1dfc02d81750dc20a3c37b84a50062080c34b86951fb63e547f98345079221dc451820d041e092c1538a0711f2091a02cc6990d361dfc02d8175040610ec35b87070dee09c425280310d2a047c02c85ab0a8611142c2867902b60524123824b045e3f6c6ff846d246a0112117c17500621a5434c869b0efe016c101843b0d6e1c1c02c82710dee16ac2a184450b0a19e40a482470496056c221800d023e1b8414784a509e613ec07f846d11a622443498827235e3fec3878045041237ba07fcfd700ee3a6a02cc17500621a6c006811f0efe016c370828f0dee080c34c857f0b0a1114467805901fe08ba20ac7451f750a3e3aa87531ff108be101805b0efe047c3498ffb0dfa32b411740598dee080c34c857f0b0a1114466892311a222942a188cf02ea1b84018805b0efe1a5408f8f951fe63fd43a9834500b210543b7869304961e5c122833d051e0bbc7db45438dee12940ba80310406016c3bf8695023e232c468916f239e1de47ee8f8f1fb60d142a189130f691de646491730dee11b2383c03100221ca40b2848b04e6019403585950b3615bc56985c307711bde3bf820308761adc0ba84810ef21a6437b857f0b0a1294101805b0efe047c5738b130e0e129402d8b25823e3f8237bc4a500b6047c37b8fe08f6b3ec41f78e9a8def047c3bf805b0406129434c86f70916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1e15888771126082c10782950f1e0dfc1828345068e0fa445c4eb78bda0ee262cc705024d2c062b7811694b70adc63c44098812100c0a849bf94b6272405f898a8dcb07f410089670d4a002c27286e5056e0acc580900c92ff26fc4fc80bf12fd1b96352800b09ca07f410089670dca3164758c51f14b52c0637d8b00901700ec4054d279a4e0abc1588e8c9c5307fc0fe89d113ea38a43cb8d6e9d3b0abc15b8f469d171224243883e944b3a2c4d487631449318601d8c608fb3001409b813d072a1f62748c1651b5d37260fe8dc89d171da44d4481f801200140348dd9021a207a05ac5650abe158c05a4e898d4e1a6c0364e7f8ca6075a4dbc5ef136d393e08f8f0e9c6f17ac2b783b894ab38d416e8de4934f29544d34bdb8dfe2f6a4c6c0e70a8a367a2dcc5b9077125ee52a8e28817b25ec4e5898d017a283a4e2c9c5130e02f45044e298f2e37926e0c1ff04023702710c6a10d4a1cda6e4ceb11db20d147804da98dda383a05ac009000a019c34d81ff03fa1a843768573050620e452a80b49b471a6c0ff81fd0d4200ec2f693570fb935ee34d81ff03fa1a849268283064e1bb2206c40d0bf61e948fb47c78be61f1c33c49d7800a04da4bbc1f303e225da30ac61513ad34362f9813694df0024516c16902ad26560ff92fc84ab09544be8da31329280600285f102751c5638a89dc92f307f497447db83fa080420d904a811f25e404789f68c270f7409a40b5801200142b08067001602d40ff81fd050620e412a8613197d11d601d86a1001232bc34281c90d4e001434d81ff00161a940fe82010e5e1cb4298852905ae102428c855f0ac2159417f8931016a0c6437880690fb61edc0a0883904aa32fc23a86139c26372c3098e6c88eb095434d800508ba07fc0fe84751ade294a41cc0090ac200142b280691402265223ac005001602d4353869b0d4a07f410086a10da626245af89f512ce20e423a479983fe10148e947938f261e6453747938f2629cc3ca8a2c94f3101466b4a559a1a29e43698a549a1b1b4436a8a52997f07fc0fe8e631af6388a500c55f1b5232fa4d8c6d10aad26ae2b382850a21210e68689f4807300e4421471593ce1c544e8408f92f2023c4d5497992f20224500497992f202344d84a01811e262a3f2c0090496001403486a10d361bc422e86a70d4a07f431d87170fca37244c547178e2e280231dc1ff03fa3af475882511b99023e31d808f12fd156e4fe855b13f1281610081fd059e28145334e1f83fe07f4192805d04fd156e4fa86490ab538360fe8201135626bc4b34a0583fa08045388a051c1a295a27cc6a70d4213e223ac08d0e2a11d2707c009000a07fc0fe839900ce0a0a500ca010e222812453c571114d263e0fe8201131e25fc4c689891c1b11944b343bd946e159c51a434d877a0d32485c7470d361a8495f86ed063215843e648a78d4a1a842b2881f01ae1cc21a6c3e7069a0cac45388b10751207e0ff86a504021a842b28dc10e61040e40f88f316a6040c29184f70ffd12fe25f8617121537ee01b883e9bdf14c4004800b0d4a1a8407485710e61043e298800900160bac08780e89a731d1c34d81ff03fa1a8495f86ed097209fa0b1c1ef0c4e058a4c0c00903fe002c0fe8201063209fc69c82fe92f726044e080c112f5260606180bf13011b9e01d81ff03fa1b9c6744dd9801200142b8856d00d1375e004800b01ca15940774dc9807a2baa6e0c31b05fd36fe24489da9b5f002400281ff03fa4b4a540cc931c1209648074a318d361a84379856d08ad1e5e0ff81fd0f2e096412d8f208f2f07fc0fe8f2d04a23ce23c9c7930f2e28ca3ccca810f3228c26d5c125033d363e0ff8d8e999f07fc6768ccf02b133b6004815294f7175430a880713ad1c5e38a871714f5288e0ff81fd13ce294c5008ced14451f660fe87d89b3f14c41dc4d9ba37e2c6a6b9c00902b11f463e883b8870b1fd41c2864b139935be6b98d6e8333196c1ff819903d1363e1fd837280970ff402549098c2a24226bfc6532575156e0f985d70ab535a631586550771357e32a815891ef187c47b403f807e35766638e4f04a6387a696c60d07712f5e0198cae958f181c2cd857c8ba32b1c34385d10d7a00cc1b88ad717ae367a693ce7f05663cba68ace9b023e3b4a682c7a5174933fe3ad8582825b121c0964cfb86ae46da055c2f500f60a8405580e899f30b748c28c4897ef00c455847cf836e49121cdc6bd09421ab437687cf0f9217cc1cd468382ca1a0a5bfc0030d622dfa5fad1ad231a025422381a717ed2e6615b8bf491830ac49b347f78f321fda2adc55b11811a0e00186828eef035c5cc43dd87ba1dda676c20519a933a6193828099ab331c6b78493091240c2663ce0d205209648014cad92d2054a575cdbf1b96371c12984871b822bac6e4439d8bf60e743ed4c9384a2094c71a4c7b9e4e09446ef47f787e61fda62ccec71dea0ac47564c4d885a4972483c8010c961e644834af387a20f6c5794777872e1ddc1ac47d589fe0ee221ac4350faa164422f4c4b84a603e2623c45300da007c21586a725d92276293889c98770d5c63e877926921e1a61cc6ad00d91a2e0db868a985f16fc2cb83b8984b1ac45ffc75900d92ff620e842507612fbe2b0856f01cd057e243815f18992ebe2d58bae95d316ac0e544698912) (q (ReplayFast.packedGroup 6 0x6522ccc6a7108a00bc00586a50a561394274860b0a0d1366100909d03fa409415886fd03fe419c3538009000a18a48e78819041631e4624824b1c963d740b2901c8123024474490d88123408c27581fd204a1ea40ff9067000a02442c284472582232c468833f1062473c04a8c79034e166472540918d4e3f244228087040242740ff906703fa40940178009000a002c2bf85811c0e3c1c26c814302ca039c72580911eb9408e7e4820105b200bc353800b108a408c2c089b50b221842811c7a90b0a408c815c4fb21f1408e51b844702f649525e5c75b0b02113467f47a9840207f484e82af2049198e33187a8942710140cb8a1282ff13dc15986fb041621dc5e5883311d605fa67ed0f9218e0e9c7fb4cef8f5a4a543db4c918a7e4a5a44ecbe123922fb229dcc9119dd127624e8527113a33f429d50038f8a2d022dfc5bf08a9214e3ad88530c161602178c2f108a9388e38084e10ecf14a43b34d2d803e14cc2cf81cd08b514ee34b845c8a5714ac29d4d258b8e14ce00f859f1a4a118222cc4590a6533f6000800309ca1a7423d4cf18ae203a2316c60519e1164638084e509ce14a475e449f8d3e1a8c39844598b22127c22c845b000233f2299c62d113a408c75e8533200518b623886a30afe18b424e90290b0518b634b869d0c5a11f25c8cde31c460b7471944498c46159c224849f1a5a15f2457c01f0b3e2e42315cce50b3e18ac32b8bce8c6318c445742ab80560aaa311c62b0c6215f208ec0150c4502961dc85ed0be62f3a02ac3250ad6029402a811c9b2315ac6c850298b223af2642cfe1190a4392672c59f0af92a265448582992300046354c85874e42c2617c02500d516fe35185808b67255c1508b0d083e0b52238c5b30b7e1f5423890230d2e3212238c5bf0b661f542938471185e3af46724c858b7e16cc3ea90230d3a324424e862d190932462df85b30faa30bc75e8c90a047227475e84e0a043006c571500f80322b8a411cc13240d18b6000845c8b2f1ac43ac92b30c5a0c32285c3b91046142c35684c48a17006c2cb850a9de707f40ff82829047165c41145cba26a40dc15b8ef28b73172c2dc500b89620ee23eac5030fa932ae08e93390ebe10b4655500399e20ee27fcc7ab164605422a0c541036116ee2dd83b89e431ad403642b5901217242c282b519fd18a64768f208bc31d6c03644a98d7a32bc254847c8b8b1b242f085c50c5215fa791c0810c1e2c1a6aec9131f6d331e6ae8cc71e46096c83547a98f522e927fac2d722e13f8e27d8fe29e031abc5524bc787da2f1c7804fe78ffa0bfc39b4ebd8c163af26d6cba11a221ff4398841f1b593f9692a84428ec70abc3b14fe3a3da306a791c251198d3c0612c86da8a6b14d41c84d27823e3eba4d1cd271d023a7479145cda5564a142e689a2952f000c0008a96895312a41dc42d1a4ce0b44191873084cb0b741f6426384c609941db4ba9855e473c5d44eb39d963acc1588f009faf0c648ac4fb3802608927d4c6970d2a1cbc6658fa58cc61ff267bccf710f518a601a86289f47120438544d182ca134269cc25305ba46f257ccd3915f2310a482c25b091e24146214f998a32490a7cbc165004a1a0c0358325019a0a0420e8393265e04d27cac58525b9162e2d58382819f001c001806b00ca033c18d858a97571eac5d5847e99e7185c6794c2d8b5630b27c8c01f1b293e3e610830d1f1316ac2ff891e9eeb211426f4f398eaa245255bc2b10dfa2ada79bc0591db13cce2c3848508893cbe43b887f19993cb60078ae281230abc0798c7905ba21c443b8d71106602440624f29802e4b12793c05924a53c864688d129ad317bc6b44f078ad635a2483c5d7120d3be601580ee9def0e4c4cc405d80ba4cc2777c07901dd2f067c1912d0a3e450213fc38d04fd1c7e27d82b70e3e2a8a5ddc07505861082137c26f244d2bee3598afa977346fc6364b8f80e64baa5b4c49316d12e3605880b3054e4d725c5c69701060a845868323241632dc16a453b8a760ee23b3c53907711d8e3b1876717721da45e047678ece1d945dd4763971e2e343b18b8a8a17142c22d4eeb8ea61d548974ee98dfe4432772d1cf25b53b163f582a29d7b18141dc4eb9868a34e273fc66512d12d5e2478259123a2d5a6bbc25101f134fe3a492be81bf037c8c54c138c560aec308497190b63b3a4b6c65d12d91ffe4b887fe84ff0c6411c827e922f0dc448b46298c5231546094d0f803e343a21bc487086e46942364d3984b6083244dc3f711352bbe0158aee9613107c5844b958eaa2e5230ac5d50c29321e37e92a8816b158405a48398ac620e2637c3f91afd02ae38180aa988f1bec8cf436d8d8a0db24a3c2c1128d24de2168936984734fc6bb48818cee220206ac00701a930460098c10944b1614512490b921634e20b1c3cf02c50c7e18f92ae97c31bf45f0471d8dfa1c72609c035190d1b6600e86d880c300b40304bc387f239fa5d3c60f188d2bce1ec8af28f9f005c3e748f9802a23e2493c013124d2c460128ba685c70b8c98444d98cae136213ac01304e925960098964933f0e344cf4b0587ae2f9a562c6bf160923be362931891732564477479b8d6631ba3b6c6fd17851b6610c8ac48bbb2c4461187bb0db21db43cd86dd0ab2187c1f985dd08de193c5bd478f85ba147c11992151825) (ReplayFast.packedGroup 6 0xbc50480ef01ca375c29e85450e42231c3d48ba50ffa29042e98a3f083a107c184864704020b645148a0907ea022405d80910012001400581fd03ae219c4348d8b11320b841ae822d13b2387c92886692655046e005820105b20014004932307f2194c04480bb178621ac4b987f4818700240ff8c52816b156436785568113030c0448009066e02d4044802f0cba046c29385ba8237030c044865d000a00bc004811b151607342d585190d3607fc10086a1032a15942b182550de2172440589a71c4a396c52a8c951155046e044865d0012030c18e815103d2107c20e802f039a080c00281fd24a2046c033431d811200bc0e685ab016a030c28c8009000a065434285650ac6149c03385c9063a0e34926841f19ad0c76004800500ce0d6c34d81ff04021a8437882552422269c7128e5b14aa22aa0cac0890cba00bc0ca42cda3c608d2101c0b501860224017800903fe456c29484090a7207a41dc815302a205de2de8372816b030c044800902ee080c33b91d902a6456c00481ff040210240a8893106e61e9c05a4203811200bc18e808901860024101808902ee1cac0618009059a25a44dc417781860224017800902ee0c7419bce7f02a50c7632e85bb0a8d0b3601786a700121a842a385b90d120b2c23e41778186417404485630d4a1a8439740c381121a9435082cd0cca30048ec80c302ee158c39742cd859a030e044852901862bfa166d0311e3e0b3410082d9063a02244e280bf0aca05da18ed03104023ef40449031059a0cdc0bb855f09d21ea404883a3063a28444e08cf314190cde05f8088863b0b7478f42cda062022428c86a70012001434d81ff04021a8416b88cd22b61cac39282cd063a3214274833702ee19746b9835b110a2cbc46d89b909021eb437880690aa625141429174866f13a41008c8501121c9439587a90d4e001434d86a50d4215942b0855f066e262c22e8a5d1392298c5af8a5f22ea0fac3238e8b0c7a3ef47f487ff05621c9a274c1ff1f550cde10084eb0d360014044856108ba45d42b28549190a1c9439582d70a32024400484e90a020cdc1f381590b5611bc5bc9173049628ac034894510da29444e38a531312296438486470ffd14064e18a33145e236c0f683eb0c8e200430b848516f513a6044856104020b5c28c835b0806221446d881f14562b2a18ec53f0a5a05da166c20103fe0224392872b119a1ea416c8009000a002c9918a3f148e29040f6864707f213a430b8555059a0c743ff898689d3080416c8089146e157c05f8176863b1cac523820103fe456c466856513262cbc0bb8a35145219744838a3c859b00bc38887ef148905de01780090d420ee42a385ef0bf211f2061c657107d02fe3538b0e8113419405f8089059a0c7427480c320be26d44e58177024a26ca274c31d017e0b3483280910c7a26d409585a10e1a286a18ec201017e0c746428089012213a478f851f1fd113a610083a72176147c7a6431d859a00243508c50859b024408f82cd011202fc10086a11e3e3fa428f8b6f19090b3601780890c22030c05f90650d4e07fc35281fd04021a8499e83b90c7a3ef478f8fab05ba283c8ad82cd06c61cb46748ff104a6277a166c02f011218443538583030b172468840c394ca02fc832818520d6272a044c6a5001613a427290650d4202246b4883f0cb2196c81d8d7281131a9400584e5017e00bc00481ff03fa080435086770a0215a42b58567059e25c423d8c85139e233439681c71a2217244c789af0112210a05fd06504020b6400586a503fa28e406184e509d202fc504831d1bb220fc28082cd1e0d3766061800b0d4a13a405f86a10cb21cda41fc02f0d4e4cf41dc42cd854e0024350847f00161a9427281fd040214042b58567059a263a18ec1fd040235a4280856b059e261c4f982cd8182268a05fc6a50016030c27484e504020b6451c906503fe07f435088cd059a27cc05f872d063a15a46b440bf8016080416c800500122b9c99186a703fa19642058dc1267a261c28380bf13450c7600580090d4a030c2748ae70639030e017800920da030c30890230cb220fc18ec31d02b120fe061802f0c22196471040c38016080416c8005001241b49918a3920ca00bc83885ef20ea197c1dc883f1412030c01785ef07720024002869b03fe1a940fe86a10e62338c3e685690ada27646ec879708ba11ec51a8d6f1bc920fe32f800b000a00249918a3922b61c8c688840b14821e8c6e08981148628c441f8986a0eb419410082d91472002c002800920da4c8c32886a50d42291c71083f90e5a1fd44b9886b22b6080416c8bc3017e261c4c984c31c3e1c2a838c6a70b0520fe4ec80bf0f2e1b4441f506da0be4194835c6a70286160a832c6a50d424174831cc810e6d417e017865b0c21320600481ff0d4a08043508409190141760048c01208f054c3d58150a0771cdc18ec1ff0d4a080435088cd22b60c743965031823e0242811c02f165906560ca83b8a03b0ac41578ed89e0f0b3c4f94e8994e6119452c4d938ad21cb257fc6a700161a946c985828f5300bc32b86108b33017c0a944d98b0217a42c141958d4e002499e85b71959024687c8e8921b2024476e8201213a07f481282b10dfa07fc83384d921de16647ae8c491126223446791af0416083c63c824b067e392c0b2870b15fe))) (q (ReplayFast.packedGroup 6 0xec51886f30203280c1dc40d7816a022417e82eb05ae00e40178005001607f410086a1076e046c06b81f107721d1c51593130ace12048ba8d3512e20b3c67e87151fc604020f8c0b501120bf434d81ff0d4207c437985ed0f9217ec1b991f683e31a9c00486a10bee1c642f58457132a1c8c3d6411b816a022417e802f00121a6c0ff800b0d42039c0f883b902360dcc2de87c902a617e437941f18ade28aa08dc0b5023617b43e489b8823700bc34d86a10de638dc6b94101820600e4048802f0d360804350810104a6094405f86ef0de217dc1dc84b91ac637ca05fc201218102d635286a1016a02fc3984101807202440fe820103e102fe044802f0d4e02fc0808089005e14ac3538c67011200bc2ca852a82031ea43a185810bd2367a05ac089005e02d408083b90236093a0f8d2b11f1507561ed89d68237022401780b5020229b2081c0390122080497a83a709d1040604480090016065405f80ee816b0024005856319e100e6044820105b200bc3538009001600e405a811b0ff21fec0808def0772040c520872101de16f42068376820700e435086a7016a00bc08d87f9011204046f783b908961a9439c87310a7a1ea42c041018072046c3fd87f904020b6405a8089017600bc353800b0d4a1cac39182eb148207541bb803b03e2103406b83b9130e080c4ec81010da628d42b384e520be160a080c20101220b6405a8a2901120bac01c811b0ff61fe435381d506ee00ec1db83bb02061c8c520880703e2040406b898703e602ec10189d906f222fc1af92f503fa319449d893d0fc209743ab8087055e3c1a101c1ff03fa0a0492686cd1bf5040e10082d9011207c406b8987005e00e408d87f90d4e02d43fd81d506ee10341dc81010e5628e451e86490e4629042a780bb11e6040c29283bc83e3080416c811b0e5628e40ea8a3d0c9200e43fc86a7016a1fec1bb8a29011202ec0178009000a002c99183f103ae21a44798525146a17dc5f783b883ab080416c811b0e5628e43918a410a9e201c01c87f9016a28a43c68089017600bc004800500161e8c521837d03e24c8c07381ed0ca20fc471b8a351556178c4a8895b23fa258c487852303aa13243008611147d07c63e1811b84020b6405a8a2900721e3404486a70012001400586a50d42291c3db87af1002046c1f9803b14120bac17e83b7077607c406b814301c6261c9958a390e5a483c37389d912ee0dec4ba8311166d07c610082d9148e046c50480b50d4e00e435087af0f6e17b451483f30f1a022405d802f001200140059323131a194c06d920d147225cc4358d1a816b00e43c680890176080416c8009000a002c05a84130406290c0f887ab029a291c6bf9322840700e410082d90f4a080c52341f1816a00e410082d90d4e1a843dc87ad03e21cac3908a09061229020f8c20105b228e401c86a10d4e1ee43d687f9147a176405a878d011202ec017800900160da406c8a3503e204040a98bef0bf20ee20f8c30103fe1a940fe86a114121cc418289d90dd20a02080c08904020b6439180d714820c544c340b580721e3410082d90012001400581fd063a291c3d587a5147a290c080814126560da405a872b0e4628e4520854f0aae1b343688fd713b102d62ec80390ff21e3404480bb04020b640178def077202d451c80d9140628d206cc64908ca149447f85b0816b07c440280390f1a022410082d90a7a1c8406c87a91482261c51f855d016a185451a85f11475040610082d900720c7452387a514861eac51e85d901121fe401780090202054c1938def18650c9e01c878d0112080416c800900161cac3918a3901ce290470f854f13b20e1c36884668203002c10082d9000a00249918039063a291c3d28a430f5628f43c6808901760dd41c7838d2656276408083f514121cac3918a391482153c4d841018c9a075c0808866863b00e43c680890176080416c86a70012001400586a10fe2080c3d6814d18de4c8a101c08904020b6401c878d01760024002800b0f4e28f4325820303ce4c8c1fc92ba84071fc4044802f0d4e002c35286a10b0615fc30885f30a5613946c98ebc82371fc401c8089005e001435281fd0d420b5c6f787370a8a0ee408d803b0bf61f1a08dc089005e15141dc8039014b1a9c35085b50f5900e6044820105b21a9c35286a102362c8c01c87370a7a0294514814d0e85029610082d902362c8c52386a10d4a00e439b80890a7a1ea451f8645141203644c3830703e600bc5508def0772174c1fb872f100202440ff81fd014a0d841ae822d241a27644b789750dce0c9c9208b3714861f043df86cd06860a041c98a14814b080416c811b1646291c35086a500721cdc044853d0f5228fc3228a0901b2261c1838def154202ec017889b0f2a0294521403984020b6408d808901c628e406b89870aa202ec00480050016080c3cc899514f24cac01d89d914860c4401c420384020b6408d808901c628e45918a47017600bc0048a2904060c741dc8719146a16dc51e87f7244a149218ec20105b2046c5918a4707e602240718a3901ae261c2a881f30c9e1a94350872d100202ec005856d0ad228d42728a3720be28fc30b84bf120e179451e81431339080e08d819583ce022208dc20105b2046c52381951a22197c4dc419584020b6408d8a470016001400493230112) (q (ReplayFast.packedGroup 6 0x67a06bc58500d2146401780050d36002c0fe82010cee158c2af8565045e02cc167808f01ae02243ba87e881af37347718d8d1dd902d601c800904020774052815907f60ec2054c9e513c225f44f389e303e629ea035ca2501ae2872034c0690b6e01ac034868501b61a9c004869b0d4202a40a981570e421eb453c89950de63132054c16900d101ae034816900d6036c080406b80d20024081806b0bde16f47fc406b820601a433a800900d62e94591815880d71a8400480db08fa02d4034868500721a9c002800b04021ecc1b7816d062e05a40358cc502a6045c21383210762064c33680a90345064e01c800500161a94273818d016d05b601c86a7267a31fa08dcc310349040e35086a5101e01a435286a1020605ac08d41038012036c03480b502061a6c35086ed0d4a36bc08dc7c50e5d040e342842d02da331205ac69b0d42036c3768069001200140ff86a503fa0a0c0b580671b5e341c1c6815102ae16f4591872e80d3036c01c802f0d4e0024002869b0d4202d40ed81dd0772158c2af856508ba04040a1814108fa0ddc3d9879300d20e6434d86a101b600bc01c80b503ba0ee42b186ed0aca0404002855f08ba00240a1847d0d4e05043d981db06ee1e4c08180698d361a843768009000a07fc0fe89a700d2410c841910f224a39c41288dbe82031a6c35086ed001200140338ef3134e064a05ac0db005e040402e80a50772158c2b280b502ce0652080c0db007200bc34d800b0d420404052819d0772158c2b286ed020606540dc811a832b00240028069134e1a6c35086ed03270954739411b81b600bc08080a50772002c01c819d0d361a842b186ed0206269c0d2899b0d4e07f41008123171e04943c387ed10ba02248a38efd20821d8c85e410381b63a446bd410181b600bc34d81ff03fa080435081010cba0ee42b1855f0aca1bb40818281021b107c21383b082071a6c35086ed0072002400286a50402269c034810307aa064c1d88c9908021cba081c00500160804059810307a6182420f83b08207001400580b303fe07f40478dcb1d763abc77e82510e29040606d802f0d4e0024002869b03fe002c0fe82010d4205641fd8d8f0762038c3d6842707aa0f4c1eb88c70e421e0c2af8565121602cc047828101121f946e489d481b700e401786a700121a840e6856101b6231c1dc87ad03ba333c05240db801217e438c85f10d4e001434d81fd01b60e2c0ea8359026e19bc43e40e384020f441d840db8bf2280206bca2513521d9453540bf83fa080454092f4816b00ec34d86a10ac615946d440a58072002c32b8665034902462798e6c81131c5c530405d84022ff201cc0b501120174071851905ae040c01c802f001208040488481039a05640a9835b0bf2236c2978c848123022405a805d01b6146408682d7020600e4004800504022e7464280910b562de4125825100d2035a048c089016a017406d80e30e5600bc353800900161a840a989b90f5a17ec4c6405d816a00e400480050d3607fc10086a100ba024423d8c85014a100c080811b0b9e052466b8373185e00ec06b86f3091e02fa08dc0090016022402e81e701ce029410080390d42024423d8c85021a040c0a9838f1c3e3564128870b01ad040604480a500ba079c1ad820100721a84004809108f6321431f80b505ae040c05d89c7149607d41f581d70b5621ac4dc89730f1a1fe49078e88814b002402e808903ce170c0ac409180ba04340818039011200240058201090202441298251017e035c25b9175014a0d6c0f385c100be039a052c103016a0b5c11b887f119e11142c289b48123017405a80890012002c0fe8091014a09fc0f38a82814b024405a8319014a170402e40a5873229d2048c05d020600e404480bb012200244ef8195137a0fac052835b06c2346c435815912e6197c90789ec814b0024005808900ba065407380f1014a120433a810d016a0b5c0818039005e080435085cd190a07d410a85ab0b32035a052c0a50122080408f8fbc814b277400586a509ca277c02e863f0072022405d809107460e9c7f484cb13ca408c82f8659137a27b458c834f07090176086810300720244017800b0d4a029402e80bf04a6277c08d8203074e040427289dd0c2207c47f442038236043405280bf0206094c02e89df005e002c3528201020213944ee8611217607c626589e48237040c05280bf021a094c02e80b501120bf401c8009000a1a6c10086a108f6276c6428487091e35648ba811b01ad040601785670201046e40f8b20821b18f401c40bf8072024405f83a71fe1035e01c80910402358c702405d814a02d404482eb001207fc0fe8281071a0e640ab802f01ae0ee40ff80b501120bac05281fd05020e3477985eb1c1e1ddc02e40d783fe02d404482eb014a07f41408399071a3bcc12582fd05ae040c01c8009000a002c10084a7021a32140738067046647dc240922910fd029605a808905fa0bac16b8103007200bc004820101ae092c05283b906c62fc43fe8c85046621fc448811b00761e943d18981249a05948fb411b8e8e1a9c34d86a112161bb41c684811a160dda052c0d7016a022417e8009023607c439186e7014a335c2db8a2c83e31a6c35286a10e5a1bb43e487fc82371a9c35281fd0d4217dc37484bb0bd61cb413f837681af00bc34d86a101ae) (ReplayFast.packedGroup 6 0x1a8423f86a70d3607fc35281fd03e6029c01e8cd5055e2baa053c03b0a92293c52886151499022e034869b0d421bc4004847f007205cc01781ff03fa1fbc706898f140a0f3c40187e70c4e20740d880bf2412156c158871319aa294a02fc0690d42050c01c81db0282076401d86a703fe080417f805f0f661f341c1855280bf00e40ec80a6807701a400486a100be00ec01c802f00161a9405a808b0772054c0ac81a50cb240ea045c169011502d6045802f186602cc05b805f016a13e40458009000a054c0ac80fb077e04f205bc05f00d20024350803b011600e401781ff00161a9410085f5077204940a9816d033e05640598659253e1cda05ac08b005e02d420f8427085a036c61940b580be00ec03480090d4a1a8405389b902b21cdc20380c2814f01a401c81ff0d4a080435081dd03b63f9a052c0690d4a1a84398872d164626e202fc08b00d200e4017800b0d4a1a842f783b90cc2195432f81a519321cda02ec039001636aa01dc08b00d200e40178009001600ec2f783b90cc219547778c99034900ee0458069007200bc004800500161a8423f803b0bf20ee40f080b51dde017c18d8881126a26e427c8b2f01f62e3c0db813d07a62d8405b403b811602940348039005e0024005805d01c600ec2fd83b90c7e05b40f080b5034a3bbc70f86591372002403480391dde029c05d86a70d421e343db8b2f07760f6c0c98803039a073c06c89c718de2962071c05d011601a401c802f0d4e002c35080e30f661eb41c786e303b223841558659033a2cbc1dc81bd02d6045a071c0690072002400580e302ee077c077417781c6100c0bb40e3811605dc1c789950185017602e80690d42022c01c802f0d4e076447089b919321eb432c8c3280bb02cc02e80bb01160294034803902e600bc00482010bf60ee431f80e303c21b9c77783fd0e4626641d883bb07a605dc6c7878d0326200c0e681cf01b2285c4e38a5913b606544fa41cf80d200e40b98a691396286c4ef819513f1073601c8173139a29cc50f89fd13c606560f681d107f20dfc1858c72832701a45338a5714e203662eb80d882ef24d401c40b384020432045c0b30115040e1ea813481c701a401c800900161a9435081e101ce3bbc64c8659101d022e01c800b01c6022c01c802f000a05dc0c6865b020505de017808b19da195475b415383ba00e2053c1fd04020f7c05393288117029401c86a70012001434d81fd0116054c0c681770f0204ec33c838b02a1062e32a8be882ef00e40458153031a2bd4676411780d200e40048117238a3bba0a9c0390166002c071c1a501c6199c01783b90d4e2112071c03901661b8c03486a10d4a418a059c039011606e4004820103160ec41fd8150811700e40178005026a054c1dc816d01c6022c0f180b282db00e400592f082a700142ca8136814b00e40178005001602940a9819302ee05b41dc87fd0cde06740ca8135093204da0cac6a70d4217bc0a087b282db199c32c816c82ef01a401c802f0d4a1a840bb81950cc20ee42f781d920c506560ca8177007200bc0ee8a6f077106560bb8153014a00e401781cd084a06543f681dd0b260ee20e6c6a703fe1a841b9814d0f59065601786a70d3610941c587870fd905de0a98193014a00e401786a70d3607fc005819d07c61fb40e683b9032a18cc3c381cf071605da0e7c9b7032b1a9c00486a1032907360a9816d014a1a9c00486a10caa06563d680c302b1064e100882482db00e40058201033e06941f183b082a700bc20d87ee81f700e4004800b024606740cf894f1abd029601780a50fdd036e01c81dd001207fc005820107620dcc6af81a4816b01a401c80090016078407340b38caa33b2052c0a5007200bc00481ff00160f8c1eb819d0346196c3e840a583fa0f7401c802f000a002c3f683e307ae06740d1865b18120ee2034c0a50166001405a806903fa184c07d80b501b602940598069007600e4017800903fe1a940fe82010d420b3c3ed816d077217b463f815302ae24c44ca87a50f92482c397416d816a0014005855f135903ee07d80b501b602940598069005e0014081cd0d077103ee05a8039000a158c2af856512d6023c0448f0481af373472884f51cc902d605a806901ae16842e48c6081af00e40db8009014a02cc002802f016a197403485ed07721594033855f0ac600ec353869b03fe07f4350867902760f7442e808901ae1bc40e7924d083e16041b9818d02a1035e00480a5016600142b2806703fe07f477982551072389c70a82531cd902d605280b300d200ec01c802f0012001400586a503fa054c0ab81dd031a265405a8ca90f8e0ee205ac0690076029405980390012054c0ab89950f4a077463f86a108fa151c2b18474814b01a401781cd014a0b2a059c00b01ae050c01c80b5033e0674002802f00d217ec32e83b90abe15940598563029200ec2ef8b05011e02243f281650aea00e40b98009000a002c0fe813d0fb2038c3ae841f1612494407d40b58cde01a401d812301ae00bc2fd865d0772158c34d86a70d4a1a840b281250f12154c6d189a10de20c6439740a5814a02d41ea80da81af059406b410193e227cc4fb832b036502364c189ef011a286206bc6a1001211f435380d70afd036e01c800b01b5035e03485fb007200bc005812501ae0ee406dc1dd0cae)))) (q (q (ReplayFast.packedGroup 6 0x9448891a10b563a5c2ff8075001e2a220f6c887239e21b48af81ed03e20d840fa8f1b1baa08dc1a282d7041e0a9c33541f5800a0d84452807b0e5203767008237068a0b5c06e833c83e300147888df500f61ca20f6c251199a469c03d8f1083a33fa40ea81d103c71bec7fb41d19fd221b434988290b8e00cc26782b902ae23ec240815b1aae37fa0e7cfe9039e07447d541e1867e4c5a0e8cf9b039a07440de886d22be075c1b081df96363fc20ebc91d1f823efc1298b9283a307440eac74f012107460e88fbc839f073c7d541d1839a07520e7cfe903a207340c98887114a20648e7886d22be3ef47cd8fc906c2073c1588b1e83ab1a4c4758b6f0b8e14642678d4f090217fc92b8585144107467f481cd0d563e6c05981d10eb206f44368887122a1a4c8af8819114a463449488eb03aa344c0e7ccfd039e3f0a0eacfb11f6e08d4279824b04a2110c6b38df309023c3c37892ef0e72281c38d41d1839a0d840de8fc3122a1a4c3ac8e1c839f0cf411a82050529073637f8fbc837b1d547e440b38b8e02ca0d7c4f51a31067600388fa816f1e7c05b41958df60d1a0c9c7550ea23f120c2c34503f105de1288361120505d6128890282db055c1258cde82d70014364872902ca072c038836b20d2173c5ad41538d924c52091c2d7167500be00286b1002a059439485a908c247c409d83db005d045e106887110ea45cc48e894912461772088c86f14b5043e341870b064a0e34140410b8d921d6c404837119fe04063db865923fd03ee00286af035d039e1a988ef076d038e0b281cb0b3e036a04bc005004a004458881650e52072c202806504820dcc0668135085a025c90c40e18cb62c4206fc90517d62be206dc01f02e903662cf848a81872d948ec40bfa2ba31dc10640bd8b3e31d205bd17322be11b429b8234816b1a7c03640b38eb200cc569858e8153166c54540a7868a085a030c06111de32440f480fc814b2cac57683ec8123171c0198ade811f1d6460c408d8eb61712045c5c7166102262c285ff144101ae01481cb1622101406f8b4308fe0dcc34a806986a22dca033c4871095017e0028f2c80bb14645e3403f896a402a01ec6fd189d00ee11a848712a500e62af8b7c805f18e404f81c6801b0444013826b00c9002e24784931dbd00260068005807601a401c8009000a1a6c0ff81fd0d4200f4017856d0ae215a423d845d00ce0aac3a3828304aa017401f805f0016276c4be89df018237842438dde8017017c004803b005e15c401e80050ada019c03480390556002c352856909ca07f40ff874705060954100805d007e2e4434d845d0d4211ec6638d6f1496262452480c11ad9017e02e803f007600bc2b8803d0ada07f40ff8009000a019c3a3828304aa01a401c82ab04022954712405d80d200e401d802f0ae20aac01e8723190100fe01d802f0ae200f42b681fd03fe002400280670e8e0a0c12a800b00d21a942b484e50d361174350847b132e274c5068a0b007e32fc6b78090805f00f401d867700d200e40178009000a07fc00586a504021a84396873105ae3444205868700ba017c0ec88a709ca233417f89310ae60c644b5848106921fbc04483af007619dc0fe820106b63414518806b1bda268c3cb89d080d707fc0fe820100d6448c819907312ce47ca035c1ff00d642240fe8201046e236c43d851f235e40e477a9247216901ae0ff81fd1cda3bf4840904101e60944946405f80d200ec33b86a50d421cb4398803d00720024002869b03fe07f410085670ad60aac033879d0de2095404681571a0a269c739405d807a0024823403d82ca00f402f808f0b92002c03486a5007615a4272805d001215c4073869b000a15b422e86a108f616ac33b8039005e1a9c0ff81fd04021d1c3a58ce31fce0e7420d87db0fde25ac959897900d6022c4bf89bf0dca3284759408b8d420024034847b03fa0804045405d8aea0172047c05f011b00ec33b80690d4a1a8439681850e61017e01e803b0cee01a435380090d361a94350847f02b20e3c02f856d0e5a3414485806d0981017e01e800902b2017c1c7806900121a8423f803b03fe002c0fe82010e9615c469480e7253e02f40ff8201253e1a6c002803b0ad211742b8806900161a940fe86a10f9a1cdc20383b71a6a0b3c045c9a31c51017e01e800902b20e3c1ad803b00d21a8423f8677007200bc35380050d3607fc00586a503fa0804052872d0e620dbc682827f1216269c045929f119a24c46e0805f01661f3c4bf819d024604943c3845f0fda288c502806b0e26451a045c6a100d21a9439882d7007600e40ff800b03fa080408782ab076e15ac08581b9033a067c24b8b05073e02248208e6d1dfa42f4070908080bf269c03480090d4211fc4bd8d591ed100f601d803903b205040ed814302ca017c21380b30e96029401d8069007200bc35381ff0d4a07f410086a10f1a1ecc45387310f3a24c43e7803d0ace1fbc0448f8300721f3c045808f1e09022e352869b001601a427280390f9e0024350847f0076152400281fd0402048c092818d08c202a431d808d020208144b38ca11d6240e201ec0390f9e01a400486a108fe00ec2a4869b0de2154c3ae82850116048c092818d144602a440380a703e600f44ff89fb121227f2053c03902e6261c4c2834d130500f605f80690012) (q (ReplayFast.packedGroup 6 0x9645b443dd891205121edc1f51bd50f5e0fa8e4287ab0e9c72143d180fa0e721e2c68303e90efe08f908e807b0ac401e43bd8912051479743bb85ba2f821d7c01706190e9e011801100110e8e1259222871b0abc9aa41d780f60bd45c340d186b62ba201dc0610d82018401d86c51f5500ee0c98f9b03fa018434f86951fd20e340368ffd1faa06f4129869f03ae0d847f084870076469406841bd837a3ff21c6c6c300c10df675c825b091e143a0ebc2531f8e3efc0eb848710e223244368443041613341e243638b8e0e0a0c9cfe900c207f434f869506c61b04361869f1fde064c37d8fea8327064c7f543758d8a1b0c7d0436380da3f320fec6b900c107ee0128008822f1d541b08bb880c302f41b191df1ffa0d8c05e803100c20dd47e481fb06fa07f47cd8d1d1a423f847fd8ff11aca0d1412581170b56038a1bac1fb017a0d8c171c03105de1c0c4778f3516160b8c7d28a9483f707ec7fe42098d5a3e420fdcfc9037a3e6c1ba838d00c21ab405e83631fd200c413881fb05de1c0c4778d650eb2255c0f1824b000601d47f08f3910da24648d7917311d221cc78d8e7d1e320adc104439d803e0c121c6c061193e02f21c3cce110e50dd605e895906c70d8c7fe8387017a3fa40e68061071a06f400f83750b3e1a6422784bd09d60e6e3018ce4871b018405e8031003e09c4356809b1fd207341be8387037a0e342cf8d0f15ba113c33c84af09d6246440b916f0bfe33942e181490a16092416b8a0726cd0e360188fb1003e0dd42cf86a30d32113c7c8845f09d63c3c40b8c050bfe146467282fb12be12f21c3cc2500c10e1654e8a2086fb085c030437b8b0a19e21bac01f1872167c4094369806248aa030c06106c7042c05e431d909e11ac2c288d704db16044748c70840b16ac2ff8cfe840745cc78641d5805a487a085c5c9021503e640c862880c301847fe408f805a0d3a030cfd51fd2078c04780bd1f3601840de81d501f200c444391cf0d2623ac46782031a663efc102875904d9080e7ed91c709ea080a0eac69311d6233c7e08fd91fd613cc18e84431ace1d644a28f171fda09ac1a281d486bf2eac39742f78e060bda136cfdd068a09b46b24061817a023c01a85c7195e01821aec075001e00220c9cfc11fb21d5418e408f9faa023c7cd80bd03263ff20cec8771146083461e833c83273fa40ce819286971d64689419d83c63fdc7f084f3037a1a4c46788eb1666359c70292d71e3d064e7f480f99a3a34847de8ff7037a03e445491871ff5030e28f8f0c811f3ff47ea80bd006a3e6c7f481e30186023c0c98aaf1aca01d40ce824b10ee2a8c7524193806a3fcc7e18345155e359403a824b1d42083427a923881873fa40f18035011e0d2c1af84790ce63ef406192a703263fcc67e8345067a2dbc6aa88a30a3212041ae40c386b62c9c06191dc86bf00d47e188611f590d7646788eb088a02246a7434f80e20d3a1acc6fb17a50d3e00b800881bb21bc75c40bd81ba354405e434d8cb233ba1a4c81923b50d1e03d8304866f3c7c19b8e0481bb3f547f480bd01ba3fda18ec4f30d2606bc69988cf11d63a7c5998d67063a37f21a1c05924250cde1358ea4864f10547e4431d84d63c5a18dc5a110110c5e3ad8090862b1d6c60c4005800a403a08ec00502390c4e00290208623001457d430d800a2b8a185c005154d0c1600291828603001475442ff800a29fa165c00511590aae00289a4833700140cd428f800a11020dac00503690a0e002932684ff0014976426b800a2b0212ec005117909560029282849f00145c04235800a4ab2119c005081d08be0029292842b001420841ed800a49220efc0050d5106561a28a9081f313cc0ca88cf11d645e422188551692161c2c4854d0c8635aa06ec4f30df60ad205ecfab1ffa3e6c06e80bd03da3fa40f180f9032621b48af81df000a007c1ad83611f823f146fa82530f22038c3948bad0902085210bcd250b8e18ac5b742158cc23e5a0f6c0dd1f3607f405ec1ed01f202f470240f984a23f247fd8361068a03e2099cab302660e6c66e41fd8b3a30841868597165907b63ac8c3883ab3fac1478e9e83a30d140ae40b7929202da06ec0dd1fa9073e00283ef0e520594902868281bb3ff47d581cf03a20d6c7f48f9b01ba07547f88ff703be3f841298cf683ab078c1ad81bd1b3607f206ecfe903c606f47f48f9b06b621b48af81d501ba08d412581ed09e613d4750820180ea07d206ec69311d624548c68887114a21b48af81751fd237e46fa8b590886359c6c4820100f61a8c3ac80dc840b344c7ed41ed922a46347d1844283ab24548c6835b02ea171c15c84cf16b22f420e8c1cf03a23fa47cd81bd03aa078c0f641ff89e6359a0eac1e303aa1a4c47581fd04a6240c1b08ceb1f8507f63498fc11fd60d840ba8dfd005223ea0f8cb6f0b8e00cc296847d03961c6426341d1839e3fa40de81e31f3607447f481ed90da457c0ff8887114a473c0f680bb03e201641b091a7046e092c16b82050d461d640fe83451c0200941f782d30cd50816002831283db0804351875903d90806436915f03fe1a4c4758915231a06bc10080251a26080e1f78ea084031a4c4758915231a344c6ff41ff84a2469c7df8c631f8507f619e820f073e0a9c14f41f5800a1ca20f8c86d22e63efc6fa851f127e) (ReplayFast.packedGroup 6 0x40f481b901b0e1e3842045c4f31db100a60458028848314d47b6401980324a6a0f8c6ff21dd07b637f914481fb04cc80640898bfe4c0a035d2d11c3100d63aa8751213100a629a8028806704c415c4029811200a435e803521de171c62d8b6f13d6047c5638fe8805311240148035228900a63c686c3005200742e3803300d603f40f888591816284c568418d86a20eda09cc75521dd02fe08f8fe881671d540594029805202fc044802881bb1d4c06e40bf88b211c424e80bf0d3e45ac814857e817f00cc23f8a971aaa136c0f640b38ea243aa046d281088900a601a853521de00a401a8535207d00a624a80290b8e00cc64882f10d8602cc20c8391158e27ac254871918aa17e456880fd0482063409c4029892a023429a86c3006a12948a285c70832143c1a28029090244ec05f825b1cd5129629a86c30166450a24ac535099911f608f8dd48853183c0574423823e3c7a203c5ab0af90e1608f8fd283c701fc266406b806600242e3806b157a01fc25289270b8e101c0f181ca86c71d642d084ce86b3029c7ae43178e7215ca0d6c227268e08a205ac2c30c69022625280b5085100d636183170d8602cc0c980350d86132410b84290112436201ac6c30166064c0d6803483c7307c97e40358d8600d4264842903c60c5637d911483c71b0c01985c719222dbc28c81e3195a05a41c241e389921b0c01985c7192210a45b78d55158e21644f584a90e322b4450980fc835b047c0c986c3006a132401980890dbe06b40f142b9844e47ac11440f586a203d20c1c6ff214d04ce37f9016817b1bec82440a78eaa3e1a01ac3630d860c5c0c98133006a13246aa8b6f0902146421480a7042e108c044901921a2060c86a40a7817a1bec1af914b22a2029c82440bd96de146401985c7045613248d085ff023e288405e8c550052302a099c4c9062a0d6401a8193042e11f41ad85c7006635540ab82b9026612040ad8693011220ac80c8d571c7911f623e85c7011204cc80c447d8b8e0ae40998175011238f2211d0f7177e435a1afc6fb22a50d6601a822b0992047c29680bc84df1d4c7c242178df643e2099c1330e8e0d7a0c9c80d0941018e1db82e904dd00d603186cb032613241ac8b6f006a108c2e3821701f9108e33288ef03d100d63658423011a02cc25080350b8e32445b7851917ae2b1c1dc8a9d15a1108e4c8850086b3018c0c984c9092a1b2c6aa85c7023e016401a84c906b200ec4b28c0b0cea17e4656435989921b2c5b789910a320234059880d0b8e2b1c4f58ad10bfe1b7c8d040638892018c833402980522b1c23f847d095627aa031c6c300c60d6402c80210b8e35545b7842319c90d662a4811f00662dbc28c908906b23e7c10a8da115ed018e03184498d8e0c5a031d0670d86018c2a684c900b2047c01d80b508911536059906f0992047c01d85490a9a01fc04486ff20b11536846900521160d143dd81f50e6a38aa280c6ff2139128687d875121f9022634988cf1aaa2dbc2408519088a02248d0409981323eca224c4491aa9064e0c9854d0a9e1af42e38d5516de316c250905b023e14047cf454f8a9e1bec35e84f31aaa32345b7454f8326153435e85c716de316c4f59061023e2b1c7d3454d806a007455845498eaa42320c9c6cd032514fe15888771126082c5c288c081c70e0c07140fd97ae03f20b5c37102d514ee0398f288a6f107458443998732169a099c6bd026514be213893681ab000406a42f18eb62b82007c60f05e10036007800c8727140c316431f87260c7a295c56112d9127627f849c86330c6477b4523803a1e6a267c6b31875125636584298b8e133c2248216812301fc1854063832610a436185c701221d6c84290c10066324436184cf13223594171806319590d7e635868d0a76000429f86311b65064e214835f20ce171c62d86bd250a27ac264811f158e064a1dfc11f20cd0d7e64f86bd0992143c0c983bf0b8e024426785d10d4600d435e82ef1aca081c374835e877f1af42e38035077e323c08f909688531324291852f0a56171c24a8b430892146424080330dfe143c8888429042a3bfa224c5c708923492287c5c70a1e2d0a297c523099214ac842852d8b8e1af45b78c5b0a0114ae08f81928a4f085478444a38c0e128a292c7311a221cb2291c6c320ce43cc048874f16de361428c86ff070b27ac2cd83848a1f171c6c28501958e27aa27ccba9110d13a633b8f24899b047c01d44cb96ae3902263c253244512fe35c81de855708d409782aa89771bdc370433590da0cd48b844a7854e1f3a24cd15f235e33321cec07b0739125e08f9092892705ec04a44419122233c2208be289173cbc015889110563c34021851901e2498a23dc74905a911e694388911e1911d628c8f0c835306a447b44678b5612041a0445d95aa488c6dd43418e160d040e54457a34e442a225cc471ead11062d5919b1a79104e84784891096425a208c11f1c81103e2d588e50afe4634680440d89ea360a140c2812431102e2138e6f0c69101e2e38b10880b02140fa4403968a04da0c1c2530f21060616e84031ae2032c0c0818323d1100e37f888f11ce100c8fa41ff8df607fa201c1871a9d0fe601180aa87ef1bf444343f3803e08d2055c02b01550fc6157825112862a7a1f5c1f51c8902ae29e80ab0cf507ee00a81fa87c7))) (q (ReplayFast.packedGroup 6 0x11a4416848905de1b1428f80311946113412580750086085c079808b176518b601883ef1da2180486945df9c8e38f40858e490ea2309c722423d9c82433c36282ef0062328c1f7824b0bbd036e018823d01b5185696c8b9a8b1709c4301909c87131be4351857286fb1d6426680830c290dee2b184a084e3108c30982710eb20dd602c862884e30dd408f82e306fa3fec1a287011c0a122401883af1d4a03cc1578913041e0e2443b8ff104e20dea1bece051faa01647fd86c50e02077c3ad8ffd0aae0df47f84375823e0b8c1ba862d184a3ebc6f98701099a3edc7da858b1a6d18b608f83751be60b8c7dc83450c5a3ebc2448031075e357474a437b891220ac46783dd008234f4001815b06f518b67dc8df30ac6155c7dd8fb506fb1eec1be46298d8a1c040ef437580620dd2313c6970d4601b230ac7050d8a0bbc69d80b90c2a0a9230cd1191e1a39e230ac3b317162ed43974613823e01821bac11f06ea01822f8ce6b091244322d9ce7309124442171c2e3097b00a481a4375810617c2171c02906ea4392103c0170b65026e00886c50136167c61284bd01c5036e018844d0006081c7a182ef0e061b140858c250b3e07ec06d82e302922d8c917830f0c561ba424f4603810617de01885f08b6711dc97489388747007c2fb437580523dc41ba80290b66047c01d8d79004e3bc42fa830302ca004496f90b122661d5436288ef1b6a018c21383a324310dd601485b306ea4b7c08f86030075182601882148c0742c47308031060608548998ef10eaa0abc36288ef179a0d944378bdd041e449c19f8345196a44c41db85a1070606e44784559842a01cc2ac4601851246e45cc45fb806211322fbc59f240e1a642304559836e005c37585588beb00c42f943758b6600c4115811f06ea17ce03f844d8e062ca214cc759089a0a622f8c2ef0842081c7a1899f02c116ce2d985ef80620eba2d9c029023e16cc2148fe08b67047c01485b31de23f8489890b1055e02043078c9b068a083c5688e6110ee03cc41980930bdb13ac2c845e9856e13ec04945e581061c143078ca908aa145c45c8639033d16ce01887010d8a020c1778f4322ca16ca2f1c5f90989177e76a871f21d11586018822e899b1afc24e440da49e18a21aac3550d1d00360b28db50019022637f86c90eb610345d4858511da02242c0434f89ea2fd20cac5610b0105fe658808e823b318c84b40e5a1a615cc722408f92b2065484e808f032a409408e84c917aa0394125817e811f0654812811d213a13245ea824b011e05fe01d802d21f205fc1a78edc895b427455b90f8832b04742648195023a132404784cc893b1d6435581de832b1334072cbd505f600b403c855b093a0764546408f8d7e0bec562808f01c9047608e875d032601544ac8bd504960654256901a832b1b7c0ca903e823b047402a9142823b25645ea824b00aa177c09c811d095b43a455b9092823b177c08e805512b22f5412586c505f604e436f802d22ca1d6444385e3239e2b1410684ad00b20cfc2d087868bc71b7c01485e3215215cc71945e380522adc89085731cc9047602a81390239142e0148add0a1504762ef895900aa1b7c362802d023a43a46919092823b177c02a89590bc62f54125805512b21b7c0169223023e3fa408e84a48bc7309484f45df80aa40fa09cc139228917763aa90ca8bb33a1486c45d3a5462dc22e8c24b185d0ed65d484f5076910365d4840c8b9f0abc77e45cda3de37121a4c2b106920fda030c6c500c1015602a8c028a0338c45b890aa83e314040f890928b8f0bec36280e583b201e40168eef01ca1864122449d97aa1b1417d8079005a3cd41929260823b2f5417d80792466047424e40558d8a01f429e82fb00aa19ea074c4870912398a02ac02d01d2015412245c59a9213cc46588e91691017e013805e8ab3167c2ac91aa8b8313d48f345bd81e601022ddc03107dd16e603f8c9a8b6b034c3e745b183ca0eca2d3d0250ea641322cec07f0e0a16663078bca8a1f020c00f859f06160e4c2158d2f0c163164287423d803608f22cbce0b09571224255459399b60b540b0841f0765163e243857088d3237447688d108d115ce244857190da45cc23691a524ad0aae15583048adf1d642c98c6689c7111c23784eb0a32138a2b6c165004a17243a08b110c1625a22b1c5c915ae1d045738916889b11342c145618b563e52007c60f00ee08540db8ad1033e21340a58507001d0dc62c285ff05310aae03e860f05562cd4568857d0b0206ec35188ba82db020464d415380620dc40b681528abf225c786455b805a09520fdc1fb16fe00542cf816501b2134470386990c72113a2acc477072a2ce22abc01f1a1e2b74257839307723af42e18ce48aab0204018830a8aa707d47094551859638622a7c02504fd153604081f480bb123c02e430580fa0c12296c48f04b2352c235450f9682381c3a687d489b73af42ca8852886f1a4c44888cf086d017602e846a899f123c40d44ab828a1a4a0e4c08103f503160e480c48953370c10a8df2894b08547734419883214fa24ec1d915dd125641b80c888ff32d408a447189f60b741598fe3190e1b4c67c437586ea0182056c33b067202b222cc4f51d2911261578294883323ac144436b88160a061408399243100361b5800d076d0e463c5837285e3) (q (ReplayFast.packedGroup 6 0x17e17b809b00c60b8c01a80270d8a1c041ba909d0dfa0ac43b6805f0e9e18a41e4848701be0b3a02fc6c5004e1bf41588701047a017c0918ac480bf017c1c38ed6847b04b4040823c870f1b1421443758d8a017c8478ed10dfa0ac406f85d90851063e139818e85ef00d40138f43117209cc17b8b1086d32a8c76a42cf859e064a031c37506d2018c3aa811f00c20c0c8a9436986d2018c3a7803506ea0e1c08f83330676018455c8d7921761034767437580c61d3c1ba436981364454031809b006a0da408f83330676018455c85b9214d0da6031809b006a047c199833b00be2ae485385e51fa9018e171809b006a009c2098387089a018c08f80611af21b1436f91410a3e49ec64d844f076a0da477e444f86d242f2031c387089a047c0308d470d8a1b7c6bc80631df6009c3b688cf106613ec9258447034e1614268406380221b140138ec709f605944778db5238e018c859842704e64862226d115070e060c013811f00c2443428f8c0f0949112e28f8910886301fc0fa4413806a104c013811f00be1b14008827f14ee080c11e8fbc88531bf401384f88827327401a43af806a32741c341838306427c37e9106870f009c1bdc5f30c250da61398ac5019f0594067426d8a3e246443688e922e60e1a11ecd2319fa45a2118c6ff2191026e04d803484073ef437e8ff681bf1b241b4403581be00d47ae419d89123c34427855f11ae16143a7826c825f067410188c4806b037c87c812f01be0b8c01a86fb1c9608c486c4035825e037c01a82e31c9643bc38088c50a324364244921d033904be612812e841308f484e412f806a0ebc06f82e30826147c362837b0852085c01a84cf0ab208240974429806a38b47228031049e10646e2441381be00d45d390ee82e72b0c27385390b3e2b3c3ea412fa1e2180476b40df81be05cc097803505c610a43ac84311bda3d942b98755082510a6612812e82e704bc171817301bd0df628f8d53157505ce3ac80590d8a077c37c825a81bf04bc01a82e300b22ffc2148759221a39ac18183830b4204e42d5838901be133489d412f82e604bc01a837d1f09104e1818f8686fb1d4c1a2837d122a46bc1078413006208544d14413854e01fc210437d8bea31120b9c2e306fa00d40b98413068a1d4c02c86ff0a3e24544368c0523422aec8d7917309d617fc2d5820f041a21e42be8583054e0abc158824b0902161434f882f1a8a1ee436a86f31df9104e01a83af05c60df40b9851f08261bfc43691730c31104e02c86ff1f220b8a0b9c2e306fa147c01a817308261d4c1bd80310606112c2268215089e11a485289111d9911a628f928708f223ac76182892141113e7178911095111360c18e3b0912085478686151d9d112e171812f06fa104c02c875306f61b7c7c84413806a17d486443af8606064a1bec2e3006a04bc02c9143068a0ebc735837d0062085477d910d0be2244c8a0437d868a167c22784eb06fa156477d43af825e42ec1bdc5f5006904be01a82e306f6104c0978f85001e0d141458f651bda067446891cf1346083a097c41308960d14137860f1e4602042268031001204bc0ce83af1bb511361d78f408897183c7a48de91ec22cf40ce82038a32080a209c00f0826183c791808108960d143a9844d00620024097819d1ba60abc10791cf07ee39da226c34515a2395c77385ed06f9112e88c8e79033a23248b987010899104e2098753068a183c7918081075e429c71d844b0339113623a88c4889700c40978008833b12243078d3d0886161427585be825f234446791cf033a08341cf824b03460694123812f029a15f2209c00f0826112c86484890c1e2c0c59e84eb0a323cea225c5e51c71104e2f290a2875f02042fb437d855e1dea101c20311910dee2aa803484e31ac43ac8628806b00d41388fc881b701dc045ccb709b62f2a01ac2711eba036c01a827105c6022c72590f9184a0a2c0f890d9046243ba12dc3831f1202ba045c2e304e2036c01a8c251c96022c2f7825a8117022c38082cf899a43ca11ec6fd21f1036e13880db1eb908c628f8489177d036e06d803504e20b8c87c810b094243bc28f828b03e246840c3834881b709c47ae85ef05c609c401a80db046208f412dc28b05b2434c80e8ed9059e33f424480f3172e2c04549423d8bde09c401a80db05c608c404590f305620a2c167837b047a216c1a4423d81e608f440a8c970bd108f616c9175152600c423f42319c7a391472386fd056200c42b183af1c9237143a8928709f645a408ec8330925036e171803504e2392c06d8557006a09c414590f10ac6096c25084ac81b7022c2ab90f28117096c5f6889d065221c201ac27105c600d479f808b01b63d4c08e8d7d1e9e02bc2ff844a823b1bac5bf844c81b7022c382837c81170b8c1388f590c063d4c0458d7d1e9e042c7ad87510fe63d5a045c60301b500d613882e30b1600d404590931c5a3094209408b984a022c28f811d0462122423588d3231a2c545cd85bb1db108c628f862c823b38f41c180af006216ac2ff83ef04623712045ce41219e0e0c01885ab07de3b545f180f311a646b42f490e8806b162c17182710116424c716823d211e042c84d8035023908f617182710b16022c849851f0216426c00f859f006a425c37d8ce115f9022e171827101b608f428f85df21b2) (ReplayFast.packedGroup 6 0x7468a28e6b21de07448a1417780be00a41b5837f02ee437c1368f5682ef017c1c38afd1cba05dc895438780be3e047bf81d11bcd0dfe10b835f1cee07448a8436ba1d244f473281d1227d09de15e827722d90d2639787370ad2151a0bec657194e007c2d1841708b6013c09b414d8a7200e2087c201003e0d1c0a681f50cee12c40be810f17590cae0b3813a84233dc47788e6101e6094402141c986fe42420c2c8d50db500be0c281c9005d061600f830503920594012836a822324548d78185056e04441078e2d068a38e20c2cec11d9606146e1403d87ee473c01e86fd05623df42638d9b04220d241958e8286ff3cfc6ca909286f742bc718818521210a164b38c791cb903de48a91af056200f463c8dec81bb324c48a837b235e243406e85a9050a13f44d584810a261b7431b87b9157e1e1206ec0dd154603dc10640dd9b863b0406e8eca86f738d485e81111d910dd61ba837b15aa488c746437b989e34e42e74375922a46bc158803d18f21172030c01f00c10d568d98f52869702fc86d431da3663d4207ec0fd173e2dd425785a285ef2d9c16742df8d8209642478c4300ba0b7c36e42f1a1b643b426590e685c70b2c169403f803e140c27f803f144d0b7e2d586a31a3d0b6e10e8019058609dc0988c0c859f0b9c381807f0e0e0a94166c2bd05170eb41db4281844a09dc29d427b8036142a139c62b0a6508c6118914284e303d456c426f8bba4272130c54920cd08f61378f5c83db145400641cf982200320c7c0810b31061e00b847682ff05fc006408f811e003207ac27b01e905f60018f9680bf017c79841798ce613a20b9c4951a9d05b660d91fb0e390536012800d03ea05940a6807f081612dc140414d804a073a099c51f234103f600f84ff0a0601862d184b30771017e0149035204a018402f8ba710bd033e5d3850e80d714e459e4061a07e0184067805f01fa3cac06f814c80c3017c80d80df00d6240428f8060819f017c067816d011240fc3ad813282db022481f8f2b029b007c13640cf801a017c067875b20360224099c06b06f9033e80380892002406c28f80cf203e2c74753801b04d903f63ad834280bf12f402f875b01fa40941a1901681371654703405fa05a0534099904f204a033c02f83610136037c04186f9023e3e6c229860f118a1154654851909d646640b685170c4618e42d581a3162e22ac16683ab0f720b5c1258d3f05aa4c420b6c55101bd017e812904501be1be408f805f1f3505ae08f84310075057e8f28122829b40b40af800d01fa04cc0a68703019e05ac0b6903d010607d42558e1682db033c0b5891b114221b48af8d710d261a6434f870302da1b340b991a706c2092c11b82d705be0b6c81f808302c24c44586811f073e12ac0a2833d0902120c1bf86f10de609843a487b91106222416a873b12c61f8404385ad08ca074c08380c682e71c0c80d808303ea165a0b6c0cf02d61a4c467886d22be1c0c812816d010612ac096855282db40e41789037023e47bc01d825d1d5905ae34988eb03fe41220afc00d01fa04cc0a68703019e05ac80c811f06fa3e340af902682d7003407e8133029a1c0c067816b02da1ae40ef857300b2406c0fb8e0a82db1c0c0b580cf204a05e40b686b7010605cc05c41798e0605b4041811f025a0a643078f9282e73c8c08f812d1f2505b62c7903682d7033c1be414d819e401c804901506c20534351875920264a1c4818891049605ac806811f1f16231428c855f08d63e8c704416b8a3e2aec2af85ab012e38220a6d009029a4034380811f1f16057e791845303bd053628f8c27202104ce006900481fb00a481a800d01fa1b043ad8133204a40fc38081df08a6217a099c0fd0a3e40140a6902d2092212c2798133184d0536816904900ce4112099c5a7090205e43c740fda00a03f4812411b8e0212aa07ec28b0136045c82740cf9e564092005c00b1dc102ce0f689e92171029e243831c80d73e3c2d34061a03e30146ca84f700363a9a006c00d204a01840068f3080c300c400680fd014e02cc171811f00c20224816903f0a3e046c01b8d791d6a13d490d904500d62b140678c9a8237386424482150b823ad2053c2e3001a1c04053845509d6231428c80810c1e32a407e80b3205a486c82288ef0236466470c8d791b72145c0a6862281fb180c07e412391a223740af40b382460b8c00680b30d22169c7c7903e8247003413885a7016702cc171800d01be01647c8903e81fb00c41bd40df817a40fa059c701014e02043078172814f003442f409ba31e405a044c133242e03f2031d0a70dfa445201ac6fd1e0900360068f5d001a026c01a802700c60ebc7b280a70c2635e47a68f7901123a3a053c6c5006a003403183af01363d943098d79014e268c6228919110e24548b788e9239e4634107820b068a092c91382d71ef24d9c7a3834b1e91018e01a816d001a108a02fc8c50bce1152006c06321f20bdc04d8063006a009c171805f03e21b1406f81230eda20cc46788eb03fe05f476a816b02ca003487681c106aa1a3c26880b321d60cfc428417d804e13ec2f491ef088603c48738481031d048e01390930a3e019c27981ff212a2ecc4738273158a12046b882d7183a032206fc027211e433c158853f0a3e23ac20c8d4f1da235e401d817d030e05940068af30d1d))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc998840918020ffc14e804f042609f4335869d0d462cfa1a6c6750caa0d32166c2a5059a0a82143c1670c69062e00e80830a5e062c20e842502ce0ecc60a863483170a1c11082c1128e062c1db439b890e16ca1c8c01d05ed0e1e72f8bd922490dfe00e8427084a0d4c16491d686f7122471a43758dfe13d4408930286ab06dc03992f912b90d2600e8353059208a218ed09121ba3b4c7a8847121bd057e0af83ec863300bc867431389ea0ad2187ce8712823daa17ed1b322f90bae15d909085c742b4279850084e309c421b8c5f21e10b4e2c790e681f303e460d42658b4233ea12cc4f51a1210ca07fc25901fe099215dc11f1f610a162798436813f047c04f427ba12a047c7da41ff9e7e07fc84b4275803a46ca139d0cd1e9e38f429690d084e313cc27a8f3684bf047c6fb424f95da469a108c7f31d1907f6436915f0d26224455d846710f107ee5b3827500d20eda0a8c1d9005605420f3cf7b229207fc89c41c7a17e3d2c0be90b883170dbc59f417d8a3e49ea0bbcc8b1cd1049e16b82fd05d646f41db824b168d043e0f5827d05c5037607a86af003a0ff413883190096089206cc0f50d5e00745478280813f08d47d840618dfe02fa027c2d3044900f61738736805f00f417f802f17f600f428286b50c4e2a6436f806d0e9e167c14d85670052007c04f804f00c242c418e8091823e46cc78a404f8b3e093c0c3804f0221018601786b517f600f4282862715321b7c036874f0b3e0a6c24084eb003e0244030409f805e167c63a829b17f6159c01e827b0b86339430685ff0a0a1ad43138a990dbe01b43a784eb003e205c030c6df1fd2125c08f8354807f2fec35a801f04522d148d5403d805e167c14d8bfb0ace00a400f803d007e018426281110cfa049a030c09f005e2fec115859f05361ad42f08567007a00fc00f8add00da1a7c6128cab073a0fcc0308623005218e409b814301b21b7c3a784eb01ba42c40878f9901d5043e8588c851fe90376014834a813f00bc5fd822b0b3e0a6c35a85e10ace00f401f801f15ba01b434f8c2519560e741f980610c4618e409b8143236e0d4c06c86df0b561204275809f08da479c46e851923ca03ac16b92671b4d027e017803f0b3e0a6c5fd856701b23fa408f90ee80c3036404f8060812321b440b91730bfe101c236403d805e167c014829b007e2fec2b3803d098a19f406c8512807b00bc35a801f0122167c5fd829b0ace00fc06c85130c7246dc1a9803d026e050c6418147061602140d083b108020aec313806d0d3e00a41fe83488123167c017829b17f6159c01f80d9003e189c01e86b50bc2144c31c8137028e02440ad852b0b562d9c07a806d0e9e1a7c240802901ba21b48b9882908da3dc4872811f1bf216f474d40dd857612042758adb05ce332c1a486e90fe2089415380dd08da038e89086fb2259037646c894d01ba085c3d0835e81bb234c8d68fe91df62fcc20840d98b3e007c1c98ba71c0e155c088403f805e167c14d8bfb0ace00fc2cf817c807f00bc35a8bfb007e170c0bb40898726189c06c402f805e0bfc06e802f07a2007c0448235007a167c014801f06fe170c2db8699240e304c308934508b5022601783d1007a16ac61280e30b4e043c0148d0f09020222093c2351c0d038e017801f046a038a07bd09d0ea64322071c02f07a200f42d58c25021e1b7c06e859f0052007c6a8819301c6120422f845b0d32208a01ec8af0a66159c01e409f8b3e007c04f802b03ce170c0ac82730721038e48c886d122a45bc8b991af08da0dec6428d1524b20a12044c08910da45cc236903481bb00bc135830103f503662828d2d024d027e2128e07038e0e5409e402f80be043c07b802f013e037433f867701b2156428486110745037604f802f01ee017c087859f003e044409b80d90ab2070c1bf86990afe2cb490340d98b3e1b7c612880903260dd406e409f984a167c00f809f0962117c34c80d8813f038c612809f074615ec06c409f805e062c2cf81f5013e13420c5c59f003e00f40fd817d0746116c303818a82fb144c31c84d0807b14cc6418ce4805f309407b805f021e189c2cf8029003e0e4c5d3802f1aa2064c0be84ff08b614cc69684810b56049c01e846d22e621b40e8c2090393047c101417d974e0e4c612859f003e044433c813b1c0e10b412f80770a0a465a088c59f0052007c2f188af08be116c34c81c8805f03dc115802f003e167c08886270a0a049c189817d074500f6858803d225907266b4920682ef007c2cf8111115e339425a8ebc822312c427f845a81ef017c00f859f184a30e43a786ad0bc231d42ab8177021e074401480f7022207f40e441d18aae1b7a087c01f021e0d1c02f410f803e0d1c0e884c9005208446a88c250326167c00f822b021e0dfc18786990afe16ac02c90e510da45cc136846d1eaa123c6ee41d1803e0d1c1088c250052033c6a8822b021e07421bfc59f0052007c230845f0ace131433e867502d217ac2898187179d0dae24890ee8423007c1a38210861f1bec1bf42118052033c2cf8c390e9e1ab42f08c75003e30940bb836b0df608420fec11f0ab207f2108c59f18ea00a402f8c390e9e343c257848110da45cc414830f0b56170c236827b04210c3e2cf830f09d630e43a7839a86d7017c2cf8c250d5a31d42f08029019e) (q (ReplayFast.packedGroup 6 0xb9c28c81139682044c5ef417780520c941c8832b0b0a16540a68adb061e0e9492b40ff808205dc07f81e796d60e6207fc177008200a407f86f91532079c08f8e050462038a0f3c04101fe1be454c817716ce020c76282bd128e0edc0af808305ce085434f8b07108a18142c88ebd0ece044e2b4873281ff05dc11580d506c6010401480ff0702221c4168aa5023e3f646fc83e31d3503fe06a822b02ee0d8c01480ff0a8621b48b9811f128a044a07fc0d5045600740d6817706c601045b3870501063b144a382bd076e2ec40be8193110e1a4c17980fe82fb17244048be50f6105de06a804116ce00a400e802f00fe00240bb86f9059e0d4419582270b0a1654125814d01c60e6c3408445049e0d7a0bbc22b00520074020807f001203541b1817704ae0d4419582270b0a092c38186810326240c1b0838682ef08ac00e804100fe002406a836304ae0d4419582270b0a1654125814d0e061a040c98693120623ac1b081e702fa05da0eec5c303ba05520a6c705118a053422a4257803a0bdc02040d580822d9c01480f5012209dc1db80d5047a0e4412b86f915322b6c7b886f901ea00745da8ded02761ae41da4257805233040178693119e095c780811f1b123fa45cd8e7c84af1c1404183dd08f9035607a804116ce09dc1db801d01aa0b3c0af801d16ce03d416786f915321ae410a814f023e08c67f48ea50a3e105a10ac6f9003a2ed401e85190276053e08f8e048277020c6c691990b0a13ac58185910c0a053a06ac0f50082024406a819302760e440afc029164904ee07a839101ea2d9c443886d0d2645cc38182e701fe04ec08f8fe91a8e37fa07fc8a523ca0074041816107ba0e7c07f8361234e365c19e413b8912047c089c8791fd103fe08f8e0281ab010402ec75b24250106020802f21b20104017805d01aa3ba41f68b4c81ab00bc02080d51ec903ee1b08903188245a206ec02f1ec90356017804101223aac13a805d808200bc8534041808200a4872805d01aa01047ae90f301fe392a06cc74f21e6057c72540d5808200a487280411eba0104104805d05ba148c00e80412366064c3a780fb04ae1c04056405d808238b41048f3f00ba02462d08c7d0ef202bc1328759266e0f7c5f3405d80524244244801d01ee221c2b983890abe20b48f2869f0a32147c6a59093049612ac1128b4700ee0b42020c041003a01742d0835718fa02bc1c1826502760f7c32a8cc90c5e051c186861080bb0104014801d00ba035437f85430122007461b811f1baa318c78c40d58082017401480f701b2035415d40d9823e073206ace4f10c6122471d405d808200a402e8543164a072406a801d023e1a4c8d98fe91baa01dc1c483dc81ab007408f86932366233c73e8dd5102a3c6202ec041005203dc02e82bb03921a4c0598389023e3fa403b83dc80bb03dc020802905d6072402e40b3823e37ca052c75b01f5017634988cf023e3a546f988151f6d010611580d506c60174020837f06aa183c0f88029015a02cc06c8193047a202416e858501ba38fc05290dc81bb147c0ce88951c8502ce06a822b06c601041bf83550c1e017405681f10bfe00a4213405d84560354020837f06aa183c10a8073010e0d8c014805d016603741c080d881bb0354020808700e60854115837f06aa183c02e80b30dfe0d8c06e823d0ea6147c0ce8e7881bb08ac06a804106fe03661aa85ff11521bfc1aa860f0bfe00a45e091a081670354020808700e60854115837f06aa183c02e85ff06c600a407b80b30d26106446782e281671be41188b5121821a0408980b280bb08ac01483630922448406e80d9003a221c43691b323ca45cc48e8f731bc60e2402e857281bb08ac1b180292242124471990b3216e0e240898681180d03666228b5101fe44ea02ec69f00b90356014801d081a0104039828101b20d241aa81b7042a0a9c2ff860f03b62e3c1cf80dd0802035421480ad079613cc87c44298dbe424c213c0f70832424206ac6df00520074213842907962e3427584c301aa1cca214c0f7083242c2213c6df092242ec6278f78883304cc6ed8c631e8d010620683ed008207c401480ad21ca3d7412bc51f033a392a056c1f106d6424c13a8f52808300a402092df216200a40568f708083010412b8c4516a21bfc28f8ecf082f13d48cc425784ae105c6f680ad803a02b48d9441781ee376c2258dc284af12240ce851f047a1a4c467821197360842020c6df0922010400e91b31ef101066b090b71e8a356c7198ec7091203cc443855f24ae20b4290851d0b12161c02180410ce2095c68b44138ea639e2208c74f01f62032206c01d0b420d5c057838304ca04ec0a38282880f00741ab82b904c90fb600e808104fe183c5688ac30b221d9c1e8cac70c72052c0cf43c98b0616040a58033033d0ed628c803c875f0b0c03a8c1507de0dfc15087eb0b6a0c92195c01d06a20caa18ac3152219011e5aa804705890e761ce83ae864b01d4161801d105e1f3c29d83251b22089434b82a0859b01fc166435f86be45121ccc01d06a20e6411343ad80fe0b041d59320859b0b9c166429d842e43ba0b7c3ad00fe06dc29b829c80732c0c59e8b450a7200e48db40b5803a10940b780b51b610e8e69583a307650ebe0b2836f0c6a076c99843a388022cfa1cec35700d207ec00e802502ca) (ReplayFast.packedGroup 6 0x34402080fb0602101c07b8101023e07347f44101860203840b2801d110e1a4c8f288cf023e3fa474a8fbb1736469c24085d081c31d0440485c901c247fa07dc04103ea034400e8085009e1034125827d01ee1b7c072c90306b60d840e585c9038d034602c80d081b3114c3578699003a06d4014816503ea3dd42b6821b04f204d431a841b06e6072c5d685c3265d0346068804100520074012827f1649034602082cb01a1035e2d0835726490356165804081a3101c068801d008206d4012810f009e09fc125856d08462a7c43d811f121a3fc47fd876b1ff9034600e8041036a0094087804f04fe092c2b684071376469c43d890d023e3ed43b58fb8817f047c48191b306c23c72052c75b0d82077a04fc27b1206034466840418082027c05280bf01560a7205fc0bf014b010400e8347014902ce2798b331192232c8b988e917c6081426a40a5813e00bc86c8041003a0c1417f8235013e00a405286950d321acc35780d5016621b4349909d05e2233c475827104b23b4a052c09f0052029487240d583263b74189836a814b010400e823505fe0e642038305013e00bc014814d0d26035c4678519024e0354052817701b2390c2e68e4481b32d746318b9b1db1029635c8737014a1cc4591875f01d5035634988eb119e1a8c1c480e51a26390204fc041003a0d1c04f80bf8082007418286de813f0074020834700b2027a059c74110120d348ff409f805e08ac05f8363013e3aac436891d22e6221c45291e5008200a400e82ff046a0e648ba81ad067e047c19e8fcb1bee3f341ad836105be0e1204fc041003a08d417f8305045602fc1b18029013e0e041a58693023e233c4a28b9b1d35027e020801d046a08ac05f83630a8600740148041045602fc1b1830505fe08d404f8693023e233c4a28fe90ae22e6c3ad897101f63a8a04fc0f70d26027c46780b2817f02fc020801d005e0bfc11a9175005e101c75588871032035408f82951d320acc7e740d5805e349a05fc04105fe101c05f8041003a0c1401480d5014a104406c8c85013e047c076c0fb1fbd036608f8fe91c0a1a4c467848918c62e6c75040b38166122408f844308b23fa206ac0290d4603541c08693119e23ac08f80291f623fa412c8e9a81ab150c35186930712233c47580b3023e3fa412c8dbc817f007411a804180821acc34c802f0456036405f810101aa03b2080c351084a1abc34b801d04120a741d7810081ab02fc06c8351084a00bc02086af0d661a5c00e822b01aa0ebc86c828708a604ec0a6c19321f20dac6d282b4827700a40be869321be0f3486d40d5817e010435786b3005200bc06a90d88203114c14340d980821abc35986990d2e1a54017822b01b202fc080814d01da08ac01780410d2a1a5c34c86b30d5e036405f8101029a04ec86c414d875e0a7404188450b2210e428b87670cee15a4665872d05ce34441a9818a8277040405f822b00821a5c35780d90d661a6434a8029005e43941d780290276084487990f900ce0daa09dc083029a064c422818b0b921f741a983a308a21eca080c0410d2e036407ac3ad059903b60768f4e81b3010435786b30d3200a401780bf0412436407680d581b2035484890dd190a1b5c71f40d581aa1a642b98e4a81db00a46ee8f51047a15ca06cc04108a6082435786b30d3200a4017822b01da0dfc1aa85ff08520b7406c90dd1c7e437c2e290da81b303641be85731c8103b61048029063a05f406ac0f705ba036205fc0590083010407681e7017e035414e8f5d0082035437c8a9901da024405f8b670052007401780830e8a43647258ec5057a251c1db811505ce1a040aa816121fa13043eb8b5d07fe2ad40898519027643843dd90dc81ab024405f8041005200bc06a8ddd1e9e3d4411e83890d262a644678e83102a3d5a06ac0bf005e03d406a90d9012202fc014810121e643e41b5806721c9040601780bf008200a4552821081ab03d405f804116ce00bc13b83b721b202fc0768041012209dc080802f0052084406a8192842343940bec693119e035c28f81779c8243a440a8ed481af0844602855f184e035a07ac22b01da024405f804116ce00a400e802f0e0a020c54c8ec5057a251c1db8bb101ea06b40be8193110e21b441691e522e609cc0a690dd1c7e0f8c769414d8d2604b41ee8e4281eb01045b380ed01061c1476282bd02ee0eda076c0bf008200a400e802f00fe0c94004840d072203d41a88b770656089c15385850b2a092c0a687030d02064c10a90d91c960d7c10b90fb01da44ea10ac02f110e21b43498915105a47948b982f1119e09cc222834f18463b5a108d0cf21b6157c7204101803a0b0c03a8a9905b6303435185810afe18bc59640d58d761d6c2e488090e820dbc08040bf81aa00bc05f8b4c82ef251c00e815597621d1404187050d720b9c0ef803d02c214a429c83ff01fe15ec2bb814708062c0a07fc15502d2164431183b881ab02fc0208029003a00bc03f8009081a3aac12b80f506a20cac11385950496053418a886d120646f41b087030d02440472a8f630652443a05fc041045603541b180ff047a05dc0f3804101aa03fc1158363047a085456d81770052330434988cf02ee0e945528211017d085606a822b003a010407f8363047a05dc5b380290e0a020c54c8ec5057a251c6f68f710276))) (q (ReplayFast.packedGroup 6 0x31607d80f9011603143a781311dba3d741c6809921e504c63a7807d074e3b7415781271c95031605785ff0b421d7476e80c5101204e2093c44105210316157919d06ea4b0c9a084850c420f040bd80b38a821632045c0fb01f202cc0458693122a46bc06280170126040e1658e4a818b031476e82af0197313c7ae40c580fa0e9c08d8e4a811702cc0c9808b01f202cc07d8edd055e031411e83f1189210bc725888d067e00448158bf4818b01f41d381031c9502ce8778019016600ec09381311eb902ce07d80f9016624548d786930196005c0498073018a04c412e8ddc826303ec07c80b305fe032e87780cb00a23b72065c86d22be24648b7869311d620ec44882dd189e147c09988791ace47d46368a9f0efe0ab415480cb0c2e191c242848307ce0de465e8cb9118502ce07d819306d602cc0708e4a8167064c05990f8824f147c0c040f180320bfc02f40c5836e005c48c916f0d2620ec16e8c4f23ea0a9c1cf80b1171e03c406241058b561614271410384a201f4380867b07ba13ac43b8a7d19b20ac4782409384a212240f081f880a324548d7891922de1a4c4758833055e488c48884f501260254981844918f2083c126851b020a05ec30d83c700a206c2045c077011501a6034911881331aac04c408b8e02022a07dc02f21b103e600c902481eb3c8c18840ed8912212a072c51f11ba23b449f873d1a9d036e5728371102d03668d287bc81af0fe4495406b8c1601aa02ec05d1e0503563518699153103460c9818f064d033612092e2816b20d440c80ad812a027e0bd92588017002c6e3409d8e0612fa04cc701097d01a63a8911a80cf004c13e8b6d03d5008e011825480c31d3c0ca8582809f4a8c40a404d890e0dea023c51f033900e638080a48033024401780390032010675590d8803300e400c802f007b00a48814019805e00e486c8059007200bc86c8039008200f4026802f003209ac023811f04ba3c4a026c0d5007b010401c803d009a013c0178314809f0074424802f110e4794030804f01c2092c8d38f6280c30074424801d005e013c07081fd0496115a026c02f007200f40c1804100d2011c06e809f074d011e0178183003a46cc0fe909e807b010401c802f003a153c5a64039808200a400e806101321acc357803921f243cc87281930d2e00f476e826b047a019c06d836a807b121c0c986910d32361c2d585830bfe46741b581b508a615b201cc0610052439404c86970082027401c82c306ba30546d8843f01ea011c1d940398082007404e884901321abc34c806100720a74056869306fa233c76a90e923de439a01cc041003a027404c86970106114c02680d701a2087c05a8039128e181401e409d81321abc34c80610082082404e826b059602b405fc37d21dd02b67a98f57050a3d5204ec09900c20824357869904e2027476a80ed21250276020802f0456036204cc061008200a4017809904d6039400c8349013a02b411e836b21ca03dc16e851f017e060419340bf86aa17fc0b98bdb01e2129a056c061005e010404c8019013a07c41358029003a03ec030802f0082026400c809d03e21a4c47580e504d6007405681ff23663d7204ec0d50133027405f80990e9e484c0c9409980c2033414e801d008201a404e8b67059e2d9c020809903f5033602081f7013b018401490e5080e010400e809d036a03340708192819b033404e40ed8d2623ac467825905a50336030801d008206d40f883a700d2027e070822b10da45cc04f835b06e6240c0f2824b162230b4385409f83962eb42d580cd08da12041e2409d813a101c020809f032615b4070409f80c202741048041080a0274203806100820074027810f0ada092c04f82fd2366121c7ac87911eb5027620680ed0e9e0104180809d00c202b407b8edd047a0b7407c90f881db018404e81f100820c04014801d01da03ee7a891b3212103b60208301013a01840f8801d080e013c07080ad049609f443681fd123a3d647ad876b1ea90276020801d0a9d0186020802f00c20274161807506ba36c400c869701ea011c76240d78d2e114c0268ec480330b0c6d8835d003a07ec5b3821d00322a644aa804902de1a8c5a78ac9038604c42868d750b01026600e884902ca009402786350812092c1098098813b016404e403d8d2e1a543b3803c809b00743a2808306a60b041109321009a040a04ec041003a018442481fb16ce02fc04e880d08620e72068c171013502fe5b380d6813b2d9c0fd801d109208ac0b280250862013c2048635049609f418f80990df20a7c1fd866a8133240c1ad87030cd5018602c80ed01ca0104135809d01a200740fa825d01c202640c9824b00c202fa076c02901a203ec96f8041013a038401484071dd6010400e811f024e0c0464280ec824f221c8f2801d236600a40278f6f0496469a07dc09d01a23db4068804101c2101c0c980fa81c307d43a085c901c2065c58840fb80820274068801d02ca03ec180809b01c200a4017811f110e479409384df0496469c7fe409b8cfa026a093c02502ca007413e81eb26362db207dc01d009e092c13e801d2366240c1ad8361039616ac2e48cd11ef5027601490b100b2034436f809c81cb0d2406bc0af17ce035a04ec04101f609ac06881f5013a03dc04c824b04fa039207dc0fb020300a485840fb80b2) (q (ReplayFast.packedGroup 6 0xd47c841d1806a4c0a0e6c0351221072601a9286838f00d48b441c3806a1bd20ddc0350f2106b601a917080af00d402b41a7806a247a0d1c035238d065e01a8f66832b00d4668418f806a1cfa0c5c03515c9061601a91a0830700d440b4181806a30120bec035186905ee01a888682ef00d448d4173806a24520b8c035123105be01a871a82bb00d426b415b806a0a4a0aac035052d053e355809c829b00d4578413b8706051c0c3412f806a15ca096c1cb263a2c42093c03518d1044e01a91bc820700d444540fb806a1a4a07cc0350309039601a92a481c700d4436402180422fda006c00d012203e2006c0e51eba003407d80191e7a0084018800900fe189c071400d801a00bc79e40fb80523dc207cc23d00523dc46f68c631ec9038e07180911f09038e01a80e300323cf43a98915123224a48b788e901ca3de47a68ded18c63d9401080f90ac23a3a07cc03509ee0a241598c1b0a321c6c16b86c5178903d61a9805081cb033c78f40e3819e00d478f8ded01ea063c4628f851f0e2e9c28c84791ec9037e01a812c819f047c7ae40cd8606158a062c34906a901b635a80d500d902ee01a858e800316dc2ca81690002381a031c01d011d00060008cac80a300c45fc88ef076e0d9436288ef04c6091a021cf4f10f2433a01ac063008614d437c8035018a41dc0668fab00a200dc055812f019e02ea066c6f9006a033402180c580d60312066c063077d02ee8378063805e033402880350086020c37c80631e5e02ec1ee811f21b1033602880350086020c37c80631e5e02ec1ee802f1faa1674307911b21b20a640ae8345223102ee01480bb1fc2047c87240bb8052018c02180350106014437c859d0c1e44cc872829907c20572031c019008600d402880370156017a01ac043019a014401a80630df2038a01ac03501761bf40179088806b010c02a800d0d8a02ec37e80510df20c4406f80210f961ad48a88c89006a00e40f680f301ca454c21a914b0f7600c413f8cfd05b22ab206fc6f9019a010c06f805081c704bc0e840cd819a02ea06fc20900c604bc0e440bb8176010c29a90b08177074402180510df204bc5d38062816f0be46a6836c8087010c01480e2808702dc021907f0df64222021c043062a1b7c37c81030d6a23bc36c4043816e1b7c028848901be010c4ac8ada808710ec36f80b700a2122406f86f902062eec28882ef1172086401b80bb022a03e437d8efb09f603cc0218519108d03e605d86df016e014424480df0df2040c5dd80f88087014407986df05de1b142448f0d11a6209c652804281f3118c02891411782105c78240df8d2241fc3f99088816f014436f86f9003200bc06f831504a2122407c8adb016e00ec03f8f2f112220ac46780c30086011469e80f302b616140c38efa81f30144244801901be094436f86f900f6122a05bc11f0539014607c80b7053a03ec37d8051211103ee05b829d01f202dc83f80191cd605ac07d41099dca048a07ec4d320cd03e637c80fb02061b141779231022601fc07c40b781f601ac05b80830df202fc062c08301fa1b1421082ef02c22a140628bb5128e090c3fe405d9e6e017205bc0fb010607d405b800f01f3053c72540b7803203ec04180f9016e07d46e980fb010607d437c810900be14d473091771ce61ae415b8691093a39e472583450ee2083c2c2887710ea20cc450811f1012492c7028e7b034e183c1b08473034502de29a80fb0106049c0a686f901f6020c08480f900be45dc035869103ea04ec6ff8e6d0b3a2314229860f1e46115473d852905322b441b083b91cea06ec3118345034616ac1cf80b7113e0cf20a6c11f027703ec098c08303ea392a093c1f51cb903e607d808303ea03e2084c0fb03ae01ec37c82f5161a04c409d8c2906420b540848126827704c409380fb0ee601ec37c82f5161a0ecc0f283fb175904c609880ab01f504c693980fa824f39ac37d8e768207040c00640c581062ef406241138bf603ea081c2ed011d03f64ac800c81f71b7c07d80fd0a9a080a07ec11f041103ee1118e3a81cb1ad43e58701004209a49658b4705a214e407e40bd8032405a028c4c90052014407184c90dbe006405e86fb0df2016408f80a500760d7c03f81f506c239dc6bb8f2f08820d143ac915080a300a402880dd805e440a028c6f900a20164052802f22350146264801906c2047c072803b00a201fc37c802f03ea395c1288d771e5e48fc1a28891054e44640eb83832522037207cc02f1cad039601781828197233c8f740c5a6221ccc1918112817f07d4715408b88f61cc2023c029008d0146017902c808f439407d80f9008e022c02880bf018a01dc08d8102818b1d642b884871dba0abc62780991ef902fe07d8051008e01f408d808b0eb215c4243807d0eb202641ea405181161d6407c804700a2032c15880bf1ead0146045875901f603e4023869311d6233c2b9805104d639046898e4480a302ec062901d22d2216c02890ee818b1d641808573017637140288e40808f03143a7808b008e02bc4228cb71d79011e09880c5011603ec07c81270b420e0c05786550c22070c26885a10e9e03944048046824f031412e81310e9e03ec07c80e50912049c03082b10bfe04ec023c139008e0d6209dc8090b0a43a462e8f5681cb377472080e510320eec722413185fe) (ReplayFast.packedGroup 6 0x48c04180c501a1048e0719173118a1154307851909d611bc5d7818a81a3020c08f81f51c09022e04580150e0a047c068408b802a020c38282990c1e1d6402380d922ee03140418099023e07d46fe401581b200640be801502460dac0458181030e44dc2e58022811705f409c80d902460dac071915f002a011c0458481091206648a288090b9216141a08e650ee2399a0ccc0e322be03648d3824b0331061e08f81868333120421d870b0be1022e09c80d902460dac0719173002a011c104812703da0394235875b0c9217542a5861d01160d846cc8d9d0b5d022e09c80d902460dac0f68585008e049c2d5857d01c645cc235851904121d6c351869f0032040c16b8737176e1964152829f0ffa01d420d808a82471d640a7804702fa005409c87592276036405d8123239e47948dd832f163504e609c8c25221904e60be801501b20dac01787030331005638180d902fa43a402380150e9e0dac09c8c250466433c873810904a6048c03a91cf06d1005606c831902fa43a400a875921d605e476a8075040202e4720401582fa43a40bd91cf106a011c09782091c8212040d38003000e01d476a82b709f600520d3c047025e07d4720419981b2006408f803b00fe02e40fa8e4c8303070c06c417d81b2006481f4161805e036207fc01903c5011e023802921b6036400c81e3008e00a407f81f51cb103fe014804721b6036400c8049205d02e60be80d880d7012406c404781b20064055805f008e020c38284531e4602e43a7802901b2038c8af817b239e33340fb8e60808f01ac07f8201008d03fe98882d7015603fc06c801900be00a489682b71de101ae05582a700d6058416b80ff81b2006402f8705005247cc06b818101c605ec8af91cf046e0cb410740d780524392035c0d9003201ac04183d30766164c5d883ff009632dc2db80fe8157036400c81d70ee60bd406b853d01560f4c8d18592831b00a47a84187801e00ea0aec51f11ba23b40bd893f02ba1d3c39e4109821203620c2ced70402390a0c0c755070244cc119912682fb05cc24c80e282f305cc8d782b709f607c41078769031d05364a789248297170c0ab40e782ca073a06cc01301a6036499d80e708360b045b391df002600c434b801301a6086417788b7053e2e8c7d480fd8cee4972073c0510025036600980d304320d4407340d382fe004a05fc74f03c2103c5c140618bfe0612025c08300d6141c2c84047801e0fbc04187050542011c1628ec4808f034c6c8900280470d140a64015a302082a009c01520de011c83f80bf1d7e13d4030804b200a004c014907702961d3c07e80231e7a147c06c817c82970054837804720fe02fc75f84f500c2012c8028013005241dc0c080e50346147c24090851e7a212403340bf80c2097407e404b80c20094833804b0e9e1d648458345029a02fc75f82b7211102fe05f80608097419c030802500963afc05fc28f09a5012e00a906f008e41fc27a81e704c206ba00ac061005241dc023907f0096005479e802301f90186023907f005241dc715806120de012c79e83f301f9011e023906f077e2e9c7d5404781fa052c040860f008e02fa00fc01f06160e4c21586270b3e2e9c3058e070e9a1f5469684e4829700a483b40018cfa00020a3c01918f504fe2098e4a825b047c01a4117822e00d2028c05102fd025e0968096827700a47ba40d583f600d2033c27d0d5e1ae4378874900cd018606a8ebf09ea122410185ff00c2039206ac48909920bfc79e851f01aa07fa025c01f0b3e086c3a7857f0096160206ad07f09e64222062c705077902c627a81a280e743748708ed321c6433486d8c230ea213d4072406da1c2438c0dd90dc809716ac2ff81a6809309440f5400f801e0bfc03981f50c12012c2ca859b0b3e005c1178029036e01cc0bc83b900da02c400c907f058e0b0c1648f3d009217fc06280d5171e0e7c1d883fd0802088206ac13f03b6063434540c5a0a6415c70d80ed20a902c6025801700e6167c0db81790b4216542cd83b900da005c11780c50d1648841cb8073036e0e2c06a814b083a0cfc02f82a7041e46bc8e7813b0af202c44ae413b86ee05ec3d8819281630664058858281ab06fc0cf40c582ce04fc5c783d3018a0afc14540c587a6412c1d8406d8f9e15ac417404b802e08bc02582ff0276089a025c04b036e0b0c5a780d5105e01b46db8d028097061c00b822f036e01cc02587cf105e04fc2b5819f0c1a181c619404b85fe005c2b0825d12720f641aa86070c1a17fc0c38395002e08bc01481b700e604fc0a38169171e15fc1c183b9073e0ec402584010e9e081c00c907f1e7a0314110cb8d0986159439940c5a0ae474482a40b18e9e05ca024c073018a0d54357837f0382109420d8017151e0d4c11080b100920022113c01700e6081c49c818702ca3c2a023c48900c2046a01ac035008d036e01a80da826700d40994223806a330a027c035009d087e01a85d2823700d408d41fd806a07f210ec03504b5086e01a826c814f00d4053419d806a067210bc0351575085601a84ce842700d41be4211806a1122104c0350ae1081601a9340840700d48ce41ff806a2eca0fdc0350669045e01a811683e300d44a041ed806a495a0d7c035035d07ae01a84ba82eb00d40ba41e7806a0ad20f2c03524f5078601a8d6683bf)))) (q (q (ReplayFast.packedGroup 6 0x4162023c04902fe005c01bc0370096011c0aa888f22be05fc0098237067206b2025c04700960176048801900260c0c406805c8097047c04884150359011e02c811f00520cec023801302fe012c0348fe11c0a3fec00e8bf71fe2123c111817101f616ac8b7882b02b6054c1538ffd044a092c0dd40698096011c009817f067601760148031129601747308ef110b200740408ab12242449c035910309ea087a02ec03100ba0074558806904fe0074035910c80d3017400e855b00622ac4181805900d201ac88c911b1eca16940e4406b80522fec2cf829b0ace13140888ad1050604da034c4811562156c034848f1cae077c6f640699042444202ec031060600a421d8859003a020403c8ab100ba01ac1cd806880d74534058852680d301a48a78f871cf6147c10a406983922244072846b09e62f0202ecab1227645148a180e9017606ec125823e8097011c009809102fd011e19d80d480830104046815a808300540148f3f212e38b4137909101da00f600a8029215242d4763804f1c65006e00a8e3d1e9e423c3128ed0802f005405e8ffe802b00f400a8017043a058400d80412226036400c8015007a010400b851f008e012c264819d023e104c01d81cd001e373a025c04701b20054264801902d5011e06c802f008e005400b8041007a087486a4047802a00f400b851f003601040ce80470426029c05f8f2709ea02740c24047803601043ac90f4802f006c0238f57008e01047c28759184a006c06c803d002a1324025805d002e3c9c0348075041204bc071915f07b6469c125809d02760e92034c017008e01047c28759184a053c7af40178096060400b405d8096005c0c080170e06011c0208f85046601ac00a84c91bca01d40fa404b808e01047c2870301b2005c1ac823306660ce46258f7c8037011c020801b1f0a1d6402e804b06860d62025c05d01b2006400a84c9008e006c067803b00fe01047c28c25002e01ac02581f51bbd012e023801b01f601047c287590095017606c8019002a132401e80470036033c01d807f00823e143ac8c25002e1c0c7a78109029e3d5200dc041007a005428f805d00d2084c57b8c270eb213dc86a8edb0036086a034c05d00d2010406c807b005e435203dc03d043a005202ec05d007a005c00a815d107a147c06c806b01c604cc10b8af7184e45cc32084f709de21e42eb811f03d60604126849b11be238c4b18841020e031c06483f503a5017602e8069807a005427980be80bb03640178eab06363a12023c07b0e06075c17a8773161a0d1c023843d0a6206ac05181f51975010606c801500ba005c01e8069000601ec02080fb02e646bc01780830126392c0fe8f5c80d301a402080e322e6036400a805d007a00bc0fa80831eba030c725408380ba4362020c01501b213243ae803d032608f4070851f005e04fc0ce804080d301743ae801500d2064c40487411aa20bfc2c285ff0082081476e406980ba005c0fa8e4b0e0602e202ec017007a005426480d900321d4c1a28173235e0174034875b0426047c01d808b002e020c106408b802a1324070408381b200bc0a388090b920d1c0948c7e80d3005426480170ea60d14034805d01b200bc0b991af0032047c01d807f03ea07e472a406982e646bc0bb88a101b200641b0820f0206047c19e82a705ae00ec1cf930e80bb005c3a98173235e05dc450834501b200f400a84c900ea008c0fc82a700d21a8c10981af00ba020c1b08103067a0b5c973408387b60e9c17f8dd080bb1e3400a81af01f603642648019023e00ec025800f00b901a63a9801700460a9c06c8173235e0d140fc803d002a132403a80fb119e3ccc00c82a10546047c02c82d7073e00ec5ca83ab014a036401e80e322be0b5c11b835b001e005403483db05ca059c0a8406981f623ac0718d7122e6147c099893f10f2078406481cd0c82120c30b81f319a616ba01ec0d9005e035c06c8017005200f41c08173235e01a41a281f90052035c00a84c900ea07d4730407581fe0362034c029226200f606b80d9002e01242d0803d00d200a440481f51cbd01a606b80d9002a132407f403d807a02bc2ff875901ae00540148755035e01a406b875502e646bc071915f0eb2005c06c802903ea1c0c0a78b891cb501a603a88a91dd9012e47588cf1a260052023c8e10b623be200bc0d90032017c3b9870300f60bd458681d7002e0b5420f832118560eca00bc0f101b1005606c8019002a005c055805e802f0364017806901160054041870501b205ec00b80471dca4342023c017002a1c140348083011602e406c804722ee0f5a00bc0690116005438280830172005c09c8e3c802f005438286b9093a01a4041808b017203ec06c80470032051424083eb0272391c0bc8dc5002e012c2db859502d217f43e9867880d3005404180d9008e01a42ce80d1005e0104062813f074e15b2068c31b00d3022c00a808301b2011c03480c5026101a606c80d1005e01a2068cc250bb1022e04580d102fa064c6128e8482fb034404580d902fa00bc020417d802a16740458c2516990346045801501061c140688c250532183c09c80830e0a02e412f40d181b200bc045801501061c14068813902f602e48e78dc71ca60d1410782b71ca104e60fb801481a3020c38280b90402003c12f408b81b2011c00a808b0e0a) (q (ReplayFast.packedGroup 6 0x183c305805500b5008e36282490d46127c33188b6803f0004039401781d603bc0389338801b0034159802309f6007400b822b003e1d4c012844700ae232c418916f1242350c04a8c1b24b21c7418383cf07d20ea4459889916a60b842ae80c1243623f2012c753056613ec3b0858902da1c74496892f1066206404a925907820fa445a81b0803f003415984fb004600741fb81c703e2063c41a88190b121f7c04a8c1b03620fa400f8856802f0034000803520cd0036011875d002e17fc00684fb002a03dc0c1400d802e00740064017804a16043a78023002a05e405e8016804b008c27d8585088e233c0e480150e82432a011c015004600b42d084fb0056110c4649173004600943ac8d30801b00540068fbc8057008c00a802b005b000484c402b802a021c00e84810912121c3ac80531be63ed403380990075003600a800c804b0054864402389f60acc01180251fca025424184871066224c4968c1b24b21c740b783c30c3e0c242ed893325921f8a012c02309f600740b1871d125a24bc46788190886496424283c10c4202ca011c2b309f6007422388cb106245bc49080951836496438e83e9079e07bc4b0801f916200041d4401d8032007c15984fb003a111c465883122de02b200ec019003a007c01184fb0b0a00943a7857f0b5600ac54d84428057008c27d82b3090a00ac497871d005a20cc4499259074223da016c1a9012900ae15980b4804b13ec15981c7031e03941d0848511ed008e27d82b30ea2072408e81c6803f000487c401d803a004400c9153056613ec00f8e7b102a12244658fe522de027a00fc019003a00448a982b302fe43f45e48197229e032c449401d803204b400940198002005484e401780020054828909702fe13ec00a801920a2004413781a3212a013c5e48e2c802332c4066400f800200d2006c60f2175002e0168acc800f005400e8bf7006201ac11a800f02e203ec4748891000e002c01e909e8017005401488790a3e0784026800b051232ca003c0151e8a00347a3400180b20044003802f00ba0002003c0110032004a002c08110b20074307801515a2001422a8ca9000e22ec1dc857d109a06940cf810d029a04940ee40078c1e02041e840058102216400e800f0c1e005435183c88003004400c8059023e00a40af8023003a00143668017060a007c01286a30eb21d6c015848703ca068c0ca80df000e146427585ab00ee1384305860500020ee46568165098200dc11f8faa806f092c3b7831701f100ae00a82d90d9a00640148f9f1fa23f4c8ba8b4b005e1eec3eb84c11bee123c60b4025803202ec3148f9e803f004408f80910829005e00e8bfb01120e4c2cf84ff1c0e0594088400580220074011800517f602241c9859f003e381c14d84dd0bf233942e187d4800b005c008801d023e001401240178022007408f875500323eac5fb80171fdd009600c8f9f17ee3f32002c0110046057c00c811f000a001e0038031004a046c6f84005823e0044011815f1fe2216403e8005003a00645fb810f1d2637c40278fa68047047c7f480110032047c7d58011003a2fdc08f8ff1023e0164008815f003a00c400b81bd004603d4015402f803a2fdc4b282670d3e3c8409d402b803a0054114803f054e45d40e38fae8047065405d8d3303460794243817b02e6192434f823f09da13c4416890d12ca092c36e80a1008a37fa00bc10b060a0332008c11f002e3e6c08f80170076016401c817f023e005c01d801500463eec7ce83610eaa070c7da81eb02ea092c6f9802502ca004438582cb013601940da84b91d7a0464057840a804705fc00b811f037a004c7fe836102f6045c0ba8049066d005e02c80230bc2003c00b802910121d042c285ff0c1e440c0148ef1040a4482011c08f002e00a401180dd0025008e00b8029206a003c00b80291de2008c00b8029009223b4468802b00521d6405782590c1e4482015ceeb02f5008e00b80150201005e0bf802b002e00ac02581eb04a2008c00a802f00be38bc180802500223d0413f81fd213d008e01580150046020430787410bba03ec0918891119e1a8c2c181050b01008e025803703d608b4128824b0056005416b817f00be008c719802503ea011c0b2801101c2025c0c485c30151017e00a80f700a7011c71d402383d6094400a817102ee23a4450805f09ea07340f085190046036c4708f8480470d14011833d073e014a02fc00f002a370c18081fd1d01014e27a81d103c217fc3718e9c809700ac0bf801520b101268e78819187e0cc4108402b82fe004c01b82d702fe012402f80790556238461582350a32159401585a70a8a03ec448886508de16ac63f838f02422b1c58983b906e61d6c99e402b85ae238428c8235005630ac0f58251045a012c029833b066601bc293405383b201e407d889108de16ac63f80530242399c030819e80971d4c1a2804b02f5017e16e805f047a3e140f5817b068a08b4025d1cf114a083c146833c809300dc16b804909461d642b788e118561df43da4049806e0b7402f81eb04a2011c6f6403781a6012c0248037002a38ea025c0d506760ce48b181548093034c0088049008e153c070819301a9012602380d3002a03dc081811306b6092c008802502ca07d40e5814b01520622023c1f50b4202bc0c884d0806f011c0bf8015006e) (ReplayFast.packedGroup 4 0x2d940288031002e018c00a85c3029200ac34b86a30b0200cc1a98134802f00c401c808f17f2005c7bb80e6802f00e401a802500c6023c01d801700d601440478063004a00d401c803b002e00bc2c285c70122064c01480011a8201cc07d81ed1122010a00bc6c5049209140288353001200540428017038a0ae430886970cb2075200bc135027a05042bc91ff0e8619dc00b403b811e01441a9803900c6002401280911b02005416b82fb010a066c141806b005e0f942c282a7003700040148d410082433c00d90d28073023c0488d8100c6005411782d9011e014401bc2c906a607041f24035811e02446c08063002a195401a8031001208bc99a82d90c5e0144164835307c900d60188063001200942ba8655002a01440178611010a18bc67a8b64805f018c047828306a604f2012c063011e1b143058605004a00bc013826715160524123402f804a023c2ba8a870b56183c00080290982005416c805500c6023c04881931a8200c45fc830d022a049c642818d1c7e3b4c0798aa8804b183c3058055011e009434c86b50afe161447781e9162200040478091032600a46a081ed21b100b66d685690a4900963058701004a00c4015c08f016e455a012c6c5011e2594031802b18ae08ec012402b85d20be40478015044a2d1c1b39266804b))) (q (q (ReplayFast.packedGroup 3 0x23c34c85b70016018c0048051002e02440c986c5002a0d4c6738025010a06e409a814303420e7c00f81ad000d007e3628017000a170c2db801b0d2e1a646738025011e1ad40488029003d009671187670059006e028803100c6023c00d835300d600fa011c0510692023a00dc08f0122018c0288b47049600142d58193005200046a0812700d9001603180170b061a64047857d006208fc011823902ae04ac11482a700a20d2416b800b0b3e161447781590d8a1a8c591802503d2001400d40258cee19945d040238d46023c5fc80228017023c0188bf9002e0bec00585830d46008e01180fd0055002e047800b05f6) (ReplayFast.packedGroup 2 0x3f0c1c480e5024606ca003c08f000a2f240008dc5001a3912002c08f0d8a00a40318017000a009c47c896504ce1a64123858309b20524246400580c6023c0488015006201444778009001600142e187fd0036001c03b822f05b2007c33f87e9006d007e014854711e9001e01880050b86006c34b802b05ae)) (q (ReplayFast.packedGroup 1 0x1abc0118003000e000486c4007800a00840474003811e0244002819304d22f54003800100123b6474180ed1daa2fdc001811a8013122421d800d003a) (ReplayFast.packedGroup 0 0x19001e004c00880030002035a001c08f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41611 : (runProg 6 (evenMask 217) (s41611,get4 s41611 0) p41611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h74 h75 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s41611 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R u48 (R u32 Z3274 32) 48),(R Z7490 u89 89),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4354,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1602 96),Z5684,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,Z6790,Z2304,Z2304⟩⟩,⟨⟨(R u65 Z238 65),Z3506,(R Z7618 u118 118),(R u65 Z238 65)⟩,⟨Z1037,Z4726,Z1037,Z1037⟩,⟨Z1818,(R (R Z5951 u61 61) u125 125),Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6889,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z374,Z3733,Z7739,Z374⟩,⟨Z1201,Z5137,Z1201,Z1201⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7028 u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u9 Z630 9),Z3994,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1425 32),Z5426,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z6560,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨Z2993,(R Z7165 u118 118),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R Z7519 u89 89),(R u65 Z71 65)⟩,⟨Z930,Z4450,Z930,Z930⟩,⟨(R u96 Z1646 96),Z5743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6809,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z283,Z3559,(R Z7647 u118 118),Z283⟩,⟨Z1091,Z4817,Z1091,Z1091⟩,⟨Z1847,Z6018,Z1847,Z1847⟩,⟨(R u113 Z2514 113),(R Z6941 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3793,(R (R Z7775 u61 61) u125 125),(R u74 Z496 74)⟩,⟨(R u96 Z1241 96),Z5225,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1995,(R (R Z6347 u61 61) u125 125),Z1995,Z1995⟩,⟨(R u119 Z2821 119),Z7082,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z667 u73 73),Z4086,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1474,Z5460,Z1474,Z1474⟩,⟨(R u105 (R u74 Z2172 74) 105),(R Z6656 u118 118),(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨(R Z3025 u51 51),Z7414,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3393,(R Z7552 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨Z980,Z4538,Z980,Z980⟩,⟨(R (R Z1734 u2 2) u33 33),Z5785,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2402 48),(R Z6831 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z310,Z3618,(R (R Z7677 u61 61) u125 125),Z310⟩,⟨Z1126,Z4911,Z1126,Z1126⟩,⟨Z1867,Z6062,Z1867,Z1867⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6971 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u75 Z544 75),Z3843,(R (R (R Z7811 u61 61) u118 118) u125 125),(R u75 Z544 75)⟩,⟨Z1312,Z5318,Z1312,Z1312⟩,⟨Z2021,Z6404,Z2021,Z2021⟩,⟨(R Z2864 u55 55),Z7108,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u74 Z714 74),Z4198,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1522 32),Z5506,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2227 105),Z6718,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3077,(R Z7438 u89 89),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z186,Z3458,(R (R Z7583 u89 89) u118 118),Z186⟩,⟨Z1015,Z4614,Z1015,Z1015⟩,⟨(R Z1763 u97 97),Z5851,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2434 112),(R (R Z6855 u61 61) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z345,Z3656,(R Z7702 u89 89),Z345⟩,⟨(R Z1173 u55 55),Z5053,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1918 u97 97),Z6116,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2669,Z6995,Z2669,Z2669⟩⟩,⟨⟨(R Z590 u11 11),Z3873,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨(R u112 Z2061 112),(R (R Z6489 u61 61) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2952,Z7134,Z2952,Z2952⟩⟩,⟨⟨Z765,Z4286,Z765,Z765⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z6739,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u61 61),(R (R Z7460 u61 61) u125 125),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 (R u96 Z3300 96) 112),Z7502,(R u65 Z26 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4378,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z5702,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,Z6794,Z2330,Z2330⟩⟩,⟨⟨Z261,Z3514,(R (R (R Z7626 u61 61) u118 118) u125 125),Z261⟩,⟨Z1041,Z4767,Z1041,Z1041⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6893,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z380,Z3759,Z7745,Z380⟩,⟨(R u32 Z1210 32),Z5156,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,Z6300,Z1963,Z1963⟩,⟨Z2737,(R (R Z7035 u61 61) u125 125),Z2737,Z2737⟩⟩,⟨⟨Z646,Z4010,Z646,Z646⟩,⟨(R u32 Z1432 32),Z5434,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2153,Z6580,Z2153,Z2153⟩,⟨Z2997,Z7398,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z7525,(R u65 Z118 65)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨(R u96 Z1650 96),Z5749,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6815,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z288,Z3564,Z7652,Z288⟩,⟨Z1096,Z4849,Z1096,Z1096⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6949,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3810,(R Z7788 u118 118),(R u74 Z500 74)⟩,⟨(R u96 Z1247 96),Z5257,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2006 119),(R Z6357 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2832 119),Z7086,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z679,Z4126,Z679,Z679⟩,⟨(R Z1489 u61 61),Z5472,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u74 Z2182 74),(R (R Z6672 u61 61) u125 125),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3038,Z7420,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z173,Z3399,(R (R (R Z7560 u61 61) u118 118) u125 125),Z173⟩,⟨Z988,Z4554,Z988,Z988⟩,⟨Z1749,Z5801,Z1749,Z1749⟩,⟨(R u48 Z2406 48),(R Z6837 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3633,(R (R Z7686 u61 61) u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨Z1138,Z4955,Z1138,Z1138⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6976,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3852,(R Z7835 u118 118),(R u75 Z548 75)⟩,⟨(R Z1328 u10 10),Z5337,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R u119 Z2873 119),Z7115,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z724,Z4218,Z724,Z724⟩,⟨(R u32 Z1532 32),Z5537,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6722,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3086,(R (R (R Z7443 u61 61) u89 89) u125 125),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z190,Z3464,Z7589,Z190⟩,⟨Z1019,Z4646,Z1019,Z1019⟩,⟨(R (R Z1787 u3 3) u33 33),Z5862,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2457 48),Z6861,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z349,Z3665,(R (R Z7707 u89 89) u118 118),Z349⟩,⟨(R u119 Z1181 119),Z5063,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1923 u97 97),(R Z6126 u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2673,Z7001,Z2673,Z2673⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3878,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u75 Z1396 75),Z5387,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2070 112),(R Z6504 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7139,Z2965,Z2965⟩⟩,⟨⟨Z774,Z4302,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z6745,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z7467 u61 61) u125 125),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3318,(R Z7507 u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z909 u2 2) u50 50),Z4402,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z5708,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u125 125),Z6798,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3521,(R Z7634 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4795,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1833,Z5990,Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z6932,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z391,Z3763,(R (R Z7758 u61 61) u125 125),Z391⟩,⟨(R u32 Z1218 32),Z5186,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1973 u118 118),Z6326,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2748,(R Z7071 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z653,Z4030,Z653,Z653⟩,⟨(R u96 Z1446 96),Z5445,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2164 105),(R (R Z6600 u61 61) u125 125),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3002,Z7403,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3375,Z7533,(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z958 u17 17) u51 51),Z4502,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5758,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6820,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z294,Z3589,(R (R Z7659 u61 61) u125 125),Z294⟩,⟨Z1102,Z4860,Z1102,Z1102⟩,⟨Z1857,Z6048,Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R Z6954 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R (R Z7795 u61 61) u125 125),(R u74 Z504 74)⟩,⟨(R u9 Z1260 9),Z5274,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u119 Z2013 119),Z6368,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2836 119),(R (R Z7094 u61 61) u125 125),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R Z694 u10 10),Z4154,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1514 u89 89) u125 125),Z5479,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R Z2214 u11 11),Z6704,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3048,Z7425,Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z177,Z3436,(R Z7567 u89 89),Z177⟩,⟨Z992,Z4570,Z992,Z992⟩,⟨Z1754,Z5811,Z1754,Z1754⟩,⟨(R u48 Z2410 48),(R Z6843 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z330,Z3641,(R Z7691 u89 89),Z330⟩,⟨(R Z1145 u118 118),Z4992,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6094,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2646,(R Z6982 u89 89),Z2646,Z2646⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3858,(R (R (R Z7847 u61 61) u118 118) u125 125),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u74 Z1347 74),Z5360,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2039 48),Z6438,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2895 49),(R Z7119 u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z746 u11 11),Z4254,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2235 75),Z6729,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3094,Z7450,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3489,Z7597,(R u65 Z221 65)⟩,⟨Z1024,Z4686,Z1024,Z1024⟩,⟨Z1796,Z5870,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6872,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3680,(R (R Z7718 u89 89) u118 118),Z353⟩,⟨Z1188,Z5087,Z1188,Z1188⟩,⟨Z1929,Z6146,Z1929,Z1929⟩,⟨Z2677,(R (R Z7008 u61 61) u125 125),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z606 74),Z3884,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u75 Z1406 75),Z5405,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2076 112),(R Z6528 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2971 u50 50),(R (R Z7144 u61 61) u125 125),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4322,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5658,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6780,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R (R Z7478 u61 61) u125 125),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3328,(R Z7512 u89 89),(R u65 Z67 65)⟩,⟨Z923,Z4434,Z923,Z923⟩,⟨(R u32 Z1642 32),Z5715,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R (R Z6805 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z276,Z3540,(R Z7640 u89 89),Z276⟩,⟨Z1070,Z4809,Z1070,Z1070⟩,⟨Z1843,Z5998,Z1843,Z1843⟩,⟨(R u113 Z2508 113),Z6936,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3769,(R (R Z7767 u61 61) u125 125),Z403⟩,⟨(R u96 Z1232 96),Z5198,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,Z6340,Z1977,Z1977⟩,⟨(R Z2755 u50 50),(R Z7077 u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z660,Z4070,Z660,Z660⟩,⟨(R u96 Z1456 96),Z5455,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2168 105),Z6621,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3018,Z7409,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z158,Z3385,(R Z7541 u118 118),Z158⟩,⟨Z967,Z4522,Z967,Z967⟩,⟨(R u96 Z1658 96),Z5775,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6826,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z299,Z3614,Z7665,Z299⟩,⟨Z1119,Z4875,Z1119,Z1119⟩,⟨Z1863,(R Z6057 u89 89),Z1863,Z1863⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6963,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3830,Z7806,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u9 Z1270 9),Z5309,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u119 Z2017 119),Z6396,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2840,Z7101,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z703 74),Z4170,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1518 u89 89) u125 125),Z5491,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨Z2223,(R (R Z6712 u61 61) u125 125),Z2223,Z2223⟩,⟨Z3052,Z7431,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z181,Z3452,(R (R Z7577 u61 61) u125 125),Z181⟩,⟨Z999,Z4586,Z999,Z999⟩,⟨(R Z1759 u97 97),Z5816,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z335,Z3647,(R (R (R Z7696 u61 61) u89 89) u125 125),Z335⟩,⟨Z1151,Z5013,Z1151,Z1151⟩,⟨Z1899,(R (R Z6100 u61 61) u125 125),Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6987 u89 89) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3862,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R Z1355 u89 89),Z5369,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2047 48),Z6458,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z7125 u89 89),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R u75 Z761 75),Z4270,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6735,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,Z7455,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3496,(R Z7607 u118 118),(R u65 Z231 65)⟩,⟨Z1029,Z4710,Z1029,Z1029⟩,⟨(R Z1813 u97 97),Z5930,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2475 112),(R (R Z6882 u61 61) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z359,Z3712,(R (R (R (R Z7726 u61 61) u89 89) u118 118) u125 125),Z359⟩,⟨(R u119 Z1192 119),Z5101,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1941,(R Z6151 u118 118),Z1941,Z1941⟩,⟨Z2681,Z7014,Z2681,Z2681⟩⟩,⟨⟨Z622,Z3978,Z622,Z622⟩,⟨(R u32 Z1418 32),Z5416,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2115 105),Z6536,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z2986,(R (R Z7151 u61 61) u125 125),Z2986,Z2986⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4338,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5669,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z6784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3254 119),Z7486,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u48 (R u32 Z3280 32) 48),Z7491,(R u65 Z20 65)⟩,⟨Z883,Z4358,Z883,Z883⟩,⟨(R u96 Z1603 96),Z5686,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6791,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z3508,Z7621,(R u65 Z239 65)⟩,⟨Z1038,Z4730,Z1038,Z1038⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u112 Z2480 112),(R Z6890 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z377,Z3741,(R (R Z7740 u61 61) u125 125),Z377⟩,⟨(R u32 Z1203 32),Z5143,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,(R (R Z6166 u61 61) u125 125),Z1955,Z1955⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7029 u118 118),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u9 Z631 9),Z3998,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1426 32),Z5427,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z6564,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨Z2994,(R (R (R Z7166 u61 61) u118 118) u125 125),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R Z7520 u89 89),(R u65 Z115 65)⟩,⟨Z931,Z4454,Z931,Z931⟩,⟨(R u96 Z1647 96),Z5744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6810,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z285,Z3560,Z7649,Z285⟩,⟨Z1093,Z4828,Z1093,Z1093⟩,⟨Z1848,Z6020,Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z6944,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3794,(R Z7782 u118 118),(R u74 Z497 74)⟩,⟨(R u96 Z1242 96),Z5248,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2001 u55 55),(R (R Z6348 u61 61) u125 125),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2822 119),Z7083,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z669 u73 73),Z4090,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1477,Z5461,Z1477,Z1477⟩,⟨(R u74 Z2177 74),Z6662,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3031,Z7415,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3394,Z7555,(R (R Z164 u2 2) u3 3)⟩,⟨Z984,Z4542,Z984,Z984⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5787,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6833 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z320,Z3619,(R Z7679 u118 118),Z320⟩,⟨Z1127,Z4927,Z1127,Z1127⟩,⟨Z1868,Z6064,Z1868,Z1868⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6972,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u75 Z545 75),Z3847,(R (R Z7816 u61 61) u125 125),(R u75 Z545 75)⟩,⟨Z1314,Z5323,Z1314,Z1314⟩,⟨(R u119 Z2022 119),(R Z6408 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2865 u55 55),Z7109,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z715 74),Z4206,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6719,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3078,(R (R Z7439 u89 89) u118 118),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z187,Z3460,(R Z7585 u89 89),Z187⟩,⟨Z1016,Z4618,Z1016,Z1016⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6857,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z346,Z3660,(R Z7703 u89 89),Z346⟩,⟨Z1175,Z5055,Z1175,Z1175⟩,⟨(R Z1919 u97 97),Z6118,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2670,(R Z6996 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R Z591 u10 10),Z3874,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1383 u11 11),Z5379,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2064 112),(R (R Z6492 u61 61) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7135,Z2958,Z2958⟩⟩,⟨⟨Z766,Z4290,Z766,Z766⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),Z6740,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u61 61),Z7462,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u112 (R u96 Z3306 96) 112),Z7503,(R u65 Z29 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4382,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2332 105),(R Z6795 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩⟩,⟨⟨Z262,Z3515,(R (R Z7631 u61 61) u125 125),Z262⟩,⟨Z1042,Z4774,Z1042,Z1042⟩,⟨Z1824,Z5970,Z1824,Z1824⟩,⟨(R u112 Z2484 112),Z6895,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z383,Z3760,Z7746,Z383⟩,⟨(R u32 Z1212 32),Z5157,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1968,(R Z6308 u89 89),Z1968,Z1968⟩,⟨Z2742,Z7068,Z2742,Z2742⟩⟩,⟨⟨Z647,Z4014,Z647,Z647⟩,⟨(R u96 Z1440 96),Z5436,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6584 u118 118),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2998,Z7399,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3357,(R Z7526 u118 118),(R u75 (R u65 Z125 65) 75)⟩,⟨Z936,Z4474,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5751,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R (R Z6817 u61 61) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z289,Z3566,Z7654,Z289⟩,⟨Z1099,Z4854,Z1099,Z1099⟩,⟨Z1853,Z6032,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6950,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3813,(R Z7789 u118 118),(R u74 Z501 74)⟩,⟨Z1255,Z5263,Z1255,Z1255⟩,⟨Z2007,(R Z6359 u89 89),Z2007,Z2007⟩,⟨(R u119 Z2833 119),Z7087,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2189,(R Z6680 u118 118),Z2189,Z2189⟩,⟨Z3044,(R (R Z7422 u61 61) u125 125),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z174,Z3432,Z7564,Z174⟩,⟨Z989,Z4558,Z989,Z989⟩,⟨Z1750,Z5806,Z1750,Z1750⟩,⟨(R u48 Z2407 48),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3635,(R (R Z7687 u61 61) u125 125),(R (R Z326 u3 3) u5 5)⟩,⟨Z1142,Z4957,Z1142,Z1142⟩,⟨Z1873,Z6080,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6979,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u75 Z556 75),Z3854,(R (R (R Z7836 u61 61) u118 118) u125 125),(R u75 Z556 75)⟩,⟨Z1329,Z5352,Z1329,Z1329⟩,⟨(R u48 Z2032 48),Z6418,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2876 119),Z7116,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z738,Z4222,Z738,Z738⟩,⟨(R u32 Z1533 32),Z5538,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,Z6725,Z2232,Z2232⟩,⟨Z3087,Z7444,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z191,Z3465,Z7591,Z191⟩,⟨Z1021,Z4662,Z1021,Z1021⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5865,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6862 u61 61) u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z350,Z3668,(R Z7709 u89 89),Z350⟩,⟨(R u119 Z1184 119),Z5068,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨Z2674,Z7003,Z2674,Z2674⟩⟩,⟨⟨(R u75 Z600 75),Z3880,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u75 Z1403 75),Z5388,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2071 112),(R Z6512 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2967 u50 50),(R Z7140 u118 118),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z777,Z4306,Z777,Z777⟩,⟨(R u32 Z1575 32),Z5649,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z6746,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7474 u118 118),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3320,Z7509,(R u65 Z64 65)⟩,⟨Z920,Z4422,Z920,Z920⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z6800,Z2348,Z2348⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3524,(R Z7635 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4802,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6933,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z398,Z3764,(R Z7760 u118 118),Z398⟩,⟨(R u32 Z1219 32),Z5189,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1974 u118 118),Z6328,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2749,Z7072,Z2749,Z2749⟩⟩,⟨⟨Z654,Z4046,Z654,Z654⟩,⟨(R u96 Z1450 96),Z5450,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2165 105),Z6606,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3005,Z7405,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3378,(R Z7534 u118 118),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4510,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5759,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6821,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z295,Z3594,Z7661,Z295⟩,⟨Z1105,Z4861,Z1105,Z1105⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6956,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3827,(R (R Z7796 u61 61) u125 125),(R u74 Z505 74)⟩,⟨(R u9 Z1264 9),Z5277,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2014,Z6380,Z2014,Z2014⟩,⟨(R u119 Z2837 119),(R Z7096 u89 89),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,⟨(R (R Z1515 u89 89) u125 125),Z5480,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u105 Z2217 105),(R (R Z6706 u61 61) u125 125),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3049,Z7426,Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z178,Z3437,Z7568,Z178⟩,⟨Z993,Z4574,Z993,Z993⟩,⟨Z1755,Z5813,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z6845,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z332,Z3642,(R (R Z7692 u89 89) u118 118),Z332⟩,⟨(R Z1146 u118 118),Z4993,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6095,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2647,(R Z6983 u89 89),Z2647,Z2647⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3859,(R (R (R Z7848 u61 61) u118 118) u125 125),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u74 Z1350 74),Z5362,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2041 48),Z6440,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2902 49),(R Z7120 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z747 u11 11),Z4258,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R (R Z6730 u61 61) u125 125),Z2242,Z2242⟩,⟨Z3098,Z7451,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3491,(R Z7600 u118 118),(R u65 Z225 65)⟩,⟨Z1025,Z4690,Z1025,Z1025⟩,⟨Z1798,Z5871,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R (R Z6873 u61 61) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3684,(R (R (R Z7722 u61 61) u89 89) u125 125),Z354⟩,⟨(R u119 Z1189 119),Z5091,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1930,Z6148,Z1930,Z1930⟩,⟨Z2678,Z7010,Z2678,Z2678⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨(R Z1408 u89 89),Z5413,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2079,(R (R (R Z6530 u61 61) u89 89) u125 125),Z2079,Z2079⟩,⟨Z2982,Z7146,Z2982,Z2982⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4326,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5659,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z6781,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3232 u55 55) u61 61),(R Z7480 u118 118),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3331,(R Z7514 u89 89),(R u65 Z68 65)⟩,⟨Z924,Z4438,Z924,Z924⟩,⟨(R u96 Z1643 96),Z5722,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6806,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z277,Z3543,(R Z7641 u89 89),Z277⟩,⟨Z1082,Z4812,Z1082,Z1082⟩,⟨Z1844,Z6006,Z1844,Z1844⟩,⟨(R u113 Z2510 113),Z6937,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z404,Z3771,(R (R Z7768 u61 61) u125 125),Z404⟩,⟨(R u96 Z1235 96),Z5208,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1978,Z6344,Z1978,Z1978⟩,⟨(R Z2757 u50 50),Z7079,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z664,Z4074,Z664,Z664⟩,⟨(R u96 Z1457 96),Z5457,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z6622,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨(R Z3020 u51 51),(R (R Z7410 u61 61) u125 125),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩⟩,⟨⟨⟨Z159,Z3388,Z7543,Z159⟩,⟨Z968,Z4526,Z968,Z968⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6828 u61 61) u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z300,Z3615,(R (R Z7666 u61 61) u125 125),Z300⟩,⟨Z1121,Z4900,Z1121,Z1121⟩,⟨Z1864,(R Z6058 u89 89),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6965,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3831,(R (R Z7807 u61 61) u125 125),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u9 Z1273 9),Z5311,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2018,(R (R Z6398 u61 61) u125 125),Z2018,Z2018⟩,⟨Z2853,(R Z7102 u118 118),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z704 74),Z4182,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨(R u75 Z2224 75),Z6713,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3054,Z7432,Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z183,Z3454,(R Z7578 u89 89),Z183⟩,⟨Z1005,Z4590,Z1005,Z1005⟩,⟨(R Z1760 u97 97),Z5834,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2431 112),Z6850,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z336,Z3649,(R Z7697 u89 89),Z336⟩,⟨Z1154,Z5016,Z1154,Z1154⟩,⟨Z1901,Z6110,Z1901,Z1901⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6989 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨Z1360,Z5370,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6463,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z7126 u89 89),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R u75 Z762 75),Z4274,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6736,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,(R Z7456 u118 118),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3498,Z7609,(R u65 Z232 65)⟩,⟨Z1030,Z4714,Z1030,Z1030⟩,⟨(R Z1814 u97 97),(R Z5934 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2476 112),(R (R Z6883 u61 61) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z360,Z3715,(R (R (R Z7731 u61 61) u89 89) u125 125),Z360⟩,⟨(R u119 Z1193 119),Z5104,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1943,(R Z6152 u118 118),Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R (R Z7015 u61 61) u125 125),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u9 Z624 9),Z3982,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1419 32),Z5417,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2121 105),Z6546,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z2988,Z7161,Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4342,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z6785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3255 119),(R (R Z7487 u61 61) u125 125),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u48 (R u32 Z3283 32) 48),(R (R Z7500 u61 61) u125 125),(R u65 Z22 65)⟩,⟨Z894,Z4362,Z894,Z894⟩,⟨(R u96 Z1604 96),Z5692,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2326 105),(R (R Z6792 u61 61) u125 125),(R u105 Z2326 105),(R u105 Z2326 105)⟩⟩,⟨⟨Z244,Z3510,(R (R Z7622 u61 61) u125 125),Z244⟩,⟨Z1039,Z4741,Z1039,Z1039⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6891,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z378,Z3756,Z7742,Z378⟩,⟨(R u32 Z1206 32),Z5147,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1957,(R (R Z6168 u61 61) u125 125),Z1957,Z1957⟩,⟨(R u113 Z2726 113),(R (R (R Z7030 u61 61) u118 118) u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z634,Z4002,Z634,Z634⟩,⟨(R u32 Z1430 32),Z5429,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2136,(R (R Z6568 u61 61) u125 125),Z2136,Z2136⟩,⟨Z2995,(R (R Z7171 u61 61) u125 125),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3341,(R (R (R Z7521 u61 61) u89 89) u125 125),(R u75 (R u65 Z116 65) 75)⟩,⟨Z932,Z4458,Z932,Z932⟩,⟨(R u96 Z1648 96),Z5745,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6812,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z286,Z3561,Z7650,Z286⟩,⟨Z1094,Z4839,Z1094,Z1094⟩,⟨Z1850,Z6024,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R (R Z6945 u61 61) u125 125),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3799,Z7785,(R u74 Z498 74)⟩,⟨(R u96 Z1244 96),Z5249,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2002 u55 55),Z6352,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),(R Z7084 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z670 u73 73),Z4102,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1480,Z5462,Z1480,Z1480⟩,⟨(R u74 Z2180 74),Z6664,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3032,Z7417,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3395,(R (R Z7556 u61 61) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z985,Z4546,Z985,Z985⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5788,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3620,(R Z7680 u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨Z1129,Z4942,Z1129,Z1129⟩,⟨Z1869,Z6066,Z1869,Z1869⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6973,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u75 Z546 75),Z3848,(R (R Z7817 u61 61) u125 125),(R u75 Z546 75)⟩,⟨Z1316,Z5330,Z1316,Z1316⟩,⟨(R u119 Z2023 119),Z6412,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2866,Z7110,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z716 74),Z4210,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1530 32),Z5526,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2229 105),(R Z6720 u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3080,(R Z7441 u89 89),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z188,Z3462,(R Z7586 u89 89),Z188⟩,⟨Z1017,Z4630,Z1017,Z1017⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z6858 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z347,Z3661,(R (R (R Z7704 u61 61) u89 89) u125 125),Z347⟩,⟨Z1177,Z5056,Z1177,Z1177⟩,⟨(R Z1920 u97 97),Z6120,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2671,Z6998,Z2671,Z2671⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3875,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u75 Z1394 75),Z5381,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2065 112),(R Z6496 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R (R Z7136 u61 61) u125 125),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z767 75),Z4294,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1570,Z5603,Z1570,Z1570⟩,⟨(R u48 Z2260 48),Z6742,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u61 61),Z7465,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R u112 (R u96 Z3309 96) 112),Z7504,(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4386,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5706,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2334 105),Z6796,(R u105 Z2334 105),(R u105 Z2334 105)⟩⟩,⟨⟨Z263,Z3517,(R (R Z7632 u61 61) u125 125),Z263⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u112 Z2485 112),(R Z6896 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z386,Z3761,(R (R Z7747 u61 61) u125 125),Z386⟩,⟨(R u32 Z1215 32),Z5164,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1971 u118 118),Z6314,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2743,Z7069,Z2743,Z2743⟩⟩,⟨⟨Z648,Z4018,Z648,Z648⟩,⟨(R u96 Z1444 96),Z5440,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6592,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z2999,Z7401,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R (R Z7530 u61 61) u125 125),(R u65 Z126 65)⟩,⟨Z941,Z4490,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5752,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R Z6818 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z292,Z3568,(R Z7655 u118 118),Z292⟩,⟨Z1100,Z4856,Z1100,Z1100⟩,⟨Z1854,Z6042,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6951,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3816,(R (R (R Z7790 u61 61) u118 118) u125 125),(R u74 Z502 74)⟩,⟨(R u9 Z1257 9),Z5267,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u119 Z2009 119),(R Z6360 u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2834 119),Z7089,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R Z692 u10 10),Z4134,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1506,Z5477,Z1506,Z1506⟩,⟨Z2206,(R Z6684 u118 118),Z2206,Z2206⟩,⟨Z3046,(R Z7423 u89 89),Z3046,Z3046⟩⟩⟩,⟨⟨⟨Z175,Z3433,(R (R Z7565 u61 61) u125 125),Z175⟩,⟨Z990,Z4562,Z990,Z990⟩,⟨Z1751,Z5807,Z1751,Z1751⟩,⟨(R u48 Z2408 48),Z6840,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z328,Z3637,(R Z7688 u89 89),Z328⟩,⟨(R Z1143 u118 118),Z4962,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1874,(R Z6084 u118 118),Z1874,Z1874⟩,⟨Z2628,Z6980,Z2628,Z2628⟩⟩,⟨⟨(R u75 Z557 75),Z3855,(R (R Z7841 u61 61) u125 125),(R u75 Z557 75)⟩,⟨(R Z1330 u10 10),Z5353,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z6428,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u118 118),(R (R Z7117 u61 61) u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z739,Z4230,Z739,Z739⟩,⟨(R u32 Z1534 32),Z5540,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2233 75),(R Z6726 u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3088,Z7447,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z192,Z3467,Z7594,Z192⟩,⟨Z1022,Z4666,Z1022,Z1022⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R Z6869 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z351,Z3670,(R Z7710 u89 89),Z351⟩,⟨Z1186,Z5072,Z1186,Z1186⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,⟨Z2675,(R Z7004 u118 118),Z2675,Z2675⟩⟩,⟨⟨(R u75 Z601 75),Z3881,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u112 Z2073 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2968 u50 50),Z7142,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4310,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5652,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),(R (R Z6747 u61 61) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u125 125),Z7476,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3322,Z7510,(R u65 Z65 65)⟩,⟨Z921,Z4426,Z921,Z921⟩,⟨(R u32 Z1632 32),Z5713,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),(R Z6801 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3525,(R Z7637 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4803,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1837,Z5994,Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6934,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z400,Z3765,(R (R (R Z7762 u61 61) u118 118) u125 125),Z400⟩,⟨(R u32 Z1221 32),Z5191,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1975 u118 118),(R Z6329 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2750,Z7073,Z2750,Z2750⟩⟩,⟨⟨Z658,Z4058,Z658,Z658⟩,⟨(R u96 Z1451 96),Z5453,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z6608,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z3006,(R Z7406 u118 118),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R (R Z7538 u61 61) u125 125),(R u65 Z130 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4514,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5760,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6823,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z296,Z3595,(R Z7662 u118 118),Z296⟩,⟨Z1111,Z4865,Z1111,Z1111⟩,⟨Z1859,Z6052,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z6958 u61 61) u125 125),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3828,(R Z7803 u118 118),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u9 Z1266 9),Z5284,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u119 Z2015 119),(R Z6384 u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2838 119),Z7098,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R Z697 u10 10),Z4162,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1516 u125 125),Z5484,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u105 Z2218 105),(R (R Z6708 u61 61) u125 125),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3050,Z7428,Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z179,Z3439,Z7569,Z179⟩,⟨Z995,Z4578,Z995,Z995⟩,⟨Z1756,Z5814,Z1756,Z1756⟩,⟨(R u112 Z2428 112),Z6846,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z333,Z3644,(R Z7694 u89 89),Z333⟩,⟨(R Z1147 u118 118),Z5001,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6096,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2648,(R Z6984 u89 89),Z2648,Z2648⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3860,(R (R Z7852 u61 61) u125 125),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u74 Z1352 74),Z5363,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2044 48),(R (R Z6448 u61 61) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2908 49),(R Z7122 u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z748,Z4262,Z748,Z748⟩,⟨(R u96 Z1548 96),Z5574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),Z6733,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,(R (R Z7452 u61 61) u125 125),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3493,Z7602,(R u65 Z226 65)⟩,⟨Z1027,Z4694,Z1027,Z1027⟩,⟨Z1800,Z5872,Z1800,Z1800⟩,⟨(R u112 Z2473 112),(R Z6875 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3708,(R (R Z7724 u89 89) u118 118),Z356⟩,⟨(R u119 Z1190 119),Z5092,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1931,(R Z6149 u118 118),Z1931,Z1931⟩,⟨Z2679,(R Z7011 u118 118),Z2679,Z2679⟩⟩,⟨⟨(R u9 Z619 9),Z3886,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨(R u105 Z2110 105),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2984,(R Z7147 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4330,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5660,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),(R Z6782 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7481 u118 118),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3333,(R Z7516 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨Z926,Z4442,Z926,Z926⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z6807 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z281,Z3553,(R (R (R Z7642 u61 61) u89 89) u125 125),Z281⟩,⟨Z1089,Z4815,Z1089,Z1089⟩,⟨Z1845,Z6008,Z1845,Z1845⟩,⟨(R u113 Z2511 113),Z6938,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z405,Z3773,Z7770,Z405⟩,⟨(R u96 Z1236 96),Z5211,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1984,(R (R Z6345 u61 61) u125 125),Z1984,Z1984⟩,⟨(R Z2759 u50 50),Z7080,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z665 u73 73),Z4078,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1458 96),Z5458,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2170 105),Z6623,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3021 u51 51),Z7411,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩⟩,⟨⟨⟨Z160,Z3390,Z7544,Z160⟩,⟨Z972,Z4530,Z972,Z972⟩,⟨Z1723,Z5778,Z1723,Z1723⟩,⟨Z2399,(R Z6829 u89 89),Z2399,Z2399⟩⟩,⟨⟨Z308,Z3616,(R Z7673 u118 118),Z308⟩,⟨Z1122,Z4902,Z1122,Z1122⟩,⟨Z1865,(R Z6059 u89 89),Z1865,Z1865⟩,⟨(R u113 Z2604 113),(R Z6966 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3832,(R Z7809 u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1276 u17 17),Z5312,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u119 Z2019 119),(R (R Z6400 u61 61) u125 125),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2861 u55 55),(R (R Z7106 u61 61) u125 125),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z705,Z4190,Z705,Z705⟩,⟨(R u32 Z1520 32),Z5504,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2225 75),Z6716,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3067,(R (R Z7433 u61 61) u125 125),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z184,Z3455,(R Z7580 u89 89),Z184⟩,⟨Z1011,Z4602,Z1011,Z1011⟩,⟨(R Z1761 u97 97),Z5837,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2432 112),(R Z6851 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z340,Z3651,(R Z7699 u89 89),Z340⟩,⟨Z1160,Z5020,Z1160,Z1160⟩,⟨Z1906,Z6112,Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6991 u61 61) u89 89) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3866,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨Z1362,Z5373,Z1362,Z1362⟩,⟨(R u48 Z2050 48),Z6472,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R (R Z7127 u61 61) u89 89) u125 125),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z763 75),Z4278,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),(R Z6737 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,Z7458,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3500,Z7610,(R u65 Z233 65)⟩,⟨Z1031,Z4718,Z1031,Z1031⟩,⟨(R Z1815 u97 97),Z5942,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2477 112),Z6886,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z365,Z3719,(R (R (R Z7732 u61 61) u89 89) u125 125),Z365⟩,⟨(R u119 Z1194 119),Z5105,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1950,Z6158,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z7022 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u9 Z625 9),Z3986,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1420 32),Z5420,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6548,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z2991,(R (R Z7162 u61 61) u125 125),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1600 96),Z5678,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,Z6787,Z2292,Z2292⟩,⟨(R Z3260 u125 125),(R (R Z7488 u61 61) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R u48 (R u32 Z3284 32) 48),(R Z7501 u89 89),(R u65 Z24 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z4370,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1605 96),Z5697,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2328 105),Z6793,(R u105 Z2328 105),(R u105 Z2328 105)⟩⟩,⟨⟨Z247,Z3512,(R Z7624 u118 118),Z247⟩,⟨Z1040,Z4758,Z1040,Z1040⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6892,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z379,Z3758,(R Z7743 u118 118),Z379⟩,⟨(R u32 Z1209 32),Z5148,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨Z2736,Z7034,Z2736,Z2736⟩⟩,⟨⟨(R u9 Z637 9),Z4006,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1431 32),Z5432,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2150,Z6578,Z2150,Z2150⟩,⟨Z2996,(R (R Z7172 u61 61) u125 125),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z7523,(R u65 Z117 65)⟩,⟨Z933,Z4462,Z933,Z933⟩,⟨(R u96 Z1649 96),Z5746,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z6813 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z287,Z3563,(R (R Z7651 u61 61) u125 125),Z287⟩,⟨Z1095,Z4848,Z1095,Z1095⟩,⟨Z1851,(R (R Z6028 u61 61) u125 125),Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R Z6948 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3800,(R (R Z7786 u61 61) u125 125),(R u74 Z499 74)⟩,⟨(R u96 Z1245 96),Z5255,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,Z6356,Z2004,Z2004⟩,⟨(R u119 Z2829 119),Z7085,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨Z1483,Z5464,Z1483,Z1483⟩,⟨(R u74 Z2181 74),Z6668,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3035,(R Z7418 u118 118),Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z172,Z3397,(R Z7558 u118 118),Z172⟩,⟨Z986,Z4550,Z986,Z986⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5791,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6836 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3632,(R (R (R Z7681 u61 61) u118 118) u125 125),(R (R Z322 u3 3) u5 5)⟩,⟨Z1133,Z4951,Z1133,Z1133⟩,⟨Z1870,Z6068,Z1870,Z1870⟩,⟨(R u113 Z2615 113),Z6974,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3849,(R Z7834 u118 118),(R u75 Z547 75)⟩,⟨Z1325,Z5336,Z1325,Z1325⟩,⟨Z2025,Z6414,Z2025,Z2025⟩,⟨(R u119 Z2872 119),(R Z7113 u118 118),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z721,Z4214,Z721,Z721⟩,⟨(R u32 Z1531 32),Z5529,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6721,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3081,(R Z7442 u89 89),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z189,Z3463,(R (R (R Z7587 u61 61) u89 89) u125 125),Z189⟩,⟨Z1018,Z4642,Z1018,Z1018⟩,⟨(R (R Z1786 u33 33) u51 51),Z5859,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6860,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z348,Z3663,(R Z7706 u89 89),Z348⟩,⟨(R u119 Z1178 119),Z5062,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1922 u97 97),Z6124,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2672,(R (R Z7000 u61 61) u125 125),Z2672,Z2672⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3876,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1395,Z5386,Z1395,Z1395⟩,⟨(R u112 Z2067 112),(R Z6500 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7137,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z768 75),Z4298,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1573 32),Z5608,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),(R Z6743 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,Z7466,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u112 (R u96 Z3310 96) 112),Z7506,(R u65 Z62 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4390,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5707,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u105 Z2339 105),Z6797,(R u105 Z2339 105),(R u105 Z2339 105)⟩⟩,⟨⟨Z267,Z3519,(R Z7633 u89 89),Z267⟩,⟨Z1051,Z4789,Z1051,Z1051⟩,⟨Z1828,(R Z5988 u89 89),Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R (R Z6900 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z389,Z3762,Z7757,Z389⟩,⟨(R u32 Z1216 32),Z5185,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,Z6316,Z1972,Z1972⟩,⟨Z2744,Z7070,Z2744,Z2744⟩⟩,⟨⟨Z652,Z4026,Z652,Z652⟩,⟨(R u96 Z1445 96),Z5441,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2162 u10 10),Z6594,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3000,Z7402,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,Z7531,(R u65 Z127 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4494,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1653 96),Z5757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6819,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z293,Z3572,Z7657,Z293⟩,⟨Z1101,Z4859,Z1101,Z1101⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6953,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3817,Z7794,(R u74 Z503 74)⟩,⟨Z1258,Z5269,Z1258,Z1258⟩,⟨Z2010,Z6366,Z2010,Z2010⟩,⟨(R u119 Z2835 119),(R Z7090 u118 118),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R Z693 u10 10),Z4150,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1513 u89 89),Z5478,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R (R Z6688 u61 61) u118 118) u125 125),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3047,Z7424,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z176,Z3434,(R (R Z7566 u61 61) u125 125),Z176⟩,⟨Z991,Z4566,Z991,Z991⟩,⟨Z1753,Z5809,Z1753,Z1753⟩,⟨(R u48 Z2409 48),Z6842,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z329,Z3639,(R Z7689 u89 89),Z329⟩,⟨(R Z1144 u118 118),Z4969,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1892 u33 33),Z6092,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2645,(R (R Z6981 u61 61) u125 125),Z2645,Z2645⟩⟩,⟨⟨(R u75 Z558 75),Z3856,(R (R Z7842 u61 61) u125 125),(R u75 Z558 75)⟩,⟨(R Z1333 u10 10),Z5359,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),(R Z6432 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2893,(R Z7118 u89 89),Z2893,Z2893⟩⟩,⟨⟨Z740,Z4234,Z740,Z740⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2234 75),Z6728,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3092,(R Z7448 u118 118),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z193,Z3488,(R (R Z7596 u61 61) u125 125),Z193⟩,⟨Z1023,Z4682,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6871,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z352,Z3672,(R (R (R Z7711 u61 61) u89 89) u125 125),Z352⟩,⟨(R u119 Z1187 119),Z5078,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1927,Z6136,Z1927,Z1927⟩,⟨Z2676,Z7006,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z605 74),Z3883,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u75 Z1405 75),Z5404,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2074 112),(R Z6524 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2970 u50 50),Z7143,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4318,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5654,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z6779,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7477,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3326,(R (R Z7511 u61 61) u125 125),(R u74 (R u65 Z66 65) 74)⟩,⟨Z922,Z4430,Z922,Z922⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6804,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z275,Z3528,(R (R Z7638 u89 89) u118 118),Z275⟩,⟨(R (R Z1068 u5 5) u17 17),Z4804,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1839,Z5996,Z1839,Z1839⟩,⟨(R u113 Z2507 113),(R Z6935 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z401,Z3767,Z7766,Z401⟩,⟨(R u96 Z1229 96),Z5192,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1976 u118 118),(R Z6332 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2754,Z7076,Z2754,Z2754⟩⟩,⟨⟨Z659,Z4066,Z659,Z659⟩,⟨(R u96 Z1452 96),Z5454,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2167 105),(R Z6612 u118 118),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3009,Z7408,Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7540,Z141⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4518,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5773,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R Z6824 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z298,Z3613,Z7664,Z298⟩,⟨Z1114,Z4868,Z1114,Z1114⟩,⟨Z1860,Z6056,Z1860,Z1860⟩,⟨(R Z2574 u118 118),Z6961,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3829,Z7805,(R u74 (R Z507 u73 73) 74)⟩,⟨Z1267,Z5306,Z1267,Z1267⟩,⟨Z2016,Z6392,Z2016,Z2016⟩,⟨(R u119 Z2839 119),Z7099,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u74 Z702 74),Z4166,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1517 u89 89) u125 125),Z5486,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R (R Z6710 u61 61) u125 125),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3051,(R Z7429 u118 118),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z180,Z3451,(R Z7573 u118 118),Z180⟩,⟨Z997,Z4582,Z997,Z997⟩,⟨Z1758,Z5815,Z1758,Z1758⟩,⟨(R u112 Z2429 112),(R (R Z6847 u61 61) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3645,(R Z7695 u89 89),Z334⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6098 u61 61) u125 125),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6986 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3861,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u74 Z1353 74),Z5368,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2045 48),Z6456,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),(R (R Z7123 u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u11 11),Z4266,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1549 96),Z5576,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6734,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3100,Z7453,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3495,(R (R Z7604 u61 61) u125 125),(R u65 Z227 65)⟩,⟨Z1028,Z4702,Z1028,Z1028⟩,⟨(R Z1812 u97 97),Z5879,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2474 112),(R (R (R Z6877 u61 61) u118 118) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z357,Z3710,(R (R Z7725 u89 89) u118 118),Z357⟩,⟨Z1191,Z5098,Z1191,Z1191⟩,⟨Z1934,(R Z6150 u118 118),Z1934,Z1934⟩,⟨Z2680,Z7013,Z2680,Z2680⟩⟩,⟨⟨Z621,Z3974,Z621,Z621⟩,⟨(R u32 Z1414 32),Z5415,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2112 105),Z6534,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z2985,Z7149,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4334,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5668,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z6783,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),(R (R (R Z7482 u61 61) u118 118) u125 125),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3335,(R (R Z7517 u89 89) u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨Z927,Z4446,Z927,Z927⟩,⟨(R u96 Z1645 96),Z5733,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6808,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z282,Z3555,Z7644,Z282⟩,⟨Z1090,Z4816,Z1090,Z1090⟩,⟨Z1846,(R Z6012 u118 118),Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z6940,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3774,Z7773,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1238 96),Z5213,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1990,(R (R Z6346 u61 61) u125 125),Z1990,Z1990⟩,⟨(R u119 Z2817 119),(R (R Z7081 u61 61) u125 125),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z666 u73 73),Z4082,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨(R u105 (R u74 Z2171 74) 105),(R (R Z6628 u61 61) u125 125),(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨(R Z3023 u51 51),Z7413,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩⟩,⟨⟨⟨Z161,Z3392,(R (R Z7545 u61 61) u125 125),Z161⟩,⟨Z979,Z4534,Z979,Z979⟩,⟨(R (R Z1733 u33 33) u50 50),Z5784,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,(R Z6830 u89 89),Z2401,Z2401⟩⟩,⟨⟨Z309,Z3617,Z7676,Z309⟩,⟨Z1124,Z4903,Z1124,Z1124⟩,⟨Z1866,(R Z6060 u89 89),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z6970 u61 61) u125 125),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u75 Z543 75),Z3842,(R Z7810 u118 118),(R u75 Z543 75)⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨(R u119 Z2020 119),Z6402,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2862 u55 55),(R Z7107 u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z706,Z4194,Z706,Z706⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2226 105),Z6717,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3075,(R Z7435 u89 89),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z185,Z3456,(R Z7582 u89 89),Z185⟩,⟨Z1014,Z4606,Z1014,Z1014⟩,⟨(R Z1762 u97 97),Z5849,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2433 112),Z6854,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z341,Z3652,(R (R Z7700 u89 89) u118 118),Z341⟩,⟨Z1165,Z5028,Z1165,Z1165⟩,⟨Z1912,Z6114,Z1912,Z1912⟩,⟨Z2664,Z6992,Z2664,Z2664⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3868,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1371,Z5374,Z1371,Z1371⟩,⟨(R u112 Z2058 112),(R Z6476 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2947,Z7131,Z2947,Z2947⟩⟩,⟨⟨Z764,Z4282,Z764,Z764⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z6738,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,Z7459,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3505,(R (R Z7611 u61 61) u125 125),(R u65 Z237 65)⟩,⟨Z1036,Z4722,Z1036,Z1036⟩,⟨(R Z1817 u97 97),(R (R Z5950 u61 61) u125 125),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2478 112),Z6887,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z372,Z3721,Z7738,Z372⟩,⟨Z1195,Z5135,Z1195,Z1195⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨(R u49 Z2700 49),(R (R Z7026 u61 61) u125 125),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z628,Z3990,Z628,Z628⟩,⟨(R u32 Z1424 32),Z5422,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),(R Z6552 u118 118),(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨Z2992,(R Z7164 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1601 96),Z5679,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R Z6788 u118 118),Z2295,Z2295⟩,⟨Z3264,Z7489,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41611 ok41611)
