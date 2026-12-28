import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2014705 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (lf 87421577519247) (lf 103366442483872) (lf 1908841)) (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 7315628109) (lf 16443662547)) (node (node (lf 29139004497941) (lf 1687630) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 133605361344659) (lf 1139544861982818492)) (node (lf 17044376608779) (lf 66524279136281) (lf 121510733439131) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (lf 2214797329) (lf 56630151012359) (lf 132506789159081)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 102266259726474) (lf 100949364644900102929465414) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 136354072559706) (lf 30238650343447) (lf 30238650343447)) (lf 100617462112403) (lf 16443416787) (lf 1056889)) (node (lf 120407194837147) (lf 9150418326558640242840) (lf 8389369933) (lf 3326259))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (lf 12081004712) (lf 5436416071) (lf 138554371571884)) (node (node (lf 26939175837705) (lf 126454441230366) (lf 26939175837705) (lf 26939175837705)) (lf 15906349229) (lf 7583965261) (lf 1761463)) (node (node (lf 100615582834823) (lf 138555109113976) (lf 100615582834823) (lf 100615582834823)) (lf 3825639445) (lf 118211661586583) (lf 3547567)) (node (lf 8043618172539944263818) (lf 33539064504349) (lf 778271) (lf 3350935))) (node (node (node (lf 80396297311661228071944203) (lf 3539327) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1035923583082487942) (lf 15638012041) (lf 111225898279995991730552880)) (node (node (lf 1812127763) (lf 1490998) (lf 1812127763) (lf 1812127763)) (lf 96768768655502) (lf 1728595) (lf 2072701)) (node (lf 84628054144109948558278664) (lf 11437260579666835849238) (lf 119311441666201) (lf 3244315)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 23757373539) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 87971601760398) (lf 12349472928) (lf 66527500755017)) (node (node (lf 17043571204107) (lf 102264782405656) (lf 17043571204107) (lf 17043571204107)) (lf 8560118009301034123400) (lf 14832738507) (lf 2007157)) (node (node (lf 86321931657363) (lf 138552290541646) (lf 86321931657363) (lf 86321931657363)) (lf 16174686353) (lf 1089990970954113170) (lf 1056831)) (node (lf 50029725442067) (lf 11511308765289616048152) (lf 990912328639266970) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 127007486189767) (lf 1117024664621220008)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 7315234859) (lf 114912858267791) (lf 1135043461982863540)) (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 14564368533) (lf 3195139)) (node (lf 120407060603019) (lf 94905178124558541550600218) (lf 139103053766869) (lf 3506487))) (node (node (node (lf 756688309946753158) (lf 3219847) (lf 756688309946753158) (lf 756688309946753158)) (lf 56628540203047) (lf 7047094345) (lf 7449927759)) (node (node (lf 114909770817679) (lf 138549069316126) (lf 114909770817679) (lf 114909770817679)) (lf 61026049810471) (lf 7583965201) (lf 13872528070710125199416)) (node (lf 100615985488007) (lf 12148170901) (lf 1777753) (lf 3375377)) (node (lf 51129237069845) (lf 68723570860061) (lf 6376054863) (lf 3227973))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (lf 3825541159) (lf 43435877294091) (lf 132506990739664)) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 50033483997203) (lf 68727329235005)) (node (lf 101715094462613) (lf 12416639155) (lf 977398781112287384) (lf 3522845)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 1982691) (lf 3277139)))) (node (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (lf 18144022470673) (lf 1745097) (lf 62129453998121)) (node (node (lf 25840603766799) (lf 126454038577176) (lf 25840603766799) (lf 25840603766799)) (lf 1342104577880981547) (lf 15906611405) (lf 68727329415253)) (node (node (lf 810733705035423890) (lf 131955757547606) (lf 810733705035423890) (lf 810733705035423890)) (lf 63225610018867) (lf 7852433491) (lf 909407)) (node (lf 32437673615379) (lf 16711622839) (lf 1810525) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 10805813401) (lf 127008023109831) (lf 68726792233005)) (node (node (lf 113810124955787) (lf 136349911810076) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 114363102478478) (lf 2040039)) (node (node (lf 47832447049751) (lf 1982578) (lf 47832447049751) (lf 47832447049751)) (lf 1089971177462849682) (lf 1761367) (lf 3285391)) (node (lf 102815008776331) (lf 103916399583387) (lf 139103053652125) (lf 3277113))) (node (node (node (lf 900812294652559497) (lf 3506557) (lf 900812294652559497) (lf 900812294652559497)) (lf 96218610196615) (lf 14564270279) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 126455514972206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91277957943850287122137102) (lf 114912858284177) (lf 16712016057)) (node (lf 7895918115861830975622) (lf 16443187381) (lf 5973401625) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 12685107373) (lf 6241787937) (lf 3162439))) (node (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (lf 7046897705) (lf 120410416439435) (lf 1990771)) (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 63227757748243) (lf 114852675792889672121417788)) (node (lf 6789122479188201341064) (lf 12282388631) (lf 67626206978131) (lf 3473695)) (node (lf 86441664234464075638292494) (lf 4228309039) (lf 61029942616103) (lf 3490135)))) (node (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (lf 2214846481) (lf 47834058006599) (lf 132506789404873)) (node (node (lf 43433863667727) (lf 136349643374616) (lf 43433863667727) (lf 43433863667727)) (lf 102816082649227) (lf 61028331806791) (lf 13724918087124272185396)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 6241820693) (lf 8658067577)) (node (lf 85232590957988797898440714) (lf 12416524441) (lf 6241869853) (lf 3522863))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 160532187676712) (lf 1035941177416278150) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 102265185058846) (lf 113811198697607) (lf 113811198697607)) (lf 12685025453) (lf 5436465225) (lf 1990871)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 3825639475) (lf 12617996333166656798742) (lf 3416479)) (node (lf 120409073868939) (lf 103366643826842) (lf 1135028616360984732) (lf 3391803))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 15638077641) (lf 62129722695729)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 97318524477583) (lf 941365585509941392) (lf 8389615675)) (node (lf 7896026205551422750854) (lf 1499191) (lf 8120901705) (lf 3375385)) (node (lf 103914386186389) (lf 139100906021037) (lf 12987084340327049003040) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (lf 11342766217) (lf 7315497035) (lf 64329148424243)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 133605361361107) (lf 139104597410012)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 104576584825608357357961290) (lf 3195173)) (node (lf 86441664369572064459407374) (lf 12685090993) (lf 13208364209366475784230) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (lf 720663361889681550) (lf 12617973936) (lf 66528037642343)) (node (node (lf 918828891648401546) (lf 86871619387416) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 7315496973) (lf 16443662515)) (node (node (lf 46731190542357) (lf 131955220676686) (lf 46731190542357) (lf 46731190542357)) (lf 16174686381) (lf 981902380739747986) (lf 1056891)) (node (lf 32437673631771) (lf 66524279119897) (lf 121510733373595) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 88521357631641) (lf 56630687883271) (lf 1117024664621465768)) (node (node (lf 87420906365063) (lf 113260167282716) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 100949364644900102929465358) (lf 139104664576181)) (node (node (lf 47830836387863) (lf 138553095848026) (lf 47830836387863) (lf 47830836387863)) (lf 102816485367955) (lf 14295916693) (lf 1056881)) (node (lf 102814874558611) (lf 1531963) (lf 6241755165) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 7047028807) (lf 7584211047)) (node (node (lf 82209907429036952849072140) (lf 1294366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 5436448785) (lf 1117025763931635894)) (node (lf 100615985488019) (lf 7852204085) (lf 14430134423) (lf 3383707)) (node (lf 8043618171440365453450) (lf 68723570860085) (lf 6376087639) (lf 3547567))) (node (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (lf 1035927981128999046) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 96218677297294) (lf 50033618231379) (lf 68727732084845)) (node (lf 84628054252200188107210772) (lf 11437260579116744491030) (lf 136903762026649) (lf 3391773)) (node (lf 8117288054694580748428) (lf 16980091053) (lf 23757471843) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (lf 87421510402190) (lf 630857) (lf 66527500754985)) (node (node (lf 43431850270731) (lf 113259898847256) (lf 43431850270731) (lf 43431850270731)) (lf 1400875) (lf 15906480331) (lf 68727597867123)) (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 1744981) (lf 1007727)) (node (lf 32437539397643) (lf 12416639157) (lf 120960977617050) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 10805829785) (lf 113812943986823) (lf 1941613)) (node (node (lf 113810124972175) (lf 1277980) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 113813078204559) (lf 1117027414004367540)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 133603213598867) (lf 16443482325) (lf 3219847)) (node (lf 120409073885339) (lf 94905178124557991190806554) (lf 139103053766861) (lf 3522871))) (node (node (node (lf 900803498022609030) (lf 3375485) (lf 900803498022609030) (lf 900803498022609030)) (lf 56628540137479) (lf 5436416009) (lf 7449927727)) (node (node (lf 114910844690577) (lf 100067235512366) (lf 114910844690577) (lf 114910844690577)) (lf 61026049777679) (lf 132505178595533) (lf 13872528070710125068344)) (node (lf 118208171532423) (lf 16443154611) (lf 5973401685) (lf 3457297)) (node (lf 51131384569877) (lf 68723570810909) (lf 6376054815) (lf 3260741))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 7046766631) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 63227623530515) (lf 114852675792889672658419804)) (node (lf 101715094462601) (lf 101717107859607) (lf 1117012018962530456) (lf 3359007)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 1892455) (lf 3359063)))) (node (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (lf 2214846493) (lf 1745101) (lf 13282160193960348811304)) (node (node (lf 43432789811215) (lf 1245208) (lf 43432789811215) (lf 43432789811215)) (lf 1342097980676988938) (lf 15906480269) (lf 68727597867093)) (node (node (lf 954848893111279762) (lf 133055269191766) (lf 954848893111279762) (lf 954848893111279762)) (lf 63225878454323) (lf 5704933397) (lf 909375)) (node (lf 32437673615371) (lf 12416622745) (lf 6241869909) (lf 3440943))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10805813393) (lf 118211393151111) (lf 1639371844329504812)) (node (node (lf 113811198697611) (lf 138548935098396) (lf 113811198697611) (lf 113811198697611)) (lf 12684992683) (lf 114363102445710) (lf 2040023)) (node (node (lf 47832446984199) (lf 2031736) (lf 47832446984199) (lf 47832446984199)) (lf 1089973376486105234) (lf 48934106587159) (lf 3293443)) (node (lf 120407194820747) (lf 102816351084699) (lf 995415378645057692) (lf 3309881))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 15638012103) (lf 62129856946281)) (node (node (lf 7674638256168252850316) (lf 1425454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957943849737030778894) (lf 132505178595473) (lf 1121530463204868280)) (node (lf 7896026205551489900690) (lf 12685058197) (lf 66526426882073) (lf 3277077)) (node (lf 85837127663781805736280076) (lf 12685107357) (lf 5973352481) (lf 3211591))) (node (node (node (lf 13624369291) (lf 119856431841296) (lf 13624369291) (lf 13624369291)) (lf 7046766601) (lf 113263389532298) (lf 67627817787475)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 11879702701) (lf 63228026183699) (lf 139104664527037)) (node (lf 7969714099905612644488) (lf 12282290327) (lf 51133398278171) (lf 3490079)) (node (lf 86441664369572614550798358) (lf 4228309023) (lf 57731273252903) (lf 3539287)))) (node (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (lf 18143888220177) (lf 56630151028807) (lf 132506789404841)) (node (node (lf 81605370723237347941498886) (lf 138548666662936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 102266259734699) (lf 44535523106831) (lf 13724936101522781667380)) (node (node (lf 17044108140563) (lf 1785946) (lf 17044108140563) (lf 17044108140563)) (lf 11289668611578937106450) (lf 7852433429) (lf 8658067569)) (node (lf 87421711769747) (lf 16711622825) (lf 68725718605853) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 1035945575462789254) (lf 132507057627309)) (node (node (lf 113811198828687) (lf 113260301500446) (lf 113811198828687) (lf 113811198828687)) (lf 11879686285) (lf 7583965263) (lf 1990839)) (node (node (lf 87421443301511) (lf 138554572243056) (lf 87421443301511) (lf 87421443301511)) (lf 3557187605) (lf 12617996332616565440534) (lf 3449251)) (node (lf 6862900449933387776138) (lf 103366643761306) (lf 778331) (lf 3506491))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 14027399305) (lf 111225898279995991999184976)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 96218744414351) (lf 1080978823360118928) (lf 8255332443)) (node (lf 1253401) (lf 34638441930803) (lf 5973286937) (lf 3424537)) (node (lf 121506572230805) (lf 139100906021021) (lf 12987084340327048937504) (lf 3342667))) (node (node (node (lf 42333143965709) (lf 133050571571216) (lf 42333143965709) (lf 42333143965709)) (lf 15637749927) (lf 6241787981) (lf 13651140117479000129618)) (node (node (lf 14161436819) (lf 117661569302606) (lf 14161436819) (lf 14161436819)) (lf 132503030849705) (lf 120410819158163) (lf 139104597409980)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 104576584825608357357961242) (lf 3227941)) (node (lf 88521357615255) (lf 12685090977) (lf 128108608413863) (lf 3490139))))) (node (node (node (node (node (lf 141838208024582) (lf 3440993) (lf 141838208024582) (lf 141838208024582)) (lf 87971601793174) (lf 12617973920) (lf 62129454243913)) (node (node (lf 918828892453707914) (lf 95667712540696) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637881001) (lf 100344827939109294114947084) (lf 134706483585203)) (node (node (lf 10182981059645284720658) (lf 133054732320846) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11879653521) (lf 1089988771796639890) (lf 1056879)) (node (lf 50029859676187) (lf 66524279021593) (lf 120410684874907) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 12027736546106405347334) (lf 1080992019110232232)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 100949364644900102929432590) (lf 139104933028021)) (node (node (lf 30238247673863) (lf 1884262) (lf 30238247673863) (lf 30238247673863)) (lf 133603213615283) (lf 14832836821) (lf 3162371)) (node (lf 120407060603027) (lf 94905178124558541550665770) (lf 8389369885) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 4899528713) (lf 7584211023)) (node (node (lf 82209907429036952849072136) (lf 131951999451166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433647) (lf 7583965257) (lf 2039929)) (node (lf 118208171532435) (lf 12416622771) (lf 14430036119) (lf 3358987)) (node (lf 1286173) (lf 33539064438813) (lf 6376087631) (lf 3178821))) (node (node (node (lf 10403029131) (lf 85771570872336) (lf 10403029131) (lf 10403029131)) (lf 1035927981531652230) (lf 1663051) (lf 132507057660081)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 63227757764691) (lf 68727329366109)) (node (lf 84628054252200188107210760) (lf 101717107957927) (lf 136903761928345) (lf 3440925)) (node (lf 8117414157133615939732) (lf 16980091037) (lf 1884387) (lf 3490127)))) (node (node (node (node (lf 9799024774) (lf 3539297) (lf 9799024774) (lf 9799024774)) (lf 1318945) (lf 178126521466952) (lf 66528037642313)) (node (node (lf 17043571204103) (lf 117657945423896) (lf 17043571204103) (lf 17043571204103)) (lf 32438747504683) (lf 14832771277) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 5973385299) (lf 1007711)) (node (lf 50029725442059) (lf 12416639145) (lf 120960977551514) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (lf 10805829777) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 113811198713999) (lf 131951865233436) (lf 113811198713999) (lf 113811198713999)) (lf 7315365933) (lf 114363102478534) (lf 1135043461982617780)) (node (node (lf 30238650327047) (lf 138553901154406) (lf 30238650327047) (lf 30238650327047)) (lf 837769598330101906) (lf 14832803989) (lf 3227907)) (node (lf 102815008776339) (lf 103916399648939) (lf 139103053766813) (lf 3178809))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (lf 10847144907794660253702) (lf 7047028745) (lf 7449731119)) (node (node (lf 6493974569610265067656) (lf 113261375242286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91277957943850287122169894) (lf 114912858316945) (lf 13872528070709319761976)) (node (lf 118209782210711) (lf 12685090997) (lf 5973401673) (lf 3490065)) (node (lf 85835946946058649289785356) (lf 68723570745373) (lf 6375989279) (lf 3293509))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 3825606697) (lf 1486230763086635018) (lf 132506990543024)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 62125695672337) (lf 63228026216531) (lf 114852675792889672658419772)) (node (lf 119307280507017) (lf 12416639143) (lf 1117012018962432152) (lf 3408159)) (node (lf 1302559) (lf 4228341807) (lf 57731273482279) (lf 3408215)))) (node (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (lf 18144022437905) (lf 14228750536) (lf 13282196222757367775272)) (node (node (lf 43433863553039) (lf 131951596797976) (lf 43433863553039) (lf 43433863553039)) (lf 102816082665643) (lf 1695823) (lf 68727597867061)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 6241853525) (lf 778303)) (node (lf 50029859659787) (lf 16711622837) (lf 6241869901) (lf 3457327))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (lf 10805780625) (lf 127007486173319) (lf 1639378441399271468)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (lf 11611234445) (lf 113813011087502) (lf 2039991)) (node (node (lf 87421443301523) (lf 2064508) (lf 87421443301523) (lf 87421443301523)) (lf 1089973376620322962) (lf 12617996333166656897094) (lf 3326211)) (node (lf 120409073901723) (lf 846779546229620890) (lf 1135028616763703452) (lf 3326265))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (lf 100616656707719) (lf 13490512009) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 131953073193006) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524510375) (lf 132505178579089) (lf 8389615731)) (node (lf 7896026202252887867526) (lf 16443220149) (lf 8120901717) (lf 3293461)) (node (lf 85837127663781805736230924) (lf 16980091067) (lf 12987084340327049003088) (lf 3342663))) (node (node (node (lf 13624500363) (lf 126453501706256) (lf 13624500363) (lf 13624500363)) (lf 11879653543) (lf 119860459298954) (lf 67627817787443)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 12470512453668838203410) (lf 139104664395965)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 67626206978075) (lf 3522847)) (node (lf 86441664369572614550798350) (lf 4228243487) (lf 13208364209916567371814) (lf 3359067)))) (node (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 2214830105) (lf 56630687948871) (lf 136905372803273)) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (lf 95669055742090) (lf 61028331806735) (lf 139104933028083)) (node (node (lf 30238247673875) (lf 131956025983066) (lf 30238247673875) (lf 30238247673875)) (lf 11289920815357093109778) (lf 14564368595) (lf 1056893)) (node (lf 87421711769739) (lf 16711622809) (lf 8389369941) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (lf 1482921) (lf 1035945575865442438) (lf 139104127393965)) (node (node (lf 6420178585566483398790) (lf 117658348077086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906250925) (lf 5436465169) (lf 1892567)) (node (node (lf 100615985504407) (lf 136355683172466) (lf 100615985504407) (lf 100615985504407)) (lf 7852171315) (lf 14564384967) (lf 3482023)) (node (lf 8043492070650799079562) (lf 102816283967642) (lf 778327) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (lf 819750800968704134) (lf 15638143177) (lf 111225898279995991999184944)) (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (lf 96768768688294) (lf 1080978823360086160) (lf 8255332411)) (node (lf 48930482233367) (lf 11437260579666835947558) (lf 8120901657) (lf 3490073)) (node (lf 103914386186381) (lf 12685058205) (lf 12987084340326780502048) (lf 3457357))) (node (node (node (lf 86321394720907) (lf 136349106503696) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 7315529805) (lf 13651140117479000129586)) (node (node (lf 7748434236364146507923) (lf 119860592590926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702673) (lf 133605361377491) (lf 139104597278908)) (node (lf 1269787) (lf 31339772715033) (lf 104576584825608357357895706) (lf 3309861)) (node (lf 88521357615247) (lf 12685025441) (lf 15503777959) (lf 3244381))))) (node (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (lf 87971601793166) (lf 12617908384) (lf 62129454243881)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (lf 15637749897) (lf 14027432139) (lf 1099011914909499570)) (node (node (lf 10182981059645553156114) (lf 136353267253326) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16174686377) (lf 1089990970819895442) (lf 1056863)) (node (lf 32437539397651) (lf 11511025036863824265240) (lf 120960977617098) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (lf 10805829789) (lf 118211393167559) (lf 1117020816129196200)) (node (node (lf 113809185431687) (lf 119857237147676) (lf 113809185431687) (lf 113809185431687)) (lf 3020251149) (lf 114912858300559) (lf 139104664330421)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 16443449557) (lf 3187075)) (node (lf 102814874558603) (lf 94905178124558541550665754) (lf 105181121517887267174711324) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199943) (lf 5973352521) (lf 7584210991)) (node (node (lf 97316511015049) (lf 136350046027806) (lf 97316511015049) (lf 97316511015049)) (lf 25841409253391) (lf 5436416017) (lf 13872528070710125199448)) (node (lf 118209782145171) (lf 12685058227) (lf 972895731106496662) (lf 3244303)) (node (lf 33537051025429) (lf 68723570860077) (lf 6376087583) (lf 3195205))) (node (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 50033081294923) (lf 132506789224625)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (lf 62125695688749) (lf 63228026200147) (lf 68727329366077)) (node (lf 84628054252200188107194376) (lf 101717107957911) (lf 1117012018962530504) (lf 3490077)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 16242229475) (lf 3162451)))) (node (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (lf 18144022470681) (lf 1679561) (lf 66528037642281)) (node (node (lf 43431850270727) (lf 119856968712216) (lf 43431850270727) (lf 43431850270727)) (lf 32438747488267) (lf 15906513101) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 1753174) (lf 117108525703317) (lf 117108525703317)) (lf 32439284441139) (lf 6241820755) (lf 1007679)) (node (lf 50031738724379) (lf 12416639129) (lf 120410617757850) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 127007083520135) (lf 68727060930605)) (node (node (lf 96217938911371) (lf 133051376877596) (lf 96217938911371) (lf 96217938911371)) (lf 7315234829) (lf 936862535504150670) (lf 2040051)) (node (node (lf 47830836371463) (lf 1966192) (lf 47830836371463) (lf 47830836371463)) (lf 1089973376620331187) (lf 9003002018649834406036) (lf 3260675)) (node (lf 120407194820755) (lf 103916399648923) (lf 139103053717661) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 100617059377319) (lf 14027399367) (lf 13503521126143398363182)) (node (node (lf 7674566190327676371080) (lf 119858445107246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122169870) (lf 132505178595529) (lf 16712114361)) (node (lf 6715326495144419672198) (lf 12416622741) (lf 8120901719) (lf 3522833)) (node (lf 85837127537679366701088780) (lf 12685107381) (lf 6241853473) (lf 3342661))) (node (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 120410416455883) (lf 132506722107568)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 50033618214931) (lf 114852675792889672658288700)) (node (lf 101715094446217) (lf 100617327796375) (lf 1794139) (lf 3440927)) (node (lf 18144022421519) (lf 4228341791) (lf 61029942616135) (lf 3424599)))) (node (node (node (node (lf 1543626759) (lf 3211625) (lf 1543626759) (lf 1543626759)) (lf 2214846489) (lf 1630279) (lf 136905372803303)) (node (node (lf 25840603750407) (lf 133051108442136) (lf 25840603750407) (lf 25840603750407)) (lf 96218878664843) (lf 44535523139655) (lf 68727329169461)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878470707) (lf 7852499029) (lf 14093889000143992897598)) (node (lf 50031738740763) (lf 136901614280857) (lf 8389369947) (lf 3506479))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 22541666230281) (lf 22541666230281)) (lf 725166411895472272) (lf 963883583378350214) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 100066161770526) (lf 113810124955783) (lf 113810124955783)) (lf 15906218155) (lf 1712209) (lf 1990887)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 12617996333166656897046) (lf 3350935)) (node (lf 120409073868947) (lf 103366643826858) (lf 1135028616763637916) (lf 3359035))) (node (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (lf 100617059360903) (lf 14564335817) (lf 62129856913489)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524510351) (lf 132505178546321) (lf 8389615707)) (node (lf 7896026205551489900678) (lf 9002857885867424759956) (lf 5973385241) (lf 3326229)) (node (lf 121506840682651) (lf 139100906021045) (lf 12986931216839938277408) (lf 3162443))) (node (node (node (lf 15944059559947) (lf 1179664) (lf 15944059559947) (lf 15944059559947)) (lf 12416524455) (lf 5436448843) (lf 64329148555347)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 120410953392339) (lf 139104127525053)) (node (lf 7969822186296669536392) (lf 1515577) (lf 67626072694811) (lf 3178789)) (node (lf 86441664369572614550765582) (lf 11732412989545260630046) (lf 13208364209916567142438) (lf 3391835)))) (node (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 2214830097) (lf 47834057990151) (lf 136905372803241)) (node (node (lf 96216999387275) (lf 95667980976156) (lf 96216999387275) (lf 96216999387275)) (lf 102266125508746) (lf 61028197523471) (lf 136905641320629)) (node (node (lf 47830433718291) (lf 133055537627226) (lf 47830433718291) (lf 47830433718291)) (lf 102816619602099) (lf 14832804051) (lf 8658034801)) (node (lf 102815008792731) (lf 136901614182553) (lf 6241820701) (lf 3309875))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (lf 1482925) (lf 1646665) (lf 131957301805228)) (node (node (lf 7600842263877932630150) (lf 119857371365406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992653) (lf 62127843434513) (lf 1892535)) (node (node (lf 118208171548823) (lf 138554706460786) (lf 118208171548823) (lf 118208171548823)) (lf 4094107701) (lf 14430134471) (lf 3514795)) (node (lf 8043618172539944263826) (lf 1548349) (lf 778319) (lf 3162431))) (node (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (lf 1035927981531660455) (lf 14564270217) (lf 111225898279995991998988336)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 96768768688270) (lf 1080978823225868432) (lf 8255135803)) (node (lf 48932092911641) (lf 11437260579666835947542) (lf 119311441764505) (lf 3522841)) (node (lf 121506572230797) (lf 16980091061) (lf 12987084339227268874272) (lf 3359055))) (node (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 5436448781) (lf 13651140117478999998514)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 16174686383) (lf 120410953375891) (lf 139104060407996)) (node (lf 17044376608787) (lf 66524279136297) (lf 121510733439179) (lf 3326245)) (node (lf 88521357582479) (lf 12416589985) (lf 1044962122311188646) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x250e321864511fd 0x12c24a2c4570829 0x113c2584947896e 0x191c4684949896a) (w 0x192c46a494b924e 0xb3a4a5c94b0c86 0x215c409494d8122 0x253e42b876a9027)) (q (w 0x22424a8c8410f25 0x157444a49538aba 0x254c49549559272 0x255e420883e92a7) (w 0x256641f8841104d 0x158420a495b8cc2 0x1e3e42b878e92bb 0x20fc4afc8411009))) (q (q (w 0x1b2c4b1c5dd12c3 0x259e30186c692cb 0x1c5a4b4c94f1001 0x20ea4b5c74310aa) (w 0x215c400496d90ae 0x25c642b885492df 0x17744b9c7171002 0x25de409883a92eb)) (q (w 0x21d23dbc8570f6d 0x219a4bcc9270992 0x25f6462897b8992 0x1e8a4b8c9711075) (w 0x121c4a2496d92da 0x10524c0c4b312ff 0x1b2a266c4cd09a2 0x20042ee44d192c2)))) (q (q (q (w 0x26163a087749307 0x18d43e488391035 0x202c3a6481b881a 0x261e12482cc8e9b) (w 0x22b24adc95b12cd 0x1c5a4c4c91d0b32 0x1d04430498b90be 0x1dc23bac7750e2e)) (q (w 0x12ca4c6c7951056 0x8842ee498f882e 0x16f448549918992 0x260425a490b8b76) (w 0x264e195800c9303 0x82a3cec8470f39 0x17ec3134995829a 0x4840fb499788a6))) (q (q (w 0xcb24ccc3f3042e 0xadc37d499b868a 0x1f2c206499d8566 0xe4c12047318e62) (w 0x267e14c800c8f97 0x2686426884f1005 0x81a4d1c13f0411 0x1d0c42549a58176)) (q (w 0x26a64058808934f 0x10224d5c82b0fc5 0x202c3f249ad860e 0x26be1ef82408fcb) (w 0x102420282b9060e 0x26ce39d87a69363 0x176a3b5c9a70ed5 0xfac45c49a792d2))))) (q (q (q (q (w 0x68c0d3800c936b 0x26e642b87f4936f 0x213c3dc49bb9002 0x176a4dfc76d137b) (w 0x1fd63fa87431002 0x324e0c9b91095 0xae41f449c3833a 0x271e2028409138b)) (q (w 0x1dfc20687370f9d 0x216e42d87169393 0xf8c37f82bd080d 0x27361cc87ca9397) (w 0x273e2d5846f0b19 0xb724aec55f12b9 0x1f5c23649d184b2 0x1f5e20687c50e4e))) (q (q (w 0x233e46780bb11f9 0x274e00680b111f9 0x324eac73d0f29 0x2c0df49d78162) (w 0x172c47d41bf8382 0x172445e41c19176 0x320e0c1c10b9a 0x276e0d789d98366)) (q (w 0x1ea24eec8570f45 0x1dcc1b089df8e7e 0x278e42087ee93c3 0x279e29c89e58ede) (w 0x20ec3f5c8570fd5 0x27ae4d9876e93d3 0x1054355848f0df1 0x27be078815893db)))) (q (q (q (w 0x1c5c3ca882b10b9 0x4f40b8479585a2 0x1d043cc49f1871e 0x14e44f187e08f33) (w 0xa5c16f47e1894a 0x27d6179840693e7 0x16ac20a49f787c6 0x236c2a788e493f3)) (q (w 0x27f63f5880093f7 0x1dca4ffc84f1099 0x21243bc47738e7e 0x176a500c2390f5e) (w 0x90239fc73f1012 0x28161e78a0385f2 0x6c4503c0b1040d 0x282e1e889cc9413))) (q (q (w 0x1bba506c2f30481 0x1f142064a0f8daa 0x284e1cc82409423 0x184a50ac3e3080d) (w 0xb8a50bc6470c96 0x1cdc3bf4a1986e6 0x3d42c547378472 0x286e05782068eff)) (q (w 0x6b450ec1350409 0x1cec40285de943f 0xbe45064a21907e 0x1cec40285da9447) (w 0xac41db4a25907e 0x902513c3d10806 0x8ac4f84a29879e 0x1cac3bc823893e3)))))) (q (q (q (q (q (w 0x1de650083888e57 0x32500c3d50771 0x2002515c1b1035a 0x6d41054a2d8f1e) (w 0x2c405788cc945f 0x28ce057820a9463 0x2ec1054a358362 0x28e617f8402946f)) (q (w 0xd8c1d389bd0f49 0x28f6238800c9477 0x81251fc3230019 0x6bc0064a41835e) (w 0x29162de85da9487 0x20043efc8570fbd 0x1fda524c4a5148f 0x1c844634a4b909e))) (q (q (w 0x293e1278240949b 0x28561208a231429 0xb444a8c9510f4d 0x294e181840694a3) (w 0x1bc05e4a5587c6 0x7da05ec4b3095a 0x1b7c48d4a5793ce 0x1f8445d4a5991e2)) (q (w 0x11c42c347e1917a 0x24a4276891894b7 0x297e30185f694bb 0x1f8c29c84a511f5) (w 0x1dc439d873d0fde 0x1f863f081f70ede 0x3ac29681db022d 0x23ec324890c83b7)))) (q (q (q (w 0x29862e088c28fc7 0xb7a531c349022d 0x299e0598a658532 0xfd4168898d03ed) (w 0x19ac22c862694d3 0x190c4974a6b8cda 0x93c17c82e094db 0x23040c188a894df)) (q (w 0x202c42f4a7191de 0x1dd63ba81f690bf 0x29ce39187211271 0x29d61e7831f076d) (w 0x29de22b845d0cdd 0x115c53cc48709bd 0x20a253dc4b3096a 0x191c469473d8e7a))) (q (q (w 0x104c26f4829925e 0x4d44ec4a7d8822 0x29fe10482070276 0xee2540c4350965) (w 0x8fc1d04a8387f6 0x3dc1984a858476 0x20ba543c3b70776 0x123c320482f90ae)) (q (w 0xa14544c66f0cd6 0x2a3611182049517 0x12242394a8f827e 0x2ec548c58b0b1e) (w 0x2a5616288cf1527 0x246254bc4330065 0x151a54cc8dd0492 0x11bc2558a9b92ba))))) (q (q (q (q (w 0x4e627f81390b1e 0x2a76145830d076d 0x298454fc0b713ad 0x16e429285469543) (w 0x163c2c5846f0956 0x2a8e0a281af09fe 0x298455085bb1236 0x89c0cd8204954b)) (q (w 0x29845508145154a 0x2a961a683e89543 0x243a553c83b0d99 0x2a844874aa98b7a) (w 0x2a862df89010b7a 0x240253fc22b14fd 0x5140064aab8b7e 0x11c4557c14b155b))) (q (q (w 0x24ba558c58f0416 0x18ac25b84c90cda 0x21dc2d286eb0bbe 0x201438687071156) (w 0x20fc39c873b109a 0x20fe38386cb107a 0x19bc33584cb0c81 0x2ad620786409567)) (q (w 0x2a2c559862714d6 0x2ae635c8930956f 0xddc41f868b121e 0x83411683ff044e) (w 0x243a41fca610b7a 0x3c40d9800d0296 0x2a8441f8209040e 0x20fe2ae8a610b7a)))) (q (q (q (w 0x81c078814b13b1 0xd341dc49d98412 0x27fc41e4abb868a 0x29fc41f8892957b) (w 0x268a41fcaa114c2 0x20fc48d4abf8456 0x89c102483f8b76 0x340a281af1546)) (q (w 0x24d2551c0b1016e 0x150c558483f907e 0x16142a34ab18416 0x10cc25a8ac194f6) (w 0x6bc0d981fb001a 0x8b41ff8ab71562 0x2a8c53f89d9150a 0x245449086c10d7a))) (q (q (w 0x16fc530883f120e 0x243a41fc5bd0b76 0x16f441f8a7f8d66 0x2a8e4a8835c907f) (w 0xef455bc2b30539 0x2dc5158ac38772 0x1b455b4ac58162 0x1c9255bc3b9077a)) (q (w 0x143bb8ac7908e 0x1a343654ac98472 0x2b362ae86ca9597 0x20c2567c68b118d) (w 0x13fc54a4831909e 0x233405a800d035e 0x234a466ca31119e 0xc9c56248cf8176))))))) (q (q (q (q (q (q (w 0x233646688ba9463 0xf3c54ac529022d 0x2b16202817102f2 0x222a568c45f0099) (w 0x2b3c4644ad38456 0x1c9c3928004959f 0x1c9e227843a8e4b 0x55425a84b10d7e)) (q (w 0x2b56003800b08e2 0x2b5e0d08227040d 0xa741e882b10805 0xbfc3374ad98542) (w 0x2b5656a820a95b7 0x82a56ec02f0965 0x2b523bfc1af0efe 0x1a2c33f4ad58366))) (q (q (w 0xd844b686cc95bf 0x1c9e39384b095c3 0xac414f4ae3896a 0x2b9e17182e115cb) (w 0xa7c57282b30805 0xbfc53d4ae5907e 0x151c57282df0196 0x10cc25a84b30b0a)) (q (w 0x6cc0da81af001a 0x2a844ec8ab103f6 0x116c02840cb9552 0x100a12fc25f152e) (w 0x8ec11e830707d2 0x52c269825e94f7 0x3421984b314f6 0x20fc0d981b5035e)))) (q (q (q (w 0x32c55486bd0d82 0x2ac2065caa115ae 0x2b0212fcaa91542 0x10cc4ec84b5045a) (w 0x6bc065800d0296 0x2aa4550825f0366 0x32e5548aa1157e 0x236212fc5bf1209)) (q (w 0x16fc483483f8b7e 0x2a5e0da858a93b3 0x23f2065c0cb1555 0x246a550c5bb0b7e) (w 0x29840658aa98b76 0x2b0626784148197 0x1c5438683170755 0x2ba612482d295cb))) (q (q (w 0x1b2a3a0c7410f79 0xe0456647bd8702 0x28862ae8a21159b 0x2372575c1190415) (w 0x247a576c90b0d82 0x822485c90b0d72 0x16943754aef816e 0x19b422c84d895e3)) (q (w 0x25843664af38cd6 0x1b3257bc5df15eb 0xefc37e4af98c06 0x1ee456683a70d12) (w 0x1e943a187391076 0x1c5438687070f46 0x180c264866095f7 0x2bfe23086d295fb))))) (q (q (q (q (w 0x2c0635a86b311b5 0x179e35d86bf0bcd 0x161c4fcc5a913f1 0x10b44ed858e9607) (w 0x1c445744b058a7e 0x3d41024ae98e2a 0x8fc355899c960f 0x2c2e1ea83ba9613)) (q (w 0xcc2586c34b0df9 0x2c3e55b83bb07ae 0x2c462c886890df9 0x32589c1b70b15) (w 0x27e452d4b158866 0x11c425a853f084e 0x161c21389f8962f 0xd5437c4b19896a))) (q (q (w 0xae416f4b1b8dfe 0x9d416f4b1d8566 0x2c6629f8b18963f 0x2b9c590c07105c5) (w 0x32c58c8aa89647 0x16ac58284149633 0x2c6455085870b52 0x14fe29f8a610196)) (q (w 0x1bfc37c83550d55 0x104c58cc48b160b 0x32c55084730b06 0x2c9603986b90d66) (w 0x11d420984891631 0x2c6635c86b30196 0x2c640d78b151649 0x1514105853f00e6)))) (q (q (q (w 0xc5c1d3453f94c2 0x92416f88d2962b 0x18fc1ae829f0cca 0x1be41c08afb0582) (w 0x25fc29388930dfa 0x2abc18b854712ba 0x1c54499892511e2 0x6d40be86bd0d66)) (q (w 0x12cc23780cb14c2 0x2c642c18585164a 0x2ae4470853f00e6 0x16ec57645278d82) (w 0x2aa4558890092ff 0x149e53085270b7e 0x14fc29384b51555 0x1412293c5bd121e))) (q (q (w 0xe34201453f8a42 0x2ac626784b29557 0xd72332c6650c7d 0x32a576c73b0f4e) (w 0x2a7c41f4afb9616 0x1ae43608b0e907f 0x2c3c2df88e8961f 0x32c006806b0162)) (q (w 0x274a58cc52714c2 0x2a8424a80b70b76 0x16fc05b88e893a7 0x2a862938a611632) (w 0x274c55081b5161d 0x2a862938a610196 0x6bc0d685bb11d9 0xb94337892e961f)))))) (q (q (q (q (q (w 0x1e4c2ef82d10992 0x1e9c3a1873b1002 0x151c1ae845d0f46 0x27e41c0855d062e) (w 0x23c425384ab0b22 0x163c2c58893041a 0x13fc09c820515f6 0x2abc0068877035e)) (q (w 0x240405880b70156 0x16ec2df82491236 0x238449989251262 0x1c5438887070516) (w 0x149c0438a610196 0x1ae435e86b30d82 0xe0457644ab921e 0x92418b88930f26))) (q (q (w 0x2494498813915d2 0x21c38a88e11266 0x1af435986c10a4e 0x162c24484730d72) (w 0x243c27f858f0016 0x16ec48c45df8956 0x177e2ef8aa88e0f 0x1ee457285bb1215)) (q (w 0x25fc57487910e72 0x177c0be81af0e0e 0x1af4293808714c2 0x23c22efc4ab121e) (w 0x29842ef8b0f15f6 0x1c1e29586fe8bbf 0xacc4ce82b71612 0x32c00585df053a)))) (q (q (q (w 0xb1448786b90d66 0x2adc11f83308197 0x1b4150829d036a 0x2402150c6b90d82) (w 0x177e2df800d016e 0x2b4a39cc5bf11fd 0x1cee4ec83810b7e 0x177e53085df0a4d)) (q (w 0x1ce457482491545 0xc5c2a182050e76 0x2c4037825f0b1e 0x21c530871500d6) (w 0x1ae435e86b30a4e 0x274c1508aa10bbe 0xb1425580cb107e 0x243c360852714c2))) (q (q (w 0x97e42387e68197 0x180c57b42a18f8a 0x233c46644ab8992 0x243c06585bb0b7e) (w 0x16f42938a6103da 0x149e34589088197 0x322efca431241 0xf5437e4739816a)) (q (w 0x1d0e172865e8e77 0x1e4622a84530511 0x1e4e05b802d0415 0x12d23d3c4fd0b1d) (w 0x149420a47b98862 0x20fe05d84b08fcf 0x19a433682810c4d 0xb364a882cc919b))))) (q (q (q (q (w 0x1b2a467c4510829 0x2ec25a490b8aa6 0x10241a6840692a3 0x1456387c492ff) (w 0xe401a87c5881a 0x58c0b2810301fe 0xd1c20249d38436 0x2b224cdc99b065a)) (q (w 0x1ab218ac30f062a 0xe82356c6f506aa 0x2766203840504fa 0xeea521c09d040d) (w 0x272411c4a6187a2 0x102415c84049393 0xb3616683629543 0x10523c8c7910875))) (q (q (w 0x104c2db4047808e 0x13242ee45b58b6a 0x2a8e405882c8b6f 0x2aa6465809110d5) (w 0x1c340f989e50a6d 0x2ade4b485d88e1b 0x12242c54ac783e6 0x48c0f94ad38b1e)) (q (w 0xe2c5114ae58b96 0x2bb6427876c95d3 0x25c638b89710d95 0x25cc2ec4af78d16) (w 0x2bee525885892e7 0x2c26233846b0f89 0x11ca587c2c10df1 0x2c662c5858700e6)))) (q (q (q (w 0x2c961af89eb03ed 0x1a161a586850d55 0xee2593c4910c81 0xc1c3354b29836a) (w 0x128c52385d49657 0x19ba596c6450976 0x27f42ee4b2f8c2e 0xfbc0f94b318a72)) (q (w 0x8c42024b33832e 0x1fde57687f6966b 0x2bb627784e30f89 0x19bc33482bd164d) (w 0xd2c1aa83b6966f 0x2cee4b485dc9673 0x2cf61f7818303e5 0x258e2ae89630d99))) (q (q (w 0x15444f34b3f8c06 0x22025a0cae50246 0xb8a108c8630422 0xa405e4b1f963e) (w 0x1ac25840bd8966 0x26ec2ec4b4380e6 0x1f043ed4b458af6 0x1f6e002846d0e6a)) (q (w 0x20225a3c2290411 0x68410348099546 0x177452384a09547 0x277e4ef87f09693) (w 0x27ac1af4b4b86be 0x1fbc4af85d8969b 0x14dc4f281f68fdf 0x2cee59d81f292bf)))))))) (q (q (q (q (q (q (q (w 0xfcc09889e703e5 0x2d3e182840893cf 0x10125a8c27504c1 0x217c3f84b5387ca) (w 0x1c5a42fc5390e2e 0x16944b94b5590b2 0x2d662cb897296af 0x21625adc3d31669)) (q (w 0x213638b884d109e 0x2cd23e7c7cf0819 0xfcc465485987ca 0x2d6636b8b5896bb) (w 0x1e8a5afc16b0199 0x25bc2ea47a392de 0x202c3f8485590aa 0x4c41f9885e8fe3))) (q (q (w 0x25be3a0886090bf 0x10225b0c7170756 0x1f0c3d54b63939a 0x1c5c1af88610f57) (w 0x12c401584ac96cb 0x19bc142840896cf 0x840b94b69860e 0x3425b5c13b0412)) (q (w 0x1fbc29c403d807a 0x2dbe3d5836296db 0x2dc62568b670875 0x20d25b9c13103e5) (w 0x103434d87cd0ffe 0x2d8e1848b6296eb 0x2dde40289e30a6d 0x15f23e4c7c90819)))) (q (q (q (w 0x27f42ea4b79832e 0x1f342064b7b8a72 0x206e155881a8f9b 0x1c5a5bec9610d8d) (w 0xa84206485590aa 0x29242ee42a189ea 0x1fee40587fa9493 0x1c5a5bfc1b90b1d)) (q (w 0x4c41af496f92de 0x25be4b783a69703 0x100a45acb5d1169 0x2bec2bd4b5d877e) (w 0xf4c1dc4afb8e2e 0x8125c2c19f1707 0x24c0fa4b8781e6 0x298e0768a629713))) (q (q (w 0x259a356c52b0d59 0x17044cc49678e3e 0x2b363908acc9333 0x2642599c5c71665) (w 0x2c456a49918e46 0x16de39185b695ab 0x2cb25b9c3f316e5 0xfac51d4b2d8e46)) (q (w 0x28863908a209477 0x2cc2592c3f31649 0x16fc5a44b318b7a 0x2d662dd8b589693) (w 0x2dea5a0c5c11681 0x170459d4b7b8b7a 0x2d162dd8b449677 0x1f8259fc721167d))))) (q (q (q (q (w 0x1c8c25541c18382 0x1cce39980048957 0x1239ac7350009 0x1cb400247298e52) (w 0x1639780048e5b 0x8e2030c74500c1 0x1dec11c472f8eee 0x8e63be82388e8b)) (q (w 0x10321fbc7bf07ed 0x1f74242440d8f8e 0x193e410864e890b 0x1c5a3bbc8610e2d) (w 0x213c3b1471790ba 0x1d6e420875a8ec7 0x12123a5c82b0e95 0x215c03044859056))) (q (q (w 0x1d76405875c80c3 0x1d3a3b3c80b0ecd 0x1f0c3af474f8f86 0x1da63e187688ebf) (w 0x1f423bdc847101d 0x211c3c0477d908e 0xfde42383f68f03 0x1ca2327c8470c9d)) (q (w 0x212420647299092 0x1cb641c872c881b 0x1f223a2c8390e89 0x208c00247bf9072) (w 0x1d563ff8754800b 0x1cca3e1c7ff0fb1 0x1ffc3e647338ffe 0x1d5e3e087568f8f)))) (q (q (q (w 0x1e323c3c7c10f0d 0x1f043d0478d8f82 0x1ed63e087b48f43 0x265a39ac7c10e69) (w 0x148434247c184f6 0x199624786648d0b 0x2cb23e4c5cb16e5 0x1c745ac47cd8b7e)) (q (w 0x1f6610b8b408fa3 0x28c23eec5cb10bd 0x189c33747e18176 0x1ffe32082bd0476) (w 0x1244336480b919a 0x2086038829c901f 0x2b0a411c1bd0771 0x1e7a415c00b01f2))) (q (q (w 0x27a429b48398e66 0x11bc5b848418d96 0x21260c287c8908f 0x11d2427c6371199) (w 0x215e25984ad00de 0x19a433782bd0c81 0x1bf4160863e90bb 0x4bc095873490bf)) (q (w 0x18c0f1486183ee 0x101a4cbc19d040e 0x1dac37849e987c2 0x28c639e865e8ed7) (w 0x902596c06d0539 0x240e14b418606 0x2dc61ea86fe96b3 0x14da5aec37716b9)))))) (q (q (q (q (q (w 0x13842c54b7389c2 0x7ca5c5c53702fa 0x12925c6c98b0ee6 0x2e3e324808f0842) (w 0x15ea5c8c4f31611 0x212c37749c19382 0x210609388409727 0x9025cac3770809)) (q (w 0x2e661ca8b978736 0x323a1c62b0e85 0x2e760a48b9b8286 0x14da5cfc5210df9) (w 0xa40064ba1824e 0x21061c088409747 0x154c091821512bd 0x18cc3e3881c974b))) (q (q (w 0x8225d4c2ad174f 0x21c4c74bab8146 0xbc006498f8a72 0x2ebe1ee8240975b) (w 0x2ec6317862d1391 0x102420282b90615 0xc0c1e884069767 0x217e42f86f8976b)) (q (w 0x101a5dbc38f1669 0x18043344bb985ca 0x191425d88549777 0x16bc2d88414977b) (w 0x2efe18484068b63 0x19aa5e0c5e10cf9 0x19ba5e1c66d08b2 0x5c39a4bc58612)))) (q (q (q (w 0x128625284a100ba 0x148637c85211609 0x9025e3c0f50019 0x2f2e1ef8bc9860a) (w 0x169e3df87fd0b4d 0x196c33084811035 0x26842ec44818c06 0x17623fec6ef0f7f)) (q (w 0xd1c198481b96ee 0x2f361de83bb16ef 0xeea4d3c9a703e5 0x3e428241a7834e) (w 0x107429a4bcf8b1a 0x20ae07d882a97a3 0xac44104bd38a0a 0x2f5e239858c97ab))) (q (q (w 0x2c64282800b01f2 0x2f6e36e896a97b3 0x5e40bd80e9022d 0x2f7e184840897bb) (w 0x100a39fc73f1315 0x26843784be18722 0x16941e485db1343 0x15942b1841497c7)) (q (w 0x2f961ce84088ac7 0x2516292848d1289 0x162a5e7cbcf0b0d 0x21c0684be7834a) (w 0x2fae352824097d3 0x2fb644281271195 0x19ba5c8c4e71721 0x13b45e84bef896e))))) (q (q (q (q (w 0x2fc61f1824097a3 0x161a5f9c12103e5 0x10525fac4910916 0x18e437d4bf7891a) (w 0x2fee1e8840297f3 0x2ff62f1877b0e5d 0x2ffe0558225040d 0x1f6c3ea840b0849)) (q (w 0x7402f80e10e6a 0x14dc29a85790af6 0x3862a88ba0803b 0x102e264821f0bb5) (w 0x21823eac0f30771 0x1b4a3edc1f50302 0x202432f48618d12 0x1b1c32986ea9743))) (q (q (w 0x13b400e46538d16 0x27fc4ab8652803b 0x2004401880512d6 0x1b6c00e46538baa) (w 0x30063458a0e803b 0x1f4a4b0c9610bb1 0xc045e54c03881a 0x26ba5e5c409080a)) (q (w 0x10442d94c0587c6 0x1bac55e86c6980f 0x1a2c32986550cae 0x195633c835e8ca7) (w 0x7ca32bc13103ed 0x1f9a2bbc5370aee 0x3dc2c54abd8912 0x101c18089cc9813)))) (q (q (q (w 0x2dca605c3d5080a 0x1fec2be4b738232 0x122c3344c0d9316 0x2b062658ac0981f) (w 0x159a608c3070481 0x81a609c40f0826 0x305e25a8c1580e6 0x1ffa509c3e11425)) (q (w 0x233425887ff8916 0x303e607885c9833 0x101a3ffc7ff1199 0x26e400e4c1b844e) (w 0x762ec88010fd6 0x17723e5c3010f95 0x177260ec65b1012 0x31c0264c1f8a9e))) (q (q (w 0x2f9e2808be69843 0x1772611c48708e9 0x1fc44194b7d96fa 0x309e01a8160984b) (w 0x2c1620986371609 0x18fa614c27504b9 0x20243304c2b8826 0x30b626485b71013)) (q (w 0x14da617c3e10481 0x13b429a4c3189da 0x30d64c983b89867 0x257e09184ed12bd) (w 0x2c9261bc1430409 0x1a8c37e4c398242 0x30f635186fa9877 0xea261fc3031821))))))) (q (q (q (q (q (q (w 0x12443344c418e82 0x18e45cc4c43882a 0x311e07d8504988b 0x1762624c2bd0df5) (w 0x16da4d0c5a51342 0x1ff25d0c4c91742 0x87c3fe4c4b8b4a 0x180c4ad4c4d8b4a)) (q (w 0x13ac1ad831a92b7 0x1e742f0867b0cfa 0x2ec439b872f1022 0xd6e05582088637) (w 0x13ae34a86931761 0xc6a2f0c02d0019 0xf2c1e4860f0c1a 0x1b2c3638967079a))) (q (q (w 0x1c243458a0f0dd6 0x27fc400882f0e1e 0xc6e40289571006 0x2f0233dc2b10539) (w 0x28445d8877b0672 0x1bb42ce85a10c1a 0x1bbc36586c712ce 0x20bc38787090d16)) (q (w 0x255c40189ff1002 0xe143664339900a 0x2eca376c7090c1e 0x5e4104827f018e) (w 0x20be0c7857a8ef7 0x283e115838f1169 0x27ec2ae813f110d 0xbf41704bc191ca)))) (q (q (q (w 0x31461e486f0989f 0x314e306860f1761 0x31560c881930e69 0x30a25bcc6df16f1) (w 0x2d12614c02905b2 0x2941704c578b32 0x316e17b82de98b3 0xb8262ec0b30969)) (q (w 0x98c1714c5f8bfa 0x3e42c34c61963e 0xa7c16e4c638b1a 0x295e0918a5698cb) (w 0x12ca633c9570d8d 0x1a1c3614c698176 0x1fac5534c6b8bca 0x31a461184b498db))) (q (q (w 0x17644dd857898df 0x31ce52384a298e3 0x15ae2b584110ad9 0x3cc013806d0019) (w 0x81410383b90776 0x31d61cc84088adb 0xf845d74c77860a 0x31ee1c9840498f3)) (q (w 0xc044f44c7d87ba 0x12cc24488ce93d3 0xf7420248cf8962 0x154458088e498ff) (w 0x2b41704b018aba 0x1b344bb85f69903 0x79c07581ea92ef 0xbc2a281549907))))) (q (q (q (q (w 0x321613d82628a8b 0xb72643c22d0811 0xf445144c8984a6 0xeec07b83b69453) (w 0x79415f80829917 0x171c0fa42bf83c6 0x10a420a4c8d830a 0x1b6434d4429939e)) (q (w 0xcf43cf8835063a 0x323e10f889c8f3f 0xcc2648c9f90b15 0xbdc5354c938696) (w 0x6bc1054c958476 0x3cc0064c97828a 0x163428f8bf681e7 0x8ec14f4bf78b1e))) (q (q (w 0x32665738c6104c6 0x12ca64dcc6100e2 0xadc1204c239846 0x29060a28a40993b) (w 0x318264fc2991799 0x12cc258843100ea 0x305e0588c169943 0x812528ca5106c5)) (q (w 0x113c5fb4ca3828a 0x81a5fbc4b50962 0x12442d94ca58366 0x21da653c6fd0df6) (w 0x123426f4ca9845a 0x32b6418867e9957 0x2fea657c31706b9 0x14142c74cb18606)))) (q (q (q (w 0x6bc07a820a9967 0x6842d6858c996b 0x141428f858c996f 0x2c0aa4b7f96fe) (w 0x147c2824cb9800e 0x2ac62158ab09977 0x10442d48b9f1921 0x32f6300866e973f)) (q (w 0x32fe09a813b0019 0x10ea540c0b71501 0x1e45644cc188a2 0x3fc0e84cc380ee) (w 0x18743344cc58312 0x25404c88668c3b 0x22ec048886e998f 0x10742524cc7998e))) (q (q (w 0x332e25d886e9993 0x3072666c4bf0cc1 0x22da60ec7230976 0x1dd2667c3f507e2) (w 0x31cc2ee4cd18132 0x14da639c7230976 0x60c4514cd38262 0x307266ac8e91176)) (q (w 0x60c4564c1d8c8a 0x176266bc8f3118a 0x4c45924cd98b4a 0x16643fa857c99b7) (w 0x1fd638a870f0e12 0x3376315859116e1 0x100c16e82b3053d 0x33860da83bc99bf)))))) (q (q (q (q (q (w 0x338e09d80b50411 0x28724dac9b5116d 0xe3c4704ce5835e 0x33a62a78b4499cf) (w 0xb7c16e806b1745 0x2d12675c2951747 0x322c6754ced89da 0x33ae14a83bb052a)) (q (w 0xe641c9824107a2 0x8ac6678a0e99df 0xf441204a0f871e 0x283c514840699e3) (w 0x235a507c39919de 0x1ce2677c3f307de 0xfac4784cf3815e 0x2832507ca0f19ce))) (q (q (w 0x283650783990726 0x238245acccf1169 0x2834507c8d307e2 0xa541204a0d871e) (w 0x26d667789b4999f 0x339e1dd8c8b1745 0x33be2c0851f0a0d 0x33d616e83650769)) (q (w 0xb7417082970e71 0x2584365429785ee 0xa405d826085ef 0x33de07d858e92c3) (w 0xb7267cc34d076d 0x2eaa67dc27d04ee 0x204c2fa42298452 0x1c242768ce899fb)))) (q (q (q (w 0xf645434ce98e1e 0x340628f850299ff 0x3252383c7070d55 0xd1467c4d038c72) (w 0x1c1e38386a899f3 0x341625e84c91205 0x341e2cb85991165 0x1c242db8ccb0bb9)) (q (w 0x8744424ccb8e2a 0x8744504885913e 0x1c2462b489f9112 0x15744404c578e1e) (w 0x15744474d099162 0xfb44694d0b9242 0x1c2425e8a489a1b 0x2cfa524c7150e26))) (q (q (w 0x34461108d0f8992 0x23dc477886d11e6 0xfac4704d139112 0x345e36088f11a2b) (w 0x81a68cc12513a5 0x66c6514d1b9646 0x347e038829e9a3b 0x824103814b1455)) (q (w 0x6b46514d219a2e 0x328c6798d209947 0x348e6548d219a2e 0x34960a580b50415) (w 0x3427f8a93192d 0x2a4e14c81b51a4a 0x325e3ef8b090945 0x2004346841b0842))))) (q (q (q (q (w 0x15742ee8a211492 0x24c448d84bd0b32 0x22ac49289331126 0x1acc35e890111c2) (w 0x283438a87130e12 0x83468b8a931a46 0x264c19380bb010e 0x51410580d91506)) (q (w 0x345c14c8d25001a 0x224c687892e8843 0x2882541c9251266 0x204c2fc4d0f8d16) (w 0x176c62b86771002 0x12f42cc855d1442 0x246c49289311266 0x1c2448088ab1126))) (q (q (w 0x349e50687150e26 0x106c3fa8b911689 0x24cc25e85990aba 0x224c48d89251262) (w 0x1c3c38489011156 0x1acc35c800f141a 0x349c4704b918d7a 0x90c0188c6f1722)) (q (w 0x1ae435986bd05c2 0x2a4c14c8d230d82 0x6b41ff800d1a2e 0xa64210817d03fa) (w 0x1086113820d1a2e 0x1ce614c8ca30e71 0x1ce4557caaf0411 0x108668b82990842)))) (q (q (q (w 0xfec16f81fd0775 0x345c2108d2107fe 0x274051800c8843 0x2e460da83ba8e73) (w 0x345e2108391141d 0xee2690c3f111a5 0x2fc1054d238662 0x1b045424d2781e6)) (q (w 0x348a68bcd17141a 0xe2c1204d239576 0x283a695c38d1a53 0x108668b8d2b0842) (w 0x341c45385a51245 0x149e29389049a0f 0x21ea68bc68b1261 0xbda696c87f0d16))) (q (q (w 0xeea697c7150e12 0x34c60d8820700da 0x235647183f111a9 0x34ce13e82b10481) (w 0x30c269ac69d0df5 0x1c2440d47ef8fde 0xc145144d378e2a 0x129422186609a73)) (q (w 0x1d243a687df105a 0x1c4c3848039018a 0x21aa3a4c4bf0e2a 0x5c23a6c86907e2) (w 0x4ec01f8179152a 0x21a66718892807f 0x2bb254ac3cf0809 0x283a576c46b08ce))))))))) (q (q (q (q (q (q (q (q (w 0xa545cc486990d2 0x1bec248863e9a77 0x34fe1a88d3d8dfa 0x23846a0c3f31185) (w 0x2382434c8691a87 0x9fc0b84d4587e6 0x35260d882069a8f 0x326a5ca2b040d)) (q (w 0x4d41014d499a92 0x283a6a6cd49035a 0x353450f8d4f99e6 0x21a64348d431126) (w 0x9026a6c1ad040d 0x29226a8cabb04ee 0x33cc1034d53883a 0x81a6aaca0f033e))) (q (q (w 0x2d41714d4f9a9e 0x356635b89309aaf 0x1c542cc8ce91506 0x1adc6354a839266) (w 0xddc5cc8a8298d7 0x86c487815b080a 0xbf417f887710d2 0x355c14a83b105c2)) (q (w 0x2d4104814b005a 0x283c455800d1236 0x6d40d8817d1aaa 0x49c5984a839a9e) (w 0x35366a68a829a9f 0x2c1e0058b071521 0x2c2c6aac2d7080d 0x35541dd4d5787aa)))) (q (q (q (w 0x107c64b4d55835a 0x292427188010832 0x154425e8d370bb2 0x23844878901024e) (w 0x1c5438987090442 0x21a448d887701b2 0x2c1c05480871946 0x353454181ad0176)) (q (w 0x2ec5838d07141e 0x35541e981ad1aae 0x350c5078a831a9a 0x238c1f988c4883f) (w 0x2a0e35b85e490d3 0x101264bc39b0811 0x34026a6c3cf1a7e 0x160634386b90b02))) (q (q (w 0x34062ae82211741 0x31626aac25b05c1 0x27c0064c5984a2 0xb41704d57814a) (w 0x27e42d94d5b804e 0x16c629585b1091a 0x13726aec6470cc1 0x136226dc4db081e)) (q (w 0x12ec2ed44dd8826 0xb84036829e9abf 0x9dc11d8cfb1ac3 0x180c32e4cfb84fa) (w 0x8d402281728cbb 0x358e1ea8402808b 0x16c637d85b10dfd 0x20ba6b2c6170cd5))))) (q (q (q (q (w 0x208455d482f8dbe 0x35a61cd8d629acf 0x10526b5c4d3046d 0x6ac2c54d6d89ae) (w 0x35c62cb88be9adf 0x2722420c5531081 0x25026b9c039006e 0x30326bac71d0e42)) (q (w 0x5d2606c3ed031e 0x154c4444d77941a 0x1b044464d7991ee 0x157448a4d7b910e) (w 0x35ee6bd8b010d82 0x35f64728553110d 0x35fe1f585511af5 0x35ec6bf854f1131))) (q (q (w 0x2c044434d7b87d6 0x2c061f58d7b0d6a 0x22626bdc4590c51 0x22326bfc54f0aa2) (w 0xe342044d818aba 0x360448a4d8385f2 0x154447d4d859afe 0xfbc4614d879116)) (q (w 0x362e2a888929b13 0xf8c2014d8d921e 0xb041204d8f85e6 0x1b416e4d918cda) (w 0xd4c13f82409b27 0x5e420284090572 0x232c115813d1aee 0x132465ca0d0a92)))) (q (q (q (w 0x35dc0bd8bc115fe 0x1524120835306aa 0x104408b4aff941a 0xd4c02680eb03b2) (w 0x4f46bb8179040a 0xbcc17e8ce315fe 0x8ac202840905f2 0xfac1f685491196)) (q (w 0xfbc4618b01141a 0x232e0598ca083b3 0x20a57fcd9305c1 0x7ac37f80650926) (w 0x9ec1704b0183ca 0x11d44a44bc18502 0x49c5b64ca1881e 0x2db606588931b16))) (q (q (w 0x12dc2be89bb1489 0x2ec4a884b308ca 0x187c54449bb8b86 0x2fce1078bf2948b) (w 0x2af64a28abd0959 0x103c59b85ad10ad 0x1ad44704b3788ba 0x16dc40689851332)) (q (w 0x89c43b892f1186 0x15244498233166e 0x2af44a280cb041a 0x15ac2928981010e) (w 0x362e1fa88d29aef 0x8dc09180ad03ee 0x32c10688931186 0x17cc1684d93810e)))))) (q (q (q (q (q (w 0x19841f88b6d124a 0x238435884c905d6 0x1ad443b88d31052 0x1cf46c9822d0176) (w 0x20344038799130a 0x83449787230bb2 0x29425b6c0870196 0x192c1f88127062e)) (q (w 0x238449888f10492 0x1ad43578b0b124a 0xbfc14e88d30d62 0x2db433782e50606) (w 0x224c2c88d770b72 0x21c238845d0a92 0x215c2c185251302 0x25142568abd081e))) (q (q (w 0x21da4c0c56b121e 0x20045e285d7097a 0x24944988bd10fd6 0x11742a486b10d5e) (w 0x90414a8cf494a3 0x2af6201838d0716 0x82a532c0af14c9 0x6c41054b6d835a)) (q (w 0x2cc25b6cb6d001a 0x94c1204bc5883a 0xeec14c80f299eb 0x162c68340f38772) (w 0xf4c2024d778b22 0x25ac41d4d93873a 0x10526cac9670c86 0x104c2b44d978d4e)))) (q (q (q (w 0x366665c8475081e 0x33ba332c2bd0cc9 0x8c463e4cef81f2 0x366e11a8c7698fb) (w 0x364a6c0c54f1b01 0x171c5bc4d938462 0x19d633a879e96f3 0x300230ec4cf0c39)) (q (w 0x172c669479f8e32 0x334e2e18c309803 0x2e22114c13b0451 0x17145e84b898b9a) (w 0x195e2e586568b8b 0x357a5e8c5bf1839 0x19146664c1d8e46 0x1c36387870c999b))) (q (q (w 0x31ca465c0071195 0x14944674c738c8a 0x353611f8d4c919f 0x2c1a01fc23d007d) (w 0x8ec5224b07835e 0x357e38f8d94948b 0x211a57bc71915ed 0x1c8c5de4847881e)) (q (w 0x2e962e58ba4977b 0x2e825f1c6d917c5 0x1c746264ba18e46 0x171e2e3895e989b) (w 0x2df24afc5cb14ad 0x1c846804a578e42 0x303636f8c0c96fb 0x1202329c7110ca5))))) (q (q (q (q (w 0x16ec00e44818c86 0x54c0048156803b 0x3862de80e082a7 0x195a0abc5c31865) (w 0x16fc60e465787e6 0x30762df8c728e23 0x327a467c945119d 0x2401f4c338016)) (q (w 0x2bde36a8af6807f 0x2f8a2dfc5bf1779 0x2ec6374bbd8e3a 0x194e382865297c7) (w 0x18fa240c71f0901 0x8d40a94705856e 0x2542524c6f845a 0x31ce2de841d097a))) (q (q (w 0x26e39687470135 0x11d23a3ca8517f5 0x82264fc0730b06 0x13b462b4d01805a) (w 0x36762188c609b2b 0x2924598808715d5 0x16442c54aeb8e12 0x168c15689c89b3f)) (q (w 0x3fc0e781cd0b3e 0x27b41f44187830e 0x19b411e8413091a 0x29ac64a8af31786) (w 0x1c240c78cec839b 0x2d624f6c1d90e1e 0x2a142014b59800e 0x368658b8ad499db)))) (q (q (q (w 0x17ee01885fb1909 0x368e11684c910d5 0x1c5438787091341 0x93c0578c649343) (w 0xf7c2014c6594de 0x369e1208da58716 0x21fa632c63918ca 0x228a6d4c909097a)) (q (w 0x26826d5c865097a 0xadc14f4dad8792 0x36b60ec8dac9b5f 0x36be16e8aff1b5d) (w 0x9046d8c38b0805 0x189c1608ab49b67 0x36d61b686b50806 0x17142fc88110bc5))) (q (q (w 0x1f7c3f588130942 0x1c242ea8b7b1002 0x82a250c7150e26 0xdcc17045e393b6) (w 0x29aa2fcc20b1a2a 0xb7c15b8b1d17c2 0x2046170825914de 0x347a2fcc5f91a19)) (q (w 0x345416f88110746 0xf8469545f98bf2 0x3432408c409080e 0x36d454445f98bf2) (w 0xdd435f86b514d6 0x100c0ff83df068e 0x345411f838b12fe 0x1ad43134d1f8bf2))))))) (q (q (q (q (q (q (w 0xb743358bc304b2 0x90468a82b30582 0x1afc64a4bc39a3e 0x242420e892c9b6b) (w 0x36d41b68dae9b6f 0x9045e184030722 0x2f0e68a83a31a3e 0x1afc35d86b50399)) (q (w 0x100c11383e918ca 0x8f411d838d0812 0xe8c05d80a91786 0x362468685f91a2a) (w 0xacc4e88c94839b 0x358416e45f98582 0x2ad655a86269787 0x1c5438787091895))) (q (q (w 0x31960cd8c369897 0x10ea64ac41d15d5 0x36d65f18d1f9942 0x34526dcc07515c5) (w 0x16644f64dbb8d6a 0x332c682887893db 0x332e38a87090bba 0x230a6dec0711745)) (q (w 0x1afc68a4dbf816a 0x24446a989269b83 0x337a6e1c8791206 0x21f26e2caff0746) (w 0x2be448389151aa6 0x834665880512ae 0x36ec0e681d90e12 0xacc6954af9810e)))) (q (q (q (w 0x27e44964d53880e 0x24643458dc78b1a 0x30744f6896508ca 0x23fc48688a90992) (w 0x2be449588751252 0x36ec0ec87150e12 0x7f4113820d010e 0x136c2b584631b86)) (q (w 0x12421e8d53041a 0x362405480b50176 0xddc506838d0c46 0x21c35d86c11b8a) (w 0x34540ec82e105ba 0x2be66e08dbb039a 0x7ec0a68c951221 0x12f41068d1503b2))) (q (q (w 0x180c6368538983b 0x31b638a8709083a 0x12ec5e2c7091789 0x1cac3d783869aa7) (w 0xce41a18bfc9b83 0xce6402895712ce 0x2ff649686031281 0x24926e1c19d040d)) (q (w 0x371668a8af904b2 0x1c4c4818cc91221 0xdb42044cc98e2a 0x25da6e4caf91a2a) (w 0x21ca4bbc7130e12 0x17640d78dcb8b32 0x20540a189a9146e 0x105c03a85f7001a))))) (q (q (q (q (w 0x2ec634883f05be 0x21f443788650c06 0x1c244bc84bb0992 0x7340ec87150e26) (w 0x96412b82431b76 0x89c1068d1515f2 0x17de25b8dc9045a 0x28dc36081af1a3d)) (q (w 0x1d440ac00d0286 0x2ec634883f05be 0x12dc2fb88791a0a 0x2be412c8257039a) (w 0x17de6e4822d1a2a 0x1fd44dd84650e4d 0x6bc488891d0b32 0x2ec51b817d0d82))) (q (q (w 0x1c9e0a1870f0e12 0x1b04488841d0941 0x249c12181d90b32 0x3322250cd1504b2) (w 0x6bc10586c1010e 0x1c9c48184a1123a 0x249c12b80d90286 0x22b468a8af904b2)) (q (w 0x177440087df044e 0x83438481d9039a 0x1c9e2fb87151b92 0x26ee4ed8c1d0415) (w 0x128427786c11221 0x26ec48e818f18ae 0x83412b81d91206 0x21e468a8259124e)))) (q (q (q (w 0x25244ca843a8943 0x13be03a8071096a 0x3405784a105be 0x95c0e688ad0e4e) (w 0x89c68a8af904b2 0x12862fb8dc9045a 0x2ec16f84ef1029 0x345457c825704b2)) (q (w 0x50c10581af17c6 0x2ec16f84ef001a 0x345457c825904ae 0x1c9e3898a5e89df) (w 0x29740d78aeb11fd 0x1fac29a872710ea 0x1c242ee88011026 0x1a2c62648158e2a))) (q (q (w 0x1c5438789958792 0x11946e389bb83b2 0x6bc10580870946 0x21d449489ed1232) (w 0x34540a1871311fe 0x7642ee88010fbe 0x240252fc7150e12 0x205452f8c1d883a)) (q (w 0x177c575481583b2 0x21f449e841d0b8a 0x2c40a892b120e 0x188c26d843d08c6) (w 0x93c1168049039a 0x177440087eb0ad6 0x128427782570d82 0x90c68a82590456)))))) (q (q (q (q (q (w 0x1c240ec8dbb15f2 0x17dc38a8dc9041a 0x18d22e2cd150d76 0x22c40f84a308d2) (w 0xaac2758ac90e6e 0x2e3c330865b0706 0x180c3938b3f0836 0x245443886ed12ce)) (q (w 0x1714446890d11f6 0x1f7c409873d12ae 0x17744008807100a 0x1c4c38480d90d82) (w 0x90c6dd81d90e2a 0x83468a8af904b2 0x17dc6e4822d0456 0x61a234c4ef0942))) (q (q (w 0x1a3439987cf0906 0x2e3c006891300a6 0xe1c36088fb0836 0x1cac3cd87af05e2) (w 0x9b41a182390e6e 0x198432d86cd0556 0x204c39e89570e4e 0x201c40287690fbe)) (q (w 0x177452b880d1002 0xfb438a87130e12 0x95c12183eb03b2 0x24520c3c6031a2a) (w 0x36ec6e281870d82 0x37241068d1515f2 0x11a427784a10bee 0x4642f18920830f)))) (q (q (q (w 0x24f40578bc513da 0x764495800d120e 0xbc668a825904ae 0x14c399811f0a6d) (w 0x241400682390cee 0xaac13683431116 0x196c366841d0846 0x1c9c4b385f50cc2)) (q (w 0x1c5438987090c06 0x1cf440088130fd6 0x47e4028957100e 0x276c1058b731921) (w 0x27b44dd8919125a 0x3443a8929015e 0x177440087eb023e 0x90c0ec87150e12))) (q (q (w 0xbc468a825904ae 0x14c421e856b08c6 0x36ec12c8623030e 0x8ac12b8049041a) (w 0x17dc68a8af9049e 0x8b427784db0942 0x1aec2348dc9039a 0x1b04452411f9a2a)) (q (w 0x20044098727083a 0x22c445488a30bba 0x17dc25084ef023e 0x76438a8709044e) (w 0x2be412c82431b76 0x47e6e4820d1a2a 0x61e6c789af0805 0x9b41bb84eb1192))))) (q (q (q (q (w 0x1c9c33086cd0836 0x2014409873d12ae 0x295c5e88801100e 0x1c5438987090bba) (w 0x834127824303b2 0x23046dd88c70c06 0x12ec68a8af904b2 0x47c0e688c51b92)) (q (w 0xfbc08f88bb07de 0x219c05684b28557 0x17742db82f1896e 0x25dc42184171352) (w 0xfbc38a87090d9a 0xe1e301820d03b2 0x17742db841705e1 0x210c40989a90e4e))) (q (q (w 0xfbc38a87091076 0xce467e42f183b2 0x36b42ec862f1002 0x1c4c38483c90b4a) (w 0xfae30181d90e2a 0x1cf411a897b0cc1 0x1bb413688071106 0xbc42d283eb0bb2)) (q (w 0x76438a87130e12 0xe1c30183ef041a 0xbb4373833884db 0x1cf42fa86610cb6) (w 0x295c40088071026 0x220c2648991070a 0x2274119823110ce 0x1c54389870904da)))) (q (q (q (w 0x180c1f7820d03b2 0x90c1bb81871192 0x36ec4638dc9049e 0x231457c82591182) (w 0xfbc08f8d15039a 0x230415583870556 0x372408f88c5118e 0xfbc57c824304b2)) (q (w 0x234c6dd81cd1a2a 0x3040ea411f87da 0x22c39940c182ce 0x73604780c4830f) (w 0x1bea136c22716a5 0x89c63f42ab87f2 0xce605b8ab085e3 0x32190c32106e9))) (q (q (w 0x95c00643858292 0xe1e2c1877f1646 0x2d0c03a8a19146d 0x21ca1f5c83f0176) (w 0x89c43289ed070e 0x2e741048a37041a 0x1b0443d887107d6 0x2ec68a83a30d76)) (q (w 0x47c17e8867107e 0xbf44378d0d07de 0x343408f84c90976 0x2cc0064387896e) (w 0x2e456e43eb8172 0xfbe52d800c87db 0x22a220dcc67104d 0x180c43a89291376)))))))) (q (q (q (q (q (q (q (w 0x108e68a86bb0d7e 0xf245d886911895 0x24f445886070c0a 0x1bec5fe84231256) (w 0x1cf4330865f0c56 0x1c4c38485dd100e 0x47c17281d90e2a 0x1ad435d86bf070e)) (q (w 0xbf410683fd1a2a 0x346a234cd0d023e 0x33ca250c20906e6 0x341c25080bb160e) (w 0x181c3028bb08943 0x1bbc495893d0d22 0x198432f8bfd0846 0x201c401873d13fe))) (q (q (w 0xefc1ef84a10baa 0x1c3c3848469080a 0x7641d187150e26 0x1aec35f838705ca) (w 0xbf419b8d150d6a 0x36241788d0d023e 0x24a4301893c88d3 0x249430189328943)) (q (w 0xe0e1c18d1089d7 0x11a46868a23023d 0x13be07b837488d3 0x764389870912b5) (w 0x17161c3811f05ca 0x1c4c384841b0cc1 0xe1c08f82e503b2 0x95c0a483748837)))) (q (q (q (w 0x10f426d84628bc7 0x82a21ecad513f2 0x50c0d7837505b2 0x178c024843d001a) (w 0x18ac49689190dfe 0x2e842b5842313da 0x1014454820d0456 0x288c1a5835505e2)) (q (w 0x21d4494890d0836 0x76438a87130b8a 0x1b0435d8d8905ca 0x1a2417c862305fa) (w 0x194408f8d0d08d2 0x12668a86b50d7e 0x83410589ed0bbd 0xdd420288b105b2))) (q (q (w 0x9041a5835505e2 0xbcc004800b0286 0x24f408f8d0d05f2 0x1b0435a89150d76) (w 0xd2c2f142d99a2a 0x3254483441b9446 0x27b44908ad50366 0x1014458820d0456)) (q (w 0x34120835505e2 0x24f448a82d90836 0xbe4024887d1256 0x76423482fd05e6) (w 0x36241c38d0d023e 0x1b0435a86bb0d7e 0x47c6868ae91a2a 0x180c49240499a2a))))) (q (q (q (q (w 0x1a2c48b41d98cc2 0xbfc49742d99226 0x12408f8d0d070f 0x47e1d683748093) (w 0x106e16e827b1511 0x18ac49a89a11155 0x8dc6c280c90cda 0xf4c1208a6f148a)) (q (w 0xefc1e883d5079e 0x108e10682ff157a 0xf741f08a4f19bd 0x2894366443d87f6) (w 0x7a430084b70b22 0x36bc15a866b0cda 0xddc695836b05ba 0x10f45f08a3911ee))) (q (q (w 0x2c17f87150e12 0x154410680e901e2 0x4dc444814711d6 0x3c40a384230092) (w 0x2f1447741e9826e 0x134c17088e904b2 0x83402484b70192 0x26841ef88f884b3)) (q (w 0xdac51c83bf1b22 0x19b43158049049e 0x9643368daf05fe 0x15440f488a1046e) (w 0x2224475820d05fe 0x46407881470846 0x230c6a28049026e 0x34ac1c885f8828f)))) (q (q (q (w 0xbfc20484071a8a 0x341b98afe83d3 0x7a40a382ff1ab6 0x106c51442599186) (w 0x283451c8bfb1ac6 0x26d4006814f0532 0xbfc6ad814704b2 0x258a0a3c8c303d2)) (q (w 0x53e38a8709097a 0x12ca0f4c4930109 0x3212cc2e10f82 0xdb451c436b8346) (w 0xbfc16e824f1452 0x93c1ba436d9a86 0x34ac51c83ad1452 0x350c0a3836d052a))) (q (q (w 0xdb602488f0828f 0x20841dc4147828e 0x106e1e7823f14ea 0xdd2211c18519d1) (w 0xc1c555443d84c2 0x11a631c86fe88c7 0x51e0a38d8b1185 0x2fe226dc3f51185)) (q (w 0x34ba2e2c6390e0e 0x8e22efc55d0b4a 0xc7c12045e3879a 0x17de1798bfa8beb) (w 0x188e49d868b126d 0xf3c53a82d50805 0xe6c17c84028c6b 0x19de0918cd28737)))))) (q (q (q (q (q (w 0xee2346c6030d91 0x1cd2373c1b719ee 0x74a376c18102fe 0x106a02fc05f00ee) (w 0x102a393c2410bea 0x1022205c7150e12 0xdd23bfc4051a72 0xca41db479b84aa)) (q (w 0xf4c0d183b48653 0x204e6ad800c8f5f 0x33c240ac23f1a7d 0x1c1c37d4913871a) (w 0x13ce27987248e0f 0x34f43838c2b0d55 0x1574264896492b7 0x25de1a8895a92c7))) (q (q (w 0x258e38a870912c5 0x1e7a33fcc250cfd 0x1c54387859b1382 0x1c5619383b68b37) (w 0x1c1a2cdc4ed0b35 0x219a4bdc95b057a 0x2ad454449b585d6 0x27062708d9e9377)) (q (w 0x1c6436a884d0f3d 0x27b66b5866e909b 0x2e4a50cc41d1175 0x2b82512c6d712d6) (w 0x293e1c08553024e 0xee252bc31706bd 0x1d43d34a5f87ae 0x2ec12c4aab80e2)))) (q (q (q (w 0x2ad658786fc84b3 0x136255ec2951915 0x2b56335866f0c6e 0x2b8647f824911b1) (w 0x2492575c3070805 0xd5c1204af98c96 0x2a42089c3350226 0x2c1ab80ef1302)) (q (w 0x26046934335835e 0x2c12081af066a 0x44e29281130012 0xa7400580751965) (w 0x8dc0898b91036a 0x149420a84510b66 0x2404528890e8227 0x2cdc06586b31236))) (q (q (w 0x105422881130b5a 0x158c37e85910a4a 0x1b4c35786b30d6a 0x1bec31b86650cc6) (w 0x2bac51c8405041a 0x2fac20183030612 0x44e201830315d6 0x2ec64c4335980a)) (q (w 0x8dc025828904ca 0x12e005800915aa 0x31bc58c81bf01f9 0x147402584d3045a) (w 0x29dc2b184150a52 0x1bcc31b86f70da6 0x1ac4335866f065e 0xf5435786b30d6a))))) (q (q (q (q (w 0x187c64b83df07ca 0x12e19a83070226 0x2b5207ec1831155 0x2caa0dfc6d30aca) (w 0x8dc0df82658de6 0xcd4183861f192e 0x1b4a0dfc11307ca 0x132c33586f30ac6)) (q (w 0xf9411b81bf0cde 0x187c1838113192e 0x151425a41bf866a 0x340e180b70416) (w 0x1c0588ae28513 0x366410542898512 0xa2423a8073094e 0x9240938a3a8513))) (q (q (w 0x238444986dd062e 0x23c44988925121e 0xa7c0be8ba311a6 0x14741448a5b0b16) (w 0x1b4c35a86b30ad2 0x19ac37986f70d62 0xefc33784cb099e 0x12c1f283e307aa)) (q (w 0x325c0df822b0d5e 0xcd418381130c3e 0x1b4c53b8ad48097 0x1241f888d6837f) (w 0x12c13281be8513 0xcd430f83070226 0x240420e87d88097 0x1acc49289ed121e)))) (q (q (q (w 0x22ac44981830d62 0x8d41f283d511e2 0x12c11688c3028e 0xcd4183861f192e) (w 0x44e622804b8226 0x1b3c08982ab0cd5 0xeda025c04b0da2 0xf5437d411387aa)) (q (w 0x334c4fe85d6837f 0x23c2132c1270aa2 0x48444642ab8dba 0x32c132432f8262) (w 0x1c842ae897284cb 0x22aa19ac0cb112e 0x218a294c91b0b32 0x1596455821f043a))) (q (q (w 0x32ba2b4c72112e9 0xa7c16f46f38092 0x23aa3ecc0070052 0x223644488b90246) (w 0xcbc443812311b5 0x225e1ef8404865f 0x22e647282491255 0x101a46dc13106c1)) (q (w 0x1244b74981845a 0x27b6013820492df 0x24923d0c7a1106d 0x249251dc4a5083a) (w 0x294616888e10492 0x101a52dc64d1201 0xc042034ad585fa 0x107432484a495d7))))))) (q (q (q (q (q (q (w 0x2c3e3ad8804960f 0x7d259bc25105c1 0x16743e34b438122 0x2dce1608ce696a7) (w 0x2e4e2d0859d0f9d 0x1cda5a9c5a116a5 0x28725f0c37f06f6 0x2a41034a1d8336)) (q (w 0x1e063c0824c97d7 0x12c2521c19d1485 0x1c92612c0a108e2 0x60c4524c2b8326) (w 0x359415b8a88988b 0x310662087769897 0x22942d284bd0e7d 0x31be57e887098cf))) (q (q (w 0x31f42038a130811 0x94c6b08c889427 0x2d4e5a9823898ff 0x32c26485a50e7d) (w 0x4b4392471b8e36 0x5c22387c49917 0x11fc02a851b01b6 0x7cc2ec85db0dde)) (q (w 0x212c0e981d103ea 0x1edc3b387731352 0x60c2d283a70f76 0x170436c80490792) (w 0xd1451c40178e3a 0x945684055868e 0xd341a9817502e2 0x11fe0148c8481b7)))) (q (q (q (w 0x1d9e145824305b9 0x1b4a3dbc599105d 0x25c2417c39f0c3e 0x2c52568c0cb1b0a) (w 0x1bf258ac0490dba 0x32ac2584c958d3a 0x8ac63a4c999292 0x2e860658ba098eb)) (q (w 0x12436f85990e7d 0x29dc24884149957 0x9141ae4a778cda 0x6446154caf86fe) (w 0x322e0948c8a9857 0xa3c12382450629 0xcbc45e4247851a 0x29de2928a76862b))) (q (q (w 0x3e634380f90b01 0x35b22c0c98d059d 0xd3437d44d589aa 0x4dc0064cb386a2) (w 0x186426b866e9993 0x5b60b680ce89af 0xd1c11e80db06e9 0x22bc34588b281b7)) (q (w 0x337e5368924915f 0x247a678c6d71235 0x20e418e4cf78daa 0x260e25e89829073) (w 0x109267ec2951511 0xa640d34d0d8c96 0x153c25e8906834f 0x66268ac5d90bb6))))) (q (q (q (q (w 0xb4a0ccc72d0ec2 0xb82169c1f7131a 0x38c41c472d8172 0x20e605c8d548ec3) (w 0x26362ee84c71725 0x2d360988b4d0f91 0x24ea68dc5710e19 0x1b5c3774d1f8992)) (q (w 0x1b5c67b4d278b2e 0x34e636a893099ef 0x10642a684b91661 0x33463268cd08833) (w 0x234a69fc13111c1 0x2444324d459472 0x358666783ba9aab 0x34542ec854f10f9))) (q (q (w 0x22c46d58c1e9a2b 0x25046d48c1e9ad7 0x307e68a8d6b0b4a 0x24d2682cd0510ed) (w 0x29145144d158b4a 0x35b6230804c9ad7 0x24d26c4c54f1265 0x16944554cf199e2)) (q (w 0x248c36d893e9b17 0x192c47f4cf799ee 0x6145634d918c9a 0x13242a78938958f) (w 0x102a6ccc5db0bb2 0x23f26cfc5a50636 0x17642ee8597097a 0x28962cb8a249b5b)))) (q (q (q (w 0x14c419781271105 0x16400d81989b77 0x7dc29b853901ca 0x20044c287eb15ca) (w 0x7da6e2c123101a 0x166455b4dc78132 0x1b6c49848499092 0x192c1248794956f)) (q (w 0x372619e87608f2b 0x14da563c599158d 0x25cc5c687f10ae6 0xf6423445739316) (w 0x1934323890288d3 0x28c651887709b9b 0x1f3a5f7c60117dd 0x202438847db8fb6))) (q (q (w 0x165c48e47118976 0x165c43948099276 0x35c44644dcf90fe 0x374603581bc9ae3) (w 0x374e2d1859f0f9d 0x37560cb86df1719 0x2ea26ebc7df18e5 0x11f637586ef08fa)) (q (w 0x15da2bac5751a35 0x203440089850fd6 0x15dc2ba85d88aef 0x292c23b857c8aeb) (w 0x15de2ca8b550e7e 0x6f255bcab71235 0x1bfa0dec0070012 0xf9c0f24ba98c7e)))))) (q (q (q (q (q (w 0xc5c4b743e7821a 0x3766639892a9a37 0x1bfa6edc3250771 0xb045444ddd8b5a) (w 0x165c48d4ddf8cd6 0x22826f1c9351bc3 0xaac4984de58426 0xf54608895a9bcf)) (q (w 0x37ae1f185c49bd3 0x24d26f6c7211265 0xc041204def8e3a 0x37ce0c181f49be3) (w 0x319e4388c67122d 0x24d4497804b1265 0x1c8c390871d1beb 0x37e64e68d629bef))) (q (q (w 0x2fc45a0cb41080d 0x26c41cc839317e3 0x249463988769bf7 0x23bc639886c9bfb) (w 0x24bc34689329bff 0x1a3447b4e01924a 0x3802346c8ef11e6 0x272c1204e038d12)) (q (w 0x37ee1158dfa9c0b 0x2192703c21910ed 0x101a704c2130432 0x31dc60284050f96) (w 0x8fc1ef8d3c8f97 0x24bc175887698ef 0x26d64da88c49c17 0x21da706c235080d)))) (q (q (q (w 0x1b644784e0f843e 0x384e4e68b5a9c23 0x282e2038a0b0811 0xc2a63dc3df18f5) (w 0x2f7a70ac23d047e 0x323c4334e17846a 0xa244694c8f9c12 0x8ac70cc41f0513)) (q (w 0x1b7468d4e1b916a 0x38761098b3c9a37 0x387e36e86d9127d 0x23e4710c6d511e9) (w 0x31144754e239c3e 0x389610988aa988b 0x2122713c723125d 0x86443e48498426))) (q (q (w 0x38ae3518d3c9c53 0x358a716c3d115d5 0xf846084e2f860e 0xc0c2014e318812) (w 0x1b6c36f88f49c67 0x23b436e891e9c6b 0x15442ba4e359c6a 0x15ce2a881230ae6)) (q (w 0x22022bac4c912e9 0x227271bc2170426 0x38de71b8883043a 0x10142018309046d) (w 0x38ee20e89269c73 0x38f6445855d120d 0x218a71fc55d11ed 0x38f425e887d0aba))))) (q (q (q (q (w 0x2602720c5d90bb6 0x25443b49818602 0x26061f189809c87 0x2444364e458482) (w 0x226c2ae89409c8f 0x38fe71f88889c93 0x392e4458cd515c9 0x36a2726c5a51161)) (q (w 0x393e2ee85d90b2e 0x22b2728c00309e9 0x3922729c93b0b4a 0x245a72ace410b2e) (w 0x250272bc89b0aa2 0x39547274e4d9c9a 0x21c45a188bc9c9f 0x2d0e57b891e917b))) (q (q (w 0x176c71e84bb12a9 0x31e45a04e3d8bb2 0x39561c689ac9683 0x228a72cc4bb125d) (w 0x226a72dc88b043a 0x373c110888f0b2e 0x21566c28d0510aa 0x397644a821d1159)) (q (w 0x228c47e8d951209 0xc6c48f48a391f6 0x24844538923123a 0x21f46ec89148637) (w 0x245416c86ee923f 0x14b408a4dd9922e 0x2e2a296c1e103ce 0x48c42d8b8d13c6)))) (q (q (q (w 0x1dd44f1898e9717 0x8cc5ef498f90b6 0x397e35f8af897bf 0x3882730c123131d) (w 0x300c2124e1f9c3e 0x388610b88c29807 0x263a550c2331541 0x2efa4c7c975096e)) (q (w 0x2ad44d74e638466 0x2e32732c69d192a 0x335626d8cd119aa 0x85c4b985911715) (w 0x377411b4b8b8aa2 0x10142018301057a 0x399e04885c69bbb 0x2e2a6f5c23f1bd5))) (q (q (w 0x1aec26d8a5b1bce 0x334c4f28b329cd3 0x334447488fd120a 0x85c26d8e691c6a) (w 0x39a635d81230aa2 0x1afc6f38af91715 0x85c72f898e9cd7 0x39ac71a81230aa2)) (q (w 0x39a635d8e6909b6 0x2e2c735cd391269 0x136c35d86bf15f2 0x24c46f187ee9717) (w 0x85c35d8b8b1236 0x38e25c5c1230aa2 0xee412081ab0716 0xf540258deb0bea)))))))))) (q (q (q (q (q (w 0x17d420d895a9cdb 0x1c141db4e6f87aa 0x377438383690c7a 0x39b435a8e6f047e) (w 0x1aec1ea815b058a 0x1c9a6eece691716 0x1c12736c04b1bd6 0xee45b885f50c7a)) (q (w 0x25cc0be85911616 0x1afc4a58ab7171a 0xf5435d8ddd1cda 0x136c1628e691716) (w 0x18f60918551042e 0x311a6eece111269 0x16b46b783b9173e 0x37142db4c478356))) (q (q (w 0x15cc6238873123a 0x8dc0e286bf1296 0x358c2028305060e 0xe8c5c583d50d76) (w 0x154431e838d1cd2 0x56c26d82c50a62 0x12ec4ba463d842e 0x248c6858dac9717)) (q (w 0x35be7208e4f1b9e 0x347a6d6cc790801 0x17742ec8dcf1bc2 0x371604888769a3f) (w 0x10126f0c48b0cd9 0x8cc4f44baf975e 0x1dd2708c24113d3 0x1622734c8710122)))) (q (q (q (w 0xb646af4e6d8352 0x3614488890d1c3e 0x24da70fc917122a 0x2ff2737c93b15ee) (w 0x25c436688af0b4a 0x22a2738c85b12ae 0x3454739c8af12ce 0x39c47374e75925e)) (q (w 0x106a738c5d91c9a 0x39bc49c431f863e 0x21e469689668837 0x17d273bc87d12f2) (w 0x39e620183b9060e 0x2a9a719c3e31c65 0xf7c5864aa792d6 0x18f4360890e961b))) (q (q (w 0x39ee6248d3c8c7b 0xcca73ec603154d 0x8cc0f24e7f961a 0x18f631e88c29d03) (w 0xc1c741c61b1511 0x18f44494e858476 0x3a2663e8c2e9d0f 0x21da745cc7d0481)) (q (w 0xaf41854e8d9c2e 0x36b61188dac9d1f 0x335626d898f19a9 0x22f2748c3e90801) (w 0x22aa45ec4db188a 0x24c44998877132a 0x2656711893511e2 0x3572622c54f121d))))) (q (q (q (w 0x3a4e30184c905d6 0x21f445880911be5 0x136c45e854f11ee 0xc147484df3991e) (w 0x24ba748c23d0476 0x24cc49288771d26 0x25ac4128c2f060e 0x3a5657c8ddd09b6)) (q (w 0x102474a8d9b1be1 0x3a561188c7d166a 0x2f40bb8a6306e9 0x1044229845d08c2) (w 0x7d205ec85d1016 0x39dc0488e9319ae 0x341c42380bd124a 0x25cc60f8119096e))) (q (q (w 0x22f46f98cd50ad2 0x209440082c5191e 0x262c3b9896b1076 0x224c74a893315f2) (w 0x1b0435d84db0c7a 0x2f66ee86b50d7e 0x25ac41d8e7512e5 0x117657c84db1bba)) (w 0x11741098e731159 0x136c6ee896b1076 0x45d95f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,4611951758295341195293),(14,2596433186307452462687031917133856),(30,62870636635062723996123271),(31,55616823422433217888854151),(34,7969898747490334834833),(35,954875282531164297),(36,516155),(37,16980582641),(42,132503299317935),(47,703177750375228977241928114187),(48,124824321182498850242396171),(77,23575750664013640577925126),(94,41874454851028377850255803048803033119),(96,3167086949730206889318536343312767618132377617),(101,95),(109,467996952189899587335354499216),(112,1540278906819895321),(121,6936818041062713122950),(124,9003105606939358675099),(126,85765866643483),(137,139100771729578),(143,57128644887837744104259734),(156,66196621656182437952249999),(163,16174530623),(167,299612924493241328095237185553),(169,963870386419859607),(171,12618090910408166268998),(182,537328847096122237376208683148),(195,14942218493972044701702),(204,27202970889757340920266758),(211,846779546028187787),(222,981871590655615111),(223,139104597409979),(224,291315936910107877093302473497235614253070),(230,673463562802440916150167601159),(236,911193386871579204057647677488),(237,121508115734677),(244,1067447680156934282),(264,5756068777307792465944),(276,87421443252359),(284,222104838832168),(291,2176963526717933445159),(300,74961997935707891241967775),(303,3187027),(306,284754017687187878264692801561),(310,139100570247325),(324,102266796621887),(331,8892118868581690892434),(336,34457706651298202730954770),(341,12483256435),(351,544755278406032920444406988938),(358,2231218577591130044095430696157206),(361,18278791642064107808912480672478838798),(364,9298249001915302977622),(376,101167217762461),(379,316949224343168706955740381216),(394,7896026205551489368087),(397,480520577804869152488502464714038332555327),(399,102816619602094),(400,6789226077373867409555),(404,1094478076094898346),(407,963870386016215063),(410,4908719494732349121981668519297056),(412,1085481323139948679),(429,932333094467453073),(437,842259452384067718),(438,1523775),(449,36574175471425633116168209),(450,824246153117843594),(451,11879702640),(461,136901815558313),(499,76472675473257231524511897),(501,113811198722191),(502,936862533691826311),(503,8117553796213210497158),(507,14351850648012016959518),(517,12987016785231180177425),(518,216059672625224),(524,4722758339472834953238),(525,41875712504042074306602112271711191096),(527,102816552321087),(528,118209916428351),(529,2454456316059539309166534706061341),(532,76473081472792229632860314),(542,569508035411287266775788601478),(558,23021349504840034489007325677832811060505889595423),(561,132503769112745),(564,1139543211641364653),(574,63140926257734657715737494368144728136),(575,1049465169229701263),(576,7464233779847732961745848897241160),(578,128452353245149422426865676),(592,9150675058121249792105),(597,299615645461909798531929210897),(614,116562259992721),(616,13023977843319485694008),(618,132505379938449),(619,1085494517279621265),(621,10603716655),(622,959381633421082768),(629,136354877808745),(631,6789226069126792003731),(633,14352084853336527945734),(656,9335169527061367455955),(659,9298248997517256466510),(660,14631010397),(662,465519862336850895076083253388),(671,1103514963975757970),(674,896316391606640786),(689,136903761952921),(690,85772108693537),(692,302093943650383212572876193824),(693,136354006220952),(694,846779545021571226),(697,2596420804489171058138181305360409),(698,2596450520793212558248561483186193),(699,2596450519885927884210384700440602),(704,86744486120295427717021710),(717,2535600816705940878209742134288410),(723,37480131907821365445066780),(728,1139540462124204220),(730,138553297944732),(731,12987016786332369551377),(735,4501514511326464565310),(738,76473708765689468830515373),(739,2332702436106670082195404007612430),(751,309521584107316793922929532953),(752,91819355553930),(753,14905532195049333653533),(755,1859767),(762,842273747646120104),(763,102816686661805),(764,74962292998031483535220909),(765,128106460790951),(782,1121528814205788361),(785,9298249016208954138736),(794,6899911046516270555303),(798,6752219970093873225753),(807,14352071353534037737518),(809,2535603294400293739227754491740222),(810,767558189680284468151704805398),(811,10551929453568162258958),(814,911162559004888583535338512432),(818,15906513073),(826,14905523218638552064018),(827,103367400738063698075312153),(829,97318457401482),(831,12655015937498684211250),(834,136355885244595),(838,7626800101776549144912080545464376),(854,136355885326525),(883,986399381686542483),(886,1841989291971141638),(889,11437499272096421175334),(898,131957301805227),(899,9335169527061367193780),(902,304559849242337851056201089046),(904,316946806270213584808546009120),(906,846779546565165203),(907,15643415502335595233342),(909,309521886228302905618987196433),(914,213856219643910),(915,842273747310575784),(916,216055242899462),(917,216057524879400),(918,932341891634348167),(919,213308745809960),(920,220457719136328),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,87420973490319),(925,139104597278907),(926,3481969),(927,316949526353262681727982616608),(928,3547451),(929,111229919958444332773392464),(930,218256548134952),(931,9150427333757626589336),(932,2292107901804066561900119276527630),(933,3481873),(934,819750799357239312),(935,3547409),(938,3318037),(939,3350805),(941,3449113),(942,3514649),(943,3547417),(944,34456525915544701768908806),(945,3416349),(947,96768767647783),(948,3547421),(949,86745150486849543809499196),(953,3514655),(954,2596450519885927753581254414614542),(955,15938563407514948059198),(956,4427475311459307946008),(957,4868313150590490819415438712316054),(958,3187015),(959,102816686538897),(960,14352026281799475060742),(963,3350823),(966,3350827),(967,3383599),(968,569517102945257209550647640198),(969,932336942758183047),(970,2596450517770307569268298883653646),(972,3547439),(973,6789226075724801294471),(974,3186995),(975,14020088512500852293692),(976,3055923),(977,2892087),(979,1094495120404332698),(981,3547447),(983,842270998262947987),(986,3350841),(987,12765570287405265018909),(988,1040449725315760270),(990,113643749955257344559865881),(991,14056995496602202996768),(992,136355079839911),(993,3318091),(994,3099395317538511470598),(995,222656742391880),(996,10551929453568162258970),(997,139098959585425),(998,4169378540207890579470),(999,224306009833544),(1000,4612181464420083810336),(1002,846779544618852499),(1003,3099404326940615180298),(1004,6862981525173181931655),(1005,389298647951281707380149624469834701185038),(1006,316949526353235657380768178207),(1007,3383631),(1008,7637794320262058107023),(1009,1035945575864721494),(1010,3514703),(1011,121510599164104),(1013,3383639),(1015,2596433183889600823457773567344662),(1016,3514711),(1018,27506014208585616442236954),(1019,2842911),(1021,3514715),(1022,2596457951153752725594211803955232),(1023,76171477306276165937881288),(1028,1135039062123348061),(1031,1085489020191482032),(1032,100617126412445),(1033,792729751819272330),(1034,1139542659738050741),(1037,316941063208415568323806494742),(1040,95669055742107),(1041,539798683541831698600162377866),(1044,16107552879),(1045,116011027513491),(1047,9187577559522083152025),(1048,3416435),(1052,1040445325188653191),(1055,936862535503962271),(1056,316949224343168704206558650393),(1059,8486488679886492393677),(1060,316941063171522080174575443997),(1062,309521584070634995852744572988),(1063,76473708761179823231574216),(1066,188591443206747232722201664297868897552260309497397281),(1067,981899081869263046),(1068,139100570230937),(1069,15495841549745918820414),(1070,1135039612819472588),(1071,1139544862251253964),(1072,1121523865061097589),(1076,1080963976731164735),(1090,783712107270357025),(1094,7896044219949998620695),(1099,139100570427552),(1103,837755302798901281),(1105,40213568967687903469126005783353622554),(1111,9298248970029465772060),(1114,100067236364351),(1116,9150620988537844391975),(1125,7933036814229268979851),(1126,9150670557827942711496),(1127,121510599188622),(1130,1080963977804906559),(1133,93694961032856553415557151),(1157,113643749955257344492765209),(1161,851283146326859956),(1167,6774938895400273953103781550481455),(1185,126457662546031),(1186,14832836817),(1187,113813010628689),(1188,113813011112078),(1189,131956831797359),(1190,747749031476021552104815714321),(1191,3383583),(1192,932356186829086879),(1193,1117019161626460249),(1194,1117024659184681049),(1195,3449209),(1196,3088753),(1197,76473708765688919074701484),(1198,119311441690777),(1199,217903743633626957657296543758),(1200,8486434611399444652175),(1201,299616552525078768995010813969),(1202,316949224343168704756180254752),(1203,13872496542763753201752),(1204,2892063),(1205,15237587132713985097790),(1206,3088695),(1207,316949526353262664134387187738),(1208,2596450523211285630467598665105464),(1209,316949526353262681728519487520),(1210,316949526353262679528959361056),(1211,626472622319213125289305907372),(1212,1080990364070625361),(1213,76473708765688919074701489),(1214,1080950781651853342),(1215,12148146336),(1216,139099832049809),(1217,124524082210176423426261009),(1218,3547423),(1219,747749032988717620942231429162),(1220,1080983767806247005),(1221,15790989454925271646270),(1222,8276094666767776777760066656010257),(1223,281775069933195953268790990996524104933398),(1224,12987016786332369494033),(1225,1094477525801844870),(1226,623996742129709652535675699288),(1227,8117288055794293702795),(1228,1288059732078305294),(1229,837769598262837394),(1230,139104596893867),(1231,842269349062525062),(1232,37782916756028488824389661),(1233,968361891486441614),(1234,932341340871843994),(1235,2596381189803045075185964910067734),(1236,3514721),(1237,3481935),(1238,132503500562592),(1239,139100905898152),(1240,139104395657376),(1241,3449143),(1242,8855148803289835233310),(1243,102814874558598),(1244,3383643),(1245,623996742093045888653330841768),(1246,3416379),(1247,2580767),(1248,120406858768467),(1249,716158662817759366),(1250,9298010295745849467036),(1251,9297996783847455588508),(1252,3099395317540793450536),(1253,139102986281120),(1254,12416549017),(1255,1139531116141191322),(1256,1040432131049119914),(1257,5679292589441038684265956960772106),(1258,3481903),(1259,932332543839166598),(1260,9150431837357522288792),(1261,120407194820742),(1262,3383607),(1263,2810167),(1264,10588710352276196474902),(1265,3449175),(1266,2810143),(1267,232759326963731764560974307354),(1268,11611119761),(1269,2547999),(1270,720663361889624199),(1271,7896026205551691227270),(1272,824246153252077704),(1273,792729753295634571),(1274,103365838479520),(1275,139099966382240),(1276,139103053766856),(1277,1117010367546597430),(1278,2892119),(1279,3416445),(1280,139100771729562),(1281,98967926202540),(1282,851283145789923500),(1283,932333094467485835),(1284,932347937941610635),(1285,102816149667993),(1286,12416393279),(1287,12215238719),(1288,213310893555784),(1289,96767761948825),(1290,1139509673516662944),(1291,13282155690358707970088),(1292,7600770183740147687454),(1293,788217906391629963),(1294,720663362091032723),(1295,842261101920067731),(1296,36574286102342783025283097),(1297,12081045679),(1298,316950433269060380278666018876),(1299,102816686686381),(1300,12685107368),(1301,102815008776326),(1302,2892079),(1303,986391133402873998),(1304,86745150432799751211188272),(1305,788217356300238987),(1306,842269348257251467),(1307,932341340804694166),(1308,132503769120943),(1309,827013463535968947225359933454),(1310,986402131471908998),(1311,842272648134213766),(1312,986406526632845459),(1313,720663362090967179),(1314,1135044011469701289),(1315,2892111),(1316,26599282932372098632523790),(1317,3416411),(1318,136350046101534),(1319,316949223900415307494430392345),(1320,747785303678107800093986250766),(1321,132503769030816),(1322,139104395567264),(1323,93695994050526330485137430),(1324,14631256187),(1325,13825335343),(1326,8929260079443331440723),(1327,1139513522210095258),(1328,102815948423322),(1330,842269899086880907),(1331,932347939015483531),(1332,2231297803637913398598737577820174),(1333,9150670557827942449320),(1334,16107036775),(1335,100617059377294),(1336,8486340030308973068315),(1337,16644964481),(1338,102816619602090),(1339,1085489020795486384),(1340,1080978823158759568),(1341,9298244482926741102748),(1342,131955691233424),(1343,2039894),(1344,1040445877024710791),(1345,1990883),(1346,1116994424628682904),(1347,8929070911221921120426),(1348,1135039612819210412),(1349,9298244482376448442537),(1350,716158662750707862),(1351,968361341596418201),(1352,986403780940742794),(1353,8080642281020750913695),(1354,102816686710944),(1355,990912328639144095),(1356,8486484158686758821927),(1357,7933045819780329840790),(1358,103366642786347),(1359,113810124980367),(1360,101166680875153),(1361,986376289995956366),(1362,9298010295746184970396),(1363,2596450523211064242517116386263096),(1364,6715398548333900587023),(1365,1094495120404078731),(1366,968361341193633926),(1367,968361891486351498),(1368,1085481323139809415),(1369,9298244508217052102828),(1370,139104597278893),(1371,16242131067),(1372,1761394),(1373,102816753819802),(1374,846779546028318867),(1375,118208171548814),(1376,132505379938511),(1377,842270998531358858),(1378,463045191184095245005942309000),(1379,2596381189501108768187486969241622),(1380,1918659564040838266886),(1381,113643749955256794804297784),(1382,1693419988129865753),(1383,9298275992726473170974),(1384,41210408681360035588022568602489569336),(1385,120410617782426),(1386,103365838373009),(1387,120407194837134),(1388,101166748098698),(1389,132506722107567),(1390,936862532081139847),(1391,111830250549877308759097394),(1392,8486430115490425069607),(1393,8486466158039661658246),(1394,86441406115155582617075737),(1395,837765749099577482),(1396,101717107941551),(1397,103365704155281),(1398,27506272503543844001349638),(1399,932333094467453063),(1400,114852675792889672658419741),(1401,8892393606303452627088),(1402,13023977843318680387640),(1403,309521584070634995852476137528),(1404,15435948079),(1405,2596450519885927888721682251628570),(1406,911162559004888583535002517521),(1407,96768768655499),(1408,626464157735231702525732356240),(1409,1139531116342493384),(1410,9335169527061703000269),(1411,100949106390486919353589774),(1412,27506161805062804009533446),(1413,139100771664026),(1414,139102986346675),(1415,2892057),(1416,139100838338653),(1417,990912328639144083),(1418,11585073225236054728730),(1419,9335038907826819940491),(1420,990912328639299788),(1421,139104060407989),(1422,103915594293390),(1423,96218677321870),(1424,788221204657979531),(1425,837765749099683982),(1426,232749654376493142173167042574),(1427,138554371711148),(1428,986391685037965471),(1429,132506990739625),(1430,95669055742095),(1431,1121528813870252208),(1432,38688873246482259215908886),(1433,10551947470165694996502),(1434,103366442328217),(1435,792729753027199111),(1436,134702725243050),(1437,316939249376847164780711198742),(1438,86441664356061815668711446),(1439,299615645461918801333137440793),(1440,1085466477518389405),(1441,40213568747308885105588079396580212792),(1442,316949525689166382076667363354),(1443,716156463458951310),(1444,316945898764084041055226871840),(1445,12654745688531666354198),(1446,215420307252143256309569151002),(1447,101166412464273),(1448,1035925232752582790),(1449,4612104892778641981480),(1450,15348267597156242407486),(1451,2596457951153531364663126521020445),(1452,981886983818403975),(1453,102816686514329),(1454,11811659833),(1455,458091013175300982749267083404),(1456,2596450519885927753596099096821786),(1457,1085462078934950033),(1458,2596450519885927753594450164989974),(1459,114363102478471),(1460,132505111175328),(1461,7969714103204348854407),(1462,842260551560183942),(1463,15975159621249294188566),(1464,139104060407995),(1465,8744598960837414461610),(1466,37481017459623294560436276),(1467,1089975025887764626),(1468,12765561280205473407007),(1469,38689020824942297481789462),(1470,299615645720236276455898816529),(1471,599229175598864247485581377675),(1472,93694961032856553415655455),(1473,102816283861146),(1474,102816283877533),(1475,806232304901111955),(1476,86441110967250403264249873),(1477,2596450520793212558248562624282656),(1478,2596450519885927753581254414647318),(1479,100949106390483070995275783),(1480,986391685037899935),(1481,224308761436232),(1482,12617777209),(1483,136901614272684),(1484,16711622828),(1485,824246153117778054),(1486,100615985488010),(1487,1139531116543705242),(1488,34156213174246631775928337),(1489,792729753094414482),(1490,299607786669183913019509448718),(1491,4132561611054912176172),(1492,9335133486167572840620),(1493,720663361621205127),(1494,109411541598346),(1495,828756900711760029),(1496,37783101318056363772248104),(1497,8855265913380808163472),(1498,132503701921952),(1499,103366375219353),(1500,12617777201),(1501,132506990542953),(1502,37782916783059432370339869),(1503,132503768924305),(1504,128104850071694),(1505,837766299459616934),(1506,255042247670913658701652164630),(1507,116008611299462),(1508,98967926177937),(1509,139100570255505),(1510,8929066404872709161106),(1511,8929215044004330766538),(1512,4169450606598625550368),(1513,8929188018558074314926),(1514,97318457401499),(1515,8117553794013985980554),(1516,73148129640483477639512268),(1517,124826313759667768529502267),(1518,534854176828936409132123234440),(1519,132503500464273),(1520,1842038771873669164),(1521,8043712770123626700938),(1522,136901010129049),(1523,1094495670428213395),(1524,7674638247921580048399),(1525,788217906391629969),(1526,6715398552734161813527),(1527,132502963167313),(1528,1139543208956854432),(1529,708130114515642441191771029529),(1530,130306826453197),(1531,986402131404865678),(1532,1139544862318100653),(1533,102816686669997),(1534,9298276032309361516649),(1535,932332544577454225),(1536,12617969311018801094687),(1537,30830707804499984368852998),(1538,16980091048),(1539,995415378108162204),(1540,990912328639078547),(1541,1139513520800604305),(1542,2596420804489207969647326115782685),(1543,1135039612819472587),(1544,132503232192684),(1545,136354006221005),(1546,914318695957905547),(1547,932353985255563403),(1548,623996742093014351363391946894),(1549,103365905473693),(1550,113256610586695),(1551,58491143595836943550005854830896799776),(1552,7379494858986439647366),(1553,8043712772873949134986),(1554,986402681496150155),(1555,693273019548548698589418889223),(1556,100067437764751),(1557,1751932692720738310),(1558,2596428236965589695763755963777041),(1559,103915929796765),(1560,103367400751576146292432918),(1561,8929066404873044705419),(1562,8965964399367460831366),(1563,824246703410593939),(1564,232749654376493142173167067150),(1565,1139544311153000629),(1566,1139544312226742453),(1567,16174710961),(1568,2596450519885927753596649456615450),(1569,8892375600151817486536),(1570,14362288217),(1571,76473487301162949479456925),(1572,1139544858761240749),(1573,76171514199765414411894955),(1574,309521886338911326762736787473),(1575,96218408689806),(1576,940873120095352194018654511133),(1577,37783396483989687744757812),(1578,1842004685268148230),(1579,27506309392519592814026778),(1580,792729753027223687),(1581,1085463729074946190),(1582,932356186829086859),(1583,1040440927142142094),(1584,8486322025257252274310),(1585,120960977551507),(1586,824246703410618515),(1587,2810185202643809740896536866445619652375068704),(1588,936862535235526815),(1589,74962403921707350382526642),(1590,2454451367623817491130021256298518),(1591,61148828598326733016084069864866234416),(1592,2596450515050150818781621819883552),(1593,100949364685436347866275857),(1594,96768365944985),(1595,139104597442741),(1596,12684951709),(1597,139100368928921),(1598,12147990681),(1599,8523233528353272463529),(1600,932341891634348177),(1601,8117414157133615882380),(1602,1049465169229701254),(1603,101166882218129),(1604,1040428282691272873),(1605,1751930493697449994),(1606,86441553689108172293513230),(1607,86871888756769),(1608,1139531116342476954),(1609,1103514961828012178),(1610,1139547611231649980),(1611,136901010202784),(1612,8855432564711244300430),(1613,69520097636387947350704262),(1614,130304208887976),(1615,121509726740635),(1616,981898531710288010),(1617,968376734960574611),(1618,986376289995833483),(1619,9335151499467107565724),(1620,10805829648),(1621,316945898985494510084391436317),(1622,15385134060407697850418),(1623,93696215411453015573782569),(1624,132503702012077),(1625,139104060121269),(1626,986404327542382734),(1627,1139531115805270173),(1628,963870386017198219),(1629,1089992620221554834),(1630,132505111232617),(1631,87421443301514),(1632,1035947225669755014),(1633,15717511525130361974661126),(1634,703177750965524787600633831443),(1635,927828394320977935),(1636,824242854582894726),(1637,106394327491063441940537376),(1638,111225898279992691517685777),(1639,842272098110234792),(1640,2596450515049671072808772833632278),(1641,12618090910408166268950),(1644,106390195055571873393016861),(1645,232759023588511171590498803726),(1646,139100771164253),(1647,16108011631),(1648,986391134678106271),(1649,788217906391621767),(1650,986376289995923603),(1651,846779546095444138),(1652,299616249518986732075993006106),(1653,846779546095444141),(1654,9150431837357253959832),(1655,133055739748507),(1656,16913219707),(1657,96217938935951),(1658,1040430481714544807),(1659,138554707230843),(1660,102816753819818),(1661,102266997956777),(1662,76171219011303095710113963),(1663,76473487157030168680571050),(1664,752189109372567687),(1665,9335169526511208620205),(1666,131955220938833),(1667,138553096110173),(1668,1116978479696125980),(1669,1117012564556595289),(1670,98531549827096999377625094),(1671,309521584070553923360387235865),(1672,36574175471425633317494801),(1673,5030631862444568748933781903589432),(1674,16912195613),(1675,133049296560245),(1676,46524764892700989860755427303318700039),(1677,316947410733078338533331492890),(1678,968361891486474387),(1679,7140032174808780426770590852644896),(1680,11677458487),(1681,73146948904731627220058258),(1682,968370137823658119),(1683,14020102025498824761404),(1684,101717107900584),(1685,12416639148),(1686,9298248963432396005392),(1687,36574286102347181608861728),(1688,846779545021571211),(1689,101716906614955),(1690,1139547611231781052),(1691,27808540869951695685419030),(1692,16241369211),(1693,1121499123969024171),(1694,1139544862250991788),(1695,100061396852759),(1696,10603716663),(1697,12215107647),(1698,132503769120814),(1699,55617118610871343442477204),(1700,6899802946928725049478),(1701,842261101919977606),(1702,1139542659670909088),(1703,316939249635182667498269179929),(1704,842274846687944858),(1705,279805581965369832403850493974),(1706,5756032695184325312527),(1707,96217066512527),(1708,1892466),(1709,96768768532615),(1710,111225898279992691584794671),(1711,302093943871829718097587798078),(1712,6936818043812901617818),(1713,139100771778736),(1714,1121528814205984944),(1715,6899915549015916511403),(1716,1139547607473193129),(1717,9298280541960665522352),(1718,1049431081818857606),(1719,58491143595840572172175143684769824800),(1720,1135026963468754974),(1721,25390246351217788077613065),(1722,16913465473),(1723,1135022565288525917),(1724,9150422813659485626426),(1725,1117024664621293736),(1726,9150404799260976144438),(1727,136349643120727),(1728,117657945710681),(1729,100617059377312),(1730,136353804386393),(1731,963883580156223566),(1732,16643727447),(1733,10470006877),(1734,14362542169),(1735,139100570378413),(1736,126457662529583),(1737,136901748301977),(1738,284753715345052500817749450778),(1739,1139545409590984885),(1740,7140022271285145504595350892314641),(1741,11342651537),(1742,532376786146502467953674535046),(1743,309521584070648503351145373713),(1744,76472638696862124325585035),(1745,6715340009789041811510),(1746,139100503318704),(1747,1139511322851246248),(1748,1135020365459718225),(1749,927827294809628700),(1750,828759099734991001),(1751,1067455378080784550),(1752,103366375415984),(1753,846777347072164008),(1754,4665494015382181712954255909929094),(1755,9298194954321929101383),(1756,69521130766643865874161798),(1757,6715326495140123959319),(1758,792729752087707787),(1759,96216865103902),(1760,2103172047373022330904),(1761,720663362090942603),(1762,79167991570447),(1763,708130115142863273691581767702),(1764,35365286342613526883942406),(1765,981863889845329936),(1766,131955220668463),(1767,1135026962529230864),(1768,8043492070650799079567),(1769,224306613780509),(1770,2596420804489170945546541353656342),(1771,124825649622825274066722833),(1772,63143441581095031577295962862051311676),(1773,1094478076094881946),(1774,16912957563),(1775,1135039612819316912),(1776,1085481873164558512),(1777,16913219677),(1778,837755296490463263),(1779,16241868923),(1780,76473708765659781479669932),(1781,1139547061408899245),(1782,2031745),(1783,2064513),(1784,98967926145169),(1786,8322482288),(1787,129),(1788,1139513521874501785),(1789,139104395452569),(1790,100953792088674267801706543),(1791,6774894316258092966342113570013231),(1792,113648177709826065356980280),(1793,113648177732349567897174072),(1794,1139531664084762784),(1795,9663946783),(1796,85771570913311),(1797,131951059410991),(1798,103365905424529),(1799,9663946781),(1800,98967322075281),(1801,102815881207961),(1802,1080963428250927248),(1803,132503500431505),(1804,100067236380735),(1805,100067236323391),(1806,10551960980964509982742),(1807,343045836833112708386833519495102555930686),(1808,10603470873),(1809,138554706968699),(1810,10469253151),(1811,1966209),(1812,1116971880478416927),(1813,9335147007960497430700),(1814,102815948341393),(1815,1139543209426747561),(1816,8892181925024727564445),(1817,139104395657389),(1818,133055538217083),(1819,86871888822305),(1820,8892177421423623766168),(1821,8855473044873370263623),(1822,7140022271288023457899419649409056),(1823,1116994972370542650),(1824,7140022261010161706786314013868064),(1825,79170139185167),(1826,1139509673046827153),(1827,6862837345655286128655),(1828,1135043455740772441),(1829,389317259151364486271167869979800128192543),(1830,1135043456009175133),(1831,58491143595836943402431902241220419616),(1832,12470512453668838203399),(1833,1135039057962598493),(1834,132503433453728),(1835,1135024764043100249),(1836,16106790991),(1837,927827295346475041),(1838,1080949682677350433),(1839,12281831471),(1840,2319559275717118002672983491346426120726896665),(1841,132503768899729),(1842,1139547611231649960),(1843,19109498356585841313412304174930141201),(1844,2386375760156245795604797801863723867795873814),(1845,16913416315),(1846,8117553796212875042955),(1847,41875590804596726696304512270659469368),(1848,2157942312982400590493979077369321397448346430263609720864),(1849,7626810005901326202649757012918300),(1851,62478827583202574600534130421159043088),(1852,72844717449827420237824154),(1853,1139544862250991793),(1854,21270122686145945190466392989589028920),(1855,9335142493365619548306),(1856,8117414155484147122321),(1857,9298244507665215881385),(1858,138554640228521),(1859,6752219983290294845487),(1860,103915124400281),(1861,94569275564185),(1862,132503500431376),(1863,8855504605810728960144),(1864,76169189653272308867104913),(1865,111225898316026437949579281),(1866,343045836589590081714057561829718300016687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014705,get4 s2014705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22946ec85a5122d 0xefc22e880b8a9e 0x2f411a8e17080a 0x212c4498e951266) (w 0x1b0435d86b512d6 0x136c35f8ddd15f2 0x224a05ec8c30c7a 0x18f405e845d871e)) (q (w 0xf945db8e86817b 0xbac61648bd817a 0x8345e58e0894c7 0x2f2e35a8932976f) (w 0x136c6e280fd03e9 0x24426387da81fb 0x3f4450886d0b3e 0x26ba07ec47b09b6))) (q (q (w 0x8d46cd84051396 0x25cc4ba859101fa 0x1dcc360890f0a9e 0x1afc6f38af91316) (w 0x22f405e84db1796 0x2edc35d8e87071e 0x3a1c1c788bd017a 0x394c4b940bd9186)) (q (w 0x1f6e11a8b4e81fb 0x39a4663854f131d 0x23ea45ec4db0eea 0x25ac4008c1f18ce) (w 0x2d3e6588726935f 0x2f4743838f058a 0x39dc2648e52976f 0x25ac41d897312ea)))) (q (q (q (w 0x229438d891698cf 0x319c2a788711222 0x37c4204471b8d8a 0x136c18f871b046a) (w 0x2f4743838f16b6 0x252c3608bcb0d76 0x39ac16286bf176e 0x153c62649178d76)) (q (w 0x22a443a890d0d16 0x16325dbc92d1252 0x164468384b70ffe 0xebc405897312ea) (w 0x2acc13d862106ea 0x22f44d7884b0232 0x136c5db864b12d6 0x1afc35d80bd16b6))) (q (q (w 0x8ec3608bcb0d8a 0xc1c20183bf1b36 0x202e743838f122e 0x307c4848dd71001) (w 0x39ac40548bd90fe 0x39ac38d480b8d76 0x245c6cd880b1296 0xb145ad86bb0d82)) (q (w 0xe3c5e580bd09b6 0x1002405c6bf1d0e 0x202a484c3d30462 0x202c106877f1c0e) (w 0x1dfe05e8e87071e 0x1c1a0a0c1410019 0x2d3c70a8e8f0d6a 0xf546b182c50d76))))) (q (q (q (q (w 0x25ea405c0bd0efe 0x8f418386bb0d6a 0x1dfc1ea8d631016 0xc14393480b817a) (w 0xb146b1880b0602 0x18f422e877f017a 0x36144b940bd9186 0x101222ecd071bba)) (q (w 0x18f611382f11c62 0x36aa393cd851329 0x25d43bfcda90b4a 0x1694684480b92e6) (w 0x15944058e411c92 0x22ba48bc96b1002 0x217430086c71a2a 0x20ec72684b7108e))) (q (q (w 0x245c22e897312ea 0x361457c8e2312d6 0x1ad431e836d0aca 0x2f435d86bf0d82) (w 0x22542a8891088bb 0x219426488ac8c7b 0x12dc2598d0490bb 0x341442a8974915f)) (q (w 0x245e0ce8a0690ab 0x26564758dff11d1 0x26be444855111d5 0x281e4ba8b5710b9) (w 0x15d643f85751275 0xb144a58a07940e 0x15444524ab39bba 0x361455948a59102)))) (q (q (q (w 0x305c4814ab38aca 0x3a4c6398417001a 0x278c492853910ee 0x1c5c42d873d1356) (w 0x36144a58e231c3e 0x5341b682c51266 0xdd435a81190292 0x2ecc19986bf04ea)) (q (w 0x89c63282f10812 0x1aec22e80bd058a 0x15747498862829b 0x254e4a989550e7a) (w 0x12447b8e3f1b3d 0x228447a88f30d6a 0x255602488f910da 0x2d3e43f8a631275))) (q (q (w 0x2d6e3778d171265 0x319c49989530e2d 0x255441486bf0d6a 0x1aec711814d0aca) (w 0x2d3a0a6c2c508ba 0xb144a5893b17fa 0x24ee04e8ca488bb 0x2eaa4a9c09d1829)) (q (w 0x290c00649558292 0x8b45a7cc6512aa 0x23b25d9c0bd029a 0x166e47588a10b36) (w 0x2f2e72e85bf1cb5 0x166c47a4c1592e6 0x5f460a804911f2 0x254c1038d0715c6)))))) (q (q (q (q (q (w 0x50c006809d1276 0x252c1a3893306ea 0xefc180830907d2 0x10142048d8504c2) (w 0x3a4436086b50d7e 0x255435d8e231766 0x2f4162814d045a 0xdd40148b50829b)) (q (w 0x1afc63e84090666 0x8ac09e820918ca 0x102406d89c4868f 0x8ac35d8347080a) (w 0x13bc006459b827a 0xd1c74886bf04c2 0x1ac2cd82290d76 0x8ac09e82050412))) (q (q (w 0x53605e82c5029a 0x334069845b009d 0x81c0328df1009f 0x1b321a3c00d013a) (w 0x20ec72684b7197a 0x13be4b5897312ea 0x23dc450868b0bbd 0x12444488f911ea)) (q (w 0x2f411387268b37 0x5341c783910d76 0xf8452945df8d82 0xe341c58b4092a7) (w 0xe4435d8726938b 0x14b2393c14d071e 0x6741038063185e 0x2712529cc65001a)))) (q (q (q (w 0x1c9e393814d0bbe 0x2bbc10281a110a9 0x1245598a530292 0x3614393894b1a26) (w 0xb142ef86bf0d82 0xe3c1c58377017a 0x388c0a6838d0722 0x227c2cd45df8d76)) (q (w 0xb04535459b8092 0xc2435f8b4f154a 0x5341c68391177e 0x1c9e05e85df045a) (w 0x2156116895514a5 0x341c0558dcd1829 0x50c61b81af0412 0x21542cd822d1c46))) (q (q (w 0xe2c1c685df0e4e 0xe3c6c28377017a 0xd1c35d814d0722 0xe342ef822d12aa) (w 0x5341c780bd0716 0x2c4105414d8d82 0x14e460e8a5c868f 0x1fac48785df9a6e)) (q (w 0x327a393c5d91002 0xb0c0f444898912 0x21561ac8dba83d3 0xea21d3c049074d) (w 0x1241d543a98092 0xe9602483a48757 0x2c1a1fbc04907ed 0xd3440a45c98b92))))) (q (q (q (q (w 0x1ede2dd87b6902b 0x37aa44fc5c11c39 0x89452149c58096 0x290e0248bda844b) (w 0x2fca529c64d18e5 0x1c745784aa587e6 0x197638f865c9567 0x3142578c71f1d25)) (q (w 0x8fc2e24b078db2 0x2d3e0588da08b8b 0x258a0a7c221029d 0x172c66d49638442) (w 0x36e1a680da96a3 0x2d32388c6450e21 0x172c4f34b4d87e6 0x21262dd88488b97))) (q (q (w 0x2d823cac3f10f29 0x1c4c32949e78092 0x259639089648ca7 0x29422e0c5c1134d) (w 0x1c8c61649a78092 0x170e2e18a3a94a3 0x289200bc213002d 0x16ec5634a258e3a)) (q (w 0x17362e68cd09477 0x3662563c0491881 0x16ec3f74b618b7a 0x247e326891e8fdf) (w 0x307a5d9c3db188d 0xfcc46d45bd8b7a 0x295e0248a5691b7 0x19725edc3f1195d)))) (q (q (q (w 0xfcc5c0465d8c86 0x2fce38e8d269703 0x194a388c7230e21 0xe2c31a46538e16) (w 0x269e57c89a68c6b 0x28ea2ddc5bb1449 0xfd42e64a258426 0x2dfc68387268b9b)) (q (w 0x1d457c84b51016 0x9043c8800d1cd6 0xef41dc83fd079e 0x83435f837306e2) (w 0x1ad46c2822d044e 0x7fc08c822b0d76 0x2f40a1814903f6 0xee21b8c14d1962))) (q (q (w 0x7ec1b883fb06ce 0x39e21b3c0bd029a 0x247c48343719962 0x1c9e25e84a286e7) (w 0x1dfe2ee877f0bb1 0x2bca3c8c06f16fd 0x2a4428284130c82 0xc9c3c8800d016e)) (q (w 0x2cb41dd83bd07fa 0xb1435d81b50416 0x32c41b380bd045a 0x4040ea4641829a) (w 0x1a2c6fe89049017 0xdcc5db88bd0dde 0x27fc6ec88010fbe 0x341c67b85d91006))))))) (q (q (q (q (q (q (w 0xef41938a9f15f2 0x82c1b883bf165a 0x32c41b3822d0d7e 0x361410682270c82) (w 0xb140a686bb0d6a 0x9021b8c0bd0456 0x3044201425584aa 0x9541ba46419962)) (q (w 0xc7c32083af001a 0x32c41b881b1035a 0xd9c05e82c5029a 0xd9e20884dc84ab) (w 0xfec0a683690771 0x37f416c437184aa 0x341c45183731a5e 0x2b0460c437395f2))) (q (q (w 0x2be44b983731942 0x176429788010fbe 0x341c2da85090222 0x6d40d881ad19ee) (w 0x1aa41b8817d03fa 0x1afc12a83770716 0x15ac1168227041a 0x53435d86b51b0a)) (q (w 0x44636080bd0456 0x101420483cf1821 0x4445da8d2b176a 0x2dfc0064111829a) (w 0x390c2514255947a 0x345bf84651202 0x53408886bb1a0a 0x36143bf88010fbe)))) (q (q (q (w 0x89c116822b0d6a 0x2f40a18149041a 0x23fc293896686e3 0x39ac5ad43739206) (w 0x128e2648e76875f 0xb94497893303b2 0x255c1d783bf0806 0x200c402873d13fe)) (q (w 0x341c68f81d9900e 0x137622e82c51296 0x13744a5825506e1 0x1ad41158d850d7e) (w 0x89c11682c50d76 0x5240a68111041a 0x2f5a0a4c0bd0286 0x2a44282851f0826))) (q (q (w 0x1e4400680b704ab 0x2c3f080be86e3 0x52410583710012 0x8b4113820d09ba) (w 0xb140a681110d76 0x2f411586b51b0a 0x76422e41498d7e 0x83435a8d850bb2)) (q (w 0x341c35d822b045a 0x89c0a68149036a 0xb140888829017a 0x132443b41498d7e) (w 0x24d46cf893083b3 0x21dc49789331156 0xb144148e6b140e 0x89c10683719b0a))))) (q (q (q (q (w 0x44435d822b045a 0x5260a48391017a 0xebc6ec8c31127d 0x34c43f589ff077e) (w 0x2e6c40088030636 0x4f46c28a071a3e 0x81c10280270232 0x341c73582c51052)) (q (w 0x24dc578893c89bb 0x243c52e84ed10f6 0x341c7358a070636 0x361468f88070e7a) (w 0x2d1435f82c51052 0x36145038d1f0636 0x39ac16281111052 0xefc20245279a0e))) (q (q (w 0x1afc088845d075e 0x44468f880313fe 0x8400643af9a0e 0x8241d7854902f2) (w 0x6c40d68527027a 0x53405e84dd02fa 0x2cb21d7c1490222 0x81c20083bb0562)) (q (w 0x3222ec19f07a6 0x81461b80270f22 0x2b1226ec1b5040e 0x8240d8800d0042) (w 0x159409e8a1f040a 0xb1422e84dd075e 0x1ad40a4814d017a 0x81404e8b9a875f)))) (q (q (q (w 0x25545158955040e 0x53405e83af08bb 0xdc21d7c6bb0292 0xaec18543718aca) (w 0xf4c632852d080e 0xe3c1c5838d033e 0xe4408882c506e2 0x5340a483af071e)) (q (w 0x53405e845d017a 0xac420341118292 0x44469583d10652 0x1b040a68149075e) (w 0x1c1c15e8de88223 0x358c16283d5063e 0x21f20a4c6b50222 0x21ec438887319d2))) (q (q (w 0x24446ca88ac829b 0x372a15dc937123a 0x25d44c4885d0992 0xda41db431f92e6) (w 0xda63838329993a 0x5241c6838b0722 0x25ea0a4c11107aa 0xdb44b943719c2a)) (q (w 0x1afc57c85291bce 0x1b1c5608bba875f 0x1f7c4ab88f7132a 0x25cc40088050092) (w 0x1bec2c886890bb2 0x50c190445d8dfe 0x2d3c19c800d04c2 0x200402487df132a)))))) (q (q (q (q (q (w 0xc8616285d912e6 0x141419c81430879 0x16442c58b0d17b2 0x117431b84150642) (w 0x2be41d78b9f0482 0xdc471986bf060e 0x8b4113820d058a 0x100c05e822b1b0a)) (q (w 0x50e0a48de70222 0x1bf218fce35063d 0x2942190c5910d56 0x21b4175843d8c06) (w 0x117647988ef11ee 0xc7c26ec0490d7e 0x23dc578886c8a4f 0x12439e88f311de))) (q (q (w 0x14be2ec8973100e 0x34144e7863f0a41 0x162c22e804912ea 0x20a46f3852f0b22) (w 0x20a429386bf058a 0x14a44b9445d858a 0x2be46f38d8506da 0x14dc48745218d7e)) (q (w 0x13ec19983750232 0x19bc13d8621082a 0x12dc582858b09c2 0x216c4ba859113c6) (w 0x1484478804912e6 0x379c1fe86bf15f2 0x50c1ef83e308ba 0x89c116822b1b0a)))) (q (q (q (w 0x4440a4820d017a 0x50c1f183df0482 0x2e7c19041438222 0x20a41b6831f12e6) (w 0x902190cde7058a 0xfec19084fb8b8a 0x4440a1838d0716 0x8b4113820d0292)) (q (w 0x50e05e822b1b0a 0x6bc199879b0019 0x8f429383218366 0x22ba199c2c51052) (w 0x1afc1ba82610062 0x25d40d785911cfe 0xccc26e831f12e6 0x4441628de71052))) (q (q (w 0x8b4113820d0292 0x7f40fd822b1b0a 0x1bf2130c0bd0286 0x16444ab86bf1c06) (w 0x20a41b6897310b6 0x52408882c51bce 0x2f41158d85041a 0x98613083fb06ee)) (q (w 0x83411e83210a41 0x50c0fd822b044e 0xeba190c149017a 0x8ac6c28227041a) (w 0x365a1d7c149017a 0x13764fc86fd160a 0x265447487df1305 0x21b400684dd0672))))) (q (q (q (q (w 0x1a9c19c8bd88a43 0x1bf4582800d09ba 0x148402489730b22 0x6bc35f824107be) (w 0x8b410683af0366 0x2f40a1822b1b0a 0x98471981491bce 0x13ea0a1c3210222)) (q (w 0x50c1c6838b07f6 0x50e08882611cbe 0x20a40a48bc90a4d 0x102405e826d058a) (w 0x50c20283e307be 0x3ac0e142618222 0x814104817500d6 0x9842a48d85027a))) (q (q (w 0x2f413681430292 0xe1419942618222 0xc1422e81b3035e 0x102405e826d0292) (w 0x9840a1840507c6 0xf8c1ef82410222 0x9860888143080a 0x15246c2813d0ef5)) (q (w 0x76c73f43218812 0x4f4102837501d6 0x9d413f856513e2 0xf7c204826d060a) (w 0xc841308241080a 0x2f420283df07c6 0xb140a481430222 0x25cc2c88e0484c3)))) (q (q (q (w 0xb144148de706da 0x884444427f9b0a 0xdc4203432190da 0x32199c56507ca) (w 0x39141994339844a 0xe341c5838f04fe 0x44405e82c504c2 0x2fc205ec1430292)) (q (w 0x2f44d8838d0716 0x12d205ec1110286 0x2f2088c4b314f2 0x344449240bd8d6a) (w 0x24cc43b892f1126 0x52625e89008287 0x2f2130c38b112d 0x101a05ec6c10d76))) (q (q (w 0xe346b1427f9d1e 0xdc650c88c08667 0x327415b8de90665 0xcce1ea87071616) (w 0x17221c2c1231679 0xe2c54a43af9356 0x13ee6bc88ea88bb 0x2ff2290c3270f5d)) (q (w 0x2192293caa715ee 0x8444414215842a 0x84410782148423 0x14be17c88d2842b) (w 0x15ae32e895912cd 0x1fac4ff85df1bb1 0x39ac71e88011006 0x2b407a8a911aee)))))))) (q (q (q (q (q (q (q (w 0x83411b8d8502a2 0x1dd466481ff0232 0x4646ad81ff1186 0xeb41e983b106ea) (w 0x2bfc16e8087053e 0x834469824f14de 0xefc66f8e6b0476 0x2f435f852f0806)) (q (w 0xdbc1da452f871a 0xdd41d9820a86df 0xb5414c82d7173a 0x2db40fd836e8b6b) (w 0x1c5467982e304ae 0x319c1b683ff0b6a 0x8b466f8e6b041a 0xdbe1158d85044e))) (q (q (w 0x2d41da83270019 0xa5416f80af03fa 0x16d41b68c668b6b 0x8341b784031a52) (w 0x39ac05e88d30a5e 0x3614113822d19be 0x4dc411436f8456 0xbcc2fa413786ea)) (q (w 0xb5414c81368b8b 0x23d209bc5c5076e 0x228447688eb0846 0x24cc02488c3026e) (w 0x8dc499871b1a0e 0xffc66f8e6b041a 0x3284088413785fa 0x24c017811186e6)))) (q (q (q (w 0x3c40a681f102a2 0xdd408c83b902fa 0x361416a829905ae 0x255c2fa83b71186) (w 0x17644068805130a 0x24c088414d9b0a 0x20144c2895703e2 0xbc45785dd101a)) (q (w 0xee40be80f102a2 0xa6416b83750232 0x532088c3b705aa 0x4446e7414d9bc6) (w 0x5344b985f51ae2 0x4466c28cdf1cd6 0x373c44789911239 0x25cc2ba87d11002))) (q (q (w 0x444478804912d6 0x24cc6c28cdf1cd6 0xffc17e81370462 0x170a088c20d05e6) (w 0x200418d82d90fbe 0x176469782bb0976 0x5f44b98cdf1146 0x2940068327076a)) (q (w 0xb7c04380ad013e 0x337c735820d052a 0x39ba04fcd0706ee 0x27c1b683350a4e) (w 0xddc66f8e6b041a 0x1fba04fcd071b0a 0x231c44c89210246 0x34a404f893d122a))))) (q (q (q (q (w 0x36141068d07046e 0x1a2c494409f871e 0x34b431184ab125a 0x1a2c25041379a5e) (w 0x25944ab86cd17fa 0x20242db84c9100a 0x2d0a09bc1371b9e 0x39ac09b85750fa2)) (q (w 0x165c69b413799be 0x248427681230fa2 0x24544a088c71132 0x27c1198137127a) (w 0x100c1bb838f1b0a 0x14bc106836f0222 0x27e66f80bd11a6 0xa6416b8b9d145d))) (q (q (w 0x1c6c02488f11722 0x337c735820d046e 0x6ac2fa83b88223 0x225209bc04911e2) (w 0x128c48888c51cc2 0x25d441d84b71a0a 0x444113813712d6 0x337c735820d1b0a)) (q (w 0x502088c2fd05e6 0xee41ba8299036e 0x9042fa863514ea 0x234c478840305e6) (w 0x4dc024871a826f 0x14bc1068111166a 0xbf404f8cdf1cd6 0x24cc05e88d30806)))) (q (q (q (w 0x166c2da82408223 0x39ac10682370e36 0x358209bc37719be 0x5360248d130356) (w 0x25d4737883b0945 0x83409b814d12d6 0x36141bb8cdf1cd6 0x2af46ab82de826f)) (q (w 0xddc2cd8d29052a 0x2004738414d871e 0x4dc119814d12d6 0xddc66f8e6b041a) (w 0xe3c6c283ff0716 0x5360528236826f 0xeec0dc81ab001a 0xa5455e8b9105be))) (q (q (w 0x393411984a28577 0x290c4b989751076 0x90415d88f70092 0x361409b893d1272) (w 0x4441c583ff071e 0x14bc1068cdf013e 0x1afc73580bd11a6 0x23bc21e886c813f)) (q (w 0x446024871311e6 0x44409bc54f11d5 0x192448141118092 0x128215dc943124e) (w 0x2b9216ccaa70a4e 0x367c45043278306 0x23e447a88f310da 0x39ac514871b0092)))))) (q (q (q (q (q (w 0x24cc19acd8519be 0x834113822b045a 0x226c19388f886df 0x357c498868b159e) (w 0x387c07e8e6b1ce6 0x262c3b9883b1b0a 0x337c1b6896b124a 0x8d438d40fd9cd6)) (q (w 0x39ac106836d01fa 0xdbc5148c7919be 0x27c29786bf1266 0x23141c288ac813f) (w 0x7f41da40fd912a 0xadc16e82df06ca 0xbfc1c58a6b0482 0xc9e46984631472))) (q (q (w 0xbfc1c5832914d5 0x2f419388d31c72 0x3512193c09f08c6 0x2e8c1da4329871e) (w 0xb7419383650a42 0xe2c5358241056e 0x118c4698a3905fe 0xc9e05e809f0652)) (q (w 0x1b2c42189a90efd 0x24cc49889350d16 0x834113822d12c2 0x192453843659b0a) (w 0x21144c281f51c96 0x13bc36688c30fc6 0x24cc0a38e231b0a 0x2b4064866f0c02)))) (q (q (q (w 0x21c17f820d046e 0x218c62a898c86df 0x1bac4468123025e 0x27fc4d481f703ea) (w 0x211441e8843130a 0x24d4487868b0d96 0x24cc71188c31262 0xd940a3836f0466)) (q (w 0xadc16e82df010e 0xe2c53582410c56 0x234c51c82ff06ee 0x3614231820d064e) (w 0x1afc05e809f0652 0xb740ff811e864f 0xfec514824f14de 0x1dac49a411f87fa))) (q (q (w 0x54407a81f71aee 0x19b41ba862b0232 0x29446183ad0762 0x39ac16e80870192) (w 0x8dc514824f14de 0x2f4469811f028e 0xfec1df809f041a 0x29619383d307fa)) (q (w 0xeb41ba8d5b1991 0x28a412782dd15fe 0x2941fe83fb11a6 0x29aa052c327017a) (w 0x29ac160811f9376 0xfec0528a7b07fa 0x2f0a04fc09f064e 0x7fe1208151849e))))) (q (q (q (q (w 0xff404f83dd07c2 0x2f405288d30d7e 0x2ba4202409f864e 0x1022052c2f91452) (w 0x2944bf84071226 0x29605e809f11a6 0x101449985650669 0x93e17e82f915d2)) (q (w 0x24cc71181110e35 0x36c09e8c8f19be 0x93c1c7840507d2 0xb9417e82f30d7e) (w 0x106c16c893281b7 0x36142cd8e2319be 0xddc1c782b313a2 0x25fc203840907d2))) (q (q (w 0x2ba45d740db81b6 0x204417982f901b6 0x2f446980a501b6 0x25fc12040a5813e) (w 0x395446982ff01b7 0x101c2fc88d2827b 0x27c052813d0606 0x21da04fc6bb017a)) (q (w 0x39f2052c92515fa 0xe14460413d8c86 0x243447788911152 0x244407e88f2849f) (w 0x22c41c288c681fb 0xb6648a889911ee 0x2f0a193c3e113e9 0x2f4469427b84f6)))) (q (q (q (w 0x249c17588748653 0x27e360809e866b 0x21d21b2cd170d91 0x8c4119889116fa) (w 0xdce27e858686df 0xe161e48183074d 0xed6203845d12f5 0xccc64e81fd05bd)) (q (w 0x358c6d8838d0e0e 0x7ec1ba433387aa 0x25ec2fa8a5f0c6a 0xccc1ff82f305f2) (w 0x15ac499433387aa 0xdbc49343e9925e 0x1bfc31583e91256 0x337c6c2823703ae))) (q (q (w 0x39ec34482fd05ca 0xa64199814107aa 0x18d41ba80f114ea 0x17d44bd8a5f07fe) (w 0xf5419482f905e6 0xe341b44141813e 0xf540a08d631b62 0xf5436083b5013e)) (q (w 0x340c6d94141813e 0x502199c46305fe 0xf5419483330d76 0x86c4334141813e) (w 0x84610a8211113a 0x446024811111ed 0x8561308a230811 0xbb417783830e5d))))))) (q (q (q (q (q (q (w 0x23cc477888910da 0x1241fb811111ee 0x82c12b89da8223 0x2d3c05d8ae7173a) (w 0x379c18f89751a0a 0x8b41158d850222 0x7b41628359041a 0x337c04f826d0652)) (q (w 0xca404f82150282 0x8b40a141118d76 0x2854088838f06ee 0x27c088838b071a) (w 0xbe40a841118652 0x5460a0836c8287 0x21c44338e6110c5 0x25d42db84b71a0a))) (q (q (w 0x361466f898b1352 0x48c4c78d04842b 0x2444462889512ea 0x379c0a88d85042a) (w 0x504088820d19be 0xf7c17e8402842b 0x363c0a18241042a 0x8560a08329013e)) (q (w 0x34142c888471751 0x25d42ec831f096e 0x379c66f898b1352 0x363c0a1824107be) (w 0x95e0a08329013e 0xbb62a78c6f1219 0x4ac6e980890e69 0x227c5b081f5025e)))) (q (q (q (w 0x231c43e854d0306 0x22648a88f71162 0x2242a782ed1221 0x9041ef840305ca) (w 0x85411a823104ae 0x26a43b9820d0222 0x54438b873d1316 0x363c0a18cdf1bce)) (q (w 0x2260a08329013e 0x3f416c813d049d 0x4f42db887481fb 0x4ae6c2898b1352) (w 0x1a3c4ba84c31391 0x21e4304860b1596 0x2a9c0958927126e 0x361442d895715a2))) (q (q (w 0x24e42db887c8257 0xa8c07e82330256 0x1dcc1068d850482 0xe3c1c6898b1352) (w 0x54404483770716 0x4440a08cdf1bce 0x24e42a789108113 0x44609b88f681fb)) (q (w 0x902044c6bb0111 0xbe4204412b8286 0x27dc6c18240825f 0x27c04482610652) (w 0x4de2cc89208113 0x224a044c6c10111 0x90c57341438456 0x340c6d2812a82a3))))) (q (q (q (q (w 0x504044832905fe 0xf8c5754089813e 0x22635f8088813f 0xb7a095c9db040d) (w 0xad4027414180ea 0x2a45a3404f85be 0x165c3df8bf2842b 0x95e2cc87ee849f)) (q (w 0x206a130c19f0ad9 0x163c2c684e10b22 0x8be11781e085b3 0x1052176c5ad0b15) (w 0x122c466431f909e 0xca642b84ad081e 0xc7e20984cb063d 0x5da199c68b0ff9))) (q (q (w 0x12b21b4c45108aa 0x1924480436f9582 0x1ac5714375924a 0x134c612438380e6) (w 0xed605c8ae6871f 0xb84171827d199d 0xd1e0d9834687d3 0xfde51189f30481)) (q (w 0xfee00581b916fd 0x106e209848b179d 0xc52211c4ff1625 0x40c3e7431590aa) (w 0x468c443d82ce 0x11460a58baa8003 0x102222ac13b15dd 0x4046b9445d84ee)))) (q (q (q (w 0x3182250c16302ca 0x11d425a44a38532 0x13fe3578a8689df 0x24ba077c0ef0229) (w 0x65c2bd41158c8a 0x148659987f70196 0xbc2293c2850481 0x123440742f1872a)) (q (w 0x14be08a8900891b 0x9022b5c09d0019 0xe64097456d8736 0x32c4f081f28aeb) (w 0x16d62078c068b37 0x241a290c6df0a41 0x1c7c46245c38e42 0x366c12045c5918e))) (q (q (w 0x8ce1198ad48b93 0x21aa2efc305192d 0x333a2fcc8750492 0x8ec7414609864a) (w 0x188e0d38c348c17 0x18261dd86090771 0x2a3a31ac9931585 0x89c1304641833e)) (q (w 0xdac311426187a6 0x39642524623834e 0x67c69246438196 0x1aa61cc89088d4f) (w 0x1afe493824911c5 0x1d1a38ac28b1615 0x1c6e1ea8d3d1cf6 0x176a3a3c0cb15f5)))))) (q (q (q (q (q (w 0x33ac4e645db8196 0x1dae1ea8a3905fe 0x7ca17bc0cb05ed 0x32c0fb41f38196) (w 0x14d6065853483ef 0x17622eec0cb0bb9 0x32c0fa45d98196 0x7c606581f083eb)) (q (w 0x26420fcc0cb03f1 0x32c2be477b8196 0x15ee065857a8afb 0x175a2bcc0cb0af1) (w 0x32c2ea45d78196 0x14e606585388bab 0x14da29dc0cb0a75 0x32c25245378196))) (q (q (w 0x1dd60658774894b 0x2c923bfc0cb14d1 0x32c4b947918196 0x16de06585b68f37) (w 0x2cf23d7c0cb15ed 0x32c59f47bf8196 0x1f8e0658b648fc3 0x25c23fbc0cb12d5)) (q (w 0x32c3bb47fd8196 0x2026065885a8eef 0x262a407c0cb16a9 0x32c38b48118196) (w 0x206e06588408e2f 0x2e32411c0cb13cd 0x32c5c7483d8196 0x211e0658bbc9083)))) (q (q (q (w 0x3032427c0cb12e9 0x32c4b248558196 0x1cfe065873e90af 0x2a9242dc0cb1abd) (w 0x32c426485d8196 0x21960658a50909b 0x15a243dc0cb12dd 0x32c65545698196)) (q (w 0x1e560658794911b 0x2b1a2bbc0cb0aed 0x32c72748978196 0x22be0658e3c9147) (w 0x30e22b9c0cb0ae5 0x32c68d48bd8196 0x2f606580bc919b 0x4f2474c0cb14c5))) (q (q (w 0x32c169413d8196 0x1c9e065872685a7 0x35ba475c0cb19b1 0x32c55348f58196) (w 0x24160658b5691f3 0x222484c0cb1829 0x32c19940898196 0x93e065824e8667)) (q (w 0x3752488c0cb1715 0x32c6e349138196 0xb6606582d8923f 0x1dfa065c0cb18e1) (w 0x14e2494c0910492 0xc5445b492d8fe2 0xbfc4694315865e 0x24de4f2853a865f))))) (q (q (q (q (w 0x23ec46c8b511175 0x23045a888de9177 0x2d4444348fb921a 0xa413148879106) (w 0x1db4525857a8053 0xb7423f82de921b 0xf541ca8a8688ff 0xe54667493f9ac6)) (q (w 0x24fe6b18d69127e 0x7da4a0c09303ed 0x156c3e749438122 0x60c0fa45578aae) (w 0x16062c081f68ab7 0x12ec4a788010bb9 0x3943e2491f923e 0x3743e249558a1e))) (q (q (w 0x3740f945198a32 0x385a06ec11b02c6 0x1dda08dc30916be 0x203a0fcc1f9130a) (w 0x2c6de495993fe 0x1fcc4c281f692c3 0x25ae00d895492cb 0x10e62a386bd0871)) (q (w 0x12ec2ee8a470949 0x1a6c3d0831c92df 0x25c611582048f43 0x136c32382eb1299) (w 0x308c25a44db83da 0x6dc07a8a90929b 0x25d658f824092e7 0x15e63f68a4b0af1)))) (q (q (q (w 0x154447589fd0a71 0x291c393497b8e12 0x1c4c38484bd0bb6 0x260e24484ae8e4f) (w 0x262e18b81831699 0x14121a6c34d0df9 0x356c105498d996a 0x34403481e8931f)) (q (w 0x2cc6dc40698962 0x34614d829f000e 0x1b4a0f4ccf9150d 0x279429b4397872e) (w 0xa7403a83fa9323 0x1a1c2f38c6a87f7 0xab415483a88bcf 0x14dc4f281f28553))) (q (q (w 0x2fd42c684e102fa 0xfec14d42ad8916 0xfee04881f48537 0x269c477879511ad) (w 0x269e4df83a8932b 0x1c5a277c00709dd 0x48c29b49ab8e7a 0x32b440741238aa6)) (q (w 0x21760c2885c9363 0x19b24ddc3d30465 0x165c2ec49c989a6 0x274630d866e939f) (w 0xa541e882f319cd 0x10de015843693b7 0xa616f802905b9 0x176a4f0c0fb0661))))))))) (q (q (q (q (q (q (q (q (w 0xadc38349e78992 0x34d40f449f183d2 0x17724f9c2b1057a 0x16642be49f58976) (w 0x279c66e865e940f 0x18ac0df4a198992 0xd2c2b6895a945f 0x34f22b6c2951a7a)) (q (w 0x17fa51dc23f0d4a 0x12a6170866f0952 0x290e1eb8b390df5 0x10da523ccb30e0d) (w 0x274417085ff089e 0x2a2221bc61b04a6 0xb82528c66b16e6 0x1f0605d8be30f82))) (q (q (w 0x29762ff8c290965 0x33e252fc0ab0965 0x20841db4a639ace 0x192c4c348218772) (w 0x294667e8a50930f 0x1bc2534c3931471 0x382c168495992b2 0x29c625b85da94df)) (q (w 0x29d62a5854d0f9d 0x29e62038d330809 0x29ee35b85e90bfd 0x2a3e38e85a50e7d) (w 0x2ec63085fd05c5 0x281e0c78a06954b 0x2042553c2fb166d 0x192420e892d925a)))) (q (q (q (w 0x2b1e17f82e0957b 0x19144884acf84b6 0x17743a588069223 0x131c50840c38186) (w 0xf3439744c78986 0x1ad4044474b8796 0x55c276857895a3 0xee4356858a82af)) (q (w 0x15e635786830d02 0x1bde16086f7164d 0x29aa574cb6f0eed 0x208a575c23b0c72) (w 0x10bc2ff4823862e 0x218c1c0887c885f 0x14e44ef8a5695e7 0x14042bc85e693bf))) (q (q (w 0x127c29c4af7836e 0x35c0318084893f 0x20ac548408581aa 0x1f5206ac00b036e) (w 0x2aec53c47d581e2 0xf6c1dd822704da 0x3dc6e843db833e 0x10141a28a789057)) (q (w 0x5d422f87e695f7 0x12ec3f0445f82e2 0x1f9e048877e8fc3 0x195a06bc23501ad) (w 0x29da57ec131126e 0x19fc29b4a77928a 0x1e6c4e085368cff 0x24724e0c80913c6))))) (q (q (q (q (w 0x25a42ec4b058fde 0x2c7e115840892d3 0x2c9631e84bb1b0d 0x1c5c39e80a5125d) (w 0x180c43240a599be 0x2cce6f780bc964f 0x28ea59ec04b1bd9 0x186c53d4a3b87be)) (q (w 0x35040fc4b3f84a6 0x49c4bd41f983da 0x8b417f8c9892f7 0xbc0188aef05c2) (w 0x161c0d981af001a 0x2d0e05d89510b1e 0x8ac44489af1a9d 0xbc4878aef041a))) (q (q (w 0x2fdc0d9800d0866 0x26be20b87090092 0x6d41158545146d 0x2d0c65a89af083e) (w 0x20fc25b895106b2 0x49c29c45458176 0x32e25a1c551135f 0x2d1e01782991b3a)) (q (w 0x10ec59886b11afd 0x2d1c0068145121e 0x2ec3848119005e 0x107c115820d082e) (w 0x224a5a3c8c306b2 0x176c40087eb1686 0x199464c86ff1a0e 0xb8c17083b105fe)))) (q (q (q (w 0x342198031121e 0x2d1c1058a35035a 0x105c05d89490e12 0x151441f84b712a2) (w 0x8ac113822d041a 0x15164618359083e 0xbc07983fd18bd 0x2d1e5cc8402907f)) (q (w 0x2d3e16f8a29052a 0x29422a2c54506d9 0x3cc53e8a291782 0x25342438a970b72) (w 0x2a5a5aac0bb18d2 0x18244c6856d0b72 0xbfc17c8a7d0772 0x356c171894d090e))) (q (q (w 0x52c3c9802f07da 0x8b405d80f3000e 0x204a079c1fb044e 0xff407943ed94ce) (w 0x25ec49140f387da 0x36d21f6c8a7111e 0x2ec0fd8be3107e 0x2d54129843a8f27)) (q (w 0x2c4c2dc84111452 0xf54170879308de 0x51407a87d507fa 0x7ec07980090016) (w 0x107c113822d0176 0x102c44a40f386b2 0x20045a1888110c6 0x15f43fc89b913c6)))))) (q (q (q (q (q (w 0x2dc4683870f07da 0xbfc24484750916 0x10cc018890f05c2 0x107c1068465082e) (w 0x344a6817d06b2 0x82c51a81b5035a 0x8b4113822b01e6 0x3ce05d8359083e)) (q (w 0x2ec4d280f10411 0x1514079836c86b3 0x3ce69089011186 0x234c50787090179) (w 0x3ce07988e0817b 0x2b421c1c0070705 0x3ce07983ed8e12 0x8b417e89611349))) (q (q (w 0xfb61f68d428a8b 0x34f2079c0f303da 0x19942d841ed8696 0x1c122d8c9490962) (w 0x16c42448b710916 0xb84511834b0772 0x1e4e1ea89db1a7a 0x1fe625a84870965)) (q (w 0x222409ce2715a1 0x2ccc469483f9aea 0x263635a883e92f7 0x25ec0258b3d0111) (w 0x1aec6f5497b9026 0xe3404482411aea 0x369a1c6c38b0722 0xbfc1c6898d1b1e)))) (q (q (q (w 0x8f411d81fe871b 0x204c4bd82ff071a 0xe2c51c8ad883ff 0x44c1dc824100e2) (w 0xf544e284630bea 0x1ad440981ff107e 0x8fc67f41ff8d76 0x11cc03a8bcc8717)) (q (w 0x10a452e40d581aa 0x18642c780d5099e 0x3562f486c317a6 0xf5449f8a470805) (w 0x1c141c5863e871b 0x10cc23784b48723 0x15b41dc44298172 0x1762231c3d51616))) (q (q (w 0x2dc10545f58a9e 0x104427b8c908e0b 0x6d438282549027 0x48c29b88c30232) (w 0x243c6c0890b0ce6 0x24c46f38ab70e06 0xf5473541239126 0x28c45c446739bce)) (q (w 0x29c26689828e0b 0x10b454d40a78856 0x4840988893121e 0x1bea215c8e10232) (w 0x10b61dc83911926 0x162a3eac7d50415 0x2a9a41fc3b913c2 0x100c4ad8399029a))))) (q (q (q (q (w 0x3414e8a230736 0x6dc0da81ab0372 0x29e415b8c9d107e 0x1c120a6cb71150e) (w 0x10a443b8901097e 0x834461800d0836 0x24bc1c882e505fa 0x5f40db81b50372)) (q (w 0x208451c8d63080a 0x8fc1a583510772 0x2dc439d862b029a 0x2adc385870f0e06) (w 0x379c0ff86731cd6 0x48c2298546829b 0x19bc6ad8df506ee 0x194451c876b05fe))) (q (q (w 0x12dc3398d390722 0x1dbc4f189570b82 0x253c40085d90a92 0x27e4677842b03e6) (w 0x6dc0dc800d0b56 0x84c0be870f03fe 0x22ac6f381b51186 0x2adc0a685910b5a)) (q (w 0x3412091c7031cd6 0xbfc16b82fd0b62 0x44c4108123071a 0x10ac2e085830ce6) (w 0x342d589f919de 0x1c3c0ff81b70372 0x6d446182130b22 0x5342d688ab1bce)))) (q (q (q (w 0x5f43818ab71cd6 0x21dc5b381488247 0xd1463b8d630612 0x170425b81231926) (w 0x230c006842b0426 0x6d40dc8cef0b06 0x1c3c381817d036e 0x16ac2c881ff1bce)) (q (w 0x5342d688ab13f2 0x52611f8ab71cd6 0x12f44c38a2d0bb5 0x2c5c35e8901124a) (w 0x354469829d165a 0x83402a804b10ee 0x101421682e50612 0x2aec14583231ac6))) (q (q (w 0x8fc0a48b0b0772 0x2384339870f0e06 0x16ac2c88de703fe 0x2adc0a685a913f2) (w 0x2b0433740d59cd6 0xe4464e8c3f0c42 0x19ec3678bfa8293 0x1c1c30e8463053a)) (q (w 0x1b9c2398149037e 0x16ac1dc83310016 0x2adc0a685a913f2 0x3540ff8a871cd6) (w 0x24020a4cde70ce6 0xe7425d8237014e 0xadc2e0892f148e 0x48c21589c5144e))))))) (q (q (q (q (q (q (w 0x33bc1d988c3001a 0x5f40db81b50372 0x2a1c53c820d0292 0x27e42d485ad01aa) (w 0x7fc0a685910b56 0x39ac55b870f0e06 0x1aec053c6731bce 0x48e35780a681ab)) (q (w 0x30140a4c03f0019 0x179a0a6cddd06ee 0x29c35084f90d72 0x30121a2ca591bba) (w 0x86444988c318ea 0x217c26a88770442 0x19942478ddd0dfa 0x133c3408b18871b))) (q (q (w 0x123c20a8a59014e 0x377410689ca8723 0x123c1c683910c7e 0xe461cc8bdc871b) (w 0x85c60283e51126 0x2c621cdcddd041a 0x159440d84cd09c2 0xe4452c87031126)) (q (w 0x37741068c0507ca 0x243c20a845b08ae 0x2c6c47080a70d72 0x377437c86890dfe) (w 0x10e0218c048723 0x1fac29b811902e6 0x45c0a686cb1076 0x29646ee8cb70366)))) (q (q (q (w 0x2384381881b1126 0x10c1cd41179266 0x377410681171186 0x1c0c40d88930a9e) (w 0x522021c93311c2 0x30141f283990366 0x10c43b82191186 0x159c270881b1126)) (q (w 0x161c631858d121e 0xe44207848706e6 0x2c6c37f86f90d12 0x8340538703071a) (w 0x24cc4708a591bba 0x45e49d800c8087 0xd14021414d8452 0x532021c0d50246))) (q (q (w 0xd1652c814d99ca 0x87c43b821d1126 0xdce10682131186 0xdcc45585ad0085) (w 0x1002021ca591bba 0x7aa1c6c3050732 0xb0c55080d702de 0x1a8c1c682410602)) (q (w 0x29c1f286ff0dfa 0x83452c8ddd0b5a 0x81206bc3731156 0x272c0d08b0102d2) (w 0x86446183e504da 0x16b410680d710ee 0x29646ee83731156 0x32541a889d881af))))) (q (q (q (q (w 0x230c1f2826d0dfa 0x16b406b8893042e 0x83405383731156 0x3540218a591bba) (w 0x29e417f8d4c8087 0x101c1dc80710cf6 0x10c10683d50226 0x208456a821081af)) (q (w 0xac40d581b50726 0x101c1dc83b714f2 0x2faa0b4c20d080a 0x86c4618877036a) (w 0x9041cc8893041e 0xf3c678820d1156 0x280c20483d307a2 0x5be1e883cf041a))) (q (q (w 0x21dc0da893b1585 0x224c107821b1186 0x83445582410732 0xf441e780d719e2) (w 0x383a107c04307a6 0x10244558241060a 0xf441e9816f041e 0x10c06b820d079e)) (q (w 0x10c06b8cf102d2 0x35e71288c28087 0xe320b4c14710d1 0x1b641c2416f846a) (w 0x84638e88ea841f 0x261a111c2231439 0x1c8c4f3437387e2 0xe3638e89ce870b)))) (q (q (q (w 0x156a1c8c6df140d 0x1c8c4fa439b8092 0x10a652480f28837 0x2220a7c14f01e5) (w 0x1c7412740898e42 0x10ae0058972849f 0x55a216c72701e5 0x1ad427f41578db6)) (q (w 0x116e3a480f288af 0x3ca231cbc501e5 0x1c8c474448798da 0xb4e1fa82d2899f) (w 0x244a27fcd5301e5 0xfcc2cd455b8092 0xbde39082f687e7 0x16022c1c1150c85))) (q (q (w 0x19144b7458187ea 0x166e35c8af68b0f 0x27ca2d5c23f14c5 0x85c2b945b18572) (w 0x187638e89048ae7 0x247a199c7190665 0x4fc21c46218e46 0x10de17d84368873)) (q (w 0x27c2027c23b009d 0x1244156464387b2 0x86e10d84a0855b 0x222052c7210149) (w 0x1b5456f40898d8a 0x128632384ce8923 0x161a09ec71f0279 0xcac2cd44cf8e46)))))) (q (q (q (q (q (w 0x166e5398e008b0f 0x2442199c6d50665 0xfd431046738e46 0x13e17a804e87eb) (w 0x243a17ac23f0c85 0x29c3e486218d72 0xfd421246438086 0xd8c2f9824d0c26)) (q (w 0x1fa43be84f501ce 0x1cc450887871032 0x168c2878dd30f8e 0x8421fac4430bb2) (w 0x24d445581231b12 0x10c321894f1002 0x377467881ab02fa 0x1b2c00c8dc88c27))) (q (q (w 0x190e02c88db1702 0x1ad64a788010421 0x1ad435dc6b11b11 0xb4c12489250d6b) (w 0x2402169c13103ee 0x1d4169809917ee 0x2b0c455828b00da 0x1c2c3878b83077a)) (q (w 0x184c6788ddd0086 0xb1449a80d511c2 0x1b5635b892485a7 0x31622bcc5790d0d) (w 0x24c57e46d99406 0x2e459b46db883a 0x1b6c36c88768dbf 0x140400686df1202)))) (q (q (q (w 0x1794492857909c2 0xa646788043014e 0xacc1e78a030482 0x238430983bd0772) (w 0xb4c4698ddd01aa 0x21c35a81f68af3 0x280c2bc825305c2 0x2e0c1e788ab0482)) (q (w 0x234c1dc83bd0566 0x184c098893505a6 0x23846ee80430e1e 0x1ae405342d381aa) (w 0xb4e169890f0af3 0x2b0a309c7030f79 0xef40538a931556 0x33c416988c3036a))) (q (q (w 0x8ac10346b59bba 0x2a5c35685e68db3 0x230c6ee8b29014e 0x48c35a8cf105a6) (w 0x82c08c82d88d5b 0x1c0c5618b2d00ea 0xef459482b30086 0x33c416988c3036a)) (q (w 0x48c499854f1bba 0x263a35ac6b5121e 0x3405a83cf1406 0x1ab428086b50532) (w 0x6d459483bd0566 0x377467882d31186 0x140650082d3814e 0xcf428d80df0f41))))) (q (q (q (q (w 0xe04309816306be 0x1d7c2a9870f024e 0x1fac41d87f30f56 0x107436a80a68d5b) (w 0x14e420b8be31202 0x1abc49985530d5a 0xb4c37080430ce2 0x49c05381b10746)) (q (w 0x224c06a81b511c2 0x44c16945018a02 0x34d45428d628d6b 0xec433d829d056e) (w 0x140416980a70d6a 0xb4c50081b101aa 0x338a35ac9710a03 0x140435a8a2b0456))) (q (q (w 0x1ad62808299197e 0xf641eb80b512e9 0xb4c1de83b71456 0xf5416943d78d6a) (w 0xf64115840687b3 0xf5441043d98a02 0xf641eb82d30562 0x2a321ebc2d30226)) (q (w 0x1f1c33a43d98342 0xd7c28b844901be 0xe0440d86cd02c6 0x177423d81231266) (w 0x1eac400883b0bb2 0x3843f987eb0ebe 0x49c021870f0e06 0x14062a880d511c2)))) (q (q (q (w 0x2d0c22280df0541 0x1fac0b2816306be 0x211441d875f0f56 0xbdc365847b0a1e) (w 0x179c1c0868910ae 0x19c438787031266 0x15bc2988043014e 0x354470812714b2)) (q (w 0x1abc150c4e10aa2 0xf5c222c0a70a02 0x24bc30184a08a03 0x30142ba830711a6) (w 0x24ba250c4050812 0x272c52a85910956 0x24942508377139a 0x48c499854f0d6e))) (q (q (w 0x224c115834510ee 0xb4c02180a70a02 0x1bd4202434587ae 0x1a2442b83770b16) (w 0x1fac60084e10bce 0x2cec2ee817d1002 0x12dc09189330a9e 0x10c053870f0e06)) (q (w 0x4c452c82d30a62 0x35447083451186 0x21dc593892e87af 0x30141728305060e) (w 0x128638584050812 0x924255c603149d 0x234c449892f0a03 0x1c0c67d839916d2)))))))) (q (q (q (q (q (q (w 0x24cc35b89250e1e 0x21da287c0a70d5e 0x180c1208865013e 0x1284385892f102a) (w 0x1adc49286af1266 0x301420382e5014e 0x234c4948876813f 0xb9404f82ff0612)) (q (w 0x12842878c05080e 0x1abc49289330a9e 0x4c4053870b0d6e 0x35447088c307ae) (w 0x27e1a282d30086 0x208435182ff18ed 0x44c20382b114f2 0xb4c053809f07aa))) (q (q (w 0x1cec54180f8813f 0xbda07cc3d50772 0x1f241b843d78a9e 0x1ab44228539130a) (w 0x24cc44985531216 0x29c338870311c2 0x8da250c531062a 0x128436f8c810c46)) (q (w 0x358c1bb89cd04ee 0xadc64e882105f2 0x1b8402180d516e2 0x44c1d1809f068a) (w 0x1a241ea83b902fa 0x3e435b869d0d46 0x24ca250c0a705a6 0xddc4e68d7f05ee)))) (q (q (q (w 0x208412082f91ac6 0x1a7435186890086 0x12842c880a701f2 0xfca287c2d307aa) (w 0x231c47288b90262 0xa541bb88d307ae 0x12842c8850f144e 0x3e4344869d0d6e)) (q (w 0xf5408983b902fa 0xd1402180d5014e 0x244126411385a6 0xd8c36388770be6) (w 0x1d8434482350f0a 0xdfc2f388930e66 0x1384150801b06f6 0x14e40c0817f0c86))) (q (q (w 0x1f2432b87bf1802 0x26143d587eb12ae 0x17644068801100a 0x22ac09189330a9e) (w 0x1c3c38185910b5a 0xb4c02180a70ce2 0x4c452c809f0a62 0x44c47083451186)) (q (w 0x5f42c542a181aa 0xfd2169ca590f92 0x97c36582711ca2 0x17642ee859f098e) (w 0x20043638c010a72 0x253c4ab89b313c6 0x21dc45582d30ede 0x1c3c38182350462))))) (q (q (q (q (w 0x29642b780a70ce2 0x111212fc54f0262 0x1c9426342d38226 0x17642ee808d0b3e) (w 0x1fac4c288010cae 0x14dc0c0817f0fe6 0xfd609887030e1a 0x13842f3868904bd)) (q (w 0x8c443b88ab07ea 0x153c1698893046a 0x27c2988043014e 0xd1446180d511c2) (w 0x44c15081231266 0x1cea021c0a70c42 0xe04449409f8d12 0xadc53540d591c2))) (q (q (w 0x21f438f88788227 0xa8631d866c84bf 0x101a169c3df1875 0x14b21a2c2f3163a) (w 0x13b424843f580c6 0x395c54788a4888b 0x165c4474491909e 0x17742ed85511cae)) (q (w 0x2c3412044a18a62 0x14b657a838c8a1f 0x14c61208cfb0811 0x5dc0ba82350099) (w 0xc9e1188326809b 0x1bfa2cbc3810ff9 0x2664461460387c6 0x188e00d87248c43)))) (q (q (q (w 0x100a31dc8591155 0x2042321c6ff0e86 0x1ab60fa87731bda 0x18dc26a844f09b1) (w 0x2042227c66b0cde 0x224a26cc8af1352 0xe043f046b5842e 0x14d236dc9210dab)) (q (w 0x1ae455b46e7883a 0x163465d858e8deb 0x178e19f85e28df3 0x12cc232841702ad) (w 0x38ec48141578962 0x14944a28c428e0b 0x237c09388908e1b 0x2382387c6e70a6e))) (q (q (w 0x138429b471983fe 0x4ec01082088e3b 0x1974483471f841a 0x1c0c32f84bb11fe) (w 0x27f4373465d8e16 0x13b440d46e78836 0x1ae435586fa8e07 0xeec41583b68e17)) (q (w 0xc1402380848e4f 0x21648681f2808f 0x1dcc46c8b8910d5 0x1d0e41e88110262) (w 0x2c523a4c30713a1 0x1db44de8a5716ba 0x27623b5c76f1366 0x1d423c2c1ff07ca)))))) (q (q (q (q (q (w 0xe408384250efa 0x58c0b285130676 0x2e943b780e70eb6 0x59201cc55303ee) (w 0xe43b780150eb6 0x154c09088bd03ee 0x29c42740158702 0x39e1a8834c8073)) (q (w 0x28e2197c32f165d 0xc9453c433b8842 0x14da1a6c3b90776 0x144e3f589dd0caa) (w 0x195605383250085 0x1dc23c3c54f109d 0x250425e8093075e 0x1dc62258518875f))) (q (q (w 0x225a3d0c3cf1bb5 0x35b23dec87b048e 0x88442747bf850e 0x27b455147e1897a) (w 0x26ac6ae482b8342 0x14740b9483f8c8e 0x21f4222887e82e7 0x244462444590e6)) (q (w 0x15cc431485990f2 0x217e438887310ce 0x248444c8677118d 0x14da33bc915127a) (w 0x9c56e48658fe2 0xca6560832890d3 0x128a0b9c52302e5 0x2bfa251c0070166)))) (q (q (q (w 0xa7c5448007190a 0xbfc52280290566 0x105c5a148719472 0x1184143862890ff) (w 0x9e40448262850f 0x4fc4b84089804a 0x118642388aa84f3 0x181c3e786970471)) (q (w 0x2d6410146058c0a 0x34da303c0b50276 0x1a5e10e8551024e 0x824105822716b1) (w 0x89c68e48478296 0xb8422e826291d3 0x7fc17e80a9045a 0x1ac4014445d8012))) (q (q (w 0xdc308843c91d7 0x1e343a2855706fa 0x40c3e2443d8f12 0x5940b3808b023a) (w 0x401b8611018a 0x116c08e8186806f 0x40798bb10436 0x31631782390c5a)) (q (w 0x11ac0c6808b00c1 0x58c08e87331986 0xdc11c80c50206 0xa443a788010002) (w 0xbcc1208337087a 0x21dc115889305f2 0x1d7c31688e11156 0x197c3178711101a))))) (q (q (q (q (w 0x12405e82c50e26 0x341c2ed88070e7a 0x834384856f044e 0x8b43288d0505ca) (w 0xdb420f80f3092a 0x18637083ed03fe 0x1abc498826514fd 0x224c47083811266)) (q (w 0x15bc1138d070456 0x8b43288d05041a 0xdb420f80f3092a 0x22e37083ed03fe) (w 0x15746c686b31265 0x224c0458061018b 0x7fc1b6841f0456 0x8ac062406187da))) (q (q (w 0x7fc1b6808b883e 0x50c20f418787da 0x50e1f681ff06da 0x86e3928125184d) (w 0x32c072818d0c45 0x1c243fa8b490f9a 0x13ca065c0f30e26 0x18342c18699011e)) (q (w 0x194428887cf0886 0x71c10d408f906e 0x11ac0478c570312 0x1cbc39b80cb08ce) (w 0x1bac1e683cb04de 0x1c2436b89a11742 0x1944682820d0e26 0x50c0c380f3092a)))) (q (q (w 0x1f7c406875f11c2 0x102c40189ff1002 0x341c11688771156 0x7fc1b6841f044e) (w 0x23e2b786e107da 0x185201ac0350399 0x59c3028695089a 0x1d2c1bc8101049e)) (w 0x1ccc39a88170e5e 0x65c7290e4a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(2,220453289410566),(10,11053743588751303482345676132114709110872051163150),(11,562982392370028573),(14,2596433186307452462687031917133856),(20,8486322025807343861928),(26,673463562802440916150704545799),(27,14062375326980857813323457695973992379519581178903476614406161),(28,73144734948612277606531104),(30,62870636635062723996123271),(31,55616823422433217888854151),(33,1458299),(34,7969898747490334834833),(35,524949448326667491403189420177),(36,516155),(37,16980582641),(38,534850550051423518200377278598),(39,52896887902249042893193350),(42,132503299317935),(47,703177750375228977241928114187),(48,797205861105360959),(52,586846450401634976841080094856),(66,2474681780118820243193819350384662),(68,126455045496953),(69,6899902026116701347865),(71,4612194984565955846207),(77,23575750664013640577925126),(79,139102986395765),(82,72544035327737081547440176),(83,1982587),(94,1425471),(96,3167086949730206889318536343312767618132377617),(97,316939249376784114384988389388),(98,10201276441),(101,14061474219602828704136749322572974004738876316340591368683526),(104,8486466158038588162219),(106,100065759666233),(107,10604478497),(109,96768567345312),(110,5801462419665033234209012604674067),(112,1540278906819895321),(115,139102986379445),(119,954879131560116373),(121,639039),(124,1139544862452310194),(126,1117024663345430617),(136,1117010367815032890),(137,74962293182675219765354664),(138,16107036751),(139,8080394567646136377478),(141,72843684279018760680095884),(143,76171477306276163790143656),(145,2039931),(149,986376289995833478),(151,101166815191200),(155,1117012562409136157),(156,66196621656182437952249999),(158,36876702119275416187813944),(160,914327493124669579),(161,516120),(163,16174530623),(164,455613017476572920945493295242),(166,986376289995923601),(167,4464580474837332598801),(168,837765747488931879),(169,963870386419859607),(171,515045623493276532892129493079),(180,100066162245695),(182,537328847096122237376208683148),(183,103365435662481),(185,7859263322892843270280),(195,5973205017),(204,27202970889757340920266758),(211,846779546028187787),(222,981871590655615111),(223,139104597409979),(224,291315936910107877093302473497235614253070),(236,9664602193),(237,121508115734677),(244,8929070911222122463402),(246,9335133468573843218604),(248,10551681742394114621454),(249,10551816850933027127318),(250,10551816850933027127310),(251,10551816850933027094542),(252,316949526353087007803786313742),(255,183),(263,11585118260681968443421),(264,1585335794216992797),(266,788217356233130129),(273,87421711753363),(274,87421711687819),(276,87421443252359),(279,56825306493165181198278796),(281,103365838348433),(284,222104838832168),(291,2176963526717933445159),(298,73148092724472930144239754),(299,316947410032075056976199131158),(300,74961997935707891241967775),(303,1117024658647949328),(304,12550660253),(306,284754017687187878264692801561),(310,139100570247325),(316,118208171557017),(317,8597020504648110669993),(319,72544293780341087542706320),(323,136355549880457),(324,102266796621887),(331,8892118868581690892434),(333,8929210537653239644331),(336,1085481873164337325),(340,11585104777371481120794),(341,12483256435),(342,4807473355763348161089877045403670),(349,131956832059503),(351,544755278406032920444406988938),(358,2231218577591130044095430696157206),(361,139104530170037),(364,542278793643060783018334748694),(374,1139531116342124698),(376,136901345665181),(378,76473708765659781815255213),(379,4464634533977927385120),(394,963870386419859479),(397,480520577804869152488502464714038332555327),(399,76473708761179823164465352),(400,837753103238774817),(403,96218878550169),(404,74962293182698312127078598),(407,1121528813870252078),(409,37783396492987540009615392),(410,8855473062466562695215),(412,716158662213771398),(413,8892299020813726900287),(418,96218878574734),(419,986402128519151755),(422,1094478076094709914),(428,932341340871843987),(429,932333094467453073),(434,113647955844436297746546744),(435,117112015798416),(436,7416487435122425118868),(437,842259452384067718),(438,1523775),(439,1085484072322023622),(440,8486430102296889712670),(441,11142297321521979711530),(442,15436726383),(449,1035945575932190859),(450,1585329197415661585),(451,11879702640),(453,9335142475223409205418),(454,1585335794418778144),(455,1085487920612253835),(456,1558295503815794717),(459,9187577554574280925337),(461,10551803340134145040398),(466,11585104750433446281258),(467,11585104750433446281242),(468,11585104750433446215706),(469,11585104749883086422042),(471,255041945144229759231042174993),(474,7637789812264853913735),(491,4464634533977860276256),(492,986375740105891990),(493,139100771573917),(499,76472675473257231524511897),(500,6899915548466227757198),(501,113811198722191),(502,1294399),(503,8117553796213210497158),(505,16926990787607296603275286),(506,3813538712263482532463274011779211),(507,810744151469572235),(509,86440483710397902728937489),(517,12987016785231180177425),(518,216059672625224),(524,4722758339472834953238),(525,1585329197147611168),(527,102816552321087),(528,118209916428351),(529,990912328974688403),(532,3246942243583560917006),(533,986401580642394259),(534,3394534210571746811918),(535,8560329705973458714759),(539,72846304045474638944657577),(540,534855084482648927517646463110),(546,7505115550092362133623752429551632),(551,76473450466220498912600240),(552,968361891486376071),(554,932333094467477639),(555,1121499673859096746),(558,1035924132234158225),(559,66800678634040638034854036),(560,5755947160329798508576),(561,31133086873890826404233238),(564,1139543211641364653),(574,63140926257734657715737494368144728136),(575,8597218666330316988586),(576,7464233779847732961745848897241160),(578,128452353245149422426865676),(579,299615645461891783584133873686),(580,14832722075),(582,132505983885488),(584,41875022689163267615040631290464813088),(591,103367253150599759224029199),(592,871585958027008468822298066976),(593,8486434621845811880075),(594,12322920481182758518798),(596,596757225156504630374375481510),(597,2596448044912875701531488238747673),(611,213310893596689),(614,116562259992721),(615,4169360520860974448654),(616,13023977843319485694008),(618,132505379938449),(619,1085494517279621265),(620,41210936157714508550557777879575805984),(621,11142342353119804121105),(622,626472622208528145703354466485),(629,136354877808745),(631,8043712773423704948871),(637,9150548933144977547322),(639,34155954829757058545614870),(640,2596448044912875701531488238821401),(647,1139531664017686696),(649,8376924879037196996799359030321174),(652,28110329535413350150782982),(656,27808651527885493341773846),(659,128105521250476),(660,14631010397),(662,316950433453500797768528494624),(663,16107815023),(664,6862999540121648595104),(666,1540279456911474758),(667,1540279456911474710),(668,1540279456911376406),(669,1540278906820018198),(671,1103514963975757970),(674,932341340804620427),(685,38689684921224353523425302),(689,136903761952921),(690,85772108693537),(692,36876702105756370431623200),(693,716152614832693382),(694,626470808745773039090908127403),(697,38689684921239748699480089),(698,96218610139289),(699,316949526353249162681555091482),(700,1761403),(701,12765696388745191374874),(702,12765696388745191309338),(704,272361317486802147735217815566),(707,1117026312949031059),(715,2596450523211285630464298385334297),(717,13873068568094002020408),(723,37480131907821365445066780),(725,102816753819822),(728,76473745411448850015985837),(730,121510666248348),(731,1585329197147226129),(733,4612208496463409823804),(734,7140032177226189398194074075979808),(735,4501514511326464565310),(736,316940458302666779409885904918),(737,136353267327054),(738,1117024659587473438),(739,2332702436106670082195404007612430),(740,98967590477969),(741,26599578080272879938953242),(742,38690127589032329954451478),(746,1585337443753328720),(747,1585317652275527712),(748,1585337443753328672),(749,1585337443753263136),(750,1585337443484827680),(751,136900540366993),(752,91819355553930),(753,14905532195049669197853),(755,9150684072474041794738),(762,12987084355170455969824),(763,102816686661805),(764,8486322008206566809616),(765,128106460790951),(769,139104060407981),(771,539798078636118969273008988295),(772,8965964399368870363290),(773,1135039612752101545),(777,113643565487816607464349721),(782,37783433363955488523550749),(784,1288116358537748494),(794,8965959888621007880326),(797,139100570198044),(798,1080981568514555993),(800,968376734893449369),(801,7464553198301550001740714594910288),(807,14352071353534037737518),(809,37783396492999086425473112),(810,12550840443),(811,10551929453568162258958),(814,911198830801286072391768571952),(818,15906513073),(825,4501514509126837190688),(826,14905523218638552064018),(827,6937198175856412664564704217071704),(829,97318457401482),(831,302092432677549112876117409814),(834,136355885244595),(838,7626800101776549144912080545464376),(843,27808503953935104232103961),(851,7932942221043364503687),(852,842269898684211353),(854,614055135781609799527059111950),(858,10200817695),(861,15502876759),(863,8855473083357954695207),(874,36574175471417386913234969),(876,87421510426766),(877,5030577357718697529698633554067481),(879,932341891634372743),(883,34155954829757059821068320),(886,1841989291971141638),(889,11437499272096421175334),(890,14631493755),(891,15906611389),(892,8929210537655118545042),(897,316949224343263281998092230681),(898,8855473096552094556231),(899,9335169527061367193780),(901,76473708738653579025809588),(902,1085495068377948360),(903,846820506821127387566534443087),(904,4169432585602442068000),(906,139100771532843),(907,1909596618937450558),(908,54),(909,76473708774696118262349976),(910,1540347076943732758),(911,716156462586454049),(914,213856219643910),(915,65893393987035604224016527),(916,216055242899462),(917,216057524879400),(918,932341891634348167),(919,213308745809960),(920,220457719136328),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,87420973490319),(925,139104597278907),(926,3481969),(927,38690127728668660636041248),(928,3547451),(929,280422913200741333182123010322837264392218),(931,316949526353253673979106279450),(932,132506654998697),(933,1747465378990456861),(934,819750799357239312),(935,3547409),(938,3318037),(939,3350805),(941,3449113),(942,3514649),(943,3547417),(944,34456525915544701768908806),(945,3416349),(947,96768767647783),(948,3547421),(949,86746921329209985479163926),(952,230281330858954635311359008774),(953,3514655),(954,316949526353118533551269265422),(955,1945625415956414526),(956,4427475311459307946008),(957,1585329197147168785),(958,3187015),(959,272361317486784133336708333582),(960,14352026281799475060742),(962,9335169492971406205080),(963,316949526759163106194851610656),(966,3350827),(967,3383599),(968,16926990841650492131688462),(969,626470203065373612714256285838),(970,38690127697123120131727374),(972,3547439),(973,38690127728668661172912160),(974,3186995),(975,14020088512500852293692),(976,133603213615258),(977,2892087),(979,1094495120404332698),(981,3547447),(983,37783396492997435614281784),(986,3350841),(987,1558295504352665629),(988,1040449725315760270),(990,2596450519884673361486088740593690),(991,128102769434758),(992,614088687458253926528391045258),(993,3318091),(994,3099395317538511470598),(995,222656742391880),(996,10551929453568162258970),(997,139098959585425),(1000,4612181464420083810336),(1002,6936818032266620067982),(1003,3099404326940615180298),(1004,6862981525173181931655),(1005,101166412406929),(1006,316949526353235657380768178207),(1007,3383631),(1008,316949526353235652982184550417),(1009,316949526353118546747019640854),(1010,3514703),(1011,272361317486784133336708333585),(1013,3383639),(1015,316947410068982056475947171862),(1016,3514711),(1018,27506014208585616442236954),(1019,1860057023036375102),(1020,113813212414094),(1021,3514715),(1022,316949526759190140437536423992),(1023,76171477306276165937881288),(1028,1891582220427968574),(1029,703177749821795129833250037772),(1031,1873567821918486590),(1032,1927611017446932542),(1033,1139531116678127770),(1034,139104328556725),(1037,38690090862199362336251929),(1040,846779546229653676),(1041,316949526537802161915496316954),(1044,16107552879),(1045,986376289995956359),(1047,9187577559522083152025),(1048,3416435),(1052,1040445325188653191),(1054,316949526353118533551269298198),(1055,316949526463988175568235790383),(1056,12322888955985366491143),(1059,8043748792322502017159),(1060,38688983931454148384645149),(1062,37783396492997435882717244),(1063,38690127728666461612785696),(1066,316945898911707530491018469405),(1067,4464634531778367258656),(1068,8855148803294063091727),(1069,36876702132791713634910270),(1070,10551947467966604615705),(1071,4422095179691056628743140178116624),(1072,1121523865061097589),(1074,1932092624492707862),(1076,114363102060679),(1080,623997044324469242924514066607),(1085,38690127728651067040612378),(1087,1540340479806595097),(1090,783712107270357025),(1091,3691789782859409328379071029248014),(1094,38689684921235900207464477),(1099,38690127728651067040546842),(1103,1288061931101593622),(1105,7140032177226189380179675566530592),(1106,963856092365529116),(1111,871584749913088801013112733728),(1114,100067236364351),(1116,9150620988537844391975),(1117,4340945741489597362302450498011150),(1118,16926990841650492131713038),(1125,7933036814229268979851),(1126,38689869474234035106930714),(1127,121510599188622),(1130,1080963977804906559),(1133,11437373169657520111647),(1140,118208171581587),(1141,9187298300608306823336),(1146,7140032177226632345236223594332192),(1148,316949526759163115541237317688),(1149,4665484102188652763256395961466894),(1156,39881018436209064592321529122839527486),(1157,113643749955257344492765209),(1163,932333094467510411),(1174,316949526353235657380768235542),(1179,1292580927314640918),(1181,986376289995858059),(1183,76473745659147929032982703),(1185,86440483710397902728904721),(1186,14832836817),(1187,113813010628689),(1188,113813011112078),(1189,131956831797359),(1190,981898531508961418),(1191,3383583),(1192,932356186829086879),(1193,132502762291357),(1194,28110587807869520008265734),(1195,3449209),(1196,316950433490421316859829141564),(1197,76473708765688919074701484),(1198,119311441690777),(1199,217903743633626957657296543758),(1200,96768768565387),(1201,36574286196909029418278929),(1202,12654745675335915978766),(1203,13872496542763753201752),(1204,1292603467974246432),(1205,230281935322067132098109628426),(1206,3088695),(1208,87421510426774),(1211,626472622319213125289305907372),(1212,1080990364070625361),(1214,1080950781651853342),(1215,12148146336),(1216,139099832049809),(1217,8154397743114857177230),(1218,3547423),(1220,1080983767806247005),(1221,284752505349182113926925770781),(1224,1292581477406097430),(1225,1094477525801844870),(1226,6125857208942641546409436120473614),(1227,8117288055794293702795),(1228,1288059732078305294),(1229,837769598262837394),(1230,139104596893867),(1231,842269349062525062),(1233,968361891486441614),(1234,932341340871843994),(1235,10588980570453130428442),(1236,3514721),(1237,1661898639432073278),(1238,132503500562592),(1239,12617969311017995788313),(1240,316949526574718196100410884146),(1241,3449143),(1242,8855148803289835233310),(1243,102814874558598),(1244,3383643),(1245,102816082534545),(1246,3416379),(1247,2580767),(1248,36390740192640560731222663532103598102),(1249,716158662817759366),(1250,139104463233197),(1251,9297996783847455588508),(1252,1085497266461343889),(1253,139102986281120),(1254,12416549017),(1257,5679292589441038684265956960772106),(1258,3481903),(1259,932332543839166598),(1260,9150431837357522288792),(1261,12550791341),(1262,3383607),(1263,284752808613717738307371589654),(1265,3449175),(1266,2810143),(1268,11611119761),(1269,2547999),(1271,7896026205551691227270),(1275,139099966382240),(1276,139103053766856),(1277,1117010367546597430),(1278,2892119),(1279,3416445),(1280,139100771729562),(1281,98967926202540),(1282,851283145789923500),(1284,932347937941610635),(1285,102816149667993),(1286,12416393279),(1287,12215238719),(1288,213310893555784),(1289,96767761948825),(1290,1139509673516662944),(1291,13282155690358707970088),(1292,61151627840740797424909207322121994257),(1293,788217906391629963),(1295,842261101920067731),(1296,36574286102342783025283097),(1297,12081045679),(1298,38688983931440402878668822),(1299,102816686686381),(1300,12685107368),(1301,102815008776326),(1303,139104597008493),(1305,788217356300238987),(1306,842269348257251467),(1307,932341340804694166),(1308,132503769120943),(1309,139104932987061),(1310,986402131471908998),(1311,842272648134213766),(1312,986406526632845459),(1313,1139540460647653546),(1314,1135044011469701289),(1317,3416411),(1318,136350046101534),(1319,316949223900415307494430392345),(1320,9298244508215709925551),(1321,12322888959833657434129),(1322,139104395567264),(1323,11437499272096421175318),(1324,14631256187),(1325,13825335343),(1327,936862535235395729),(1328,102815948423322),(1330,842269899086880907),(1332,1085470876437438617),(1333,9150670557827942449320),(1334,16107036775),(1335,747788324590704287064929910798),(1336,1585381976390205472),(1337,16644964481),(1338,224306345467980),(1339,132505983983792),(1340,103366174007456),(1341,127558852591782),(1342,131955691233424),(1344,1040445877024710791),(1345,1990883),(1346,1116994424628682904),(1347,8929070911221921120426),(1348,1135039612819210412),(1349,9298244482376448442537),(1351,37783433363951090477039645),(1352,986403780940742794),(1353,8080642281020750913695),(1354,102816686710944),(1355,990912328639144095),(1356,8486484158686758821927),(1358,103366642786347),(1359,113810124980367),(1360,101166680875153),(1362,62569253788949747051257990),(1364,6715398548333900587023),(1366,968361341193633926),(1367,968361891486351498),(1368,1085481323139809415),(1369,14020088513050675347485),(1370,139104597278893),(1371,16242131067),(1372,1761394),(1373,102816753819802),(1374,316949526094981240349438492694),(1375,118208171548814),(1376,132505379938511),(1377,842270998531358858),(1378,463045191184095245005942309000),(1379,132502896558222),(1380,1918659564040838266886),(1381,113643749955256794804297784),(1382,1693419988129865753),(1383,1085494515534512263),(1385,120410617782426),(1386,103365838373009),(1387,120407194837134),(1388,101166748098698),(1389,132506722107567),(1392,8486430115490425069607),(1393,8486466158039661658246),(1394,86441406115155582617075737),(1395,837765749099577482),(1396,316949526353118546196928184342),(1397,9335169526511208628397),(1398,27506272503543844001349638),(1399,932333094467453063),(1400,13577348635934461386769),(1401,9150269686871960772624),(1404,15435948079),(1405,103366106898592),(1406,26297162157928485549760526),(1409,1139531116342493384),(1410,39881261755788483058122955333147295766),(1411,114852675792881974466011165),(1412,27506161805062804009533446),(1413,139100771664026),(1414,139102986346675),(1415,2892057),(1416,139100838338653),(1417,990912328639144083),(1418,11585073225236054728730),(1419,9335038907826819940491),(1422,103915594293390),(1423,101166882218137),(1424,788221204657979531),(1425,837765749099683982),(1426,8855401038960740999249),(1429,132506990739625),(1430,95669055742095),(1432,38688873246482259215908886),(1434,103366442328217),(1436,134702725243050),(1437,316939249376847164780711198742),(1439,1085494517078286505),(1440,1085466477518389405),(1441,1540278906014588953),(1442,316949525689166382076667363354),(1443,136901815566508),(1444,316945898764084041055226871840),(1445,12654745688531666354198),(1446,26296202859679909463449626),(1447,9187320818606443659406),(1448,26296202859679909463449614),(1449,4612104892778641981480),(1452,981886983818403975),(1456,871584749912737487254077046801),(1457,1085462078934950033),(1461,7969714103204348854407),(1462,842260551560183942),(1464,139104060407995),(1466,37481017459623294560436276),(1467,1089975025887764626),(1468,12765561280205473407007),(1469,38689020824942297481789462),(1472,11437373169657520209951),(1473,102816283861146),(1474,102816283877533),(1475,806232304901111955),(1480,986391685037899935),(1481,224308761436232),(1482,12617777209),(1483,136901614272684),(1484,16711622828),(1487,1139531116543705242),(1488,34156213174246631775928337),(1489,792729753094414482),(1491,4132561611054912176172),(1494,109411541598346),(1496,37783101318056363772248104),(1497,9335142492817742848157),(1498,132503701921952),(1500,12617777201),(1503,132503768924305),(1504,128104850071694),(1505,837766299459616934),(1507,116008611299462),(1509,4868288383326301803079282245222433),(1510,8929066404872709161106),(1512,4169450606598625550368),(1514,97318457401499),(1517,11437526291494759424041),(1519,132503500464273),(1520,1842038771873669164),(1521,8043712770123626700938),(1522,136901010129049),(1523,1094495670428213395),(1524,7674638247921580048399),(1525,788217906391629969),(1526,6715398552734161813527),(1527,132502963167313),(1530,130306826453197),(1531,986402131404865678),(1532,1139544862318100653),(1535,932332544577454225),(1536,12617969311018801094687),(1537,30830707804499984368852998),(1540,990912328639078547),(1541,1139513520800604305),(1543,1135039612819472587),(1545,136354006221005),(1547,932353985255563403),(1549,103365905473693),(1552,7379494858986439647366),(1556,100067437764751),(1557,1751932692720738310),(1561,8929066404873044705419),(1566,1139544312226742453),(1567,16174710961),(1570,14362288217),(1572,1139544858761240749),(1573,76171514199765414411894955),(1575,96218408689806),(1577,37783396483989687744757812),(1578,1842004685268148230),(1580,792729753027223687),(1581,1085463729074946190),(1582,932356186829086859),(1584,8486322025257252274310),(1585,120960977551507),(1588,936862535235526815),(1594,96768365944985),(1595,139104597442741),(1596,12684951709),(1597,139100368928921),(1598,12147990681),(1599,8523233528353272463529),(1601,8117414157133615882380),(1602,1049465169229701254),(1603,101166882218129),(1604,1040428282691272873),(1605,1751930493697449994),(1606,86441553689108172293513230),(1607,86871888756769),(1609,1103514961828012178),(1610,1139547611231649980),(1611,136901010202784),(1613,69520097636387947350704262),(1617,968376734960574611),(1618,986376289995833483),(1619,9335151499467107565724),(1620,10805829648),(1624,132503702012077),(1626,986404327542382734),(1628,963870386017198219),(1632,1035947225669755014),(1634,703177750965524787600633831443),(1635,927828394320977935),(1637,106394327491063441940537376),(1638,111225898279992691517685777),(1641,12618090910408166268950),(1647,16108011631),(1648,986391134678106271),(1649,788217906391621767),(1650,986376289995923603),(1651,846779546095444138),(1654,9150431837357253959832),(1655,133055739748507),(1656,16913219707),(1658,1040430481714544807),(1664,752189109372567687),(1666,131955220938833),(1667,138553096110173),(1668,1116978479696125980),(1669,1117012564556595289),(1670,98531549827096999377625094),(1671,309521584070553923360387235865),(1681,73146948904731627220058258),(1682,968370137823658119),(1686,9298248963432396005392),(1688,846779545021571211),(1690,1139547611231781052),(1693,1121499123969024171),(1694,1139544862250991788),(1695,100061396852759),(1696,10603716663),(1699,55617118610871343442477204),(1700,6899802946928725049478),(1701,842261101919977606),(1702,1139542659670909088),(1704,842274846687944858),(1706,5756032695184325312527),(1708,1892466),(1713,139100771778736),(1714,1121528814205984944),(1717,9298280541960665522352),(1722,16913465473),(1725,1117024664621293736),(1726,9150404799260976144438),(1728,117657945710681),(1730,136353804386393),(1731,963883580156223566),(1733,10470006877),(1734,14362542169),(1735,139100570378413),(1736,126457662529583),(1737,136901748301977),(1741,11342651537),(1743,309521584070648503351145373713),(1745,6715340009789041811510),(1750,828759099734991001),(1751,1067455378080784550),(1755,9298194954321929101383),(1759,96216865103902),(1760,2103172047373022330904),(1761,720663362090942603),(1762,79167991570447),(1766,131955220668463),(1769,224306613780509),(1774,16912957563),(1775,1135039612819316912),(1776,1085481873164558512),(1777,16913219677),(1778,837755296490463263),(1786,8322482288),(1787,129),(1788,1139513521874501785),(1789,139104395452569),(1795,9663946783),(1798,103365905424529),(1799,9663946781),(1800,98967322075281),(1801,102815881207961),(1802,1080963428250927248),(1803,132503500431505),(1804,100067236380735),(1805,100067236323391),(1808,10603470873),(1812,1116971880478416927),(1813,9335147007960497430700),(1814,102815948341393),(1815,1139543209426747561),(1817,139104395657389),(1819,86871888822305),(1827,6862837345655286128655),(1837,927827295346475041),(1838,1080949682677350433),(1841,132503768899729),(1842,1139547611231649960),(1843,19109498356585841313412304174930141201),(1846,8117553796212875042955),(1856,8117414155484147122321),(1858,138554640228521),(1860,103915124400281),(1861,94569275564185),(1862,132503500431376),(1863,8855504605810728960144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014705 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x584274844d1761 0x3fc08e857b0796 0x83436b8189198a 0x1d7c4708143030e) (w 0x20044dc880d0ed2 0x8b443b88ab0816 0xdb420f82271a0e 0x15bc37083ed03fe)) (q (w 0x6343fa40ff811e 0x32a0b0c0f308d6 0x1d7c470818701fe 0x196401a862d0c5e) (w 0x102c406874f011e 0x50c43b856f1a0e 0x341411388ab02c2 0x3cc24a822d0ca2))) (q (q (w 0x107c10686e107da 0xda01ac1ff06da 0x18b432c803506fa 0x20343a7875f011e) (w 0x238445588770816 0x15bc1138d07041a 0x125411686511a0a 0x7fc1b6841f01e6)) (q (w 0x50c0c386e107da 0x1d2c08080c0806b 0x274c08e87250e5e 0x1ac449240018002) (w 0x33143928841006f 0x1cbc4998403077e 0x41bb83790702 0xbbc3af87690fbe)))) (q (q (q (w 0x2034400862f0c5a 0x102c5e881610e22 0xd447088ab10ee 0x34140308143030e) (w 0x83407984950ca2 0x107c1138d07045a 0x1b841f681ff06da 0x35ac49940018ade)) (q (w 0xbfc1bb83811472 0x243c514833a806b 0x274c4998127148a 0x24bc17f8035029e) (w 0x7fc20f822d10ee 0x2f40b0806187da 0x20343af80010dc2 0xdb420f820d071a))) (q (q (w 0x32a420f408f83fe 0x3061f681ff06da 0x30425e808f11c1 0x22a047c1ff01e6) (w 0x1d2c405408b83fe 0x6c31887250e5e 0x2d2421684850312 0x23c233807b0fea)) (q (w 0x1da440381610e26 0x83438485db101a 0x3cc06084bd0116 0x7fc20f82271a0e) (w 0x1b841f6836d0ade 0x10b40438b4e811f 0xbfc0a784671266 0x2384497803500c2))))) (q (q (q (q (w 0x1d7c455816104ce 0x3cc25e85db101a 0x15bc1f682271a0e 0x7fc20f820d0e12) (w 0x22ac060808f0116 0xdb420f8227017a 0x437083ed03fe 0xdb420f822b1126)) (q (w 0xe8201ac3ed03fe 0x8ec14a85f711d6 0x7fc3708a89047e 0x6000892e80c3) (w 0x2f400082ff00c1 0x7fc1b6841f0456 0x601a860107da 0xd611d829511d5))) (q (q (w 0x2a1411582310e4d 0x17dc1e88c5b006a 0x7fc5448295176a 0x28a45348240806b) (w 0x22e64688aa80c3 0x29141ce8cb100c1 0xf443938c5a811f 0x282c118822b052a)) (q (w 0x29c433640c18ade 0x27fc40086f10c56 0x341c36b876d129e 0x230c045856f0dc2) (w 0x2f0451c8087077e 0x35d40608061050a 0x8341158231011e 0x15bc01a80011416)))) (q (q (q (w 0x96c4db408b8dc2 0x5f40fa808705c2 0x30612d800c811f 0xb841b580b91145) (w 0x23c4a788010182 0x47c46181a31aea 0x2e0c0d38285150a 0x22c1d080550002)) (q (w 0xf4c51c828503fe 0x156370856f006a 0x224c047c55d0a59 0x255c1b289328173) (w 0x32e37088a3100a 0x8340458055046d 0xddc35b80ca80ab 0x1b847428a291472))) (q (q (w 0xdd43fb40cb841a 0x1b8445188010196 0x1f0410680010dae 0x18046ba805514ca) (w 0x22c370856f006a 0xa469d8a3880ab 0x15452286171452 0x1b842b7803503fe)) (q (w 0x25fc5da852680ab 0x2e4499408b8812 0x8343008b991aea 0x22c1bb8055046a) (w 0x2e6370856f006a 0xa54542861708fd 0x15411a81ff0172 0x1b842b780350116)))))) (q (q (q (q (q (w 0xdd431589588173 0x35d406480ad0cda 0x28a4742861f1782 0x341c05c8a39077e) (w 0xd404580551376 0x436b856f0dc2 0x15635e890e806b 0x30aa05cc11308fd)) (q (w 0x1240fb81f3011a 0x32e09384628193 0x208207fc54f0421 0x8a46a44113938a) (w 0x7820a1ca1f0e72 0x6ac5c1414f869e 0x1f8c1df8b9482c3 0xb3c16882470f7a))) (q (q (w 0xd820b3c7770f32 0x10241df83770f7a 0x1eac0b382e5080e 0x2dc42341678eee) (w 0x10742a78538830f 0x94c17d84a88313 0xbfc01a418d8c36 0x68e1c08360806b)) (q (w 0x69e10789bf0735 0xa4c319878d103d 0x1bc4153805700f6 0x154c4d7405783a6) (w 0x71e11d827a80f7 0x25320e6c2ff163d 0x312a03ac4b500ea 0x8c42ba41d38c2e)))) (q (q (q (w 0xb842fd84b28437 0xfd4103424f8cde 0x226c000888e84df 0xa46053877684f7) (w 0xbfc6ef8ced1511 0x1d9c1d242a783fe 0xc5c3d587410de6 0x164c2ca8a1085df)) (q (w 0x226402588948677 0x321b2c7210e46 0x20fa1b5c4511482 0x200450c43798e46) (w 0x1c54167437d904a 0xb3e1fd809102fa 0x256c0c686bd086d 0x6362f482f50742))) (q (q (w 0x280217ac9771a79 0xe960fe80b51326 0xdd40e086ad06e1 0x2b046c2844f167e) (w 0xe84142866f096e 0xc5407c83510d42 0x7fc35c8147121e 0x276c5cc8407041a)) (q (w 0x10c0be80870806 0x7061ea8ce70766 0x21f449c84c90bb9 0x255c5398d851216) (w 0xddc4a788010ede 0x243c0e08d3d0d12 0x7c420189db1732 0x5f41ea8407041a))))) (q (q (q (q (w 0xdc60ff8315010e 0x14bc48581f911c9 0x255c1b880ad14e6 0x8341bb81f10ede) (w 0x10c0be8087080e 0x34f43448ce70766 0x276c5cc890f0382 0x7fc18a83d50806)) (q (w 0x2b635c88931186 0x238c34484bf10ad 0x100c1bb81ff1a7a 0x7061ea8407041a) (w 0x2cfc4af841d11f5 0x239443581c1028e 0x221c5cc88bd1afa 0x83435c890f061a))) (q (q (w 0xf542018377080e 0xac45d88c303fe 0xc344c98c590e5a 0xb6c0568a010c12) (w 0x101c1068377010e 0x100c4ed8ce70532 0x2b635c81ff07aa 0xecc12086a301f1)) (q (w 0x2b20e0cd5104ee 0xa640e082e1074a 0x101c20189db19ce 0x24c46c40ad87aa) (w 0x2734056409390d6 0x7061ea840313b6 0xbe41798e2b0481 0x7061ea81c105fe)))) (q (q (q (w 0x34f20f8cba110d5 0x37021b8c2ff07aa 0x9c40618ba1055e 0x2394435809305ee) (w 0x3cc0b48d410e22 0x24e0ff88c30e86 0x24c4fd8d410e7d 0x7fc487823702b6)) (q (w 0x105c5984093841a 0x23840068033024e 0x36142da803380a2 0x6d40fd81ad1126) (w 0x16440eb80930456 0x5f410681ff121e 0x224c6c2803280a3 0x243c11581fb035a))) (q (q (w 0xce539820d03fe 0x1d0c0b48d4103e1 0x26ac32140939186 0x24c4fd80fd1a82) (w 0x18ac31f840f0066 0x3414539805116e2 0xbf417281ff121e 0x35341ff820d066e)) (q (w 0xa6402186a50d12 0x5f459c82d505ae 0x14bc1ea834b0772 0xbe4120837105fe) (w 0x2ce416b82d50f26 0xbfc17c824106e2 0x2b944f286768067 0x1466c28a4d0e42))))))) (q (q (q (q (q (q (w 0x14449887ef1235 0x51c11b84d709ba 0x3614106890f062a 0x6b406082e080a3) (w 0x16440eb805103fa 0x2aec1a8817d0e76 0x224c14c8407031a 0x24fc0f482f5139a)) (q (w 0x704019840303fe 0xcc49f86c307aa 0xe2a019c1c103fe 0x7fc0e08033052a) (w 0x1c1c367899c8067 0xac4201823f056e 0x1461ea81ff0716 0x101420385b113b1))) (q (q (w 0x24e11f83d503fe 0x2dc464a8e8f19d9 0x30611d83d503fe 0x1a842b38b6b1325) (w 0x6d41db86fb0b6a 0x29e41ce82bd03b6 0x10142038d31069a 0xf5411583db1396)) (q (w 0x231a061c051047e 0x3f61eb88e5169a 0x2e020b4ce29118d 0x153c43586cb12da) (w 0x13442ea418d8432 0x5a40c6897d0a9e 0x1bec186868901fa 0x5f42c883b714e6)))) (q (q (q (w 0x29e41bb839d057a 0x2ed41a68e2d1396 0xf544878405080e 0x30c0ff8051047e) (w 0x63655481f482d3 0x25f44228b4d130a 0x164442b86cb08d2 0x3f607e87210a9e)) (q (w 0xadc5b8859107ad 0x3f418683b70383 0xcc70d83d5121e 0x5a411a820d0186) (w 0x3f60ff839d06ee 0x3f40be81c11615 0xddc0b4820d121e 0x7065a6818c81fb))) (q (q (w 0x26d44338ba11189 0x153c40689850382 0xc34530817d0bea 0x18ac2c88a731052) (w 0x1cec5fc80f9133a 0x243c07e8689037e 0x386c469805107aa 0x834061803303fe)) (q (w 0xe741bb8169046a 0x236c35b88b881fb 0x2440fb876f1366 0x2394463887d0262) (w 0x243c1bb839d01fa 0x7fc70d88d300a2 0x8d410680c30066 0x2d8443e40fd82d2))))) (q (q (q (q (w 0x253c40085f514e6 0x1f240c641c194e6 0x164446181ff0382 0x29845b88d3502fa) (w 0x358c71982b1057a 0x5a4106823501fa 0x7fc4878e1b0186 0x30e028803307aa)) (q (w 0x35649980d507ad 0x34d42c880fd8d12 0xc0415e80c10df6 0x7fc4878d631c66) (w 0x30c049820d0066 0xe82049c3d500a2 0x24c11d823f0d5e 0x1460ff80510186))) (q (q (w 0x1441ea869d1a79 0x2c19840938096 0x1a945438821053a 0x14401983d503fe) (w 0xf540288d3d0126 0x2a743c840938096 0x12ac43a40c18b02 0x218c43e825f0bf2)) (q (w 0x2242061c8590122 0x30445c82490702 0x2302060c0c30efe 0x231446385c50a02) (w 0x236a0b4c883116e 0x100c12489b306ee 0x7dc17283350ede 0x7fc0b480c30182)))) (q (q (q (w 0x30e3448a2e8183 0x63620285ab13b1 0x24c01983d503fe 0x222c57084aa8383) (w 0x240c46c88ff120e 0x1a8c19280f883af 0xf540f6882083b7 0x18fa0f8c03300a2)) (q (w 0x15c45b88a99055a 0x200429b85f50b22 0x1dbc4a788b913c6 0x1440fb877f0eea) (w 0x29cc0e0820d1b0a 0x234c0b483151296 0x7fc48780930066 0x3560ff80d483f7))) (q (q (w 0x217c21d83050079 0x124c2478bf5095e 0x2dc431f840f0916 0x1a2434280d50b22) (w 0x26404881d71a7a 0x8341ea81fb010e 0x9044a58a730382 0x234c0b4805103e2)) (q (w 0x7fc48780930066 0x3045f48790807b 0x18fc249848f11c2 0x1a2406a859116e2) (w 0x252c0e0820d1a7a 0xcc4698169062a 0xc340ff890f0126 0xb94201828306ee)))))) (q (q (q (q (q (w 0x7c412083d5007a 0x1a0c361403d80a2 0xf5401e88208133 0x18d201ec03300a2) (w 0x12bc05b81fd0162 0x256c31f848b091e 0x14401983d516e2 0x164407e8d3c8183)) (q (w 0x7c410680510182 0xf540ff890f0126 0xd82060c03d0382 0x368c264824915e6) (w 0x176206ac22d03fe 0x1eac40080d51312 0x14e44bc87f30fd6 0x361406084171662))) (q (q (w 0xcc4698a73041a 0x8b41ed890f0126 0xa7206ac1c1007a 0x6d45c882d908e2) (w 0x361402883d501aa 0xcc53981c1041a 0x35601e890f0126 0x3f65c883470539)) (q (w 0x5a644a812711c5 0x22644318af11121 0x237c578886a83e3 0x7ee0f8812711ca) (w 0x17642db857110e5 0x1fac3fb89a90a6a 0x5a40fd8825105a 0x46407e80c1082e)))) (q (q (q (w 0x361402883d501aa 0x234c4a58a73041a 0x7fc48780930066 0x3060e0803d045a) (w 0x197206ac1fb02d1 0x24ac19a86130186 0x1c1420e81f111be 0x1cf44ab80d51662)) (q (w 0x213c2ee8807100a 0x8b406081d71a0a 0x7fc48788d3007a 0x29cc0e0820d1b0a) (w 0xf6019894b0126 0x30646883f111bd 0x3042318a5317d9 0x8b4400874d0fbe))) (q (q (w 0x235445a841b0976 0x7fc487803d01e6 0x8340498d850066 0x2fb4231403d8382) (w 0x1d3421484bd012a 0x51c060822d083a 0x25610681ff01e6 0x243c449812711c1)) (q (w 0x544af40c183fe 0x76c36140158122 0xddc6b183070482 0x175a061c05103fe) (w 0x1a0c25b873b0b22 0x100c14288210cde 0x1b0c0ed8241060e 0x14401983d503fe))))) (q (q (q (q (w 0x27e2c8809e81ab 0xd843d489a901a9 0x234c10682490186 0x24c6c2803d012a) (w 0x7040608033121e 0xc3434480f88187 0x1eac4ab835f159a 0x35440688050d86)) (q (w 0x30c495838103fe 0x70401e8095041a 0xcc48780931b0a 0xddc71740c38182) (w 0x1eac0ed83610482 0x14406a880d0d86 0x224412480c1041a 0xf404a88d30186))) (q (q (w 0x243c0498d850382 0x7fc470803303fe 0x20840f6895a807b 0x306116835a812b) (w 0x29ea061c7210bb9 0x1fc429c80d5882e 0x2084186835f0f52 0xddc13b828501f3)) (q (w 0x22d41ea83050806 0xf5404a40fd83fe 0x3f412081db0383 0x1c641168d85062a) (w 0x243c0198093007a 0x100a0ebc05103fe 0x9040eb83090b56 0x8b46c2831501fa)))) (q (q (q (w 0x14401983d5121e 0x1c6401e81ff0126 0x1c0c04f87ee81fb 0x75e6e285c6813f) (w 0x560eb801510e5 0x75e43e8e671241 0x2444b24015802a 0x246447886319a6)) (q (w 0x75a00ac5cd0029 0x230c04880150e42 0x234c0e28bb3156e 0xcc48788b5046e) (w 0x1c6401e85eb03fe 0x24c6c280fd041a 0x1c8404f40159262 0x246a048c8b1114e))) (q (q (w 0x2c451f409f84ae 0x2a040be81571402 0x12f452585c30af6 0x334c13287ed096e) (w 0x21f4490859909da 0x27c1ed80910e42 0x223a048c3db0122 0x2441b2888104ae)) (q (w 0xf44878ab707b6 0x361407e820d0e32 0x76c00a89310126 0x24414d8b908123) (w 0xcc1ea81db002a 0x354598401580a2 0xddc13b80f90e12 0x1d2430d8403096e)))))))) (q (q (q (q (q (q (q (w 0x243c00a8241060e 0x1c64028803307aa 0x24c6c2803d041a 0x540938892802b) (w 0x248200ac719121e 0x14ec276888f0aa6 0x262458240918a72 0xcc0e0409f82d2)) (q (w 0x1adc00a809300a2 0x25a43e44015807a 0x540c6403d9c6e 0xcc1ea81ff0126) (w 0x1c5c0fa8a4c802b 0xb443cb89d50ee6 0x2ac466380a714b6 0x76c02581bd09ba))) (q (q (w 0x9d4120830b04ba 0x234c70982431852 0x358c17281ff1c36 0x10141158235041a) (w 0xcc1ea8051139a 0x1372049c17d002a 0x13206ac1bd085e 0x3544f783690e1a)) (q (w 0xd2452186630bfe 0x1b0c41083b3161a 0x12c183824103b6 0x8ac6b18e1303fe) (w 0x1444e684050126 0x24e00a803307aa 0x1adc41080991a79 0x2f5422b4099812a)))) (q (q (q (w 0x358c0ff8e150132 0x1444e68405046a 0x24c00a803307aa 0x3dc3418c928127) (w 0x24c54185e88133 0x136c3c7837c8127 0x17e416640d58e46 0x230435b80a681f3)) (q (w 0xdf43c787f706e6 0x219c46286470e46 0x2c2c14581ff116e 0x1adc358809481fb) (w 0x354435813101f2 0x234c1ea81ff0c8e 0x28041868b0b0516 0x4c44148580812b))) (q (q (w 0x7fc04a88e310b2 0x3f4585828b11a6 0x13204ac2e511a6 0x16cc2da81590a4a) (w 0x18dc33d829b000e 0xd2c1918349037e 0xc1c61f850f03b6 0x24c5858a01012a)) (q (w 0x101410682350456 0x386c70989cd1ac6 0xf540198051002a 0x391a00ac1ff121e) (w 0x355441e87750306 0x27743ac40338eea 0x8fc1e88456809b 0x24e3b581f280a3))))) (q (q (q (q (w 0x189c20884530651 0xf0418983a6812b 0x3e6132892281ab 0x22e203808b1bbd) (w 0x3f654880fb19c1 0xa1c314828502f5 0x1fac24f865682af 0x4c44068801130a)) (q (w 0x6f617e8be4831b 0x24ba048c4170121 0xb1c57441bf89d6 0x37dc1f88823062e) (w 0x7161ca8a948383 0x15742cb8b110f35 0x13f449841d79bee 0x7b6357893083b7))) (q (q (w 0x24c20f8c3251261 0x1a1c49841fb8d3e 0x95e33886aa846f 0xcc212ec9931261) (w 0x19c4283425f8ce2 0x9d66fb85dc84e3 0x1b2a143cdf70bb1 0x37dc36642af9bee)) (q (w 0xaf66fb86c68563 0x24c2163cdf70d91 0x19c428242cd89f2 0xc2e3388508860f) (w 0x196a189cdf70cbd 0x37dc37843159bee 0xc966fb85da8647 0x1bba194cdf70ba9)))) (q (q (q (w 0x19c436143319bee 0xd1e3408930866b 0x1982195c32b1261 0x37dc3ba434b9bee) (w 0xd963d3893086b7 0x2b2a1b4c6710a7d 0x37dc59843719bee 0xe2e6fb879a86e7)) (q (w 0x2dea1cacdf70fc5 0x37dc59d43a59bee 0xece6fb8b44874f 0x1fda1e0cdf70fb9) (w 0x37dc3fe43cd9bee 0xfd66fb877687e3 0x203a1ffcdf71011 0x37dc408440b9bee))) (q (q (w 0x10b66fb87168837 0x20f2217cdf71035 0x2f9c49844379bee 0x766fb801c887b) (w 0x2f32227cdf7109d 0x19c461944538ce2 0x116e3388cee88af 0x348a231cdf710a9)) (q (w 0x37dc66644678ce2 0x11ae3388d2c88d3 0x1702242cdf70e7d 0x37dc527448b9bee) (w 0x127e3388706891f 0x21ea254c67112b5 0x325449844ab9bee 0x13466fb888c897f)))))) (q (q (q (q (q (w 0x289226bcdf71091 0x37dc3ca44db9bee 0x11f66fb847c89bb 0x15da274cdf70b99) (w 0x37dc44b44eb9bee 0x13e66fb87ee89e7 0x16f220ccdf70831 0x37dc45744fd9bee)) (q (w 0x14166fb85728a03 0x1a3218dc6710635 0x37dc46645079bee 0x143e33889c48a13) (w 0x24c2292cdf711e9 0x37dc47c45279cca 0x14d66fb8b068a5b 0x156a29dcdf71211))) (q (q (w 0x37dc16c453f9bee 0x154e3388b7685b3 0xa6a2abcdf70e8d 0x19c412a429b8ce2) (w 0x7a633881e884ab 0x26522adc671150d 0x179c49845679bee 0x15ce6fb88228ae3)) (q (w 0x24c22bbcdf71579 0x19c42b645818b0e 0x160e6fb85f48adb 0x7e22c3cdf71381) (w 0x37dc49641f99bee 0x12866fb84a08b57 0x2ada248cdf70921 0x19c405345b18ce2)))) (q (q (q (w 0x16ce6fb89b0814f 0x13622dec6710df1 0xb4c49844d99bee 0xd361a6893085a7) (w 0xe22cbcdf70b2d 0x24c201cc6711bee 0x37dc04745c18f42 0x15e6fb8056811f)) (q (w 0x1f820b3cdf702cd 0x37dc3c345c39bee 0x19c46fb82908b8b 0xdf66fb837c8523) (w 0x24c217ac67105e9 0x37dc04f40ad815a 0xf66fb803c813f 0x24c2019cdf70065))) (q (q (w 0x19c408945c7987a 0x173600089348227 0x1b6c48e45d58636 0x15ec46e888f1232) (w 0x140628088011372 0x15ee003843317c5 0x175e2978acf06e9 0x1cec22d8a770a8d)) (q (w 0x2b41208d6306a2 0x2afc69282ff023e 0x1acc128825b016a 0x2b60a5803113b6) (w 0x108417a8d0709b1 0x2ae40da86f50806 0x175c1068ba30762 0x276c35986a7157e))))) (q (q (q (q (w 0x15ec10480ad0012 0x2d40a58d25036a 0x151c2a485d484a3 0x3cc280852509c2) (w 0x2ae438d8d07090a 0xff416a83b70132 0x1acc0568d0504a2 0x8340be825b0062)) (q (w 0x175c37a822d0d82 0x2afc69281b50af6 0x2d4353814b0412 0x4685831a8063) (w 0x341c2428525126a 0x288449940999a0a 0x4dc68440ad9a0a 0x26a44ab8ccb159a))) (q (q (w 0x20944168827079a 0x1bfc31589890626 0x224c34480ad0b22 0x238455c80990e36) (w 0xec41728d050d66 0xc417182e1158e 0x1a9c37a857b0bae 0x1b041068d25036a)) (q (w 0x52c104822d157e 0xbfc0454031816a 0x27fc3cf89348117 0x341c55c85251006) (w 0x11fc49980bb1526 0x377c7428a451782 0xbfc0ff83bf1452 0x8ac1168227041a)))) (q (q (q (w 0x8ec54540ad8116 0x8ac35982a6826f 0xa5423f414b8116 0xbfc0ff86171732) (w 0x94455d83a084a3 0x2b451c81370296 0xbfc0ff808b0456 0xd9c12b8ca6815b)) (q (w 0x5141428a370cde 0x119c22e8a930482 0xf546b18aeb1576 0x1af41ed804b1616) (w 0x7fc17f80ad1572 0xa642b6825c815b 0xc458583d51402 0x4473414b815a))) (q (q (w 0x29c26c425191ba 0x128c556425d99be 0x3f214cc031146e 0x7fc549845308ae) (w 0x24cc687893485ab 0x341c12e825104f6 0x7fc14c8d0505aa 0x89c106814b015a)) (q (w 0x1af455c822b045a 0x286c651800c815b 0x246a056c031015a 0x1acc056414b8b9a) (w 0x1492018c0311456 0x1340b140ad9352 0x238444983610aba 0x1a241f8404d9266))))))) (q (q (q (q (q (q (w 0x87430e425d8ae2 0x334c4f183fe8533 0xb8e400827485ab 0x254c1208c3f18e9) (w 0x1a2415742f598fa 0xd361e9834c8627 0xd9e37186e50909 0x1bec1bb868907ad)) (q (w 0x29541f18e33041a 0x1644499890f0c72 0x7b431c86031572 0xc400a44218a1e) (w 0x1246a088ef08b7 0xc8a22ec1ff11be 0x1cac1e384d98c62 0x7c21287d3081a))) (q (q (w 0xca2206c26b0886 0xf7c5df44258982 0x273401d817a8887 0x143e2a7813c8a03) (w 0x149632381c103f1 0xe5416a831711d9 0x88443b456d8b62 0x224c1f2820d177e)) (q (w 0x334c1bb8b4a8ae3 0x247431e826d062e 0x15ee00a88c511e6 0x26a4669877b10e5) (w 0x295c3d485510fe2 0x2b5420283770642 0x1c4c2bd864711a6 0x49c00a83e5041a)))) (q (q (q (w 0x15ee48781ff11c2 0x12470c8ad50641 0x22fa190c1ff041a 0xddc0af826d05aa) (w 0x7fc47081270b62 0x57c2a8856c82bf 0x49c2b8857b0642 0x7fc1f2801511c2)) (q (w 0x1ad42d6890f1126 0x894228800c82bf 0x234c26e8924844b 0xc8417f88148643) (w 0x276417285b1010e 0x834557432183fe 0x1acc35e832089bb 0xf9460d84dd07ca))) (q (q (w 0x7fc470826d0b5a 0x9ba190c20d02be 0x6746e18063029e 0x834474826d0642) (w 0x1ad446183e502be 0xddc323839480c7 0x2b542028e5d110a 0x238410683df0886)) (q (w 0x13545e5414f83fe 0x53c1208047099a 0x228402486dd062e 0x243c00a88a5024e) (w 0x8740ff88e1041a 0x24ec1b58411081e 0x26042c8820d0b6a 0x14ea023c0631c6e))))) (q (q (q (q (w 0x59c1df815d177e 0x2a4442864d0956 0xc5c72d817d010e 0x30410282090092) (w 0x83465181451142 0xa0c6434145843a 0x53c1208305019a 0x4644508049062e)) (q (w 0x81c10481b100ca 0x11440a2800d013a 0x26040ff88e1041a 0xddc6434145843a) (w 0x1eac1208a57060a 0x12418b87f3029e 0x229409388a119a6 0x229c0a2890f002a))) (q (q (w 0x87402389f90b62 0x26040ff88e10b22 0x159444980631c6e 0x1424478404780c6) (w 0x51652b88f080c7 0x81a0a7ce0f1155 0x6c422b8453165a 0x91417482d082bb)) (q (w 0x191c0f78c8b0e5e 0x9164c881f682bf 0x7941a480ed04bd 0x7447e40ed8772) (w 0x361a00ec09f0c8a 0x121400e863d0c8a 0x13f2137c90f0b62 0x1a2c21742839352)))) (q (q (q (w 0x2c9400e838a85a3 0x7648785b104de 0x902137c5751429 0xf7c50142e9864e) (w 0xc164fb84050812 0x24120825b052d 0xc863008468852f 0x72193c9fd0185)) (q (w 0x8ac50d401d9a0e 0xd2651a81b11972 0xbfc53d86b11af5 0x2a0421a825b05f2) (w 0x33d4170436b9072 0xd643ea83cf07fa 0xdac00681ad0176 0xca21b5c1ff0692))) (q (q (w 0x1ac46828d071b0a 0x28ac1e68ce31002 0x107c17f82fd0a5e 0x6d42d8819f03fe) (w 0x6d404c43fd840e 0x111204cc52f014e 0x3cc41688330642 0xa0c04f830d14f6)) (q (w 0x9541dc802f003a 0x1ac46c280990416 0x7fc1a4890f0bd6 0x552141c25b0012) (w 0x1ac404c820b0faa 0x834113822b0506 0xbf417f8a0507fa 0x7fc00a836b05ca)))))) (q (q (q (q (q (w 0x9942a8831a8133 0x1244128827b169e 0x83411384a11a0e 0x34140d6842b040e) (w 0x96c5b6825302aa 0x29c0ff890f05c2 0x8ac6a541ad8a5e 0x6b41168ad48417)) (q (w 0x28a4170825b0416 0x6b61b582e104a6 0x210c15884f91241 0x28e40568d0706ee) (w 0x55451486010856 0x89c1168d851512 0x22c0e98061041a 0x96c5b68119035a))) (q (q (w 0x26417082df04a6 0x7fc487801506d6 0x182c55d82408117 0xbfc51c840703fa) (w 0x2647428a288133 0xccc07c827a8133 0x2b6487801d1a0e 0x226c4318d9f1101)) (q (w 0x1fac29b80e102d2 0x243c24884fd1002 0x36140568a9109c2 0x29c0ff820d1a0a) (w 0x24453d40ad8a5e 0x55414289e30856 0x81420483ff0232 0x238463a80ad083e)))) (q (q (q (w 0x24cc053852f0762 0x17ac35882531912 0x2d40ff890f0692 0x9041e983bf0152) (w 0x280c1e7809906d6 0x24600a808b079e 0xeec0f481fd0809 0x105c26740ad83fe)) (q (w 0x7404f8a7b01e6 0x3ec1d08a91050a 0x36041dc8abb08ce 0x101c106822b03fa) (w 0xb6c16b84031836 0x24435880ad1266 0x243c04580870132 0xdac2f581ff0692))) (q (q (w 0x22e469801d802a 0x296c499832f0a5d 0x2662d882d48123 0x2b9a04fcdc511a5) (w 0x3e6369839707d2 0x154c1de80331185 0x1cb420188d315b2 0x1b4c10682310cce)) (q (w 0x1254079839d02f6 0x8c01680070232 0x54c2b184b50b0a 0x137c29180a706d2) (w 0x1fe443483070822 0x3d40ac802f004e 0x199c396403383fe 0xcc57c88d301f2))))) (q (q (q (q (w 0x21a4016800709be 0x9c3fc81530ac6 0xda40ff8159005e 0xce07a83070822) (w 0x2b0c14e823f04bd 0xe7436940f988a6 0xe7c11a817a81f7 0xcc26980fb0c4a)) (q (w 0xc1c1b484110a46 0x54c2b188690046 0x56401780270ff2 0x21da019c1ff01ea) (w 0x7b207dc8c31286 0xc9c29b40338066 0x4640b4c9330a9e 0x21a425b890f09c2))) (q (q (w 0xcc0ff80f502b2 0x7a670388c2835b 0x276c07c41ad835a 0x295c08880070a02) (w 0x27ec106817b06ee 0x1fc43d5853702d2 0xb34053841b07ea 0x133466f851d0a46)) (q (w 0x3cc01981ad09a6 0x243c2708119092a 0x21a425b802302a6 0x9c01784b50b0a) (w 0xce0ff80f502b2 0x1ac425b8169121d 0x134c15f8c8e81f3 0x148c07c820d02ae)))) (q (q (q (w 0x356422c83070a3a 0x15fc0198a7b0d62 0x21a425a87f90b0a 0x1c0a984e10232) (w 0x564013802f005a 0x1f9a019c1ff01ea 0x21dc492824905d6 0x13ba07cc92f11c2)) (q (w 0x7fc0ac8027005e 0x3d401985030826 0x2b0443440338a86 0x54e3f582e28223) (w 0x36144348537096e 0x138408c890f02aa 0x140a0abc1ff01ea 0x12420d6c41308de))) (q (q (w 0x55c02586b115f2 0x12cc56384b711a6 0xbc016849501e6 0x3d40ff8155016e) (w 0x12ca0abc0a70066 0x2dc166815714fa 0x7fc0aa802f0066 0x54c070415781ea)) (q (w 0x238444981d90aa2 0x55c088890f125e 0x161456b8207045a 0x32e40d680b708ea) (w 0x7fc07a84e102aa 0x1b62088c5430066 0x6b423a80730162 0x3d40198111027e))))))))) (q (q (q (q (q (q (q (q (w 0x3d4088813b147a 0x2a7c5fb81118066 0x275a0a9c03301ea 0xcb20abc4b5004e) (w 0x7660218ddd161a 0xcc10081110969 0x54c0d98bad02a6 0x251a0a9c03301ea)) (q (w 0x1ac400681690162 0x44401984e10232 0x140c208843b121e 0xbc2a080f502a6) (w 0x33c400a8a5882a7 0x54c07a815682d3 0x81a088c0330222 0x12d43fc84750b0a))) (q (q (w 0xcc5e380b7005e 0x305a017c111041a 0x8340ff8cb90a82 0x2de019802f0222) (w 0x10ea0a9c20d182d 0x140c20881531ab2 0xbc00380f50616 0x44401980b7027e)) (q (w 0x4441068ca4816f 0xbc05b80330162 0xce26486be805f 0x36b205bc9e91d15) (w 0x254c17f821b139a 0x366c05b40f58462 0x4464d48328816f 0x26b20a0c06f0281)))) (q (q (q (w 0xc0c15041538732 0x7f6368866a82af 0x68a100c6551bb9 0x25fc29841a3824e) (w 0x98a105c22712a6 0x7fc0258a4503a6 0x86e09b811e83a7 0x11ec0b1877102c9)) (q (w 0x125c09985388493 0x12e42ab857d15da 0x106c3fd87f10ba2 0xa0e17f8a5084cb) (w 0x6ea150c23517c9 0x97a0ddc58d18c6 0x89c112425f961a 0x2ac034422591d2))) (q (q (w 0x24e024809280d3 0x311215fc9a703e5 0x194466f86530d7a 0x16542c98b7485ab) (w 0x10c41e0890e85af 0x28340e642db882e 0x116c17f8a4485c7 0xcd2175c14706da)) (q (w 0xc416281ff0116 0x138411b408b8476 0x255c15e870f0d12 0x20141d689330fd6) (w 0x180423f85e51002 0x22c153860b09fa 0x125451c82eb1b0a 0x116c17182ff01e6))))) (q (q (q (q (w 0x107c113822d041a 0x51c1b68031121e 0x116c17f813703fe 0x3562045c14706da) (w 0xc4542821b003a 0x2e6414a8050826f 0x22c5148a39026e 0xbfc171836d08b6)) (q (w 0x7fc507814703fe 0x2f401883ec80a3 0x1544065408b86da 0xa22065c8891a0a) (w 0x117209bc1ff1446 0x31d4106822d0196 0x3cc24a8c970d62 0xa2448783ed00a2))) (q (q (w 0x7fc024801511ae 0x13fc358845c8197 0x8344448551024e 0x9046c789f7141a) (w 0x23cc144890f0196 0x7fc02488d700a2 0x32e0458015026e 0x8ec6c78a0d0741)) (q (w 0x31fc22e414783fe 0x13ec1c08127090e 0x51c1208c751112 0xfb409b80cb11ee) (w 0x1444798289121e 0x124045801511ae 0x205420140cb83fe 0x4de06583df00a2)))) (q (q (q (w 0x21b44b1868918ed 0x22241c0813705fa 0x235c02888f30512 0x5447b80cb03fe) (w 0xc12024c0490116 0x7fc1448a0d0456 0x4dc51d8048826f 0xfb402880150196)) (q (w 0x1b9c49240498116 0x10a2065c0f31b1a 0x125443c863d0e0a 0x21c00e80cb01e6) (w 0x138407e8cb5052a 0x3cc24a8a9104aa 0x8b4106890f00a2 0xd240da841f0456))) (q (q (w 0x22c1f681ff06da 0x76024814b017a 0x341c09385510749 0x3562024c25104f6) (w 0xd24548401d803a 0x1a5c48c84e1036a 0x22a444880010b4a 0x125420e8db711be)) (q (w 0x107c113822b01e6 0x7fc018890f08b6 0x27f43874001803a 0x13846c680f304ea) (w 0x1240da83491522 0x89c115820d0002 0x3cc24a8d0508b6 0x243c20f822d00a2)))))) (q (q (q (q (q (w 0xfb400e81ff0062 0x9d2000c36d017a 0x8d40de401d8aa2 0x14617d866e8093) (w 0x41af89eb03e5 0x2f62c885828117 0x32e45682131189 0x113a079c0c9098d)) (q (w 0x3f600085ab0936 0xb5a09bca6d0499 0xabc143838d067a 0x253c22089571002) (w 0x172c1d38b4d0ede 0x51e00081310f92 0xe3419e844905ad 0x200415782b1050e))) (q (q (w 0x22c3b7894f12ae 0x52e00081f3074e 0x7da0dec00103e5 0x40fa41f38002) (w 0x7de000835e83eb 0xd72109c00106c1 0x41b1422d8002 0x936000835a846f)) (q (w 0x1eba128c0010715 0x43e842558002 0xa26000839484f7 0xf3214ac001074d) (w 0x41f842bd8002 0xbae00085be85c7 0x102a17dc00107e9 0x420d43058002)))) (q (q (q (w 0xc2e000842c860f 0x113a18dc001086d 0x44af43218002 0xcb60008484864f) (w 0x216a197c0010915 0x424743498002 0xd76000884c86b7 0x16ea1afc0010ad1)) (q (w 0x426d43618002 0xda600084ea86c7 0x4f21b5c0010a09 0x4296413d8002) (w 0xe2e000861c86db 0x155a1cac0010ce5 0x4156439f8002 0x37600080dc855b))) (q (q (w 0x15da1d3c00114dd 0x454743ad8002 0xf360008586877b 0x16ca1f4c0010b55) (w 0x405243ed8002 0xfc60008512814b 0x2121fac0010b2d 0x401c40858002)) (q (w 0xfee00083fa8073 0x59a1bcc00106f1 0x42e141678002 0xebe00083ae87fb) (w 0x1712167c001059d 0x414843ff8002 0x75e00081d68523 0xa62205c0010a1d))))) (q (q (q (q (w 0x412e42998002 0x136000804c84bb 0x57a07dc00101f5 0x41b3415f8002) (w 0x916000824486cf 0x9920d1c0010345 0x415f42658002 0x60008098857f)) (q (w 0x160204cc1ff1335 0x15bc000440f83da 0x10460ff84528003 0x1c2a209c7d91785) (w 0xf54089441b8d66 0x107e0ff88708227 0xe9e04380a1074d 0x1ee42518c9b17ed))) (q (q (w 0x2cc0ff8471000e 0x17f45908bf68853 0x2cc2148ae318ba 0x1f22059c471000e) (w 0x12ba214c131126e 0x2fda215ccc1128a 0x27c0d3442d88e2 0x23c446188ab062e)) (q (w 0x159a04fc93511c2 0x2840f441a78f32 0xcb221ac42d0162 0x2be405384ad096e) (w 0xd942c685910d7a 0x2cc469843508e2 0xe9c0198876886f 0x10d421680a1065a)))) (q (q (q (w 0x2be405382fb0f32 0x11c41b280b311a6 0xb94246403383fe 0x29c17d87990ace) (w 0x1054019841115f2 0x164435e8437084e 0x234c0ff800b0b1a 0x10b403680870166)) (q (w 0x163c27b847106ca 0x2bf4470403388e2 0x2be469f80f880db 0xdbc20b806c81f3) (w 0x10b4050808701f2 0x1384019890f086a 0x11c42c7858d0a3e 0x356405988d303fe))) (q (q (w 0x11c4019800b0b7a 0xce21680b11186 0x1b644e83bd1191 0x1dcc03683fb10ed) (w 0x13dc1558b03060e 0x2b8c25b8ac11572 0xe3c64789490962 0x6a40be8471000e)) (q (w 0xcc0d981b900d6 0x1e05988d315f2 0x1b60198ab90705 0xc5c1078b171269) (w 0x243c38c88f11156 0xbec18d87411a7e 0x6a40be806d0556 0x2cc4698af900d6))))))) (q (q (q (q (q (q (w 0x2860ff80330372 0x3e6155852511e1 0x22ac17380d502bd 0x3e40f7856711e2) (w 0xaac17d87990e82 0x28447080cb00da 0x14c57c80071186 0x5f405988d303fe)) (q (w 0xcc0d981b90352 0x7e40e08de4800f 0x6a41c78c8e80db 0x1b2050c0330366) (w 0x191c0dc817d0556 0x6a40d980a10196 0x238409880b311a6 0x11c400387b9121e))) (q (q (w 0x1b60ff803300d6 0x230a050cd59000d 0xcc0d980a100da 0xcc0d988c280db) (w 0x138421488e08197 0x105c4a4817d1606 0x243c065806d096a 0x1ac23880070f72)) (q (w 0x27a07cc03303fe 0x4c418d8829071e 0x2cc15580f911c2 0x6cc0dc81a902fa) (w 0x243c05080cb00da 0x1ac23880070f72 0x234a003c1ff0066 0x76c2c5403395f2)))) (q (q (q (w 0xdc418c87c480db 0x19e4432409f83ee 0x49c1fa8289060e 0x11ec4aa40a18702) (w 0x94402c801b0882 0x85c4cc87c9003a 0x14dc3b982bd1002 0x2ce18387f1024e)) (q (w 0x32e1e382a90645 0x2e141e98afb0775 0x165428c40f9833e 0xa1c13a844b0022) (w 0x1d744d4816502c6 0x7dc04580590f52 0x57e0908217117a 0x9d400881950491))) (q (q (w 0x5940de8999050e 0x85c3ae87731352 0x19e41d940118242 0x19d418e81950b2a) (w 0x1d543ce87250e62 0x146c08387510ea6 0x58c226801301be 0x37e19e821702ca)) (q (w 0x1654224809f0ec1 0xa1c13a81950032 0x253c40681bd1332 0xcf406f87590ebe) (w 0x1ea456682b10426 0x4840af80111086 0x224204fc55d042e 0x21ba06fc8750442))))) (q (q (q (q (w 0x320cac0a90176 0x21bc1ac89171a02 0x254c06d4195832a 0x37c43c825305fe) (w 0x15940ca86490c8a 0x36e110815b041a 0x37e1ee8e630229 0x9dc1298bdf124d)) (q (w 0x9044a98114832b 0x36c10680df032a 0x87445586450c92 0x4562f080c081bf) (w 0x83472d83590a8a 0x245c08a419582b6 0x774731411586b2 0xb415d80cd0406))) (q (q (w 0xbf4054825b004a 0x2e641d04025822a 0x13c204897f04ee 0x2a40ff82fd004a) (w 0x83406d80df032a 0x2a4627402582b6 0x230c110802510ee 0x182c1d04025842e)) (q (w 0x2f7c4bf83e5172e 0x56c18489531cc6 0x34a016c82903fe 0x2ac5ff84d303ba) (w 0x252c47f83091cc6 0x234c325864d005a 0x230c10e820d1156 0x88443b8217004a)))) (q (q (q (w 0x224c111800c804b 0xb61068917004a 0x83401684551125 0x3d4297402d804a) (w 0x234c17a8dcc809f 0x8340168893009e 0xb60a781e9004a 0xc9a027c4170749)) (q (w 0x24d2069c41d0aa2 0x48404540db8d16 0x45652d88d281bf 0xc5c06fc38101bd) (w 0x139c2ac87c4832b 0xa1c192847700ba 0x26a40fa8b790f6e 0x1762cc87730ff6))) (q (q (w 0xb741bb82430459 0xeac1df828b0806 0xc5c3d487bb162a 0x114452081168373) (w 0x20c731863e8383 0x265c0f587010926 0x1e14542834f06a2 0x834023826d07ca)) (q (w 0x15741fa408383fe 0x29c112887d08d6 0x940ff88e10106 0x20e55c8e210442) (w 0x15cc152828f1591 0x2a40be88d30a12 0x4741358209040a 0x295c3798119024a)))))) (q (q (q (q (q (w 0x1a3c023873b1142 0xdb445987ab0d12 0x16c412a82fb05c6 0x342445881c10702) (w 0x388455c80830aca 0x238410e8025041a 0xbc4708404783fe 0x22ac023820d0bbe)) (q (w 0x38841108877043a 0x2a1455040479126 0x39c3c2408383fe 0x2dc02340a984da) (w 0x7061e5835c81cf 0x39e0f480e701ad 0x90463a83991a8d 0x115400641db81d6))) (q (q (w 0x7a613c89a300d6 0x2734120826d007d 0x4fc0ed81e9017e 0xfe13c89a300d6) (w 0x3a3c20d40bf9396 0xf8c52a85af080e 0x2fc01f814f0476 0x83402380e718f6)) (q (w 0x2fe0ed800c807f 0x4fc01f89f719c6 0x31ec13c89a300d6 0xfe106804701ce) (w 0xfc2288981017d 0x268c035813f18f6 0x11c0738279041a 0x268c03580be807f)))) (q (q (q (w 0x158438f8c20817f 0x10141a9817502e2 0x4fc10689a312fe 0x11c1c9823d01ce) (w 0x102415c80be83b7 0x2fe13c813f080a 0x252c46981a705f5 0x101c172830305e6)) (q (w 0x252c03141a783fe 0xb0415982dd14d6 0x9040d383bf07f2 0x1af4131800d1946) (w 0x5f44d1806b010e 0xe741cc80a704f2 0x39c55c81db017e 0x11c10681ff11c2))) (q (q (w 0x29ac284850680c7 0xddc1df83f90582 0x364415e883b034e 0x5f4043868b0d7a) (w 0x193428440bf814e 0x23dc45889070792 0x2fe4e3817d017e 0x284a0d3c03f1269)) (q (w 0x7fc320856705ca 0x268c05a88d3010e 0x29e405641e98d7a 0x2d6456289cd07a2) (w 0x2409f827903d2 0x2732004c9a30042 0x271c1cc839d017e 0x2bbc13c81b50342))))) (q (q (q (q (w 0x268c05a88d3027e 0x27546c8830a815b 0x69c05680090d7a 0x18c05a8aef11a6) (w 0xfc55c80a703b6 0x11c07389a3027e 0x2610681ff11c2 0x1de201fc17304e1)) (q (w 0x24ec0a7404784d2 0x224a031c20d01f2 0x87400682050276 0x33c44558063036a) (w 0x83400a832b01f2 0x18e05380430012 0x296404c81af170d 0x18e021820d00c6))) (q (q (w 0x85c43b80b71125 0x18c46180d70432 0x2b6415811680c7 0x9e013856b02b1) (w 0x2d61f083dd0b91 0x2d40b7807f1d15 0x2fe013816c816f 0x230c21582db1305)) (q (w 0x5c4060803b018e 0x20a40ff88e1017e 0xee24482fd0612 0x14040ba89c302b1) (w 0x240205fcaa103fe 0x15244a2803b05d6 0x8bc0f58591017e 0x904184810d125e)))) (q (q (q (w 0x18c1068aa10802 0x2dc05a816f0012 0xec1c98e108077 0x383201dc0b502de) (w 0x5bc1c982410602 0x20a400081fa817f 0xc242a48c1306ae 0x117c0ba824105fa)) (q (w 0x4c405f8aa10802 0x3dc07888c31236 0x320c117819b034a 0x5bc05b803b0212) (w 0x24487820d016a 0x81201dc1ff11c2 0xbac2c881e301d2 0x18c1068bdf125e))) (q (q (w 0x2ffc48080091b1a 0x224c10b88c30336 0xbac49740b58076 0x31e41fc85910c16) (w 0x3a40f081e307ca 0xeb449280b5040a 0x8340cd8bff1202 0x85c46181271b1a)) (q (w 0x2384004890f00c6 0x2d601d889303fe 0x7fc1028027040d 0xca42e38de2804f) (w 0xfe425b86650482 0x334067827d0602 0x8c10440b7841a 0x67400680a3016e)))))))) (q (q (q (q (q (w 0x18c18389a9004e 0x2d4056891b0002 0x49c10682171186 0x363448781ff11c2) (w 0xec44980250012 0x33c01181548003 0x12dc48080ab0182 0x378c497832905d6)) (q (w 0x2b4000826d17be 0x230c6c6820d016a 0x9418389a9042e 0x7fc031803b1126) (w 0x12bc48040018012 0x24bc19482eb096e 0x36341368bdf1bc6 0x1fc45a184171352))) (q (q (w 0x23840318025060e 0x11d4004890f03fe 0x28c040820d015a 0x230c000807d001a) (w 0x8e01d8893042e 0xc3c2f982eb0819 0xdb449789351bc6 0x24cc5df80a911e2)) (q (w 0x84c0ee81df033e 0xddc0138b990512 0x2b448d84e30046 0x230c0938d8d041a) (w 0x1eac18289ff042e 0x1fc40708b4305f6 0x243c0318025060e 0x224c0ff88e10012)))) (q (q (q (w 0x8e000807f0076 0x24cc18680a104b9 0x49c1bb8b990512 0x378a013c1ff11c2) (w 0x24bc17585910b12 0x11cc013826d17be 0x8c0cd8bff1202 0x403e808100fe)) (q (w 0xc1c3f880e109c2 0x363410b80251186 0x18c487803b1126 0x600481ff11c2) (w 0x21dc1108b351125 0x1c7473640238002 0xf64006811900de 0x16446f18ad71056))) (q (q (w 0x54c49784c90652 0x8c1ee83e10482 0xc1c4d487f1121e 0x9b40048063005a) (w 0x230c11088930446 0x443b820d0432 0xa0443083308047 0x2f942028e89077e)) (q (w 0x15242a785cf1266 0x83413689350046 0x27fc1108893121e 0x18c004802d060a) (w 0x443b82191186 0x9634a8b528047 0x24d44fb827f0e01 0x183c1948591004a))))) (q (q (q (q (w 0x1a2449784c90c1a 0xdb415183e112a6 0x24cc120854f055e 0xddc1ce83990726) (w 0x224c4d4883b0046 0xb41108307057a 0x243c106800110ee 0x1f5a000c00900c6)) (q (w 0x14441948425098a 0xe7c23183611352 0x15144698829060e 0x18c49782eb1202) (w 0x14c0a6891b0b32 0x224c3e589350792 0x35c10f8877043a 0x46c00088ab041a))) (q (q (w 0x5f403281b111e2 0x83404e82070412 0x224c10f887701ae 0x8e00088ab043a) (w 0x296c18382650221 0x854480817d11a6 0x3409a80c1040a 0x18c48782290046)) (q (w 0x166400481ff11c2 0x874449814d1236 0x83406b821f10ee 0xe5a011c0011156) (w 0xde4120860106aa 0xb941808405125e 0xa842ef88d31c2e 0x153c4998049073a)))) (q (q (q (w 0x224c01185490ba6 0x22ac10f821d10ee 0x2448780630002 0x5ac0344001841a) (w 0x385c26989c90182 0x234c4148a5b0612 0x258409a81c28013 0x2fac17e82151416)) (q (w 0x33c2004c22b0012 0xcb447886f5002a 0x246c2cc800109a2 0x33c46058a588047) (w 0x32c5d38534804f 0x1f2c3eb89350976 0x63c2cc802700a6 0x53448d814311e2))) (q (q (w 0x4cc487402d8456 0x2c2402281670872 0x2404075808711a6 0x3041028209042a) (w 0xb400680d9026a 0x1edc1b484e10a1a 0x212c3fd89bd0722 0x111c15e8307060a)) (w 0x7fc47080010046 0x242a480270452 0x246c0a188f1031e 0xb6455822b029a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,33),(2,220453289410566),(3,14698537099),(4,8043496574250292224111),(8,129660651857437951351054361),(10,16980295867),(11,562982392370028573),(14,1585314902959194137),(17,119854150058013),(18,37783396501995287946297384),(19,981872689965834363),(20,8486322025807343861928),(22,716158112927719513),(23,14161666199),(24,118210050777247),(25,15436464239),(26,1085470326278561883),(27,2039910),(28,517974436193370144),(30,3205007000611796708259505081933850),(31,539805633869057708348199207027),(33,1458299),(35,4427475311459307937816),(36,136900942962833),(37,16980582641),(38,614073271218403502857119776788),(39,7342218520886470377494),(40,1085495067505189033),(42,1892438),(43,34713830762588592115086239259555710356986219675665),(46,583944648542469077495657104962697379856390),(47,703177750375228977241928114187),(48,8892172912877133693081),(54,990912328974418034),(58,981898531509198990),(61,12618117929805699014681),(65,1116987825881022609),(66,302085178237160657725253959702),(68,126455045496953),(69,16926990841650492131721238),(71,37783396443447392205013017),(72,1040445876957282415),(73,435789652622731293624763629590),(74,74962293196215708481609896),(76,102266595180690),(77,23575750664013640577925126),(79,299608994709532803707403730969),(82,8855473062467905462320),(83,1007731),(89,302090618292690998554507075609),(92,5030634339232965133009376467329192),(94,1585388572990169120),(97,1585333595194130464),(98,10201276441),(100,117578587760862821385158673),(101,940929335145964265476970618906),(104,8486466158038588162219),(105,31133049944347491539558414),(106,94905178363248771642662938),(109,138546586230899),(110,708186330525489717430808944659),(111,36572035410388216220696601),(112,1540278906819895321),(118,544750443698991235197847158899),(119,954879131560116373),(121,708127092902087694368196706321),(122,132502896484505),(125,10552249258070979641366),(126,302090618292691002951010009103),(127,12987070844371237863453),(137,9335137971623513407603),(138,13825851503),(143,76171477306276163790143656),(145,2039931),(149,986376289995833478),(151,101166815191200),(155,88864902678755475015917574),(156,66196621656182437952249999),(158,4501550551669362327608),(160,111612242813067),(162,11437819058456290058262),(163,20106885856273355596054844290183192602),(164,455613017476572920945493295242),(165,20106885856273354452352195476112752662),(166,986376289995923601),(168,837765747488931879),(169,132502493855897),(171,132505111470253),(174,463044587163925313157160067187),(175,27506309275421605663858713),(176,120409074057373),(180,14631485563),(195,8043748803869186187399),(196,12618117938602933084182),(198,874019218673991593613242662943),(202,299616248301339463385859964953),(204,27202970889757340920266758),(209,11437526309087280939033),(214,7896156836882275721362),(220,1059729872821258487176098144282),(221,66499000662538279307149450),(222,1288047087694594070),(223,136355549855849),(224,37783396492997435882643485),(226,136901748498592),(227,1049440979571302569),(230,1085468677011398809),(233,9187564012986053222534),(235,626454483893474856687041249305),(236,990894184817901691),(246,2039922),(248,102816485367922),(249,1288047087694561294),(251,1396146674501828630),(254,1121528814205608112),(255,183),(256,16912916603),(261,8892168409827463389341),(264,1585335794216992797),(265,1396146674501730326),(269,76171477306276164394156204),(273,87421711753363),(274,118208171581585),(276,87421443252359),(281,103365838348433),(283,1396146124410372118),(284,222104838832168),(290,26599578134303431016497166),(291,2176963526717933445159),(292,381131705011954687059855483829009095147526),(294,4501500967538407948302),(295,72845455409661261185933454),(296,549499633853464608),(299,1117027411990839411),(300,74961997935707891241967775),(303,9335043393282626437235),(304,12550660253),(311,1139509673516597401),(314,193519952724000),(316,118208171557017),(317,563010432668467232),(321,1135039612819300527),(323,193520221224992),(324,4501500980734158323734),(328,28991971438),(330,3246987262537337356310),(331,72846303838287613058605191),(332,4612235518060972449817),(333,8080637770274096636019),(339,9298276038363923734680),(342,586849774873455586068528357398),(344,1693419987324829752),(350,27716960366),(351,302075505649831975989350187030),(355,1693419988130267192),(358,120410819158130),(359,50184158236481399798829263291211309073),(360,37783396492984790827851801),(361,139102986346610),(362,4612231017211802542172),(363,37481017459628243369394228),(364,66196141802109452939427862),(372,810744151469695129),(374,1139531116342124698),(375,8782719166170007879066882278883383),(379,4464634533977927385120),(381,28992028782),(386,27918286958),(387,28723593326),(393,1693488158186602552),(394,13577312605488510992464),(397,4501500967538407981078),(399,76473708761179823164465352),(400,549499633584963616),(401,14020088513050138345532),(402,193520221159456),(403,26599578080260235488075790),(407,3394561215127013769238),(408,14020088513050675216444),(409,37783396492987540009615392),(410,1117019165787865203),(412,716158662213771398),(413,213311497658440),(418,96218878574734),(419,16443400306),(420,4501550553319300980824),(421,13577312605488242360368),(422,842261101785858162),(428,932341340871843987),(429,4464580488031405129753),(431,4501550550019088187424),(433,409875946682949654),(435,4612213000064245301280),(437,495445992628543513),(438,4501550550020161994808),(439,1085484072322023622),(441,3247018814125625311254),(442,15436726383),(446,1020139063828835222613804711953),(450,1585329197415661585),(451,11879702640),(453,4612235518060972474397),(454,1585335794418778144),(456,1558295503815794717),(458,549501282852397088),(461,10551803340134145040398),(468,11585104750433446215706),(469,11585104749883086422042),(470,4501469473131100495894),(471,31133049944347491539533841),(474,7637789812264853913735),(478,4612235518060435603485),(480,36876296178307006592376863),(486,542264285352552721957534302230),(491,4464634533977860276256),(493,139100771573917),(499,76472675473257231524511897),(500,4501500998328492015638),(501,113811198722191),(502,4501528034771206815794),(503,8117553796213210497158),(504,1022573837773095336522956595222),(505,16926990787607296603275286),(506,36876702132790063360565273),(507,810744151469572235),(510,4501500998327954776081),(511,4501550550019021078560),(517,4501550551669362319416),(519,120409073803378),(521,837766299459616903),(524,391856603189739542),(527,76171514199764311880433839),(528,16980517037),(529,990912328974688403),(532,26297162157928485549760538),(535,4464634531228745654297),(540,534855084482648927517646463110),(542,990912325082046578),(554,932333094467477639),(560,5755947160329798508576),(574,7707625171273973753493712152436808),(575,8597218666330316988586),(576,7464233779847732961745848897241160),(591,9335169523759611019379),(593,8486434621845811880075),(594,12322920481182758518798),(596,76473708756653131980701811),(607,1139547609687883890),(611,213310893596689),(619,3357703786014794047517),(620,114852565098897936226943021),(628,4501361364196363853846),(633,4501500982933449949210),(636,34760011924706101771370518),(644,4243246565901516333082),(656,27808651527885493341773846),(659,1139547609687720050),(660,14631010397),(663,16107815023),(666,14020088505352482938909),(667,1540279456911474710),(668,1540279456911376406),(671,4058693556219932827670),(685,6936818044912748806259),(691,747785303826006044842182172686),(697,36876480744811541320515610),(698,96218610139289),(700,1761403),(705,1585333595462623264),(717,13873068568094002020408),(723,37480131907821365445066780),(731,1585329197147226129),(734,8080637785666051260531),(736,102816485163122),(741,26599578080272879938953242),(753,14905532195049669197853),(765,128106460790951),(771,539798078636118969273008988295),(777,113643565487816607464349721),(784,1288116358537748494),(797,139100570198044),(807,14352071353534037737518),(811,10551929453568162258958),(831,302092432677549112876117409814),(852,842269898684211353),(861,15502876759),(874,36574175471417386913234969),(879,932341891634372743),(886,1841989291971141638),(890,14631493755),(891,15906611389),(914,213856219643910),(916,216055242899462),(919,213308745809960),(920,220457719136328),(921,222652312666118),(922,224851335921670),(923,224853617901608),(925,139104597278907),(928,3547451),(932,132506654998697),(939,3350805),(941,3449113),(942,3514649),(943,3547417),(945,3416349),(948,3547421),(953,3514655),(956,4427475311459307946008),(958,3187015),(960,14352026281799475060742),(962,9335169492971406205080),(972,3547439),(975,14020088512500852293692),(977,2892087),(981,3547447),(986,3350841),(988,1040449725315760270),(991,128102769434758),(993,3318091),(995,222656742391880),(996,10551929453568162258970),(1005,101166412406929),(1010,3514703),(1013,3383639),(1016,3514711),(1023,76171477306276165937881288),(1033,1139531116678127770),(1040,846779546229653676),(1044,16107552879),(1045,986376289995956359),(1047,9187577559522083152025),(1048,3416435),(1067,4464634531778367258656),(1070,10551947467966604615705),(1072,1121523865061097589),(1087,1540340479806595097),(1103,1288061931101593622),(1118,16926990841650492131713038),(1125,7933036814229268979851),(1127,121510599188622),(1133,11437373169657520111647),(1140,118208171581587),(1191,3383583),(1192,932356186829086879),(1193,132502762291357),(1195,3449209),(1198,119311441690777),(1200,96768768565387),(1203,13872496542763753201752),(1205,230281935322067132098109628426),(1208,87421510426774),(1215,12148146336),(1218,3547423),(1221,284752505349182113926925770781),(1231,842269349062525062),(1233,968361891486441614),(1234,932341340871843994),(1236,3514721),(1241,3449143),(1244,3383643),(1246,3416379),(1254,12416549017),(1261,12550791341),(1262,3383607),(1263,284752808613717738307371589654),(1265,3449175),(1279,3416445),(1284,932347937941610635),(1288,213310893555784),(1291,13282155690358707970088),(1293,788217906391629963),(1295,842261101920067731),(1297,12081045679),(1299,102816686686381),(1300,12685107368),(1305,788217356300238987),(1308,132503769120943),(1314,1135044011469701289),(1323,11437499272096421175318),(1324,14631256187),(1325,13825335343),(1327,936862535235395729),(1334,16107036775),(1338,224306345467980),(1355,990912328639144095),(1362,62569253788949747051257990),(1369,14020088513050675347485),(1370,139104597278893),(1372,1761394),(1375,118208171548814),(1376,132505379938511),(1382,1693419988129865753),(1385,120410617782426),(1389,132506722107567),(1395,837765749099577482),(1400,13577348635934461386769),(1404,15435948079),(1415,2892057),(1417,990912328639144083),(1418,11585073225236054728730),(1422,103915594293390),(1425,837765749099683982),(1429,132506990739625),(1434,103366442328217),(1440,1085466477518389405),(1441,1540278906014588953),(1443,136901815566508),(1446,26296202859679909463449626),(1448,26296202859679909463449614),(1457,1085462078934950033),(1466,37481017459623294560436276),(1472,11437373169657520209951),(1481,224308761436232),(1487,1139531116543705242),(1496,37783101318056363772248104),(1500,12617777201),(1504,128104850071694),(1505,837766299459616934),(1517,11437526291494759424041),(1520,1842038771873669164),(1521,8043712770123626700938),(1522,136901010129049),(1527,132502963167313),(1536,12617969311018801094687),(1537,30830707804499984368852998),(1540,990912328639078547),(1543,1135039612819472587),(1547,932353985255563403),(1557,1751932692720738310),(1567,16174710961),(1572,1139544858761240749),(1577,37783396483989687744757812),(1578,1842004685268148230),(1582,932356186829086859),(1584,8486322025257252274310),(1588,936862535235526815),(1596,12684951709),(1597,139100368928921),(1598,12147990681),(1602,1049465169229701254),(1605,1751930493697449994),(1613,69520097636387947350704262),(1624,132503702012077),(1628,963870386017198219),(1647,16108011631),(1649,788217906391621767),(1650,986376289995923603),(1656,16913219707),(1670,98531549827096999377625094),(1708,1892466),(1714,1121528814205984944),(1733,10470006877),(1734,14362542169),(1735,139100570378413),(1737,136901748301977),(1741,11342651537),(1751,1067455378080784550),(1759,96216865103902),(1769,224306613780509),(1774,16912957563),(1775,1135039612819316912),(1776,1085481873164558512),(1777,16913219677),(1786,8322482288),(1788,1139513521874501785),(1789,139104395452569),(1856,8117414155484147122321),(1858,138554640228521),(1860,103915124400281),(1862,132503500431376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2014705 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xee11482230671 0x24128402d805a 0xec4558599005a 0x40a6891b004e) (w 0x378c02740098456 0x317408c840507be 0x2734120812b00e6 0xd140068209121e)) (q (w 0xd641f584550d7a 0xc844808cdf134a 0x24bc2648001072a 0x8ac2ba800910ee) (w 0x29646728098804f 0x8ac013802d8086 0x8ac01640278746 0xee003800c805b))) (q (q (w 0x11546fd8de319ca 0x12f42648901125e 0x8ac000832104a2 0xea022c00910ee) (w 0xf24177403b88aa 0xbfc40688ab06ee 0x356413a80f5039a 0x296c1ba84bd11a6)) (q (w 0x2384000803b1202 0x2443b822b03fe 0xfda01dc3a3005a 0x181c1c9800d015e) (w 0x8ac0a980f5039a 0x46429c890e809f 0x305c1048abf082e 0x296c22a800d0162)))) (q (q (q (w 0x20043f5804f11a6 0x401d891b071a 0xe8c01680450456 0x18cc3e1881c8077) (w 0x32c02f847908da 0x5f41e485350722 0x193411182051156 0x2443b800111a6)) (q (w 0x246c09a83a3005a 0xea2027c22b19ca 0x22ac1e4818f00ae 0x27fc02782c501ea) (w 0x200c3b487411372 0x378c1c6880d1002 0x194401d8ce51236 0x2443b822b0002))) (q (q (w 0x24d41d1802d008a 0x11401388288077 0xea013c3a3005a 0x243a013c0271bf6) (w 0x2be401dc6bd0d76 0x243c05d8438809f 0x153c58e82970c32 0x377c49982410172)) (q (w 0xbfc1ce8393080e 0x7fc02788d3039a 0x37ec11581530a92 0x19b425b83bc80a7) (w 0x90474482c11156 0x54c000897f080e 0x15e6fd89350456 0x18ac09d87bf0cd1))))) (q (q (q (q (w 0x14d40ba817b096e 0x22ac1a983bd0b4a 0x9041c98c7d080a 0x2400080570606) (w 0x37ec49a822b02a6 0xe8c01682bd1096 0x9c2a4805300af 0x19f42f6823680a7)) (q (w 0x1ac43448317124a 0xd2c30086d303da 0x24cc1ce8be505ca 0x238400083ff0a66) (w 0x9c2a4822b03fe 0x1384029892f0992 0xaf4412800910ee 0xbec3d583051062))) (q (q (w 0x234a02fc3a3005a 0x344808af106b2 0xac25289251266 0x1af4359806b082e) (w 0x4fc13c8547010e 0x1f9402f890f1346 0x8ac15e8307104a 0x9c2a483a3005a)) (q (w 0x1384029892f0992 0x305a02fc00910ee 0x26940068071154a 0x20a4297845506b2) (w 0x7fc270805300be 0x2ec64d40538456 0xdd44698455134a 0x7fc013803b15f2)))) (q (q (q (w 0xb1a013c3a30456 0xd9c5c9862f17c2 0x6fc2ac8481062a 0x24bc49280011266) (w 0x1804430405f8a2a 0xb9418b834b07da 0x17c1ce8be503da 0x15c49784c9070a)) (q (w 0x209441d85490076 0x9c15e80451002 0x41d1802d00a6 0x21dc11581ff11c2) (w 0x52412040278012 0x7b420282b902ba 0x7fc1ce8be5038a 0xb6130822b143e))) (q (q (w 0xac010803f0a8d 0x2ae40d881b5001a 0x243c4d1813f04f2 0x287c01689330a9e) (w 0x452010c22b0a92 0x22aa015c45519c6 0x8140cf81b50046 0x4ec01388f10056)) (q (w 0x8ac22a8901097a 0x33c2011c00910ee 0x296c40082bd05b2 0x234c487801504ea) (w 0x9e425e811900de 0x24044b882071436 0x287c0068a090362 0x9c47880210046)))))) (q (q (q (q (q (w 0x2443b822b0002 0x86025841e8013 0x1cbc3c58bdb0525 0x16c1e28c8b0e66) (w 0x4a42b9850901aa 0x227c1cd8183025a 0xdfc1634023862e 0x155423e8bb118a6)) (q (w 0xef455985a50ab2 0x20ec000868b0716 0x70405382bd1096 0x2d042cd40278b4a) (w 0xae11883770732 0x3a246cd81530149 0xac2048b3505ca 0x9c455823118fa))) (q (q (w 0x7fc47089350d16 0x29c15e883b1266 0x9043448c48804f 0x2cd420383990056) (w 0xae1188c7d07ca 0x27342548c3f0805 0x7fc24f855b056e 0xe1c469402d87aa)) (q (w 0xb9443b82cf06fa 0xe4c63d8403046a 0x8c47883d5005a 0x2384000802b1156) (w 0x1e6400488c303fe 0xa443a087ab130a 0x29c15e883b1266 0x1acc35e80270047)))) (q (q (q (w 0xec409c800c804f 0x246c36f8bc10806 0xd4030821b08fe 0x7fc25189db0506) (w 0xae49a82ff0d7a 0xac4788317002d 0x230c0ff88e1126a 0x3d445586b30012)) (q (w 0x42c1f7891a8057 0x1bdc560805d0a46 0x4b4094840302ee 0xe64595866f0232) (w 0x98c64281b90126 0x2f0c20981830112 0x24461800111e2 0xbfc05386b31266))) (q (q (w 0xac21080f51156 0x337c1ba8af911a6 0x7fc47080270d7a 0xbfc01584211bf2) (w 0x2be41ba8cdf11a6 0x2d8a013c0270d7a 0x12f40ab8877046a 0x24041ba8321096e)) (q (w 0x8c06d402b8002 0x24cc4978a6d0692 0xdba011c925014e 0xac18f84cb0ffe) (w 0x157c35e853d0046 0x9c2a4895d0ac2 0x902011c6b3014e 0x2ae2013c42105a6))))) (q (q (q (q (w 0x5f41a640238046 0xe3440689850f92 0x8c40008015126a 0x4c448d83631156) (w 0x7fc4708023121e 0x24ca015c0091186 0xac016c54f03da 0x82015c023121e)) (q (w 0x135c2a78933073a 0x337c46980f51156 0xac478853f15f2 0x243c09880011ab2) (w 0x230c0ff88e10046 0x22aa010c91b0012 0x153c0c289331b26 0x546f184f9010a))) (q (q (w 0x7fc47081310002 0x8427680091186 0x8c487891b02d2 0x16641bb863a8057) (w 0x65c2908b4d1bc6 0x13b401588f1062e 0x4c4000891b0042 0x7fc4708023121e)) (q (w 0x18fa010c0091186 0x363c51c854f055a 0x9a437f88d30ef2 0xefc19f82a50592) (w 0x26cc58a83ab046e 0x1db43b78377137a 0x43e4831b169a 0x8c487813102b6)))) (q (q (q (w 0xc5c05380091186 0x840ff88e111e2 0x95c025863e8057 0x1bf408782c30926) (w 0xf9c0f281e70dfe 0x60c455823107ca 0x24461802b02fa 0xf14023402b91e2)) (q (w 0x2c5406a82370b06 0x253c4de89b31002 0x227c4c5876d0ede 0x16442d688ab0306) (w 0x4c40ad80010056 0x244618023121e 0x23c418b80a70042 0x11a015c1ff11c2))) (q (q (w 0x32c11b85830786 0x27fc4d98801162a 0x1db43b7894f137a 0xc5c09887c9169a) (w 0xf1c26c8730807f 0x1161c487790f62 0xcfc023c3430661 0x152c2a68045808a)) (q (w 0x8dc2c1828704d2 0x27fc4d9880114ae 0xc5c3b6876f129e 0x1a442a5867e80a7) (w 0x2b9c469405789ca 0x1eac11b82430596 0x944480880d000e 0x42a68419050e))))))) (q (q (q (q (q (q (w 0x2384011890f0262 0x8400488c303fe 0x3cc04d405b810e 0xc941658019093a) (w 0x1eac15e89a9046e 0x176429884b10a2 0x21dc02486b10065 0xbec192803381e6)) (q (w 0x8dc3d487ab1352 0x16c499804504d2 0x64c029865700ba 0x15c0ad803f0322) (w 0x23c418b802b126a 0x8c4878131014e 0x7fc47080091186 0x6439940458002))) (q (q (w 0xf1c3d58239046e 0xdfc1bd879f101a 0x195c02e80450b06 0xfc0c8819300a6) (w 0xac49a805702b6 0x4c405388f1062e 0x244618023121e 0xfe00081ff11c2)) (q (w 0x160c19280331265 0x2e0414487a91352 0x56c0008053007e 0xc5c015893500ae) (w 0x238409880a711e2 0x243c00488c303fe 0x12446940338046 0x32404b803f90ee)))) (q (q (q (w 0x153453a8a1118aa 0x8c48781310002 0x2446181ff11c2 0x9d4220896a808b) (w 0x4c44ef8c010093 0x1fc45a68b5100b2 0xc5c5c087a91352 0x153c022893280a7)) (q (w 0x2d343d4877300a6 0x15c0008b8116a2 0x4c405388f1062e 0x2446181ff11c2) (w 0xcc2d08023121e 0x1f22029c02b126a 0x7fc4708001008a 0x153c49980091186))) (q (q (w 0x6e2022c023121e 0x234c62a83371446 0x9a416580190712 0x1dcc4d98307046e) (w 0x29d43da80450ede 0xc5c02b815b0a9e 0x238409880a711e2 0x243c00488c303fe)) (q (w 0x24d401985a10046 0x2402022c0530056 0x105c24d84b70966 0x278c400853904ea) (w 0x21c000876f129e 0x3d43c1813680af 0xb2c00c88d30e52 0x1ea4183823704d2))))) (q (q (q (q (w 0x3004024853880b7 0x64c02d87f11352 0x11402b87c90322 0x8c48781310002) (w 0x230c00b88ab014e 0x238447883170012 0x24d401985a103fe 0x9d200bc0530056)) (q (w 0x2e4c53a85390882 0xec49240458b42 0x4c400f824b0a72 0x7fc4708023121e) (w 0x1cda00fc0091186 0x315458a83c70786 0x8dc1348045003e 0x26f44d989e31002))) (q (q (w 0x195c3b6876f129e 0x24d40198053002e 0x447883170056 0x2384011890f0262) (w 0x5e00488c303fe 0x6ac49980bd01d9 0x41188d9307a6 0x5c011890f03fe)) (q (w 0xcfc0e8401f8042 0x8dc13483890682 0x1db43b18131169a 0xae3e4876f1366) (w 0x1dc202823510ed 0x4140e881cf077e 0xac18c83110e6a 0x1d8c0ad87570f6a)))) (q (q (q (w 0x7fc47087c90eda 0x24ba019c933073a 0xee26084c31d1a 0xedc41081b7133d) (w 0x4140e883bf0772 0xc1868311144e 0x1d4c019802b001e 0x1f1c3988a750f66)) (q (w 0xcbc2a5839d0076 0x3fc2d2854d1266 0x200400f88ab0422 0x1f243b6894f0ec6) (w 0x243c098815b0002 0x2446181ff11c2 0x5c00a89350042 0x26cc3b240038046))) (q (q (w 0x1e412581d511b6 0xe2439b892510ee 0x90413386b10fb6 0xee408283bf079e) (w 0x23841868311144e 0x1ed43ab815b03fe 0x7e4998d931156 0x277432b8019046d)) (q (w 0x11a00cc131129e 0x8dc13483890bc6 0xfa015c1311702 0xaa019c097011a) (w 0x1dbc01d89b30f8e 0xcc4008657064a 0x1bb400f80191096 0x24cc6c988ab02fe)))))) (q (q (q (q (q (w 0x42a5854f0a9a 0x230c0ad81ff11c2 0x24d4053890f0012 0x5f40118017002a) (w 0x1cd200cc7b50006 0x14e402c84f10036 0x26143f586571802 0x4c4143880d1002)) (q (w 0x641ce8932803f 0x2384000801f0a9e 0x243c00488c303fe 0xf5a00cc0030046) (w 0xddc1ce89330d16 0x5449a890f0002 0xa6a00fc023002e 0xeec4978cb11472))) (q (q (w 0xccc12883bf05aa 0x29c48780010a9e 0x5c00a89350042 0x7c001817d0046) (w 0xee44178a28807f 0x16e466f830d0a56 0x1ac43d6802b119e 0x1c94399858b15a6)) (q (w 0x3004043803309c2 0x1fac4ff89010cae 0x200c0c689850f56 0xa1c128880d1002) (w 0x56c0ff88e10002 0x24d401080a7121e 0x6040be8023002a 0x24cc6c988ab02fe)))) (q (q (q (w 0x244618017007e 0x120c19140458006 0xee408283bf03aa 0x1eb4015830d0622) (w 0xcc39287330ea2 0x1da43d589ff0cae 0xc944068803130a 0x1142a58a750076)) (q (w 0x364c455818102fe 0x6400f803f1266 0x56c0ff88e10002 0x29c48780091186) (w 0x8c00b8015126a 0x3b200cc00302fa 0x1694455823107a6 0xc0be80190b22))) (q (q (w 0x7fc00b8015126a 0xbe435440038046 0xad40338241053a 0x6ac0f883bb03ce) (w 0x5e118816107a6 0xba41cc82f90801 0x343421440198462 0x284462a877d0636)) (q (w 0x1054007843f1726 0x138423881ad001a 0x13a42c5858d1202 0x43c084801911a6) (w 0x4c400081e5021a 0x7fc4708023121e 0x16742d080091186 0x5c6ee88f10462))))) (q (q (q (q (w 0xc2c885a51156 0x1f2200cc6e10042 0x152462a824500ae 0x10421f81791726) (w 0x6b40068415001e 0x1384166802f08e2 0x10f42c5858d1202 0x4c400088d309d2)) (q (w 0x16944558591121e 0xf741208399025e 0x7fc470801907c2 0x8c401180091186) (w 0x22ac00b8ddd11e2 0x8400185910b4a 0x96c1da40198dc2 0x7e07a852f19be))) (q (q (w 0xa542e584411805 0x234c274864b009e 0xc6c006800f003e 0x640be81a9034a) (w 0x167445580171bba 0x437085a50b42 0x2384011890f0262 0x8400488c303fe)) (q (w 0x9a007c5910006 0x20a457c84b70e92 0x418d8295002f 0x2384011890f0262) (w 0xc00488c303fe 0x234c00789350b22 0x5f41a382ec8033 0x7fc21e81d90032)))) (q (q (q (w 0x153c01086fd002a 0xc1f284bf1266 0x243c2c8800f126a 0xb4c118826f0046) (w 0x164400789350006 0x153c1bb8312803f 0x9044998d8f156a 0x164400182d30a4e)) (q (w 0x22ac44f876f12ae 0x24d400a88f1003e 0x8c4878131001e 0x2446181ff11c2) (w 0x1442db892e804f 0x318449984a70a9e 0x6ec0e3841303da 0xebc480800701a2))) (q (q (w 0x1f6c43b8d59124a 0x9c11d839905f2 0x164401080030002 0x22ac44f894f1002) (w 0x24d400a88f1003e 0x8c4878131001e 0x2446181ff11c2 0x10c60481d8804f)) (q (w 0x8429b801909c2 0x1dbc4f181830b22 0x23c400f88ab113e 0x4c40078935002a) (w 0x7fc4708023121e 0xb401380091186 0x3e0018023121e 0x24cc5608967125d)))))))) (q (q (q (q (q (q (q (w 0x107448081ed0966 0x35644924019882e 0x21c40289570032 0x1fa427a85110a16) (w 0x195c00d8059000a 0x1f2407280030a72 0x842b7880d130a 0xa1c40087eb0a6e)) (q (w 0x2384098800f0002 0x243c00488c303fe 0x243c001802d0046 0x54411b40038046) (w 0xbec12687ab010e 0xc0628892800b 0x28cc3598cb88013 0x3e00181ff0366))) (q (q (w 0xdd405380fd01a5 0x243c35881ed124a 0x3c46181210d66 0x224c0ff88e10002) (w 0x1c48080090006 0x25840a085bc801f 0x24bc49282ff1ab2 0x240008395075a)) (q (w 0x49c00389010016 0x23840018893121e 0x1fc40c4400b83fe 0x35640fb89250f52) (w 0x2c02180a7061a 0x24cc1c080071202 0xc449890f024e 0x2b6a005c1ff11c2)))) (q (q (q (w 0xdb449784b70c02 0xdd405386d50072 0x2c35e8ab9124a 0x400789330702) (w 0xc44981ff11c2 0x2e00389010012 0x105c25b8c691185 0x41f48321000a)) (q (w 0x164788317014e 0x337c43b84c90641 0x417f82fd125e 0x2cc0da88c2801f) (w 0x41f483cd000a 0x224c093800b0012 0x29c0ff88e10006 0x276c5148b46800b))) (q (q (w 0xadc0fe8a388033 0x64014829f0566 0x1466f804b148a 0x24941d68901001e) (w 0x49c0f680a70d62 0x224c0ff88e1121e 0x1acc00580090006 0xc845f7836c800b)) (q (w 0x1cec0dc88f08033 0x204c4d4868902fa 0x2b0406188570b52 0x2ae4153866f096e) (w 0x4f4497801906ea 0x224c1c0800f124a 0x24cc0ff88e10006 0x6e0008009000a))))) (q (q (q (q (w 0x93c12c80870c41 0x26144d48275096e 0x180415888451086 0x24bc00c83750036) (w 0x4492800f027a 0xc44989330702 0x2400281ff11c2 0x654461401b8d7a)) (q (w 0x2c4c0be81af11e2 0x1eac0a2401f8b16 0x1a243f989350e76 0xe0421780e105a2) (w 0x23840018893024e 0x6546df402183fe 0x8e0be88f11646 0x24d44618d8b0079))) (q (q (w 0x8c00a81b50356 0x7c0be800d04b6 0x401084e10b16 0x356400d890f0016) (w 0x224c00480051266 0x7e0ff88e10006 0xa1c1eb83f11001 0x46ac801f0b22)) (q (w 0x1449983810012 0x224c00d890f024e 0x7e0ff88e10006 0x11fc0e380b901a1) (w 0xdcc2f7835a8043 0x19bc6d784b70486 0x8609380210cd6 0x276c00686df023d)))) (q (q (q (w 0xcd40108015081e 0xeb449789010032 0x7c492800f0816 0x400d890f024e) (w 0x24cc1c0800b0012 0x23840018893000a 0x2b6c0df400b83fe 0x7415884b70c02)) (q (w 0x1ea44ee89a91076 0x2ae4487812703ee 0x24cc1c080090002 0x23840018893000a) (w 0x10c18680a703fe 0x2c0538d590016 0x126424e8326800b 0xf02005c18d003a))) (q (q (w 0x1bd40b4401b8166 0x37d41c08018803b 0x7fc470800104f6 0x7448d80031126) (w 0x1e8c0d14019925e 0x2f0c2948243050e 0xbfc00a84210416 0xa9c300808e803f)) (q (w 0x1b141c0801f126a 0x6400588c31236 0x741ca892f05fe 0xc449890f000a) (w 0x7e00081ff11c2 0x18ac478820b08c1 0x2446b28035096e 0x230c00f89331bea)))))) (q (q (q (q (q (w 0x24bc17f80190016 0x12541d68395124a 0x1400e891b0002 0xc449890f024e) (w 0x7b2005c1ff11c2 0x40258de309f2 0x224c09380051236 0x24cc0ff88e10006)) (q (w 0x32e40398a32803f 0x337a010cbe312a2 0x243c499801f0d62 0xcec2f88780803f) (w 0xac4225801304e6 0x20ec0b281a30b06 0x1fac3af87ab1002 0x49c03d83730fe6))) (q (q (w 0x65c0a340238702 0x4404f87a914ae 0x105c01088c309ae 0x400f83810046) (w 0x49c002891b058a 0x23840018893121e 0x46005890103fe 0x230c3f8887f0041)) (q (w 0x2404008836b060e 0x7fc470890f0016 0x7448d80031126 0xbfc00c400b800a) (w 0x8cc43b84c9125e 0x24d42cc88ab07ca 0x413d82510642 0x46002801d1236)))) (q (q (q (w 0x28e42f582850129 0x193c17f804b0cde 0x21dc26484c7125e 0x378c2c983e50466) (w 0x2404002891b058a 0x2ec3104019896e 0x224c0ff88e1010e 0x378466f401f8006)) (q (w 0x12c42188475001e 0x20344c2801f0966 0x12dc4658019050e 0x1400e81ff0002) (w 0x6648080110016 0xa9c13b83e51471 0x10c42fd81d304c6 0xb8416f80750866))) (q (q (w 0x337a010c1ff05fe 0x261400f80210d7a 0x400c8275101a 0x4400580050006) (w 0x6e455c40199202 0xe4423287b9001e 0x230c01888f1031e 0x26144dc885d003e)) (q (w 0xa1c40688011352 0x240400c88ab0b32 0x224c0ff88e10002 0x1400e891b0006) (w 0x1af41ba40058016 0x2c00284950022 0x89c5dc40058012 0x22ac54b856718f2))))) (q (q (q (q (w 0xa646f186170c3e 0x24bc6fa804b181e 0x297c04388770992 0x105c27084ad0966) (w 0x16444618b4301c2 0x6c3f88799096e 0xc1c17d832104a2 0x234c44988e10002)) (q (w 0x7fc48786c5000a 0x2600186b31b1a 0x48c00486b115f1 0xda004c00511a6) (w 0x243c6c68127075a 0xc44981ff11c2 0x48c35980091202 0x254c74282408013))) (q (q (w 0x24d413d882915f2 0x234c00082270f0a 0x24499855d000a 0x52a005c0031126) (w 0x27c0af8197062e 0x400588c30242 0x15740ff88e10702 0xc44980091266)) (q (w 0x1ba42d3400b9156 0xa1c28b844908f6 0x255c4008acd0562 0x1dbc4a78043057e) (w 0xfcc0de830d048e 0x15741c082950116 0x20c07d400f8242 0x211474289850482)))) (q (q (q (w 0xfd4566882915f2 0x157400288d30002 0x230c09080091266 0xc44981ff11c2) (w 0x1d6416582bc8023 0x1d440838163009a 0x234c00080971856 0x24cc2ae8381000a)) (q (w 0x7fc47081210012 0x660c880031126 0x30c14380130491 0x26cc40081650426) (w 0xe043b7894f0eb6 0x1a4c00c40138aba 0x24d46ee80110d2a 0x4c0f983a31156))) (q (q (w 0x234c005800f0326 0x4840048933000a 0x224c0ff88e11186 0x3a02008c0010006) (w 0xbb42d68b9f01de 0x4c07d801107ca 0x4007817d0326 0x24499800511a6)) (q (w 0x484005891b1156 0x224c0ff88e11186 0x3740cc400f8006 0x16404b875d0ee6) (w 0x37c0fb88bd0f52 0x3c4788161061a 0x234c00088c30242 0x7fc4708381000a))))))) (q (q (q (q (q (w 0x224c00489330aba 0x2c48d88ab0006 0x466ac8af8801f 0x4e4ee82bd14ae) (w 0x10f40aa401991a6 0x2b342c8868b00da 0x64400883b050e 0x24d413088f11bba)) (q (w 0x20ac10287850232 0x246c00782270342 0xe0400280010016 0x24cc2ae81ff11c2) (w 0x22ac00188930012 0xa2407184f28017 0x1d4c1468a17020e 0x1cc401288190dd2))) (q (q (w 0x145c13987c70b4e 0x2b34158844b08f6 0x58c0b280c3050e 0xe043ac88011076) (w 0x42b780130aba 0x24cc1c0800511a6 0x238400188930012 0x3e005833703fe)) (q (w 0x24cc1c080050031 0x238400188930012 0x285c144401383fe 0x9cc3e383171032) (w 0x113423d859305ae 0xe341438acd0562 0x200441d81650186 0x3c48d80130eb2)))) (q (q (q (w 0xe0400288d30002 0x24cc2ae81ff11c2 0xcdc00188930012 0x1a2c17b400f8016) (w 0x67c49a8de30b82 0x246c04f88c307b6 0x7fc47083810002 0x224c00489330aba)) (q (w 0x23c400588ab0006 0xa240038a5a8027 0x5841dd830d053a 0x3c47880130356) (w 0x24cc1c0800511a6 0x238400188930012 0x2c1ee823f03fe 0x16b416940079156))) (q (q (w 0x3e053801d0402 0x61c4808a5b07f9 0x6740cf81a1001a 0x894113820510ee) (w 0x48448788c311d2 0x3c0038119024e 0x234c47088ab0016 0x24cc2ae81ff000a)) (q (w 0x1e00188930012 0x2e46986bd15f1 0xefc0c5828f0751 0x1cd439d81d711e2) (w 0x16446e98935137a 0xe2c18284490d12 0xd7c1fa836d04a2 0x1446980010016))))) (q (q (q (q (w 0x24499855d0702 0x243c08e8125000e 0x224c0ff88e1024e 0x49c48785790006) (w 0xc44981ff11c2 0x113423d8b748017 0x184c15881030202 0x59406182870422)) (q (w 0x1d744d4883b02c6 0xc340fb87a913ba 0x15741c08043014e 0x1a6c19e8288801b) (w 0x1f1c40c8835142e 0x9d45878164801f 0x3e0078449089a 0x99c007801106d9))) (q (q (w 0x234c3448ab50482 0x342ae8381000a 0x224c00489330016 0x40ff88e10006) (w 0x164416985a30b3e 0x3e00385a5126a 0x3c1fa801710ad 0x234c2c885a5126a)) (q (w 0x342ae8381000a 0x2449980070016 0x7fc47080031126 0x44128400f8002) (w 0x157400288d3001e 0x24cc003800b001a 0x238400188930012 0x152007c00103fe)))) (q (q (w 0xbdc57c880107e2 0x144698251050e 0x2c006855d0702 0x224c0048933000e) (w 0x40ff88e10006 0x72c58a4011801e 0x1d744de81630392 0x4e52b87a90f4a)) (q (w 0x75c12f81131051 0x23c400a83d50846 0x169448d89350026 0x3c00885910b32) (w 0x1574003800b001a 0x1400489330702 0x7fc47080031126 0x2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h95 h96 h112 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014705 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,Z761,(R u96 (R Z1653 u95 95) 96),Z2647⟩,⟨⟨Z288,Z3918,Z288,Z288⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R u123 Z2941 123)⟩,⟨⟨Z471,(R (R Z4109 u53 53) u117 117),Z471,Z471⟩,(R u96 Z1222 96),Z2109,(R Z3229 u128 128)⟩,⟨Z620,Z1404,Z2309,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u48 Z795 48),Z1765,Z2692⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,(R (R Z1075 u81 81) u117 117),Z1979,Z2997⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,Z1264,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z648,Z1444,(R u48 Z2343 48),Z3561⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z365,Z3975,Z365,Z365⟩,(R u82 Z1120 82),(R u48 Z2025 48),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,(R u18 Z1302 18),Z2211,Z3339⟩,⟨Z668,Z1506,(R u63 (R u48 Z2392 48) 63),Z3613⟩⟩,⟨⟨⟨Z218,Z3886,Z218,Z218⟩,(R Z966 u81 81),(R u98 Z1841 98),Z2884⟩,⟨⟨(R u1 Z417 1),(R (R Z4045 u53 53) u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z3177⟩,⟨Z587,(R Z1366 u59 59),Z2258,Z3445⟩,⟨Z718,(R u96 Z1540 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z775 u95 95) u111 111),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2655⟩,⟨⟨Z302,Z3924,Z302,Z302⟩,Z1021,(R u98 Z1936 98),Z2965⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R u96 Z1228 96),(R Z2116 u97 97),(R u63 Z3236 63)⟩,⟨Z625,(R Z1420 u32 32),(R Z2324 u111 111),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,Z1778,(R Z2699 u114 114)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u18 Z1083 18),Z1991,(R Z3013 u114 114)⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,Z1274,(R u98 Z2158 98),Z3319⟩,⟨Z653,Z1471,Z2361,Z3578⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3868,(R Z188 u66 66),(R Z188 u66 66)⟩,Z935,(R u34 Z1811 34),(R u63 Z2823 63)⟩,⟨⟨Z388,Z3980,Z388,Z388⟩,Z1142,(R u48 Z2031 48),(R Z3093 u59 59)⟩,⟨Z555,(R u82 Z1322 82),Z2223,Z3392⟩,⟨Z678,Z1510,(R u63 Z2399 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3900,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z972 18),Z1856,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,Z2071,Z3196⟩,⟨Z594,(R u123 Z1371 123),(R Z2271 u112 112),Z3458⟩,⟨Z722,Z1551,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,Z779,(R u98 Z1736 98),Z2666⟩,⟨⟨Z308,Z3934,Z308,Z308⟩,(R (R Z1045 u17 17) u53 53),(R u98 Z1948 98),Z2971⟩,⟨⟨(R Z506 u66 66),Z4120,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1239,(R u34 Z2125 34),(R u63 Z3244 63)⟩,⟨Z630,(R u96 Z1427 96),Z2329,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z815 96),Z1789,Z2773⟩,⟨⟨Z341,Z3959,Z341,Z341⟩,(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z531,(R (R Z4159 u53 53) u117 117),Z531,Z531⟩,(R Z1285 u81 81),Z2170,Z3324⟩,⟨Z658,Z1481,Z2375,Z3585⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3878,(R Z193 u66 66),(R Z193 u66 66)⟩,Z949,(R u98 Z1827 98),Z2859⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1154,Z2044,(R u123 Z3106 123)⟩,⟨Z560,(R u82 Z1329 82),(R u48 Z2230 48),Z3412⟩,⟨Z694,(R u96 Z1528 96),(R u48 Z2450 48),Z3642⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3907,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z985 18),Z1893,Z2912⟩,⟨⟨(R u65 Z443 65),(R (R Z4060 u53 53) u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1203 u32 32),Z2080,Z3201⟩,⟨Z612,(R u123 Z1383 123),Z2282,Z3464⟩,⟨Z746,(R u63 Z1571 63),Z2601,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u48 Z786 48),Z1751,Z2679⟩,⟨⟨Z320,Z3938,Z320,Z320⟩,Z1063,Z1964,(R Z2989 u50 50)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1251,(R u34 Z2135 34),(R u63 Z3265 63)⟩,⟨Z643,(R u96 Z1437 96),(R u48 Z2333 48),Z3543⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),Z2794⟩,⟨⟨Z345,Z3965,Z345,Z345⟩,(R u82 Z1113 82),(R u48 Z2016 48),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R u18 Z1290 18),(R Z2195 u59 59),Z3331⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R Z2381 u112 112),Z3591⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u98 Z1837 98),Z2872⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,Z1161,(R Z2059 u112 112),(R u63 Z3128 63)⟩,⟨Z564,Z1341,(R u48 Z2240 48),Z3432⟩,⟨Z703,Z1535,(R u48 Z2458 48),Z3668⟩⟩,⟨⟨⟨Z261,Z3914,Z261,Z261⟩,(R u82 Z999 82),(R u34 Z1911 34),Z2922⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1213 96),Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨Z616,Z1397,Z2297,Z3489⟩,⟨Z750,(R u96 Z1643 96),(R Z2620 u59 59),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z771 u95 95),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2652⟩,⟨⟨(R Z296 u66 66),Z3919,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),(R u34 Z1924 34),(R u123 Z2942 123)⟩,⟨⟨Z472,Z4110,Z472,Z472⟩,(R u96 Z1223 96),(R Z2112 u97 97),(R u63 Z3232 63)⟩,⟨Z621,Z1410,Z2311,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,Z804,Z1766,(R Z2695 u114 114)⟩,⟨⟨Z331,Z3949,Z331,Z331⟩,Z1076,Z1982,Z2998⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1267,(R u98 Z2152 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z650,Z1447,(R u48 Z2344 48),Z3572⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,Z917,(R u34 Z1802 34),(R u63 Z2811 63)⟩,⟨⟨Z377,(R (R Z3976 u53 53) u117 117),Z377,Z377⟩,(R u82 Z1121 82),(R u48 Z2026 48),(R u123 Z3068 123)⟩,⟨Z550,(R u18 Z1303 18),(R u123 Z2212 123),Z3341⟩,⟨Z669,Z1507,(R u63 Z2394 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3895,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z967 u81 81),Z1850,Z2898⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z3182⟩,⟨Z588,(R Z1367 u59 59),Z2265,Z3452⟩,⟨Z719,(R u96 Z1541 96),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z776 u95 95) u111 111),(R u34 Z1719 34),Z2656⟩,⟨⟨Z304,Z3928,Z304,Z304⟩,Z1023,(R u98 Z1937 98),Z2966⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,Z1231,Z2117,(R u63 Z3238 63)⟩,⟨Z626,(R u96 Z1421 96),(R (R Z2325 u111 111) u125 125),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z809 96),Z1779,Z2753⟩,⟨⟨Z335,(R (R Z3956 u53 53) u117 117),Z335,Z335⟩,(R u18 Z1089 18),Z1997,(R Z3015 u114 114)⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,Z1280,(R u98 Z2160 98),Z3320⟩,⟨Z654,Z1473,Z2363,Z3579⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3873,(R Z189 u66 66),(R Z189 u66 66)⟩,Z937,(R u34 Z1812 34),(R u63 Z2824 63)⟩,⟨⟨Z399,Z4017,Z399,Z399⟩,Z1148,Z2040,(R Z3094 u59 59)⟩,⟨Z556,(R u82 Z1323 82),(R u48 Z2224 48),Z3395⟩,⟨Z690,Z1519,(R u63 Z2401 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z974 18),Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,Z2074,Z3198⟩,⟨Z599,Z1375,(R Z2272 u112 112),Z3460⟩,⟨Z723,(R u63 Z1566 63),Z2594,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u48 Z781 48),(R u98 Z1739 98),(R Z2670 u50 50)⟩,⟨⟨Z309,(R (R Z3935 u53 53) u117 117),Z309,Z309⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1950 98),Z2977⟩,⟨⟨(R Z507 u66 66),Z4121,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1242,(R u34 Z2126 34),(R u63 Z3245 63)⟩,⟨Z632,(R u96 Z1432 96),(R u48 Z2330 48),Z3539⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,(R u96 Z817 96),Z1790,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z342,Z3960,Z342,Z342⟩,(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z532,(R (R Z4160 u53 53) u117 117),Z532,Z532⟩,(R Z1286 u81 81),Z2174,Z3325⟩,⟨Z659,Z1490,(R Z2377 u112 112),Z3586⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,Z950,(R u98 Z1828 98),Z2860⟩,⟨⟨Z403,(R (R Z4029 u53 53) u117 117),Z403,Z403⟩,Z1155,Z2047,(R Z3123 u128 128)⟩,⟨Z561,(R u82 Z1331 82),Z2233,Z3417⟩,⟨Z695,(R u96 Z1529 96),(R u48 Z2453 48),Z3644⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3908,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z986 18),(R (R Z1901 u97 97) u117 117),Z2918⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1210 96),Z2083,Z3221⟩,⟨Z613,(R u123 Z1387 123),Z2283,Z3465⟩,⟨Z747,(R u63 Z1572 63),Z2604,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,Z788,Z1752,Z2680⟩,⟨⟨Z323,Z3939,Z323,Z323⟩,(R (R Z1071 u81 81) u117 117),Z1965,(R Z2990 u50 50)⟩,⟨⟨Z513,(R (R Z4128 u53 53) u117 117),Z513,Z513⟩,(R Z1256 u17 17),(R u34 Z2137 34),(R u63 Z3266 63)⟩,⟨Z645,(R u96 Z1438 96),Z2339,Z3546⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,(R u82 Z906 82),(R Z1796 u97 97),Z2795⟩,⟨⟨Z346,Z3969,Z346,Z346⟩,(R u82 Z1114 82),(R u48 Z2019 48),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z543,Z4164,Z543,Z543⟩,(R u18 Z1296 18),(R Z2196 u59 59),Z3333⟩,⟨Z665,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1838 98),Z2880⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1167,(R Z2061 u112 112),(R u63 Z3136 63)⟩,⟨Z565,Z1342,(R u48 Z2241 48),Z3434⟩,⟨Z704,Z1536,(R u48 Z2459 48),Z3670⟩⟩,⟨⟨⟨Z262,Z3915,Z262,Z262⟩,(R u82 Z1000 82),(R u34 Z1916 34),(R Z2933 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4103,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1215,Z2097,(R (R Z3225 u125 125) u128 128)⟩,⟨Z617,Z1398,Z2299,Z3491⟩,⟨Z751,(R u96 Z1644 96),Z2630,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3760,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z773 u95 95) u111 111),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2653⟩,⟨⟨(R Z298 u66 66),Z3922,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1011 82),Z1929,Z2948⟩,⟨⟨(R Z483 u2 2),Z4111,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u96 Z1225 96),(R Z2114 u97 97),(R u63 Z3234 63)⟩,⟨Z622,Z1414,Z2320,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,(R Z1769 u33 33),(R Z2696 u114 114)⟩,⟨⟨Z332,Z3950,Z332,Z332⟩,(R u18 Z1081 18),Z1983,Z3004⟩,⟨⟨Z520,(R (R Z4153 u53 53) u117 117),Z520,Z520⟩,Z1268,(R u98 Z2154 98),Z3317⟩,⟨Z651,Z1469,(R u48 Z2345 48),Z3574⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,Z922,(R u34 Z1803 34),(R u63 Z2814 63)⟩,⟨⟨Z378,Z3977,Z378,Z378⟩,Z1129,(R u48 Z2028 48),Z3071⟩,⟨Z551,(R u82 Z1316 82),(R u123 Z2216 123),Z3361⟩,⟨Z671,Z1508,(R u63 Z2396 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3896,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z969 u81 81),Z1852,Z2901⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,Z2067,Z3194⟩,⟨Z590,Z1369,Z2269,Z3454⟩,⟨Z720,(R u96 Z1542 96),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3764,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z777,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2664⟩,⟨⟨Z305,Z3929,Z305,Z305⟩,Z1025,(R u98 Z1942 98),Z2968⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1235,(R u34 Z2119 34),(R u63 Z3239 63)⟩,⟨Z627,(R u96 Z1425 96),(R (R Z2326 u111 111) u125 125),Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z811 96),Z1781,Z2767⟩,⟨⟨Z336,Z3957,Z336,Z336⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,(R Z1282 u81 81),(R u98 Z2161 98),Z3321⟩,⟨Z656,Z1478,Z2365,Z3581⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z940 u17 17),(R u34 Z1815 34),(R u63 Z2826 63)⟩,⟨⟨Z400,Z4022,Z400,Z400⟩,Z1151,Z2041,(R Z3096 u59 59)⟩,⟨Z557,(R u82 Z1325 82),(R u48 Z2228 48),Z3397⟩,⟨Z692,Z1520,(R u63 Z2402 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z981 18),(R (R Z1875 u33 33) u53 53),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1198,Z2076,Z3199⟩,⟨Z600,(R u123 Z1376 123),(R Z2274 u112 112),Z3462⟩,⟨Z724,(R u63 Z1568 63),Z2598,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,Z782,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50)⟩,⟨⟨Z310,Z3936,Z310,Z310⟩,Z1051,Z1958,Z2978⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,(R u34 Z2128 34),(R u63 Z3246 63)⟩,⟨Z633,(R u96 Z1433 96),(R u48 Z2331 48),Z3540⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,(R u96 Z820 96),Z1791,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z343,Z3963,Z343,Z343⟩,(R u82 Z1108 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z539,(R (R Z4161 u53 53) u117 117),Z539,Z539⟩,(R Z1287 u81 81),(R Z2191 u59 59),Z3327⟩,⟨Z660,(R Z1494 u95 95),(R Z2378 u112 112),Z3587⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,Z951,(R u98 Z1829 98),Z2862⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,Z1156,Z2053,(R u63 Z3125 63)⟩,⟨Z562,(R u82 Z1332 82),(R u48 Z2235 48),Z3418⟩,⟨Z697,(R u96 Z1530 96),(R u48 Z2456 48),Z3651⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3912,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z997 82),(R (R Z1903 u97 97) u117 117),Z2919⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,(R Z2089 u33 33),Z3222⟩,⟨Z614,(R Z1388 u95 95),Z2286,Z3467⟩,⟨Z748,(R u63 Z1573 63),(R Z2616 u59 59),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u48 Z790 48),Z1763,Z2690⟩,⟨⟨Z328,Z3940,Z328,Z328⟩,(R (R Z1072 u81 81) u117 117),Z1968,Z2992⟩,⟨⟨Z515,Z4129,Z515,Z515⟩,(R Z1260 u17 17),(R u98 Z2145 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z646,(R u96 Z1439 96),(R u48 Z2341 48),Z3553⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,(R u82 Z907 82),(R Z1798 u97 97),Z2799⟩,⟨⟨Z347,Z3970,Z347,Z347⟩,(R u82 Z1115 82),(R u48 Z2020 48),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z544,Z4165,Z544,Z544⟩,(R u18 Z1297 18),(R u123 Z2204 123),Z3335⟩,⟨Z666,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z964 u81 81),(R u98 Z1839 98),Z2881⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2062 u112 112),(R u63 Z3137 63)⟩,⟨Z572,(R Z1363 u59 59),(R u48 Z2242 48),Z3437⟩,⟨Z705,(R u96 Z1538 96),(R u48 Z2460 48),Z3675⟩⟩,⟨⟨⟨Z275,Z3916,Z275,Z275⟩,(R u82 Z1007 82),(R u34 Z1917 34),(R Z2934 u59 59)⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,(R u96 Z1216 96),Z2102,(R (R Z3226 u125 125) u128 128)⟩,⟨Z618,Z1402,Z2300,Z3495⟩,⟨Z752,(R u96 Z1646 96),(R u123 Z2640 123),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z774 u95 95) u111 111),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2654⟩,⟨⟨Z300,Z3923,Z300,Z300⟩,(R u82 Z1012 82),(R u98 Z1932 98),(R Z2963 u125 125)⟩,⟨⟨(R Z484 u2 2),Z4112,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 Z1226 96),(R Z2115 u97 97),(R u63 Z3235 63)⟩,⟨Z624,(R Z1415 u32 32),(R (R Z2323 u111 111) u125 125),Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z806 96),Z1777,(R Z2697 u114 114)⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R u18 Z1082 18),Z1988,Z3010⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,Z1273,(R u98 Z2157 98),Z3318⟩,⟨Z652,Z1470,Z2354,Z3575⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,Z934,(R u34 Z1810 34),(R u63 Z2815 63)⟩,⟨⟨Z385,Z3979,Z385,Z385⟩,Z1141,(R u48 Z2029 48),(R Z3092 u59 59)⟩,⟨Z554,(R u82 Z1319 82),(R Z2218 u111 111),Z3385⟩,⟨Z677,Z1509,(R u63 Z2398 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3897,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,Z1854,Z2904⟩,⟨⟨(R u1 Z426 1),Z4049,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1186,Z2070,Z3195⟩,⟨Z591,Z1370,(R Z2270 u112 112),Z3456⟩,⟨Z721,Z1545,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩⟩⟩,⟨⟨⟨⟨Z88,Z3765,Z88,Z88⟩,Z778,(R u98 Z1735 98),Z2665⟩,⟨⟨Z307,Z3930,Z307,Z307⟩,Z1037,(R u98 Z1943 98),Z2969⟩,⟨⟨Z498,(R (R Z4119 u53 53) u117 117),Z498,Z498⟩,Z1236,(R u34 Z2122 34),(R u63 Z3240 63)⟩,⟨Z628,(R u96 Z1426 96),(R (R Z2328 u111 111) u125 125),Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1782,Z2768⟩,⟨⟨Z340,Z3958,Z340,Z340⟩,(R u18 Z1095 18),(R Z2006 u111 111),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z530,(R (R Z4158 u53 53) u117 117),Z530,Z530⟩,(R Z1283 u81 81),Z2166,Z3323⟩,⟨Z657,Z1479,Z2374,Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,Z948,(R u98 Z1826 98),(R Z2829 u53 53)⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,Z1153,Z2043,(R u123 Z3101 123)⟩,⟨Z559,(R u82 Z1328 82),(R u48 Z2229 48),Z3399⟩,⟨Z693,(R u96 Z1527 96),(R u48 Z2448 48),Z3641⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3906,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),Z1880,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,Z2077,Z3200⟩,⟨Z605,Z1381,Z2276,Z3463⟩,⟨Z729,(R u63 Z1569 63),Z2600,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3794,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u48 Z784 48),Z1746,Z2678⟩,⟨⟨Z317,Z3937,Z317,Z317⟩,Z1052,Z1959,Z2984⟩,⟨⟨(R Z510 u66 66),Z4123,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1248,(R u34 Z2134 34),(R u63 (R Z3247 u59 59) 63)⟩,⟨Z634,Z1436,(R u48 Z2332 48),Z3542⟩⟩,⟨⟨⟨Z158,Z3849,Z158,Z158⟩,(R Z825 u112 112),(R Z1794 u97 97),Z2793⟩,⟨⟨Z344,Z3964,Z344,Z344⟩,(R u82 Z1109 82),Z2011,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1288,(R Z2193 u59 59),Z3328⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R Z2379 u112 112),Z3589⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,Z960,(R u98 Z1836 98),Z2865⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,Z1158,Z2056,(R u63 Z3127 63)⟩,⟨Z563,Z1337,(R u48 Z2236 48),Z3420⟩,⟨Z701,Z1533,(R u48 Z2457 48),Z3661⟩⟩,⟨⟨⟨Z249,(R (R Z3913 u53 53) u117 117),Z249,Z249⟩,(R u82 Z998 82),(R u34 Z1906 34),Z2920⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,Z2091,Z3223⟩,⟨Z615,Z1394,Z2295,Z3488⟩,⟨Z749,(R Z1574 u32 32),(R Z2619 u59 59),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u48 Z792 48),Z1764,Z2691⟩,⟨⟨Z329,Z3943,Z329,Z329⟩,(R (R Z1074 u81 81) u117 117),Z1977,Z2995⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,Z1262,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨Z647,Z1440,(R u48 Z2342 48),Z3560⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,(R u82 Z910 82),Z1799,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z349,Z3971,Z349,Z349⟩,(R u82 Z1119 82),Z2021,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,(R u18 Z1299 18),(R u123 Z2210 123),Z3337⟩,⟨Z667,Z1500,(R u63 (R u48 Z2390 48) 63),Z3606⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z965 u81 81),(R u98 Z1840 98),Z2883⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2063 u112 112),(R u63 Z3140 63)⟩,⟨Z584,(R Z1364 u59 59),Z2253,Z3439⟩,⟨Z706,(R u96 Z1539 96),(R u48 Z2461 48),Z3680⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,(R u82 Z1008 82),(R u34 Z1918 34),(R Z2935 u59 59)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u96 Z1217 96),Z2103,(R (R Z3227 u125 125) u128 128)⟩,⟨Z619,Z1403,Z2307,Z3496⟩,⟨Z755,(R u96 Z1649 96),(R Z2643 u119 119),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
