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
private def s2014635 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458467762266) (lf 90119) (lf 90119)) (lf 88521357615255) (lf 118210990497927) (lf 134156727894226)) (node (lf 17043571204103) (lf 11879653513) (lf 114363102445710) (lf 3482023)) (node (lf 46731190542357) (lf 63225878470707) (lf 119311441748167) (lf 3359055)) (node (lf 7969822190145161560200) (lf 94905178124558541550665754) (lf 6376087639) (lf 100065222246416))) (node (node (lf 13355786375) (lf 2214830097) (lf 14027399367) (lf 974935)) (node (lf 96217938927759) (lf 102266125508746) (lf 114912791199888) (lf 3359007)) (node (lf 30238650327059) (lf 1089973376620322962) (lf 5973286937) (lf 3318163)) (node (lf 102815008792731) (lf 4094124061) (lf 1892455) (lf 126454038577176))) (node (node (lf 110512261243017) (lf 1482921) (lf 120410416455883) (lf 8255332411)) (node (lf 26939175837705) (lf 25841409253391) (lf 133605361377491) (lf 3457327)) (node (lf 118208171532435) (lf 34638441930803) (lf 104576584825608357357895706) (lf 3375473)) (node (lf 8043618172539944263826) (lf 4228243487) (lf 860201) (lf 113260301500446))) (node (node (lf 11476885643) (lf 127005338427527) (lf 15906611405) (lf 974911)) (node (lf 3422724115) (lf 3288719401) (lf 14295916693) (lf 3391803)) (node (lf 84628054252200188107194376) (lf 31339772715033) (lf 761941) (lf 3375485)) (node (lf 103914386137229) (lf 1745101) (lf 7449976913) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 133056342933606) (lf 1204363) (lf 1204363)) (lf 720663361889681550) (lf 127008023044231) (lf 133605831098546)) (node (lf 43433863553039) (lf 15637749897) (lf 5436465225) (lf 3244303)) (node (lf 117108525703317) (lf 102816619602099) (lf 118761685926086) (lf 3539279)) (node (lf 32437539397651) (lf 103916399648923) (lf 6241787937) (lf 119856431841296))) (node (node (lf 11208417415) (lf 10805829789) (lf 14564335817) (lf 7986896951)) (node (lf 113810124955787) (lf 4094042157) (lf 50033618231379) (lf 3490079)) (node (lf 47832447049751) (lf 7852204085) (lf 119311374647496) (lf 3473761)) (node (lf 102814874558603) (lf 12685107373) (lf 108203214782563847118569510) (lf 95667980976156))) (node (node (lf 1006739467) (lf 30239724216359) (lf 119860593524939) (lf 7852630109)) (node (lf 97316510998665) (lf 91277957943849737030778894) (lf 981902380739747986) (lf 3162419)) (node (lf 118209782210711) (lf 93696104730988573316399126) (lf 120410684874907) (lf 3506545)) (node (lf 33537051025429) (lf 1548465) (lf 1941613) (lf 1294366))) (node (node (lf 86321394720907) (lf 1035927981128999046) (lf 44535523139655) (lf 14093861976347205419070)) (node (lf 5570453523) (lf 11215841098488869093392) (lf 16443482325) (lf 3547567)) (node (lf 101715094462601) (lf 3825541145) (lf 761885) (lf 3539325)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 1657385143260479568) (lf 126456320278586)))) (node (node (node (lf 2617319431) (lf 87421510402190) (lf 1646665) (lf 7852679221)) (node (lf 43433863667727) (lf 32438747488267) (lf 663629) (lf 3293461)) (node (lf 17044108140563) (lf 133603213615283) (lf 1777753) (lf 3424599)) (node (lf 32437673615379) (lf 103366643826842) (lf 1585318752055590944) (lf 85772107743256))) (node (node (lf 22541666230281) (lf 88521223381137) (lf 14564270217) (lf 7986913385)) (node (lf 113811198697607) (lf 12684992683) (lf 63228026216531) (lf 3260709)) (node (lf 118207768879251) (lf 16443154611) (lf 1794139) (lf 3162467)) (node (lf 120407194820755) (lf 12685058205) (lf 127558852821158) (lf 117658213859356))) (node (node (lf 5033385995) (lf 10847144912192706764806) (lf 7315529805) (lf 1711434936395595836)) (node (lf 7674566190327676371080) (lf 792729753094504590) (lf 1744981) (lf 3408183)) (node (lf 7896026205551489900690) (lf 100617327796375) (lf 120960977551514) (lf 3252619)) (node (lf 85837127663781805736280076) (lf 1515681) (lf 1941676) (lf 126455514972206))) (node (node (lf 95118293082253) (lf 3825606697) (lf 100949364644900102929465414) (lf 3219847)) (node (lf 10403111059) (lf 11879702673) (lf 48934106587159) (lf 3293509)) (node (lf 119307280490633) (lf 12416639145) (lf 995415378645057692) (lf 3441023)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 1990771) (lf 119860592590926)))) (node (node (node (lf 4765048839) (lf 2214846489) (lf 7047094345) (lf 16443654356)) (node (lf 113809185431691) (lf 102815948431499) (lf 663569) (lf 3522841)) (node (lf 30238650343447) (lf 133603213598867) (lf 5973401625) (lf 3359067)) (node (lf 50031738740763) (lf 33539064504349) (lf 23757373539) (lf 102264782405656))) (node (node (lf 110511187370119) (lf 725166411895472272) (lf 50033081294923) (lf 1693418338057388088)) (node (lf 7600842271574581174410) (lf 15906218125) (lf 120410953392339) (lf 3211559)) (node (lf 100615582834823) (lf 12685058197) (lf 67626206978075) (lf 3424615)) (node (lf 120409073868947) (lf 4228341807) (lf 1908841) (lf 133051376877596))) (node (node (lf 13624254603) (lf 100616656707719) (lf 14832738507) (lf 1007727)) (node (lf 7674638256168252833928) (lf 96768768655502) (lf 7852433429) (lf 3211577)) (node (lf 1253401) (lf 101167352037526) (lf 6241869901) (lf 3449251)) (node (lf 103914386186389) (lf 696393) (lf 7449927759) (lf 117659958689846))) (node (node (lf 918828891648401546) (lf 12416524455) (lf 113813078204559) (lf 3293443)) (node (lf 14161240211) (lf 1466419) (lf 103366625961301253300994070) (lf 3342663)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 778331) (lf 83572547584016)) (node (lf 86441664369572614550798358) (lf 12027736550504451858438) (lf 111830139851395719213367378) (lf 119861129461846))))) (node (node (node (node (node (lf 141838208024582) (lf 1785946) (lf 141838208024582) (lf 141838208024582)) (lf 88521357615247) (lf 127008023109831) (lf 134156727894194)) (node (lf 43431850270727) (lf 15637815465) (lf 113813011087502) (lf 3514795)) (node (lf 10182981059645553156114) (lf 63225610002451) (lf 119311441748119) (lf 3440975)) (node (lf 1269787) (lf 94905178124558541550600218) (lf 6376087583) (lf 102264245534736))) (node (node (lf 10134610055) (lf 2214797329) (lf 14564270279) (lf 974903)) (node (lf 113810124972175) (lf 102266259726474) (lf 114912791167120) (lf 3408159)) (node (lf 47830836371475) (lf 1482805) (lf 729113) (lf 3375457)) (node (lf 120407194837147) (lf 4094074909) (lf 61029942616103) (lf 1245208))) (node (node (lf 900812294115631238) (lf 1482925) (lf 113813212455051) (lf 8255135803)) (node (lf 82209907429036952849072136) (lf 61026049777679) (lf 120410953375891) (lf 3506479)) (node (lf 118209782145171) (lf 93696104730989123407855654) (lf 104576584825607806998102042) (lf 3441009)) (node (lf 8043618172539944263818) (lf 12685090977) (lf 7047028777) (lf 117658348077086))) (node (node (lf 13624369291) (lf 127005875298439) (lf 14832738445) (lf 909407)) (node (lf 5570224147) (lf 3288719377) (lf 14832836821) (lf 3506491)) (node (lf 84122774184073) (lf 3825655849) (lf 6241820701) (lf 3391869)) (node (lf 121506572181645) (lf 14228750536) (lf 7449944145) (lf 113262180548666)))) (node (node (node (node (lf 9799024774) (lf 1982578) (lf 9799024774) (lf 9799024774)) (lf 87971601793174) (lf 963883583378350214) (lf 2007157)) (node (lf 25840603750411) (lf 8560118009301034123400) (lf 663631) (lf 3522833)) (node (lf 954862087250813074) (lf 100617462112403) (lf 118761685926038) (lf 3162451)) (node (lf 50029725442067) (lf 103916399583387) (lf 1585318752055656528) (lf 126453501706256))) (node (node (lf 13355901063) (lf 88521357598865) (lf 15638077641) (lf 7986798679)) (node (lf 113811198697611) (lf 7315267629) (lf 63227757764691) (lf 3522847)) (node (lf 47832446984199) (lf 12416622771) (lf 119311374647448) (lf 3490145)) (node (lf 120407060603019) (lf 12685107357) (lf 128108608643271) (lf 100066027552796))) (node (node (lf 1812062219) (lf 30239724199943) (lf 113263389532298) (lf 7852630077)) (node (lf 114910844559501) (lf 97318524510375) (lf 1089988771796639890) (lf 3277107)) (node (lf 118209782145159) (lf 101717107957927) (lf 120960977617098) (lf 3359091)) (node (lf 85835946946058649289785356) (lf 1548449) (lf 893005) (lf 100067235512366))) (node (node (lf 95117487743115) (lf 1035927981531652230) (lf 44535523106831) (lf 3162371)) (node (lf 10134659219) (lf 11879702701) (lf 14832803989) (lf 3178821)) (node (lf 119307280507017) (lf 11511025036863824265240) (lf 121510733455517) (lf 3359103)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1657385143260479536) (lf 1523770)))) (node (node (node (lf 1543626759) (lf 1318945) (lf 5436416071) (lf 7852679253)) (node (lf 81605370723237347941498886) (lf 1342097980676988938) (lf 5436448785) (lf 3375385)) (node (lf 30238247673875) (lf 102816619585683) (lf 5973401685) (lf 3473751)) (node (lf 50029859659795) (lf 103366643761306) (lf 1585318751787155488) (lf 86871619387416))) (node (node (lf 40133852274697) (lf 10805813401) (lf 15638012041) (lf 1693418338862825560)) (node (lf 113811198828687) (lf 11611234445) (lf 50033618214931) (lf 3309861)) (node (lf 87421443301511) (lf 12685090997) (lf 67626206978131) (lf 3309923)) (node (lf 102815008776331) (lf 12684992669) (lf 1044962122311188646) (lf 119857237147676))) (node (node (lf 9597722763) (lf 100617059377319) (lf 5436448781) (lf 1711434936395464764)) (node (lf 7674638247921714299016) (lf 96768768688294) (lf 6241820755) (lf 3424567)) (node (lf 7896026202252887867526) (lf 828762948696850582) (lf 120410617757850) (lf 3375481)) (node (lf 85837127663781805736230924) (lf 1450145) (lf 909415) (lf 1425454))) (node (node (lf 112710479126669) (lf 7046832169) (lf 100949364644900102929465358) (lf 3227907)) (node (lf 12013723795) (lf 11879686289) (lf 65426915254295) (lf 3342661)) (node (lf 119309428007061) (lf 12416639129) (lf 121510666338460) (lf 3473791)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 67627817787443) (lf 126457662455886)))) (node (node (node (lf 9597689991) (lf 2214846481) (lf 5436416009) (lf 16443408564)) (node (lf 87420906365063) (lf 102816082649227) (lf 114912858316945) (lf 3244315)) (node (lf 47830836387863) (lf 837769598330101906) (lf 5973401625) (lf 3391835)) (node (lf 85232590957988797898440714) (lf 4094124085) (lf 23757471843) (lf 113259898847256))) (node (node (lf 92919001391241) (lf 434221) (lf 50033081278475) (lf 1007731)) (node (lf 7600842271574581174406) (lf 8707709976289488486540) (lf 133605092925651) (lf 3309867)) (node (lf 118207768879239) (lf 16443220149) (lf 67626072694811) (lf 3457383)) (node (lf 120409073868939) (lf 4228341791) (lf 860263) (lf 95668115193886))) (node (node (lf 10403045515) (lf 127005875314855) (lf 13758980237) (lf 1007711)) (node (lf 1204243) (lf 96218677297294) (lf 14564368595) (lf 3277113)) (node (lf 84628054144109948558278664) (lf 100617260679318) (lf 761947) (lf 3506553)) (node (lf 103914386186381) (lf 178126521466952) (lf 7449927727) (lf 119858981978166))) (node (node (lf 918828892453707914) (lf 11342766217) (lf 114363102478534) (lf 3326211)) (node (lf 14161436819) (lf 32439284441139) (lf 103367511432038939215151126) (lf 3424585)) (node (lf 7969822190145161576596) (lf 1531963) (lf 778327) (lf 85771570872336)) (node (lf 86441664369572614550798350) (lf 118211393167559) (lf 111830139851395719213367346) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 88521357582479) (lf 118211393151111) (lf 134156727763122)) (node (lf 25840603766799) (lf 12416524425) (lf 1712209) (lf 3547567)) (node (lf 86321931657363) (lf 11289668611578937106450) (lf 119311441649815) (lf 3457359)) (node (lf 32437673631771) (lf 94905178124557991190806554) (lf 6376054815) (lf 113259361976336))) (node (node (lf 11208351879) (lf 88521357631641) (lf 15638012103) (lf 7986896999)) (node (lf 113811198713999) (lf 1417261) (lf 114912656949392) (lf 3440927)) (node (lf 30238650327047) (lf 3825639475) (lf 119311441764505) (lf 3408225)) (node (lf 102814874558611) (lf 4094009373) (lf 108203214782563847118798918) (lf 133051108442136))) (node (node (lf 900812294652502150) (lf 12081004712) (lf 120410282221707) (lf 8255348845)) (node (lf 97316511015053) (lf 91277957943850287122169870) (lf 133605092909203) (lf 3522863)) (node (lf 100615985488007) (lf 93696104730989123407855638) (lf 121510733439131) (lf 3457393)) (node (lf 8043618171440365453450) (lf 1548473) (lf 128108608430249) (lf 119857371365406))) (node (node (lf 13624500363) (lf 819750800968704134) (lf 8707854109071898132620) (lf 909375)) (node (lf 3422773267) (lf 3288702993) (lf 16443449557) (lf 3522875)) (node (lf 101715094462613) (lf 3825655833) (lf 761933) (lf 3416479)) (node (lf 121508719730837) (lf 1630279) (lf 7315726417) (lf 117660227125306)))) (node (node (node (lf 1105927) (lf 87971601793166) (lf 1035941177416278150) (lf 958579)) (node (lf 43432789794827) (lf 1400875) (lf 5436465169) (lf 3178773)) (node (lf 954862087519248530) (lf 133602945179827) (lf 118761685827734) (lf 3277139)) (node (lf 50029725442059) (lf 102816351084699) (lf 12986931216839938277408) (lf 1179664))) (node (node (lf 13356032135) (lf 10805829785) (lf 14027399305) (lf 7986798647)) (node (lf 96217938911367) (lf 7315365933) (lf 50033483997203) (lf 3178789)) (node (lf 87421443301523) (lf 12685058227) (lf 119311374549144) (lf 3514795)) (node (lf 120409073885339) (lf 103916399665309) (lf 127008828350631) (lf 102265050841116))) (node (node (lf 2885804043) (lf 56628540203047) (lf 119860459298954) (lf 7852499005)) (node (lf 114910844559497) (lf 97318524477583) (lf 1089990970819895442) (lf 3309875)) (node (lf 6715326495144419672198) (lf 101717107957911) (lf 990912328639266970) (lf 3391859)) (node (lf 85837127537679366701088780) (lf 12416589985) (lf 892973) (lf 113261375242286))) (node (node (lf 95118293049483) (lf 1384489) (lf 61028331806735) (lf 3187075)) (node (lf 10403094675) (lf 97318524526737) (lf 1761367) (lf 3195205)) (node (lf 119309428007063) (lf 12416639157) (lf 121510733389981) (lf 3383707)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1657385143260282928) (lf 133053390143546)))) (node (node (node (lf 2617368583) (lf 18144022470681) (lf 5973286983) (lf 958549)) (node (lf 87420906365067) (lf 102816082665643) (lf 663625) (lf 3424537)) (node (lf 47830433718291) (lf 133603213631667) (lf 5973401673) (lf 3490135)) (node (lf 32437673615371) (lf 102816283967642) (lf 1585317652275527712) (lf 95667712540696))) (node (node (lf 84122371432583) (lf 10805813393) (lf 8560262142083443769480) (lf 1693418338862825528)) (node (lf 6420178585566483398790) (lf 12685025453) (lf 12470512451469814947858) (lf 3326245)) (node (lf 100615985504407) (lf 12416622741) (lf 51133398278171) (lf 3342691)) (node (lf 120407194820747) (lf 851282596235411612) (lf 127558852591782) (lf 126454307012636))) (node (node (lf 10403029131) (lf 96218610196615) (lf 7315496973) (lf 1711434935858593852)) (node (lf 7674638256168252850316) (lf 792729753094504590) (lf 7852433491) (lf 3506487)) (node (lf 7896026205551489900678) (lf 101167352135846) (lf 1810525) (lf 3408249)) (node (lf 121506840682651) (lf 103366442483872) (lf 909391) (lf 102266795671606))) (node (node (lf 112711552868493) (lf 7046766601) (lf 100949364644900102929432590) (lf 3260675)) (node (lf 14161207443) (lf 11879653521) (lf 65426781003799) (lf 3162439)) (node (lf 119309428007049) (lf 101717107875993) (lf 121510666272924) (lf 3506559)) (node (lf 1302559) (lf 12027664488512367419398) (lf 64329148555347) (lf 1687630)))) (node (node (node (lf 10134560903) (lf 18143888220177) (lf 7047028745) (lf 974963)) (node (lf 96216999387271) (lf 102266259734699) (lf 114912858284177) (lf 3490077)) (node (lf 30238247673863) (lf 1089971177462849682) (lf 729173) (lf 3440987)) (node (lf 87421711769747) (lf 33539064438813) (lf 1884387) (lf 117657945423896))) (node (node (lf 110511187435657) (lf 160532187676712) (lf 1486230763086635018) (lf 1007707)) (node (lf 7600842271574514024582) (lf 1433647) (lf 118211795902611) (lf 3326251)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 104576584825608357357961290) (lf 3506535)) (node (lf 6862900449933387776138) (lf 4228309039) (lf 7047274569) (lf 100066161770526))) (node (node (lf 11476787339) (lf 100617059360903) (lf 14832771277) (lf 1007679)) (node (lf 1543675923) (lf 1450033) (lf 14832804051) (lf 3309881)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 6241869853) (lf 3187075)) (node (lf 121506572230797) (lf 1679561) (lf 7449731119) (lf 126456051843126))) (node (node (lf 1171471) (lf 15637749927) (lf 936862535504150670) (lf 3350935)) (node (lf 15944596496403) (lf 63225878454323) (lf 103367511432038939215052822) (lf 3162443)) (node (lf 7969822186296669536392) (lf 32439015923739) (lf 778319) (lf 86871082516496)) (node (lf 86441664369572614550765582) (lf 127007486189767) (lf 111830139851395719213236274) (lf 1753174))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 87421577519247) (lf 127007486173319) (lf 1099011914909499570)) (node (lf 43432789811215) (lf 15637881001) (lf 5436465229) (lf 3383707)) (node (lf 99516339658901) (lf 11289920815357093109778) (lf 118211661586583) (lf 3490127)) (node (lf 50029859676187) (lf 103916399648939) (lf 6375989279) (lf 117657408552976))) (node (node (lf 13355835527) (lf 88521357631633) (lf 13490512009) (lf 7986896983)) (node (lf 96217938911371) (lf 3288703019) (lf 1728595) (lf 3473695)) (node (lf 47830836371463) (lf 7852171315) (lf 119311441666201) (lf 3440993)) (node (lf 120407060603027) (lf 12685107381) (lf 108203214782563847118798886) (lf 86871887822876))) (node (node (lf 1138699) (lf 1368103) (lf 120410416439435) (lf 8255348829)) (node (lf 97316511015049) (lf 91277957943850287122137102) (lf 133605361344659) (lf 3211569)) (node (lf 118208171532423) (lf 93696104730989123407757334) (lf 121510733373595) (lf 3482023)) (node (lf 8043618172539877081226) (lf 12685025441) (lf 15638003880) (lf 126454441230366))) (node (node (lf 7453250302387237781643) (lf 1035923583082487942) (lf 1695823) (lf 778303)) (node (lf 5570256915) (lf 3288670225) (lf 14564368533) (lf 3350935)) (node (lf 119307280507029) (lf 3825639449) (lf 6241755165) (lf 3506557)) (node (lf 121508719730829) (lf 47834058006599) (lf 7315726385) (lf 119859250413626)))) (node (node (node (lf 1006706695) (lf 87971601760398) (lf 1035945575462789254) (lf 7852679253)) (node (lf 25840603750407) (lf 32438747504683) (lf 5436465169) (lf 3277077)) (node (lf 1237015) (lf 102816485367955) (lf 118211594469526) (lf 3359063)) (node (lf 50031738724379) (lf 103366643826858) (lf 1585318752055656480) (lf 133050571571216))) (node (node (lf 13745036271623) (lf 10805829777) (lf 15638143177) (lf 7986667575)) (node (lf 113810124955783) (lf 11879686315) (lf 63227623530515) (lf 3195173)) (node (lf 100615582834835) (lf 12148170901) (lf 119311240331416) (lf 3539297)) (node (lf 102815008776339) (lf 103916399599773) (lf 127558852821190) (lf 113260167282716))) (node (node (lf 2885902347) (lf 10847144907794660253702) (lf 6241787981) (lf 1711434936395595868)) (node (lf 6493974569610265067656) (lf 96218744414351) (lf 1089990970954113170) (lf 3359031)) (node (lf 7895918115861830975622) (lf 101717107859607) (lf 120960977617050) (lf 3506547)) (node (lf 85837127663781805736280084) (lf 1515697) (lf 1941708) (lf 119858445107246))) (node (node (lf 112710479093899) (lf 3825541159) (lf 61028197523471) (lf 3195139)) (node (lf 12013707411) (lf 11879702697) (lf 65426915254355) (lf 3260741)) (node (lf 101715094446217) (lf 101717107974297) (lf 121510666338508) (lf 3408255)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 1657385142991847472) (lf 117661569302606)))) (node (node (node (lf 4764852231) (lf 2214846493) (lf 5973352521) (lf 958517)) (node (lf 96216999387275) (lf 96218878664843) (lf 5436416017) (lf 3490073)) (node (lf 17044108140551) (lf 133602945163411) (lf 729175) (lf 3539287)) (node (lf 50029859659787) (lf 1548349) (lf 1859683) (lf 100065759117336))) (node (node (lf 92919001325703) (lf 10805780625) (lf 1663051) (lf 1693418338862694456)) (node (lf 7600842263877932630150) (lf 15906250925) (lf 12470512453668838203410) (lf 3162407)) (node (lf 118208171548823) (lf 16443187381) (lf 51133398212635) (lf 3359079)) (node (lf 120409073901723) (lf 4228341815) (lf 127008761233574) (lf 1277980))) (node (node (lf 11476770955) (lf 127005338443943) (lf 14027432139) (lf 1007735)) (node (lf 7674638256168252850312) (lf 96768768688270) (lf 6241820693) (lf 3522871)) (node (lf 7896026205551422750854) (lf 101167352135830) (lf 6241869909) (lf 3424633)) (node (lf 86322065875085) (lf 630857) (lf 909359) (lf 113261912113206))) (node (node (lf 918820095555379338) (lf 11879653543) (lf 114912858300615) (lf 3285391)) (node (lf 12013756563) (lf 797232803100295312) (lf 103367511432038939215151174) (lf 3211591)) (node (lf 6789122479188201341064) (lf 12416622745) (lf 121510263619740) (lf 3539327)) (node (lf 17044242358287) (lf 12027736546106405347334) (lf 64329148424243) (lf 133054732320846)))) (node (node (node (lf 11208302727) (lf 2214830105) (lf 99135754527527676485877768) (lf 974951)) (node (lf 113809185431687) (lf 95669055742090) (lf 114912791199944) (lf 3522845)) (node (lf 47832447000599) (lf 1089973376486105234) (lf 729161) (lf 3490139)) (node (lf 87421711769739) (lf 4094124077) (lf 1982691) (lf 119856968712216))) (node (node (lf 110512261177481) (lf 1417385) (lf 1486237360156401674) (lf 1007675)) (node (lf 1187857) (lf 26941189349415) (lf 133605361361107) (lf 3359023)) (node (lf 100615985488019) (lf 1499191) (lf 104576584825608357357961242) (lf 3285391)) (node (lf 8043492070650799079562) (lf 4228309023) (lf 860233) (lf 102265185058846))) (node (node (lf 13624270987) (lf 127005875364007) (lf 14027432077) (lf 974959)) (node (lf 1812111379) (lf 3288719405) (lf 16443416787) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 3825655861) (lf 6241869853) (lf 3219847)) (node (lf 103914654638221) (lf 1745097) (lf 7449976937) (lf 1490998))) (node (node (lf 43431850270731) (lf 12416589993) (lf 114363102478478) (lf 3449251)) (node (lf 29139004497941) (lf 32439284424723) (lf 103367511432038389123694614) (lf 3342667)) (node (lf 7969822190145161576584) (lf 94905178124558541550665770) (lf 778271) (lf 95667175669776)) (node (lf 86441664369572064459407374) (lf 127008023060679) (lf 133605898215603) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca406c57d08e1 0xf8a407c5d30baa 0x108423f48118852 0x175c3e848138906) (w 0x21416248158ba6 0x1cde3b68736902f 0x1e82350c76d0d41 0x206e2dd88198a46)) (q (w 0x1d0a40ec7590ead 0x14ba40fc7570eb2 0x149c1f148218852 0x1afe3b686be9047) (w 0x1d5c412c7590e4d 0x18ca414c593104f 0x1c8a415c5bb0c3e 0x20be0fe882d8d42))) (q (q (w 0x20c6343876b0cd1 0x1c8a419c76d0ea5 0x1db43b548358eda 0x19a441cc723106f) (w 0x1d4a41ec5931077 0x1db436f483f8e6e 0x1e2a420c7230dbf 0x12643be48438932)) (q (w 0x1cee340873a908b 0x1b3a41bc8370ea5 0x9f42e348339066 0x21260118480908f) (w 0x1204425c4571021 0x126c24e83e2909b 0x4bc18b8356909f 0x214e34286aa90a3)))) (q (q (q (w 0x19a242ac31506ad 0x1a143bb48578eea 0x1a9a355c6ab0cd2 0x120242cc6c10e8e) (w 0x3c4106485b87ca 0x88c2c9485d841e 0x4ec286485f8932 0x187c31087fa90c3)) (q (w 0x21960cc81fa90c7 0x219e31086230fb1 0x1f72426c84d0905 0x16d2434c61f0c46) (w 0xc64005486b84c2 0x1b263ae86c890db 0x1802437c1490421 0x21c625d850b09ca))) (q (q (w 0x194219bc3370c35 0x17aa439c6170736 0x112170c2e10b82 0x10a4286401f803e) (w 0x4640fe48758842 0xc6a43bc3bf0432 0xf4410748798656 0x19dc358823c90f7)) (q (w 0x21fe12f85b090fb 0x1bbe33b86ef07b5 0x2a440c3770489 0x1d9439248838536) (w 0x4dc10748858ec6 0x2226059820c910f 0x1d82445c0a70015 0x1cb4395488d8d0e))))) (q (q (q (q (w 0x1c163a38704911f 0x1b0c383c72d0e0d 0x1b4e33f86d29123 0x1efa449c82d0b21) (w 0x6ac0054895876e 0x6a40054897834e 0x1c6244dc1a51133 0x227e391889d8eda)) (q (w 0x1b82450c6830dc5 0x228e35186e18eca 0x1f9a450c8a10e3d 0x164244bc89b112e) (w 0x1a1e38c86870e46 0x67438cc19f0015 0xf6c33e86f2914b 0x100c23d48a78d6a))) (q (q (w 0x1dc63b886689153 0x208a440c3791101 0x1bf421e48238a4a 0x10f61ed86eb0cda) (w 0x1b0237ec4c10a11 0x2a400548ab8d02 0x70c00481c0915b 0x70e0da800a8383)) (q (w 0x1db436748af8362 0x22ce17c83809163 0xd1c45ac6830da9 0x1d6438848b78d52) (w 0x13f445dc6a51173 0x1c3e3b6870e917b 0x1b4c35248bf8ea6 0x230e07881569183)))) (q (q (q (w 0x19a436087470ee5 0x1b123a3c2c70d83 0xa5c16b46c58d0a 0x231e12f835a918b) (w 0x1c8a464c5170fb1 0x1d943b148cb8e1e 0x1aa634186a8919b 0x1a0e341872b0b21)) (q (w 0x832467c2ef0489 0x234e0d988d18152 0xb5a46ac2eb0489 0x18ec32948d78166) (w 0xc1c33b86ca91b3 0x1bac1ed46778d62 0x8f433e86b48d63 0x1ad622385508cfb))) (q (q (w 0x82a365c0a70419 0x23760d788db825a 0x1d5c33f87270b29 0x19fe17788d48b2b) (w 0x8f23abc3a70489 0xe3a338c6710d5e 0x2a357c39100c2 0x1c8a46ac1b3035e)) (q (w 0x84246fc2c70d7e 0x238e0d988e1814e 0x2a472c0b30421 0x18400548e7888e) (w 0x23ae0d8820a91d3 0x1c8c380c76d0e01 0x1c6a477c47511db 0x1cec38948f18eca)))))) (q (q (q (q (q (w 0x43239dc4fd0b52 0x23ce19c84eb03ca 0x120423d805f0169 0x1fac321880291eb) (w 0x1c0e3ac870291ef 0x16d247cc4470a95 0x12c440048fb84be 0x16ec2d448fd9012)) (q (w 0x24062bf87c891ff 0x7aa481c32f0219 0xa6c16b49058ada 0x7f2484c0ab120f) (w 0x21661e082c710b2 0x12f629284bd0a15 0x1fa43e381850f69 0x1dd639687749217))) (q (q (w 0xe3a355c6ab03f9 0xd5a486c3a70612 0x2446097890f8626 0x120c21484570949) (w 0x1a043a249138902 0x1d162eb87d28d03 0x24561ef83e10949 0x120240fc81f0c71)) (q (w 0x3dc18e4917880e 0x33a48cc38f0726 0x1d2a48dc05700ba 0x894105476d8eda) (w 0x112a48fc137123b 0x24862a7855308b2 0x93440049238166 0x1d9436849258fb6)))) (q (q (q (w 0x1d2e446874a8da3 0x18e2446c0af1159 0x15ec3fe49278ea6 0x24ae2be87f49253) (w 0x51c496c1410015 0x70e0a381c2925f 0x24c619583330721 0xa7a3aac8cd0ea9)) (q (w 0x24ce1c883950562 0x1ab449ac75d0cd5 0x18da49bc23d0006 0x28c3c149398c1e) (w 0x18da49dc7e30f7e 0x1d943a6493d8a46 0x24fe273810c8e9b 0xa4a0c4310085))) (q (q (w 0x103a335c66d0cd6 0xac240466d8842 0x251630685fc9287 0x20ce1a388330c71) (w 0x19b6241866d08fd 0xb6c16c82af0541 0x25260db854e928f 0x1b924a5c5791005)) (q (w 0xd9431b46858d0a 0x24f61b2893c8dcb 0x8422cac5230b2a 0x2bc107494d821e) (w 0x25462b4864e929f 0x17ba4a9c5bb0c71 0x17ba4aac5bb0932 0x3d4105481f903e))))) (q (q (q (q (w 0xac415a82d692af 0x256e13b82d692b3 0x1c2a4aec3010701 0x2a385c6eb0eba) (w 0x13042a9495f815a 0x258e3ac873892c3 0x8324b2c4030905 0x143a4b3c2d700c2)) (q (w 0xf8a4b4c029005a 0x2cc23f496b89c6 0x139421883e292db 0x25c6202850e92df) (w 0xf8a368c6d10e35 0x2cc241497389ba 0xd5c13c826692eb 0x24d4375497786b6))) (q (q (w 0xbc375c3db0006 0x57c08080fd0066 0x24da49ac21d02ba 0x186a17dc2fb05fe) (w 0xecc0f442ff8676 0x254106493780da 0x25ee18a835a92f3 0xe4a4bec3150729)) (q (w 0x229c11e497f8752 0xfe01f83e2914f 0x15d24c0c4230815 0x164a2b9c57307c2) (w 0x18c24145758932 0x261639687489307 0x21824c3c4c10a15 0x13a430048619046)))) (q (q (q (w 0x262e25f854f1313 0x26363e580850f01 0x13ea33bc6770479 0x196c32b81f91176) (w 0x263e416858e8cb7 0x11642a7499183f2 0x188c49e49938aa6 0x161408d81f8927b)) (q (w 0x265e18a8608932b 0x1a8a4ccc30b06ad 0x20dc31b499b8eca 0x187430688378cd2) (w 0x20ee41d858e933b 0x14f44cfc8f10edd 0x26862bc855b0cd2 0xc0429f86d10689))) (q (q (w 0x1b4632183b70962 0x268e21c843b0dd5 0x269621584210b69 0x153c2a580630895) (w 0xd1446081fc934f 0x26ae0db83909353 0x122c23988ed0b15 0x109c02249ad8baa)) (q (w 0xa1614280218042 0x26be27e88cb0b25 0x26c60cc83bb03f1 0x1baa38dc99b0e35) (w 0x164a259c4b30952 0x6140fc499b905a 0x20a431c49b38776 0x26d62dd85231053))))))) (q (q (q (q (q (q (w 0x1124dbc22710b9 0x26e606c80d50036 0xb6a4ddc4030a1d 0x16c23f495b92b6) (w 0x227c2c749bd80c6 0x8ac10749bf8a7e 0x1caa4e1c0a31383 0xc54301472b930a)) (q (w 0x16f424a85e8930b 0x27160d1820c8b7b 0x11c24e1c1371385 0x1c52238c59311da) (w 0x23041a248b5916a 0x1c44412858e938f 0x20964cd81f88e23 0xefc09488bd03f1))) (q (q (w 0x2726291858e917b 0x1c524e5c27704cd 0x1dd627e86690eea 0x20ea4e6c76f0cd1) (w 0xdd41ac49cf8ad2 0x156c41d49d184b2 0x1d8c3b2876e93a7 0x1d9632787638cd2)) (q (w 0x5da379c6f307b5 0xefc3e5476f806a 0x274e31e89d293ab 0x162a367c8350d9d) (w 0x1c523b5c76b106a 0xefc3ba47158e5a 0x1a143bb47758252 0xe163348385106b)))) (q (q (q (w 0x1b5a4ebc82d03f1 0xac28546d78dd2 0xe841c049d98a12 0x277636b834893b7) (w 0x277e4ec840d0a11 0xd5c4f0c02904cd 0x9044f049e386aa 0x7e24f0c35506ae)) (q (w 0x22e427d49e58252 0xdc41aa49e78e4e 0x27ae391858a93d3 0x16da4f6c4070b6d) (w 0x1502423c5af108e 0x232c2c549ef8332 0x1bc41ed49f189fa 0x18f42c186688de3))) (q (q (w 0x1824198861a93e7 0x209c31949f58c02 0x1dae3b5866893ef 0x164a385c70b07b5) (w 0x1cb438f49f991de 0x27ee271854a8e3f 0x19a24fec1bb0aa5 0x4a41a24835906a)) (q (w 0x20d641a838093ff 0x1ce23ddc9d50f75 0x20e42c847038e06 0x14fa39cc55b13e6) (w 0xe4241cc669133e 0x100c284499f8756 0x27ce1f2847493ab 0x240a00fc27b003d))))) (q (q (q (q (w 0x13a417f490381de 0x21ce31f88729403 0x12f243bc57f10ed 0x160c4d844bd8262) (w 0x274609c89d09363 0x279249cc61d1271 0x18f44d049e5877e 0x26a61df89a89343)) (q (w 0x11c24d7c57b135d 0x15e44e944718afa 0x27c62bd89f093a7 0x26fa412c57f1049) (w 0x18bc3ba49bf8af2 0x1b4631386d08eeb 0xa39cc57f0e71 0x19ec00146798cf2))) (q (q (w 0x19be33780028cf7 0xa339c6730005 0x1ab411e40038cea 0x8f6359823c8ceb) (w 0x107a1edc6ed07b5 0x1ddc334441f8df6 0x19a63b986688d5b 0x107a34ac7590d29)) (q (w 0x1cb434b441f8eb2 0x1a76396869c8d2f 0x1a62345c6e90d15 0x1ba434f46998dd2) (w 0x1ace3ae87308d3f 0x1ada374c75d0de9 0x1d7c33746b78eba 0xf6e3af83da8cdf)))) (q (q (q (w 0xa339c7510ce5 0x1c8434840038e7e 0x19e639086788d23 0x1af2376c7210de1) (w 0x1b9c33d46bd8dce 0xb862eb82e08cf7 0x26b2373c58513c9 0x188c2ca46f18afa)) (q (w 0x1bd62c287748b2b 0x26d2368c5810da1 0x63c4ed46fb8c3e 0x1cb6030829e8e43) (w 0x1cc600380f512ed 0x13ea39fc6790d99 0x1b9a3a8c637117e 0x13744c44759830e))) (q (q (w 0x180c26f86088ebb 0x11ec02f844c8ebf 0x17414f47738902 0x1dde25386048eeb) (w 0x22fe18b813f06ad 0x26260a1814b0015 0x26b60c184a70a9d 0x102428749b589f6)) (q (w 0x215c35481f893b7 0x20c1f8847493cb 0x1d8432943f18bb2 0x1d4608f87509407) (w 0x2a502c71b0a7d 0x28260a28a07827e 0x2a505c11f09f5 0xd943a84a0d804a)))))) (q (q (q (q (q (w 0x283e02f800a8ea3 0x216a508c09b041d 0x2a42dc4fd00fa 0xac0054a1381e2) (w 0x285e1d88244942b 0x28662e685cb114d 0x14fa50dc4a70a15 0x1cc250ec1870abe)) (q (w 0xf94287473181f6 0x2886013850e943f 0x12d215ac2b50489 0x91c2d844b58e16) (w 0x122c3b5470b8b72 0x4dc285476b8baa 0x142407a84cc9447 0x16642fd4a258a1a))) (q (q (w 0x28a607a800a944f 0x276a515c2f50489 0x22142c749db8296 0x5f2517c653145b) (w 0x8c0054a319206 0x16dc21285b09467 0x279e4f3858e946b 0x27824cbc59d132d)) (q (w 0x14324f0c61b066e 0xcb418e4a378812 0x7e251cc3950726 0x6a41c948939126) (w 0x28f6098800a9477 0x16ba51fc0f706ad 0x17a2520c5b907ca 0xffc5124a438b96)))) (q (q (q (w 0x43c50d4a4587be 0x291e22585509437 0x7e2524c31506a9 0x15ac1f14a05940a) (w 0x51c286456d8ada 0x1a0e34188569497 0xc7a526c8850ca9 0x293e1ad83590656)) (q (w 0x27ca528c14504c6 0x212a4f9c50d00fa 0x52c51b4a5389b6 0x1584289858a94ab) (w 0x138c22e881094af 0x29660d3854e9023 0x150252dc03b02fd 0x7e252ec58f113e))) (q (q (w 0x11741f14a5f8232 0x298e18a839094c3 0x278a532c071019d 0x7dc29f4a67862a) (w 0x166c359867494d3 0x28c113820c94d7 0x29be07d800a94db 0x1432538c4030b5d)) (q (w 0x2a424c4051092 0x282a539c09f0132 0x8842c84a0b8a32 0x3cc1c84a758932) (w 0x29e639585ec94ef 0x183431985df0c9d 0x17423f45df8c3a 0x233440e85de94f7))))) (q (q (q (q (w 0x1c8c39287271062 0x23622efc61d0b16 0x209c2c74a7d8c1a 0xf6e1ed86f6904f) (w 0x178c32787550c65 0x187430685df0bc2 0x178609481fc8bbf 0x7e22f1c02504c9)) (q (w 0x25aa29dc4fb0a76 0x3dc2a7475588b2 0x215c38f854094ff 0x13140a1850a9503) (w 0xf741f085289507 0x2a1e031820c950b 0x4a44d84a898906 0x2a361fd87729517))) (q (q (w 0x25ca547c32d0635 0x1d1441d4a9188b2 0x17a439585929527 0x2a5e28b8592952b) (w 0x133252cc4c714b1 0x3d44ea4a9989b6 0x26ea54dc4030a1a 0x113254ec0f901e2)) (q (w 0x10bc4234a9f88ae 0x27dc2c94aa18b5e 0x1d3e38a874e93ef 0x17ba551c02f02b5) (w 0x12642ba872b8e56 0x2a9e1d98244954b 0xe42554c4b109f5 0x4fc1054aab90da)))) (q (q (q (w 0x18342588750955b 0x2abe08c89a88ea3 0x163a558c6850705 0x15d2526c569149a) (w 0x28ba53cc49914f2 0x8845174ab38ad2 0xd041824ab58ad2 0x16642fc85fb095e)) (q (w 0x19f433a87350d92 0x165c2d343059432 0x12be051820e8683 0x17e621782830b8d) (w 0x1cd630b86151431 0x1e255bc0290015 0x16fc182407988b6 0xe941d183a10b82))) (q (q (w 0x193c31b86331056 0x198432e860d11b2 0x1c9446687230eda 0xa7a182c727103a) (w 0xc94513445b855e 0x16fc3588a190d66 0x20ac32885610aca 0x183432986370c66)) (q (w 0x1c8c3b686610cba 0x1c9c40e8725119a 0x17041b486388edb 0x63c29f48d98cc2) (w 0x2ae60148a28944f 0x130c28784790aa5 0x2aee477858a88f3 0x143c28883e513f1)))))))) (q (q (q (q (q (q (q (w 0xb6255ec57d0a16 0xe8432a4abf85e2 0x10142a484829583 0x136c4264ac392e2) (w 0x2b164b884050a1a 0x2b1e2df85c11431 0x2b260c881950cf5 0x19e24f7c64313dd)) (q (w 0x26fa565c193032e 0x136c3004acd8aba 0x27416c4acf89ca 0x2b4e055848295a3) (w 0x2b564ad826905b5 0x120256bc81d0c65 0x227c29e4ad98166 0x23b4239489f8b1e))) (q (q (w 0x14ac1ef852c95b7 0x8c02e800a8a57 0x8341c8839301e6 0x107c393452d8416) (w 0xce01982230b26 0xe4220fc3b3142d 0x20fc2d443198632 0x3b40f9483f8c72)) (q (w 0x10cc4dc4add83de 0xb4a219c0d90512 0xea43ab4adf84ae 0xe4c07b838e8eaf) (w 0x2aa63138aa895c3 0x2b8e0c3858303f5 0xc1a572c3fd07c5 0x1b3619386cd0c7e)))) (q (q (q (w 0x1202573c2210f4d 0x1532574c405013e 0x11ec241881100b6 0x2ae42864aeb888e) (w 0x91c4194aed8a12 0x20ce2d785b70b72 0x842577c0f31465 0xe52578c1410362)) (q (w 0x2a642864af386a2 0x2bde079800a95eb 0x154c2a884dd14c1 0x9a411f82a094c3) (w 0xc6a57cc94715aa 0x2bee30486010662 0x2be656a806115f1 0x25d454fca9f0901))) (q (q (w 0x1204529850c95fb 0x83c0e1820c94a7 0x23ae0a088ea8387 0x142c57fc4230819) (w 0x13043044b018a1e 0x180419886089607 0xc6c30443318982 0x28e2198c4c10662)) (q (w 0x97c1ac4b058536 0x2c262108a60960f 0x2a22585c45d0949 0x9f41324a898152) (w 0x33a586c5af0b6e 0x136c2864b0f879e 0x82a588c40512e2 0x10bc2da4b138282))))) (q (q (q (q (w 0x2c5e20185b6962b 0x2c262418b0908fd 0xf8a58cc1b50419 0x100c5864b1b87fe) (w 0x24a4475888c963b 0x70c49589011296 0x24044a5892911d6 0x9e418f83568387)) (q (w 0x24a652782670482 0x2c7e48088af1295 0x80458f8ac31295 0xfd2561c1c31202) (w 0xfec58543db87b6 0x1544117848308fe 0x5040e1800b088e 0x24045618211028e))) (q (q (w 0x294c4dd43f59296 0x11fa1fdc40312ca 0x100c2da4a538886 0xfd61fa892a9587) (w 0x143c285802715fd 0x24a40128a4e95ff 0x9401385b6963f 0x2c8e30686349643)) (q (w 0x80c4a584790015 0x2bc05481c3040a 0x70e48083f51256 0x2a32102c52f0a15) (w 0x1ff21fac3dd10ea 0x15420e1c57b0386 0x11e64fe84cb09ba 0x2406002800902a5)))) (q (q (q (w 0xd641aa814515ed 0x252e26e84ca9257 0x2a546c0f50c09 0xff458a4b258266) (w 0x2c5615d824487fb 0x942593c32d063d 0x103a128c66f0d72 0x3f40e74b298846)) (q (w 0x2443be4b2b8316 0x2143c24b2d8112 0x1e12596cb2d0f82 0x123c2f74b2f8916) (w 0x2a562458a949663 0x2cce1e083bd0f79 0x164a59ac0910d55 0x13ea56dc48b15b6))) (q (q (w 0x36259bc1290c5e 0x6143d74b3980e6 0x2a5259dc7e30f82 0x15a42c74a958baa) (w 0x26a609489a8967b 0x19742ae86870a81 0x6dc1ca46878cce 0x4cc056820e967f)) (q (w 0x225644a87bc9683 0x26fa5a1c1b111b5 0x16c5064b458a2e 0x1f525a3c2d705a6) (w 0x257a5a4c3bf0776 0x2ccc3dd495f814e 0x1f4c1de87de8f77 0x2d2e5a087d29667)))))) (q (q (q (q (q (w 0xe4a5a6c2950489 0x6cc1c94b4f9106 0x2d2c122800b0532 0xef41db87eb11ba) (w 0x2d2444a4b4b8fbe 0xe4c5708b46912b 0x9145a4c29515c3 0xf445a587bb112a)) (q (w 0xddc1bc83cf078a 0x1d7c19b4b4b86e6 0x6bc1084b518c06 0x209c31b4b53825a) (w 0x2d560598266904f 0x2d525abc20f129e 0x28d42054b55804a 0xcce199838e8817))) (q (q (w 0x2d6613f827905a5 0x169a115c22b1421 0x12c45a24b5b8e6e 0x13742644b458cba) (w 0x2d7e07b835a96bb 0xb42195c32b0665 0x1faa13fc27f04f2 0x6bc3f543338366)) (q (w 0x2bfa199c3330016 0x13040e24b6193b6 0xd6c16782a296c7 0xa8e0a4800b01ee) (w 0xa8e151814910f5 0x83c15183cd05ad 0x2cbc2c94b658292 0x29e2597c6670aea)))) (q (q (q (w 0x1e0c333866505c6 0xaec2e487d30772 0x14bc1f0824500ee 0xdb41e6822f0786) (w 0x2d2c107821316ca 0x3dc1ad8279033a 0x143c28584230a22 0xa8c0a4800b01f2)) (q (w 0x2bfc12f80b680ef 0xf0e4dd8b548547 0x1c045aac48b08e9 0x2d962ae858f0e46) (w 0x19943d687e71276 0x1f3249dc07d0cce 0xee43e787a916ca 0x1f433386651276))) (q (q (w 0x1ea410f87949277 0x1e6410f87ac96cb 0x24ec5b283b916cf 0x6740fa80bf0a22) (w 0x2d2c1f2850b0362 0xf0c57f825f0546 0x3dc1ad807704f2 0x52400580f90a1e)) (q (w 0x2fe32e8acc80ef 0x148c3c842a38a46 0x24ee291879e8787 0x52403b805b10f5) (w 0x2b361dc87d280ef 0x1f3c3d482a30f29 0x199424689f88547 0x126437d4b698cce))))) (q (q (q (q (w 0x2db60c780be96d7 0x1dc0a483d10415 0x1e542918b6c80ef 0x1ea61dc87cf0f52) (w 0x10241ad85ff0b6d 0x524528826313b6 0x2b416c47cf800e 0x129c26087a896db)) (q (w 0x71421b89fa8f53 0x84424684710a5e 0x2d843e683e50802 0x1ea428589710a1e) (w 0x2db43ca877f0a46 0x8a41e6822f0772 0x2d2c33282130fd6 0x1c0a48a4f000a))) (q (q (w 0x88c5b547a980ee 0x1e543bf87d10f9b 0x1fa43e687828eff 0x1dfc1dc87d18f32) (w 0x26c5a5835d0cce 0x1f3c3d4820f015a 0x21ea3d4c14900ee 0x5243d487cf804a)) (q (w 0xedc3ef407780ee 0x1de03b87eb0f53 0x24d243dc55d0f59 0x6745894b6b823a) (w 0x8340a388d496db 0x2c4a5b7c077041e 0x257c5b74b13835e 0x2bd25b7c0771626)))) (q (q (q (w 0x8425b8c969005a 0x2bc25b9c147015a 0x2dcc00584c31246 0x11ca491c29b036e) (w 0x16524d1c7011346 0xf445b74af18c1a 0x2dd6101839296df 0x2dde04a809b0015)) (q (w 0x2bc0138af516c1 0x2de60d981b70016 0xe425bdc3bd0fa5 0xa640054b7d863a) (w 0xf84266820496ff 0x24c45be420587ba 0x2e061b6824496fb 0x15a43d94b8386e2))) (q (q (w 0x18344054b858ab6 0x2e26306878e970f 0x2e2e3338661104d 0x6cc106805d0725) (w 0x1f7c1de877e971b 0x14bc4bd85ff146a 0x143c28684db099a 0x2d2c1ae8667071e)) (q (w 0x9c04d8b1316de 0x82c0db820f004a 0x1dfe03b83d1028e 0x1f7c1de8b650545) (w 0xe34287835b094e 0x9c5b78b4b0efe 0x6dc0c1820f004a 0xf440a3820b0342))))))) (q (q (q (q (q (q (w 0xd6c59942a380ee 0x82c01282a30712 0xf445b78147041e 0x52459942a380ee) (w 0x2c4c00581b30416 0x2d9656789f48eff 0xf445b782a30efd 0x19843a8407780ee)) (q (w 0x912151c51b0cce 0x1c445544751855e 0x35c22f807a8e23 0x19844f3445f819e) (w 0x17c4b0477f8cce 0x5fc49f8176971f 0x1e8a49fc133006e 0x10e42594b919682))) (q (q (w 0x2e4459944b38876 0x2e4e1df87c89723 0x2e465c88b958fbe 0x8325cbc1b30419) (w 0x2e5c0054b9991aa 0x6bc0968208972f 0x257c5994209972e 0x1e8c10488dd1737)) (q (w 0x912104cb91172a 0x832498c93104f2 0x2e4659981a112be 0xb6a5cdcb9b0419) (w 0x182c3bb4b9d815a 0x16544df880b0eef 0x123c28d85690546 0x1fd4178878d043a)))) (q (q (q (w 0x2e741c68afd05b2 0x51c01580290ffa 0x2c40180ad041e 0x2ccc32e87b70fbe) (w 0x6cc0c18b910412 0x2d1210ecb9b036e 0x217410e42a3843e 0x244ab8920891f)) (q (w 0xe44079820a8a37 0xfbc4d14595835e 0x2da4254872307ce 0x1464246877f0b1e) (w 0x1f7c3fe87f5023e 0x36c33386650446 0x2c4c10488030f1a 0x2cc28d80a100fa))) (q (q (w 0x2ccc247821d035e 0x6bc059851b170a 0x87424785950756 0x29e206dcb951666) (w 0x532104c5230446 0xb6210ec50b13b2 0x95456843ef84c2 0x8c01482d8891f)) (q (w 0x165630f88308953 0x128a4abc5d70bdd 0xe42250c4a107ba 0x122c2c844a380c2) (w 0xb6402e82a09347 0x2e4601e8178968b 0x190c5134b9b846e 0x2e7621785c6944f))))) (q (q (q (q (w 0x27457b4b9f850e 0x2e8616c835906aa 0x34c11a805700f5 0x2e8e1ee842701ae) (w 0x2a061dc818f1501 0x171a5d2cb4b02f5 0x148c3ce4ba78856 0x4fc5af8aac9753)) (q (w 0x2eae07d831e96bf 0x277a5d4c5171751 0x1f225d6c509084a 0x2dbc5d44baf8776) (w 0xd5c0538a6e96df 0x5244378b730a16 0x2ec64ac824494df 0xc7a5d9c05d05a5))) (q (q (w 0x2ed61ac835501e6 0x2d1a5dbc5230f25 0x29c030820f07a6 0xd6407c825d0016) (w 0x2ea40a48a6f0a16 0xeec5db851116de 0x148c3ca4a6f8f52 0x2da3cac3b914de)) (q (w 0x223402d8b77004a 0x82c107835901da 0x1f2c1168135174a 0x222a3e5cb4b0a22) (w 0x8b45d2820f01de 0x4d41ac835704ba 0x1f2c5a585110fbe 0x1f241dc83b70f2a)))) (q (q (q (w 0x2ecc16c47958776 0xa0c13e82d88f97 0x29be46a886e9117 0x2dbe1ee844d1025) (w 0x243a10ac21514bd 0x29c483490f827e 0x2e961f689ae94bf 0x2ece2ce82570489)) (q (w 0xe441c9829b15ed 0x15542a78b849773 0xb421380429777 0x1d4a5dec50d02fe) (w 0x165641585d30b2a 0x10a515c2f31455 0x41c0c04bbf803a 0x1e602c80789783))) (q (q (w 0x1b324f7c58313dd 0x161459b45f38be6 0x16062c08aa88d9b 0x16f2115c1330455) (w 0x160c50e45bd8ba6 0x1c8631e8720943b 0x282a52bc57b14ad 0x160c4324a0b8c5e)) (q (w 0x17862c285e08b07 0x2cc2432c57d1529 0x197432d4a958baa 0x29460038a508cb7) (w 0x2d82554c5d515b5 0x90449f4adb8046 0x146e0d8851a927f 0x2a02019c4970065)))))) (q (q (q (q (q (w 0x198c2ef4a818c86 0x20ce31188328bbf 0x2e605c80050175 0x2ee0a8800702a9) (w 0x282a0a8c63d1439 0xeec2c141558af6 0x160e1df85e08af7 0x2aa22f0c57d1345)) (q (w 0x2458249a38afa 0x24fe003893e9417 0x1daa4cec63b1339 0x2cc57e476b8afa) (w 0xce2908032943b 0x24e33986890125 0x148603185470899 0x151e3af861b0c05))) (q (q (w 0x6f2344c0231441 0x83a510c005000e 0x100c56a4aa98052 0x26bc03e894c95fb) (w 0x153a4a6c66116d2 0xcec1224b058aaa 0x159c15688a69663 0x3f40e681cb0ac6)) (q (w 0x197452641898312 0x12343d741cb8cce 0xe840e541cd8ef6 0x4fc4cc42ad8f2a) (w 0x2c07d8b008ac7 0x2e0a2b3c07706ae 0x103428648a78766 0x2cde5a282d2949b)))) (q (q (q (w 0x2ace333865d1565 0x103a5b0c19d1559 0x25645984b6996de 0x9744748b469663) (w 0x1dc1ab835901ee 0x2f0e0308b4691d3 0x199c33286610e75 0x16c451a85c68e77)) (q (w 0x2f1605687c8946b 0x28d42cf83170016 0xeec1ac835b06e2 0x2f1e16c87cb0f52) (w 0x2c5e4c13f0f91 0xb643e58bc70046 0xd525e3c7a90776 0x2f12577c35915de))) (q (q (w 0xd6a5e2c00b0776 0xeec5e283171792 0x2f163d487cb05b2 0x3dc1058213165d) (w 0x1e541bd834d063e 0xd6a597c7a906da 0x1d6c4478b2f1412 0x1e5433085bb0c72)) (q (w 0x2cc403835d0f52 0x1f2c5e38baf0142 0x1ea45778bc505b2 0x2e92577c7cb05b2) (w 0x29aa597c48b0cc2 0x2074415876d0652 0x158c122476d8e4e 0x4fc51f8aac8ac7))))) (q (q (q (q (w 0x2e960cf820c947f 0x2c4b3c0a712cd 0x2bbc5e2c25d147e 0x83a5e3cbaf0f52) (w 0x97c4034bc992be 0x1cd25e5c7a915de 0x23641d086550b7e 0x1e843da86390c6e)) (q (w 0x254c3ca86610cba 0x1c9439388cd103a 0x6c40ce8b850b16 0x2d2c1a78bc90416) (w 0x199c3308bc706ba 0x1ea4577825f0f2a 0x198441f4953975e 0x28442e483f8cca))) (q (q (w 0x2f2424584990f0a 0xd3c12f825316ae 0x254c3d48aef178a 0x15743c4485d975e) (w 0x223c472858f0362 0x16a4005873d027e 0x25b416b83e500ca 0x1dec2dd80b315b2)) (q (w 0x210c24584990f0a 0x1e5433386650cc2 0x2bbc12f825d048e 0x8bc11482130f52) (w 0x2da239ec48510ba 0x4fc47288e90362 0x21bc20748e98016 0x19403084831026)))) (q (q (q (w 0x2cc16b88e912a7 0x1ea4577825d04be 0x4fc10881b1143a 0x2cc16b89530016) (w 0x1ea4577825f04ba 0x4fc004856691d3 0x199433088fe95b3 0x6c44a687f29697)) (q (w 0x13dc5a5878b11fa 0x1c8c39b870f0cc2 0x2ad24a6c6670b26 0x199c32e83a10c1a) (w 0x2d5e3c588090f2a 0x25345ab83ed0fe9 0x97c474822f0f2a 0x84c57782470f52))) (q (q (w 0x22fa4a6c73d10ba 0x21743d4894d07a2 0xfa439a85e8929b 0x236441585bb1696) (w 0x25343ce87fb0fde 0x1c9c39b8681103a 0x2b642c987230e52 0x91c3ca86670cca)) (q (w 0x1ea4577825f04ba 0x1cf442e822d0426 0x11540c4494d91d2 0x11c30786790de6) (w 0x21ba0c4c00b0ffe 0x136c05384cd115e 0x524580850d0ace 0x62222ac25f04ba))))))))) (q (q (q (q (q (q (q (q (w 0x11543f783e907e2 0x1b1c36c82e906d6 0xca411e867d0ce2 0x18e41f282ab04e2) (w 0x20745a585ef0bd2 0x1a7c38087370d02 0x1cbc39187290e4e 0x1994330859313ee)) (q (w 0xedc3ca83b90cce 0x16ec3d4825d048e 0x21741098aef1796 0x6264a688e90e7a) (w 0x11c33c811509f5 0x1fdc005823d0bea 0xaac13883290f36 0x17a431c83ed07e6))) (q (q (w 0x2d2c41585a70bde 0x199c33286610b76 0x1a0439187370e1e 0x2d5c393881d0e52) (w 0x91c3ca86670b26 0x6243d4825f04ba 0x1cf4577822d0426 0x253442e822f11d2)) (q (w 0x6261388734822b 0x17bc2f4863907d6 0x19842dd8b4b1056 0x1cd415642e98cca) (w 0x199c32e83a1156a 0xf9c01943298f2a 0x1e2c46c83290b7e 0x207417487a10fe6)))) (q (q (q (w 0x1ca439387370d02 0x1e5433385930e46 0x8bc39e8213048e 0x23a412f885d045a) (w 0x200a019c7a915de 0x21bc2538183017e 0x1e540a48b010982 0x84c577825f04ba)) (q (w 0x1ea408a88e910ba 0xaac53542e9814e 0x1cdc34085a70bde 0x1c8c394836906ce) (w 0x1fbc2c988650df6 0x199433082e90f3a 0x8b412387950cce 0x4542dd85f10e7a))) (q (q (w 0x2bbc42e821311d2 0x253400580331796 0xce3d48aef04ba 0x1cdc5a583e90e69) (w 0x27dc43283690e46 0x1ebc2dd86fb0b26 0x23a401987910f6a 0x1984114822d0e7a)) (q (w 0x97c12387950cce 0x217410987a915de 0x18e41f481888067 0x1a0440e8b4b0bde) (w 0x1c8c39487270e6e 0x19842c989f710ca 0x91c3ca86670cca 0x97c3e385bb0426))))) (q (q (q (q (w 0x217424587a915de 0xb5a08ac3bb0066 0x4543e0418980be 0x120208ac3bb0066) (w 0xaae242877d014a 0xf9444785930aea 0x198431c883f0eb6 0x84c3ca83bb0cce)) (q (w 0xf9415542e98b76 0x223c5a585930aea 0x199c3a9875b0e6e 0x2d6a155c7950776) (w 0x163c2e687230eda 0x19841d08569055a 0x16ec3ca86670cca 0x8dc42285ee855b))) (q (q (w 0x9c439487930d02 0x15a4156858f11b2 0x1e5433386650556 0xba42dd83bb0426) (w 0x17a41f587348557 0xb94325876c855b 0x1a042d385ef0bd2 0x27dc39187290e6e)) (q (w 0x1e4c24c885f06d2 0x1e9c11a82330efa 0x199c33286610556 0x16ec1dd82130f2a) (w 0x97c3e3885d048e 0xeec01987a915de 0x1f1c08a82e9022a 0x91c12f885d0066)))) (q (q (q (w 0x1f4c3d483bb15de 0x3040e940338772 0x20c06140c182c2 0x4560a2800a8107) (w 0x74e106820f00c6 0xaae495825d0015 0xba60c7855d14b9 0x194472834f05b5)) (q (w 0x1e22194c96d137a 0x8a4223877b05d2 0x158c0e982ab0426 0x1ea43ca86670cba) (w 0x1e1405982ef05d6 0x2b3401982f10efa 0x83a0e9c4370776 0x74c1e683291412))) (q (q (w 0x1df43c280b312da 0xeec24c848b05e2 0x121456680330f52 0xba6186859e83a7) (w 0x2b5c3a1432986aa 0xda62dd880886cf 0x17ba1dbc5bb100d 0x1e54332866106ce)) (q (w 0xd9e0e9803305ba 0x1e543328661103d 0xee60e9803305ba 0x154a1ddc40b0b6d) (w 0x83a1e6c59f0bfe 0xf3c1e98359059a 0x2ebc56680330f52 0x1e9442f878e87cf)))))) (q (q (q (q (q (w 0x169c2cb85f50c0e 0xbc45d781350cca 0xd445668033048e 0x1d2444787370f52) (w 0x1d0438784fb094e 0x199c1f3810f0cc2 0xfa61b3860b0f2a 0xfae3c5885f0f41)) (q (w 0xbc45d7813507d2 0x1ea4566803304be 0x199c1f38749111e 0x16ec1f543e98f2a) (w 0x199c3a4888f07d2 0xbc45d781350f2a 0xf9c566803304be 0xedc2f743e98f52))) (q (q (w 0x74c16e866507d2 0x1ea4566803304be 0x1d24447885e87d3 0x1e743fd85bb0bde) (w 0x199412f83e90f0e 0x74c16e87950cce 0x1ea41f38149026a 0xcc56682f1175e)) (q (w 0xfae30687fe87d3 0xfb416d89530fed 0x18340058809014e 0x199c33083eb09fa) (w 0x4fc0878acd0f2a 0x1ea41f38149028a 0x1c3c1b383e9175e 0xcc16e85ef0e82)))) (q (q (q (w 0xd54186866503a6 0xfa43d483b906ba 0x2b3417782eb048a 0xba412241d38066) (w 0xbbc17581d3146a 0xd741aa8033159a 0xedc1f487a90772 0x9141b6832883a7)) (q (w 0xbbc1f481d3146a 0x2b3401987a905d6 0x74e07881be8067 0x91412987cb0015) (w 0xd9e0d2800a8653 0xe421dcc0330fd5 0xe9c121890d0e5a 0xfa609e835687cf))) (q (q (w 0x16721f5c31516a1 0x29241f8c54704b6 0xf043e443f3862a 0x148c2b48b8a8817) (w 0x158e184824488ab 0x12022b3c2530ead 0x130430045f5805a 0x192e26089d88c1f)) (q (w 0x158a333c66714e9 0xebe1ca8393075e 0x158a338c3090cfd 0x163a363c2f305ea) (w 0xc541c746d9860a 0x1d0e1b882448e7b 0xc54524802906ad 0x9642b183568e93))))) (q (q (q (q (w 0x16c005476d8052 0x1ea6254800a8f2b 0x108c4b5481f81e6 0x14ba41fc50b0a1e) (w 0x8c1ac48458846 0x1d3c2fe485d804a 0xe5402d89588e9f 0xb8c3be48af871e)) (q (w 0x23a60a1835691b3 0x158a4a6c4a71609 0x254e1ab835904b6 0x29f2504c25b0775) (w 0x1d8c53e474b8e96 0x1ddc32947638c76 0x18743b147778a7e 0x29761778ade8ec7))) (q (q (w 0x280a535c6170479 0xd12501c63d1062 0x2d641224a758602 0x1944b04ab58656) (w 0x9343eb4acd80c2 0x176c4034ad78fe6 0x2bbe0c287b295b3 0x1f52582c1fb0af6)) (q (w 0x2bba5a5c033077a 0x232c2c64aef8332 0x163608f85190b02 0x1faa4b9c97313b1) (w 0x19043f54b578602 0x4a408c879c96b3 0x16360e1858c96b7 0x1edc110821f0ef1)))) (q (q (q (w 0x63c0cc87a696d3 0x2ebe0c387ac9717 0x2d6c3cb811b0fb1 0x2d6e291858a8f2f) (w 0x13044c9883f0a9d 0x109421786fc978b 0x2c2238bac884b 0x1bf430285ab01e6)) (q (w 0x1d54274875d0c96 0x2f144b0842507c6 0x1096260854f1326 0x82a217c0331069) (w 0x2eb610688358046 0x5141ab87cf06b5 0x1db63b683588f9f 0x2f1e18b8a8d06ad))) (q (q (w 0x2a546caf71519 0x24442c4bc98276 0x139430c4bcb8bba 0x7a4039856e979b) (w 0x14c58a4bcf83da 0xfb44034b1580ba 0x1f7c126880697a3 0x17743fa4bd3858e)) (q (w 0xea414c873c97ab 0x2f66079850a97af 0x243c1554bdb81f6 0x176423a490f94be) (w 0xadc06a45d987da 0x95416c42b78572 0xae604281fa84ab 0x28fc1554a5f8332))))))) (q (q (q (q (q (q (w 0x158437642ab92ce 0x290e2488a4297bb 0x2f7e2b285610de5 0xd625eec56517b9) (w 0x27b25f0c2630272 0xc3c1c849ed84c2 0x222c51a430f834a 0xd7c33e4be38b62)) (q (w 0x2f743274be586c6 0x22be14d88ae97cf 0x2c1c1aa802715ed 0xa0c143888b0f96) (w 0x21fc12f85b7146a 0x236e0ce88da90ff 0x8325f4c56306a9 0x1adc1274beb8142))) (q (q (w 0x241e04b89068d6f 0x23125d0c7cb1741 0x2ac16b48c5812e 0x2fbe33d8bde97db) (w 0x2fc642e825d05b1 0x2ae24bcc19f12f1 0x111c23f4bf3888e 0xf2c1e98ae097eb)) (q (w 0x2fe60ca866a97ef 0x1ab25fdc1850f61 0x12343414ab19562 0x1dda5fec7b10ad2) (w 0x2b7a3bbc8cd11e2 0xecc1228257168a 0x12642b4868295bf 0x88c3ce4b458386)))) (q (q (q (w 0x494335479d8f0e 0x4c20b86ea97ff 0x114c02484d901ba 0x7e42c785910ca6) (w 0x1d840e881cf03f6 0x1b7c34e86a9111e 0x6142b483810dc6 0x15fc31f80330742)) (q (w 0x6642ad88928027 0x2572024c57f0066 0x11fa06ec0330c82 0x29e20e7c8131616) (w 0x214c2bd41d18386 0xd8c1248342882f 0xb240fb83488687 0x114e0c88bf883ef))) (q (q (w 0xbea34ec12117fd 0xa3c148824b0492 0xa3e28f858a8493 0x8f42cc86110bf5) (w 0x8dc06b42918e66 0x17ee3cb87c28b33 0x1dda308c59f0b65 0x1b7e31f855b0332)) (q (w 0x1b7a371cb5106ad 0x18fc01981991166 0xd543e5881e8dbf 0x1ffa3bbc25f160e) (w 0x2442bd47ff8c3a 0x22ce1298bb4903f 0x1ee24aec16b01a1 0x174c4034a798c1a))))) (q (q (q (q (w 0x2c2e31e8802960f 0xc1a5fcc63b1009 0x12c42fe473f8e7e 0x2ffe41785928bfb) (w 0x28ea600c5db07ed 0x145c2c74a3b8536 0x19cc34d819a9807 0x19ce072873e8337)) (q (w 0x1b9a1f7c0b107dd 0x275a34dc129138e 0x195c4df858f09ea 0x13bc2798a0489eb) (w 0x14cc32d44ef89ea 0x156c31e865289e7 0x14ce31e8bf889eb 0x2cd232dc63b1015))) (q (q (w 0x4a43ef473f8bba 0x15a40e68a96938f 0x12643c649d79806 0x2a5e2b487b6940b) (w 0x199a4c8c1871321 0x1f7259ac569060a 0x1fc2315c62f0c56 0x163c2c9855b091a)) (q (w 0x280e2ad8a0297f3 0x13b43cb811f0f25 0x301604881fc9807 0x15744c74c078236) (w 0x13c429f47598eb2 0x9343a344f18e3e 0x27923a3c62d0bb6 0x13c641d885709e2)))) (q (q (q (w 0x13be278865709dd 0x13ea278c55d1321 0x20ec4f287150a6a 0x122c3fa453590ae) (w 0x122c39585e09323 0x30262ad87888e57 0x302e0cc864313c9 0x17f632f86590bf9)) (q (w 0x13ca606c25b1769 0x1c3c29d44f38a72 0x14e6397872310a6 0x13ce29c84f30b1d) (w 0x1ee229cc07103dd 0x4240f5453b8ad2 0x18743fb456b8ad6 0xdd61ba8a5a981f))) (q (q (w 0xdbe1b7830d07d1 0x10be3148301085d 0x6bc52dc2630015 0x1ffe31087fe9823) (w 0x1f62147c489051d 0x18ae31587fb0c5a 0x200a3ecc61f0f8d 0x121406a4c138ab6)) (q (w 0x18a431287dc982b 0x305e10b87ac8c4b 0x91260ccb591015 0x6140fd4c1b85e6) (w 0xeac3db4c1d842e 0x2ff65fe8786983f 0x1fac3e48a5f0f19 0x1edc0488c1c94bf)))))) (q (q (q (q (q (w 0x30763f587f50f92 0x1ecc04882171609 0x1f163f387f10f8a 0x16c2610c21b0f19) (w 0x1dea611c28304ee 0x1e32612c2170436 0x7ec46c4c2785c6 0x23663628853058e)) (q (w 0x3072614c2210f19 0x18fc3f54c1d905a 0x2b8e57187c49857 0x1ff2616c21b0f05) (w 0x28c41f44c2f8a2e 0x90c17b4a31827a 0x2b9c3be4c318482 0x18744054ae7984a))) (q (q (w 0x1f8c04887be984b 0x30d617187849867 0x2d2e06d8b4b0fa5 0x26ca217c641085d) (w 0x2b8c3d64641842e 0x1f92582cb0515c7 0x297c4014bfb97f6 0x30de10b87b694bf)) (q (w 0x1e4a3acc2170eb1 0x1e6c3cf8799103e 0x1f6c32187d49873 0x14d428c84f29877) (w 0x20f2279c5190236 0x85c3c845358932 0x87c3d34c3d8432 0x266a3d3cc3d0f26)))) (q (q (q (w 0x1e6a4cdcc070916 0x102c5824c3d8a46 0x1e0c40f8788960b 0xb1c2e08250987f) (w 0x94637d82e30bde 0x1de261cc5231871 0x164461e848d0a46 0x30cc5714c418b1e)) (q (w 0x148c3cc4ae38f7e 0x31162b487ae9887 0x197c2ed83f709f9 0x31262ad8c40988f) (w 0xae63c382b90f85 0x7ec08b8acb14d5 0x122c61e47c383fa 0x1e4a535c58f0b22))) (q (q (w 0x1de2565c21b0446 0x2b2e565877d0432 0x1ff2625c6210fdd 0xc341224c4d8c42) (w 0x1fe631087f8989f 0x31463f880890f11 0x1e2462882e3058d 0xd2c51a4c518bae)) (q (w 0x3156626883a98a7 0x1ebe3cd821f0f5d 0x88c62bc55b0f3d 0x18844184c599812) (w 0x316462dc58b0e46 0x1e765d4879d140a 0x162c3918c4d1061 0x31343b54c5d890a))))) (q (q (q (q (w 0x31865c287af18bf 0xc163d983051009 0x1e6c3c287cd0fe5 0x7bc275810a8f37) (w 0x263c4d847cd83d2 0x122c62547f38ab6 0x2fba402c59309da 0x1254045808f0322)) (q (w 0x18fc2eb86ab13ca 0x1f043f1811b131f 0x164c402848b0816 0x312e2768c4a900b) (w 0x18fc6258bd51061 0x1f22625c40b0fc6 0x1c8c2058c4b180e 0x2016402872f10a6))) (q (q (w 0x8d4603c2f307a9 0x279445c89b49897 0x216a631c11b0ee2 0x216e3b886ab1172) (w 0x26d44ca4c658236 0x1c3c39788530236 0x31924cac5930e46 0x121415e87451856)) (q (w 0x20143108555132a 0x1f22402c7c90816 0x201640289958432 0xaf44dacc2b1525) (w 0x2016402840b0c42 0x20743b285e50c65 0x265440247658ee2 0x20f4242885a900b)))) (q (q (q (w 0x1f8c3f987f090b7 0x2a4e4028c128fe7 0x102c5968a0517fd 0x1cfc59d89e498cb) (w 0x2a4c41d4c678816 0x20ec2aa8c629527 0x31a63a2885a98c7 0x188410c840b1525)) (q (w 0x175c28c880511ee 0x146410c8c62900b 0x8644cd87f49527 0x8c4bd499b8a32) (w 0x1214131891718c7 0x60c0dc88250016 0x9141d48bd70722 0x266c1f385470b3a))) (q (q (w 0x46c28c82190816 0x245e15e8805062a 0x274c585873f0fe1 0x46c28c82190bae) (w 0x1d14585885a9337 0x102c15e89171336 0x188408d85190432 0x1d1432d8a92922f)) (q (w 0x188420582bd1337 0x304c3884a93922e 0x2a4c388c8031016 0x46c28c8219122e) (w 0xdc412083f2922f 0x1c42402c805122e 0x102c15e88051336 0x188408d85190432)))))))) (q (q (q (q (q (q (q (w 0x143c0168b008e23 0x20b4535480586b2 0x152c0c1855503f2 0x138c2bb49178aa6) (w 0x3442888c65046a 0x269c4b78c651042 0x17c02c851109ca 0x2c48b86fd088a)) (q (w 0x1824302810f0b5a 0x102c1ab88e906aa 0x2cea4b7c4c113b6 0x214c0fe81f90122) (w 0x29ac1ff872f0ada 0x10942aa83510b6a 0x111403189a7178a 0x276c005840b122e))) (q (q (w 0x2d92212c3170982 0xd644c3850f0b5a 0x13044b78425021e 0xf7c27289de884b) (w 0x167430789f512df 0x1c443fe84c1084a 0x14ba4cdc1590432 0x25bc19b4a93959e)) (q (w 0x281455e879a92df 0x139c0f98071165a 0x2884200852f0ada 0x261c5e2850f1602) (w 0x25bc3028245069a 0x269a510c4c106ba 0x2cee19b83e109d2 0x152c15d8461107d)))) (q (q (q (w 0x2f14566806300aa 0x91418b834d0016 0x28844ed8b3b0c0a 0xf441e783c50982) (w 0x197c4cd836d0ffa 0x1186388821902b2 0x2bdc4c58063122d 0x197e4fa810f0296)) (q (w 0x10942ce89e3100a 0x102c15e87fd0982 0x20fe388821902b2 0x18fc48bc48b1079) (w 0x266e3f287ef1752 0xffc03189fb0a5d 0x2f14287850b0016 0x167418b834d13b6))) (q (q (w 0x130459d86010c0a 0x118441f85d71336 0x1c4410c81590816 0x20fe38887fc88c3) (w 0x1674402865f0c11 0xdc441f84c1084a 0x8640ac840b08c2 0x50c575800a884b)) (q (w 0x276c4dd840313aa 0x23e457b8b0288c3 0x2b3c438875d0c96 0x1304230859d13ea) (w 0x109638884250ffa 0x214c57189b10f89 0x102c5c28a6b0e5e 0x197e1718c3e88c3))))) (q (q (q (q (w 0x1cbc3628853058e 0x2cb4502879b0b26 0x29a43e2483f8816 0x1c8c429889d160a) (w 0x2e142308a6b0e5e 0x24ea3e2c8f70816 0x1a8439185931892 0x8d45968a0503f6)) (q (w 0x102c0f881f30306 0x310c024893a83e3 0x28144fc879a9337 0x24ec5fc49f9965a) (w 0x27ee6208c491812 0x2e1435087231391 0x29a622c80669443 0x26e2571c4751869))) (q (q (w 0x27ea4dcc2f3046a 0x20be2058b2d105e 0xf523f9cc3d0fe5 0x2f2c16e8aeb883e) (w 0x91c41782350fe6 0x2c161ab8355021e 0x2cb45028ae3058d 0xf944dc85d70816)) (q (w 0x1c8c42386c50e02 0x117453583dd0e5e 0x1b40f885550ade 0xecc12382630016) (w 0x17fc122810b146a 0x12ec2628b05061a 0x129c3e287110ffa 0x26e60ac8219084a)))) (q (q (q (w 0x16d40388ba70865 0xd6c0878507105e 0x7c41ee856e95c7 0x2c286806d0a5e) (w 0x2b8c131834f0b5a 0x12ec1b6810b16a2 0x17fc62941f1898a 0xf3c1e2824503e2)) (q (w 0x1f144dc836d07a2 0x10943fe8159094e 0x11820f8c2190e22 0x26e61ab810f160a) (w 0x143a571c3b31895 0x20ba582c3590b5a 0x2a4a59dc46115c6 0x143c2858b0507fe))) (q (q (w 0xc341228b3b021e 0x35c41749b99372 0x142c005810f162a 0x1142e7849f1506) (w 0xcdc1ef83e109ca 0x1fc219bc9db0c0a 0x2af439787e3082e 0x35c5968a0513f6)) (q (w 0xf842e7849f162a 0x142c1ff80210a5e 0xc5c1a6800b0a1e 0xf441e783c5066e) (w 0x7c44ed89b906da 0x1c4421287fd02b2 0x16520f8c5d70432 0x66413887e90f86)))))) (q (q (q (q (q (w 0x7ec62882c7107e 0x1b1442982471872 0x27ec087872f06b2 0x2b8c1528b3b165a) (w 0x56420587c5048a 0x9c62eb88f70432 0x2014122810f1675 0x278c1868271094e)) (q (w 0x10943fe8159057a 0x9c60f882190e22 0x942152c59d16a1 0x7ec61f847300a2) (w 0x1b1442987010d02 0x1c8c3948111022e 0x27ec417879b0e5e 0x5642058b2d140a))) (q (q (w 0xaea128c5d70432 0x16c2b7845d056e 0x2f3c0f981c700c2 0x914085825100e2) (w 0x129c26284bb0f8a 0x10943fe8159067e 0xd740f882190e22 0xf141e783d106da)) (q (w 0x127c06b425184e2 0x144429789f907c2 0x142c1f280210802 0xd345808aff0a1e) (w 0xf3c128896f0c0a 0x7c4138835d07a2 0x1c443fe81590bae 0x141c2db41f18432)))) (q (q (q (w 0x9c6272860684a3 0x10ca128c5ff04a1 0x14142c985b5090a 0xf945aa42b78a22) (w 0x1c8c12882b70a12 0x7f435386a10e0a 0xbd40348091046a 0x20bc3f9846115ee)) (q (w 0x43c4f4840b0bae 0xdc412d83590296 0x9042ce8546856f 0xe042ad8896866f) (w 0x139c4ef44178306 0x7ac08583df0976 0x1a41ea8397082e 0x29ac2308555046a))) (q (q (w 0x1b84391833705f2 0x2440fe86a30d42 0x20bc3f9800b05ea 0x102c087814b0286) (w 0xadc1b8824111ee 0xb1c32f8c348217 0x27ec39786c510a6 0xcde2eb840b165a)) (q (w 0x36443a88211499 0x1f1419b823500d2 0x9dc25384bb0016 0xc5c123827b04b2) (w 0x42c1ab8359100a 0x1ff40f882b706e2 0x1094388821902b2 0x7c6609858e8217))))) (q (q (q (q (w 0x7f415bc0850f19 0x148c0f8872f10a6 0x19041e143378432 0x187c41d44179886) (w 0x7e448584170867 0x200a230cb851442 0x120424287eb0092 0x16d45d388f4893f)) (q (w 0x43c19b46078806 0x275232fc40b084a 0xf8c25d860509ca 0x25942408457093a) (w 0x1a9e201800b0132 0x9442da8b9d13a9 0x52c20186a706a2 0xf2c06742518286))) (q (q (w 0x173c02282f30576 0x19402c849d048a 0x264241848108ae 0x1a0c30f890a893b) (w 0x2e1406984851126 0x9141798ae300d6 0x2c04c849d0042 0x9444f18815061a)) (q (w 0x43c0a581430cbe 0x23dc10c8159057a 0x1c44212810b0ffa 0x2a84286465f8816) (w 0x26ec20185ff0d4f 0x2bb441084808e0b 0x14202885d1622 0xd5c1ac870504ce)))) (q (q (q (w 0x56415e87fd0cbe 0x118232fc10b0e22 0x23dc10c81590816 0xadc0fd446195b2) (w 0x1e6e29181f0856f 0x1fa23e1c40b14bd 0x214c3e147c58c3e 0x109410c879b0e5e)) (q (w 0x1fce30f88068f87 0x11414284310a19 0x26403580d2850b 0x1672417c00b050a) (w 0x8406746078c0e 0x181c24e809900d6 0x50c5a887430016 0x5641a6834f0296))) (q (q (w 0xd3e1e783d106da 0x25dc24ec0251589 0x26403580ce8c0f 0x2b1241fc00b050a) (w 0x91441f8893813e 0x2a41fc159062e 0x98c04c8897898a 0x1b8c2ce83fb1376)) (q (w 0xd3c3e1883f06b6 0xdb43fe83d1079e 0x42c38882bd0cbe 0x1e240cc8782869f) (w 0x197e0fe81f9010a 0xfc612083f113d1 0x26410c8403093d 0x19a24fc10f066e))))))) (q (q (q (q (q (q (w 0x2094284818308ee 0xfc4cd84bb159e 0x35406784850936 0x1674230823500d2) (w 0xcdc17a8099093e 0x43c0a581430016 0x42c212821902b2 0xa74388840b0ffa)) (q (w 0xfe1a782bd047e 0x2641f1849b14a5 0x2c2ce87c310e2 0xd6438283f504b2) (w 0x1ff41f8803f062e 0x1094085834f06e2 0x225c287403f8e22 0x26244bd85ad04c6))) (q (q (w 0x151c2ce824517ae 0x42e18a83e70ffa 0xf9c085837107e5 0x1c4415e803f062a) (w 0x187430f8808807f 0x164c30f88428217 0x1a84354872310ae 0xd3e0d5854c866f)) (q (w 0x30221f9c61d0f1d 0xfd62c785930932 0xfd4391810b1061 0xfd647b82bd102a) (w 0x163c2c9848b1889 0x118604889a2884b 0x1a9a23bc99d0fed 0x20ac3da449f8806)))) (q (q (q (w 0x18744c746a794f2 0x1f0e24587f70fc6 0x1fdc31f861d1061 0x1202404c40b1866) (w 0x1f0c2c9483f974e 0x24440447c38b1e 0x1cbc391885303fa 0x22a23e1c40b0f86)) (q (w 0x2e9c4ea8a4517e6 0x100c5388aa1108e 0x148c3e14809946a 0xaf42cf87451012) (w 0x1e6a44bc10f0432 0x1e6e24085070a9e 0x155403e8183111e 0x1aac4f28857090a))) (q (q (w 0x42c3e1883d1076 0x225c40a8c190a46 0xfc10c82bd021e 0x225e388840b0ffa) (w 0x164c47ac49517dd 0xf5c21f490b8b1e 0x11d437c86ff07f2 0x2442458461103e)) (q (w 0x18743f687f70cf6 0x214c3808c191062 0xf5e485872f0e46 0x35a1fcca5b149d) (w 0xa161e883cf050a 0x8d40f683c901ad 0x3bc2878bbb0042 0xa141ab80fb01ee))))) (q (q (q (q (w 0x164c2aa8485140a 0x13c0fd42858b1e 0x1b14429804f8592 0xfe405e82850e5e) (w 0x45c1eb80470116 0x8640ac87c30222 0x1c4420587fd112e 0x91c15e87450b42)) (q (w 0xfc2cf8a3504c6 0xfc2cf849f0a46 0x2f644b87110ffa 0x1ab435486c5009d) (w 0x2672027c08b10ae 0x6541ac87ed06ba 0x22c02781fb048e 0x44408b86a911ea))) (q (q (w 0x1f0c42b883d1076 0x306410c840b0216 0x7b2045c2bd102a 0x3dc0778359078a) (w 0x8d4494897704ce 0x12141fa8b8515d2 0x42c41d8555107a 0xa1615e88151832)) (q (w 0x293c58f85f51251 0x1cc453f897687af 0x155414283d7000e 0x42c41e883b090a) (w 0xfc60c82190116 0x225c388840b0ffa 0xa1615e80bd102a 0x1cc4527802d1251)))) (q (q (q (w 0xa14288850b0a1a 0xaf43fe8897017a 0x303205ec03f0e22 0x43c3e142858482) (w 0xaf440a82190116 0x1f40c1879a8117 0x102c08781fd03f2 0x304a1ebc5550432)) (q (w 0x24a407b87310a9e 0x223c2aa83d706ae 0x215c41d84850d52 0x1ff4045810b107a) (w 0x8642058bb504b2 0x20541208c190e22 0xfc05e8371050a 0x2ffa045c523057a))) (q (q (w 0x2f63f780910916 0x16ca12cc30907cd 0x2c2048a37173e 0xe4c189834b0532) (w 0x128c00543d78722 0xfd6184890d074e 0xea41fcc6af0015 0x96451a8351048a)) (q (w 0x50c0a582bd0b3e 0xa344bf8952887f 0x1b1446c82c90306 0x2cb450285930e5e) (w 0xd6412385d70816 0x6ec10285ce88c3 0xa64035897f0576 0x118412283a905e6)))))) (q (q (q (q (q (w 0xc2418982630016 0xf5a035c35706b2 0x214c0fd81830b3e 0x24424585930e5e) (w 0xdb41e2824508ee 0x1ff421f806b06ba 0xfc045840b0bae 0x1ae0ac82190e22)) (q (w 0x8163fe859f1011 0x8143fe859f093d 0x1ae01f871100d6 0x8161c9829915ed) (w 0x8140c189911049 0x43c18482450752 0x278c1e283f8840b 0x2f40a58143040a))) (q (q (w 0x1c4410c840b021e 0x2f615e806b0116 0x2b8c088873f1889 0x20ec0278a0511ea) (w 0x914006865b107a 0xd64184824704ce 0xaf440a821913c6 0x196c41e404f8216)) (q (w 0x13c1ae84770916 0x86420580bd0216 0x1ac40a803f0116 0x2e24415404f857a) (w 0x2dfc1c940bd9086 0x52c32d89e50306 0x99a102c3a9021e 0x158c1028359093a)))) (q (q (q (w 0x42c40a89e30626 0x8160a182048577 0x20ba1ebc60706b5 0x12643a980bd15d2) (w 0x196c41e8831090a 0x91410283d70626 0x42c15d836d079e 0x1ac40a804f0ffa)) (q (w 0x8640ac840b057a 0x13e045803f0e22 0x3012035c48b08ed 0x10943978c0f10a6) (w 0xaee35a8b84840b 0xf5e1d5823507a9 0x7f4048863b0fed 0x1cbc39188531062))) (q (q (w 0xbd41eb8205084a 0x81620585d718ca 0x43c102859f162d 0xdc411f825b12a6) (w 0x1c8c32d883087f3 0xc4c00580471216 0x44408b83570eda 0xdc411f8205021e)) (q (w 0xfe408582bd102a 0x13c388840b0ffa 0x45e01f82190116 0x141c17a83d71775) (w 0x1f40428481017a 0x1aac24287530306 0x20f441d883113ca 0x43c08582bd102a))))) (q (q (q (q (w 0x34a1ebc3710cb6 0x21423f80bd00b2 0xaea21fc48500fa 0xb2414683930756) (w 0x1b143a989bd087e 0x1ab441884850aaa 0xaf440a883d1076 0xc4c005865b0216)) (q (w 0x1db4123827b04ee 0x45c1eb835906ae 0x8fc1b887fd07f2 0x1c4410c840b009e) (w 0x143201fc08b007e 0x148c01f404f8806 0x22e4188926807f 0x45e3f186430fe1))) (q (q (w 0xaee28588450a1d 0x21321ebc5bb0115 0x21ec3f343f98806 0x118611a81ec887f) (w 0xd5a01fc03f0f91 0x162a128c2510e0a 0x127642b888f0eca 0xfaa251cc4f13c5)) (q (w 0xfc3d145b38b3a 0xac28289808b9f 0x9141d887a68beb 0x15d417188de8c0f) (w 0x4a33dc5d7010a 0x8cc57546b585f2 0x4f462686aa8df3 0x91c33d46ff821e)))) (q (q (q (w 0x1c0604286ff06b2 0x1e3461582bd0e8a 0x1fe2388c5cf0816 0x60c0d5883b09de) (w 0x1a40f981e90aaa 0x2c08383b10ffa 0x1d14122823706de 0x319a277cc2b057a)) (q (w 0x1884398c40b10b6 0xc343fe8357021e 0x30ac15e874506de 0x214420584ef048a) (w 0x13be38885cf17c2 0x223c09181271215 0x102c31088570e62 0x30742124123808e))) (q (q (w 0x102c09187fd04a2 0x2b8c61582bd0e8a 0x13bc5f088510016 0x1272091c5cf0e22) (w 0xcf40f9860b0aaa 0xf24122830d020e 0x49e37c82bd0e8a 0x1ff4128c36f0489)) (q (w 0x1a4093862109df 0x30ac57188510016 0x85c61087b717c2 0x173c20581230426) (w 0x3194310885a8247 0x30ac15e87450816 0x33c03e86fe824f 0x388c23300d2))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(9,265739867953291293),(15,109962371203209),(16,109412682498185),(25,516155),(31,824245599536013337),(36,3357667741823068790806),(39,1040450275608486038),(53,599225242752541289418695622712),(59,118209916428351),(60,111611974123661),(65,673463562802440916150167601159),(69,302093036956063540896340623416),(73,23575750664013640577925126),(92,927837191354318991),(93,963870386419859607),(94,113647956303813902884020240),(95,27506309392519592814026778),(96,3167086949730206889318536343312767618132377617),(109,102816552321087),(110,11585073225236054728730),(133,16242229367),(138,824246153117843594),(139,981897980947685454),(145,330792845878514279460452999646371142557727),(147,30907755879271815326909756754907881494),(168,1558295504352436253),(170,1540278906819895321),(196,914327493124898955),(205,27202970889757340920266758),(224,981886983952629915),(225,95),(229,3984893071327114821661),(230,927827294809628700),(231,995409330659524750),(232,4058770133357590478865),(233,8043492070650799120522),(248,1585386921910796320),(251,3457026586479831237007000344157016830582710299),(258,2698670592766985036730685484869011081099730966),(260,4058770136656125304849),(266,708130114515642441191771029529),(270,65289927304997658451706002),(277,87421443252359),(286,222104838832168),(292,2176963526717933445159),(296,8966085994359584784537),(298,792729753027199111),(300,102816619602094),(312,8966135552649935339698),(319,833262149740863630),(322,8929264565456276480169),(327,1585318752055582793),(328,8195009592380937480495735750623272),(337,284754017687187868917099085849),(338,133606099329202),(341,6789226074625692401823),(342,7464216445362304921085144503738408),(346,103915929870504),(347,708145227269010778767552143386),(348,47524241676198501125843350148574609434),(349,968390482211307670),(368,202317387653161),(372,124806852157619),(381,17833685210871661313736710),(383,16443408573),(386,874058815791048187406661124159),(391,846779546430840979),(396,1094478076094660755),(404,55314997867965573409947782),(405,102816753819818),(408,73450582456316567458594962),(409,87421577379898),(411,5821621052191931693727592099594272),(416,108207236208804011422048294),(417,93696104730988573316472873),(423,8117553796212875042955),(435,842259452384067718),(436,133056342933609),(439,1094492919233421465),(442,65288746528717261354746001),(450,2474746158743703448010216396111898),(471,6899906535768945041562),(475,1884265),(476,1523775),(477,8523413693231168536710),(481,85772108242972),(486,1022437525493801114),(491,302093036956059037296713252920),(493,25995004526041467670028294),(499,842273747780386990),(500,968375087236792473),(501,1094498966815842487),(503,1040445325188653191),(504,133602945155241),(505,133050571612176),(506,842273747780124806),(508,8523373161384681005198),(509,1040449725315334286),(510,1040450824827379878),(517,10603716655),(523,708157923277918347322682761238),(527,12684951709),(530,12987435655182978580512),(535,34760676020988159155691546),(537,302090618846124857510272155680),(542,3099404326940615180298),(543,981886983817895994),(553,1751932692720738310),(554,4279928382665613615129),(557,97318457401482),(559,435806883542358030672054009992),(560,8117414155484147122321),(568,33248707026690681051070496),(571,599225242752541289418494296120),(572,599229175598864247485581377675),(583,792729753027223687),(590,302093037177451491378888114238),(591,1040455773166624918),(592,14027440272),(593,73450729872625577185607848),(596,96768768532615),(599,932333094467453073),(601,27506272503543844001349638),(602,34457559077345613054541842),(606,118211795427475),(631,8965941873123926417494),(632,232760233694953922238804631574),(633,2393596708452654353898708792500249),(634,208914994651196),(653,986401578830520467),(656,121509726740635),(661,14564376728),(662,846779545021571226),(665,16242131067),(666,302093036956018501599786958865),(668,66497856833787026402918545),(669,133051376877661),(675,133605830852786),(689,842273747646120104),(691,851283146192576679),(693,66196547657538609962229900),(694,121510733349021),(697,14832844956),(698,1585318751786762257),(701,10551947470165694996494),(704,12618090910408166268950),(705,10551929453568162258958),(710,284754017687187878264692801561),(714,4501528028173063356478),(716,7674638252319962153096),(729,1094501165839098039),(734,202317388111945),(743,824245603428712495),(748,100949106390486919353589774),(751,4501523528971348279358),(752,193520221151264),(753,819750800968704143),(761,1819521877274943506),(762,119310837670039),(764,15638143153),(765,7896026205551489368087),(766,111829918476953285426864178),(771,6973643971367699415073),(775,1099011914909573335),(776,1089998668676251814),(786,126456051982451),(789,126458199982199),(800,10551960980964509982742),(805,1094495120471548039),(813,1982587),(815,47524322875161557932398246693529968662),(819,1585317650597388305),(820,15643388478538807754814),(821,213856219643910),(822,8486466158039661658246),(823,216055242899462),(824,842273747646161071),(825,34456525915544701768908806),(826,213308745809960),(827,34456525915544702910005266),(828,222652312666118),(829,232759326041290968738218369041),(830,224853617901608),(831,12081045679),(832,3481969),(833,302093036956018503800018419744),(834,3547451),(835,27506014208585616442236954),(836,118211594018951),(837,3547409),(840,3318037),(842,3449113),(843,3514649),(844,3547417),(845,2393539753538149253282085220900890),(846,1751930493697449994),(847,3547421),(848,3383583),(851,13873041540993713373212),(852,3514655),(853,2474746158743703447995371713904654),(854,15938536383718160580670),(855,103366643826827),(856,213310893555784),(857,3187043),(858,806176771040075805),(859,14352026281799475060742),(862,3350827),(863,3383599),(864,11179276412701096263742),(866,3547439),(867,842273747646161041),(868,3186995),(869,788217906391629963),(870,12617969311018801094687),(871,2892087),(872,2332704912893443004169322554933270),(873,3449143),(875,3547447),(876,34760085716185994626334749),(879,1032536902406387905875705028639),(880,3416379),(881,1094498966547349654),(882,13872483031963192975385),(883,10551929453568162258970),(884,3187015),(885,3099395317538511470598),(886,222656742391880),(887,220457719136328),(888,414379549531914254),(889,224306009833544),(890,36876296178307006592376863),(892,828759099734991001),(893,3800452661533363929113),(894,1094495120471548102),(895,30409193986144077458639608310806077454),(896,2051917670381363601709924490824131159261437969),(897,2941263),(898,8966158069548157657238),(899,3514703),(901,127008760471591),(903,3383639),(904,136952935680183695741441939590793696559989144642912287),(906,3514711),(908,716158662817759366),(909,2842911),(911,3514715),(912,11584965139944509423645),(917,4058752121160184758304),(918,95669055742107),(922,64328745680936),(923,3383655),(924,35667370372199327472025631),(925,257522661258232982507863982102),(926,1094478076094898346),(927,2474746153907446767222890132922390),(929,101717107966124),(930,1425519),(931,302088502893755003050719043598),(932,1094477526137757831),(933,203967125225532),(934,3416435),(935,103669890568996972283969586),(936,98967926169768),(938,121510599155912),(939,12685107368),(940,28413114464729800399642653),(942,133605831188693),(943,133605831123122),(945,4243246584595428655164),(949,4501537029324601417790),(951,55616491349509745386070151),(952,15495814525949131341886),(953,981899081869263046),(954,95669055742095),(955,1040432681274704047),(959,27808540869951695685419030),(970,85221950218374),(971,963870386016215063),(974,4422095177877372652326928582688801),(979,86871888822305),(980,792729751819272330),(983,927827295346475041),(989,100067236364351),(994,126456320417850),(997,96768768655499),(998,465519862336850895076083253388),(999,100617260621959),(1000,69520097501262912005029944),(1004,126454441369630),(1017,1884279),(1023,16242098295),(1026,69521167673662056447795350),(1028,73148535500378846061199511),(1030,12322920481182758551622),(1031,15436726383),(1032,14832836817),(1033,113813011112078),(1034,15436464239),(1035,747749031476021552104815714321),(1036,126454038577241),(1037,126454038601817),(1038,3449209),(1040,119311240405144),(1041,119311441690777),(1043,35667591746645609683550240),(1044,35667149024785641094184992),(1045,206715971493976),(1046,2892063),(1048,15237560108917197619262),(1049,571996609763960917596576342038),(1050,720663361889624199),(1051,302093037177451491378619465784),(1052,2474746158743703583135799550918682),(1053,302093036956018503800555290656),(1054,302093036956018501600995164192),(1055,1049452525919731854),(1056,2892091),(1057,126453501706321),(1059,127008761249990),(1060,972895730972352647),(1061,119311240405195),(1062,977397681265098894),(1063,116562259992721),(1064,1094475876802961555),(1065,3547423),(1066,1094477526137757846),(1067,15790962431128484167742),(1068,2231297803637913398598737577820174),(1069,281774072931069476167279631445439889530902),(1070,101167351849095),(1071,1585318751786704913),(1072,968386083359498375),(1073,15436791927),(1074,486445940266885152),(1075,14362787959),(1076,15436529783),(1077,1044962120431952007),(1078,1094477525801844870),(1079,968374535870169230),(1080,1094498968695120022),(1081,208914457518133),(1082,118211527385238),(1083,1288059732078305294),(1084,837771247731761298),(1086,220455571390504),(1087,127008761110703),(1088,12416549017),(1089,842269349062525062),(1090,3121505),(1091,968361891486441614),(1092,932341340871843994),(1093,128104850071694),(1094,113810124980367),(1095,3514721),(1096,2744623),(1097,968387729405649031),(1098,102266796490815),(1100,842259452384133254),(1101,102814874558598),(1102,3383643),(1103,302085782737004516373655273504),(1104,2842939),(1105,2580767),(1106,87421711769734),(1107,103916265463965),(1108,1040449725382910154),(1109,3481903),(1110,932332543839166598),(1111,842270998598623371),(1112,3383607),(1113,73146875104243433854066857),(1114,2810167),(1115,86744781268205005653196822),(1116,3449175),(1117,2810143),(1118,2393557092557860841790336626057242),(1119,1094475876803010707),(1120,2547999),(1121,7896026205551691227270),(1122,792729753295659147),(1123,1040432131183337622),(1124,117659958714422),(1125,2892119),(1126,3416445),(1127,98967926202540),(1128,932333094467485835),(1129,932347937941610635),(1130,102815008776326),(1131,932341891634380959),(1133,720663362091032723),(1134,842261101920067731),(1136,788217356300238987),(1137,842269348257251467),(1138,932341340804694166),(1139,986402131471908998),(1140,968375087236792467),(1141,986406526632845459),(1142,2892111),(1143,106691762288069591509286926),(1144,3416411),(1145,121508719665298),(1147,14631256187),(1148,990912328639307915),(1149,1044962120432017583),(1150,8929260079443331440723),(1151,13208400242012120989734),(1152,963870386017198219),(1153,116560246309013),(1154,66196252509633430609363084),(1155,842269899086766219),(1156,932347939015483531),(1159,6899911046515935010975),(1160,842274297670213779),(1161,977394931881607310),(1162,14295900304),(1163,302093036956018501600928055328),(1164,8929070911221921120426),(1165,6494024117452704669832),(1166,716158662750707862),(1167,968361341596418201),(1168,986403780940742794),(1169,8080642281020750913695),(1170,8486484158686758821927),(1172,599232499111764944048062873734),(1173,828762947891486858),(1174,968361341193633926),(1175,118208171532426),(1176,842274846687944858),(1177,842270998531358858),(1178,5679292589441038684265956960772106),(1179,6383294111765882896523),(1180,1693416687716180024),(1181,119856968712281),(1182,206715971100697),(1183,55616823422433217888854151),(1184,977373487780929670),(1185,936862532081139847),(1186,13651140118578511626290),(1187,837765749099577482),(1188,990912328639144095),(1189,1089992620221554834),(1190,120406858768467),(1191,932333094467453063),(1192,1711434936395595805),(1193,8523238036351483216022),(1194,1657385142924476433),(1195,1657381842846089263),(1196,103915594293390),(1197,96218677321870),(1198,537328847096122237376208683148),(1199,96217938935951),(1200,1094495120404332698),(1201,3449191),(1202,1040449725315760270),(1203,792729752423358603),(1204,118211594215559),(1205,121510599164104),(1206,936862535503962271),(1208,968389382498336903),(1209,8154433776310325674119),(1210,932356186829086879),(1212,720663362090967179),(1213,1094477526070509718),(1214,1094477526070542490),(1215,102815948423322),(1217,932353984919879819),(1218,1099011914909311159),(1219,1094495120471548054),(1221,1094498968963555482),(1222,6715398548333900587023),(1225,120410617782426),(1226,10603470873),(1227,1094501167382618295),(1228,828762948898046099),(1229,539798077787248942869794512918),(1230,4243246584595160219704),(1231,102816283861146),(1232,4353927047387747532862),(1234,127007620407462),(1235,990912328639299788),(1236,2393557092254485621197366150553614),(1237,986391685037965471),(1238,120960976576539),(1239,35666558697445686279143446),(1240,10551947470165694996502),(1241,86441664356061815668711446),(1242,460566287241169688975441903648),(1243,716158662280880270),(1245,1040449725517127830),(1246,114363102093451),(1247,36875632109031702491562010),(1248,716156463458951310),(1249,968387730009694353),(1250,986376289995956366),(1251,100061396852759),(1252,1585318752055197721),(1253,1035925232752582790),(1254,15348240573359454928958),(1255,302093036956018501599786958877),(1256,100616656593031),(1257,4353927047388150087712),(1258,1040450275608510671),(1259,106393072887286448725352480),(1260,118761685926023),(1261,1040449725516931207),(1262,130870573684138420438614038),(1263,8486475169637500305608),(1264,9039940540592490430638),(1265,8486331036855090659496),(1266,2474746158743703447995371713937430),(1267,292182262422707962825824010262),(1269,1855534729697886288),(1270,1040455772629491847),(1271,12765561280205473407007),(1272,35666706275905724545024022),(1273,6774859662701926677460795519533135),(1274,133605831114962),(1275,35667591791682705469079584),(1277,106393515834328600525127712),(1278,986403780672577675),(1279,767558490878627124790486777887),(1280,16443482301),(1281,35667591818704303434481724),(1282,1179729),(1283,824246153117778054),(1284,69823804974949733793865862),(1285,8929066404873044705419),(1286,91819019985034),(1287,111610229284998),(1288,720663361621205127),(1289,85222285721734),(1290,109411541598346),(1291,103915392925853),(1292,490938543704014888),(1293,118761684885527),(1294,8043712770123626700938),(1295,118211594076231),(1297,972895731106177177),(1298,8929206035155875692742),(1299,104575551798932480008347677),(1300,116008611299462),(1301,12081045649),(1302,1715923141249400864),(1303,36876517566260238858289184),(1304,534855084556336815274632355976),(1305,83022926962826),(1306,127008760987814),(1307,1040450275608019079),(1308,8929066404872709161106),(1309,846779546028187787),(1310,968358042658750598),(1311,828762947488833683),(1312,127008760471623),(1313,202317522337869),(1314,8929264583050610270409),(1315,8117553794013985980554),(1316,1094477526137757862),(1317,972895730300870791),(1319,8929061901822569136274),(1320,8929264565456209174663),(1322,1040450275608289415),(1323,193519885656144),(1324,1094495670428213395),(1326,127005338452137),(1328,986403230916870298),(1329,1094478076094898330),(1330,53199119357155448965939336),(1331,73450729886136926427529384),(1332,66800715464475091397607563),(1333,12987435652983955357728),(1334,932332544577454225),(1335,7932942225441410891910),(1336,1044962122311327951),(1337,113809252556943),(1338,767558491911644794567556259862),(1339,846779544618852499),(1340,133051376902172),(1341,936862535503929483),(1342,208914927550524),(1344,2393596708452691265407853602922525),(1345,1094493471136735379),(1346,14564376781),(1347,914318695957905547),(1348,932353985255563403),(1349,86441553801713007995387935),(1350,9003105565702706249862),(1351,851282596369686674),(1352,121510196502728),(1354,1657381842778980369),(1355,1278045),(1356,1089990971155439762),(1357,1040450275608486035),(1358,1040449725315375251),(1359,8043712772873949134986),(1360,127008761389254),(1361,693273019548548698589418889223),(1362,33249297385556380597092369),(1363,103915929796765),(1364,752189109372567687),(1365,8965964399367460831366),(1366,824246703410593939),(1367,2393557082885273603167948818817038),(1368,2474746158743703448010766755905562),(1369,4280040976506467647517),(1370,842274846889312426),(1371,91819355553930),(1372,116009685147786),(1373,272375221794141874578946310158),(1374,532377691032761948295938703374),(1375,96218408689806),(1376,14020074994553600827421),(1377,1044962121573064870),(1379,59930430832692),(1380,1842004685268148230),(1381,86871620321313),(1382,1094495120404078731),(1384,792729752825897095),(1385,932356186829086859),(1386,8486322025257252274310),(1387,8486430115490425069607),(1388,15435948079),(1389,7933045820878834753671),(1390,8117414157133615882380),(1391,69822439789773195599798429),(1392,846779546095444138),(1393,101166680875153),(1394,1040448076048335047),(1395,86871888756769),(1398,972895730300936330),(1399,981870484633411611),(1400,4243165512103071318041),(1401,6899906535768877908119),(1402,73148055835491134084399250),(1403,98416425255046),(1404,69520097636387947350704262),(1405,8966135548799832473746),(1406,532376786146502467953674535046),(1407,8486470663288824971407),(1409,1094498968963571890),(1411,1884271),(1412,986402131404865678),(1413,1785979),(1414,8523413684433464967302),(1415,6826015962937036996744),(1417,968376734960574611),(1418,71333560143779537324466315),(1419,1040455773166624934),(1420,986376289995833483),(1421,1040449725651321031),(1422,69823804979453883109982342),(1423,599232499111764944048062873743),(1424,127008760782983),(1425,1693418338795716664),(1426,716156463526068362),(1427,1089975026156200082),(1428,1035947225669755014),(1429,703177750965524787600633831443),(1430,927828394320977935),(1431,31133086873890276648419350),(1432,1103485824300023950),(1433,12215238719),(1434,517962339887325201),(1435,837766299459616934),(1436,62871706577752443885592712),(1438,1585318751786762269),(1439,986391134678106271),(1440,788217906391621767),(1441,986376289995923603),(1442,36876591425277631301656593),(1443,792729753094414482),(1444,846779546095444141),(1445,100067236380735),(1446,842272098110234792),(1447,6936818041062713081990),(1449,842260551761551502),(1450,12322920488879339913230),(1451,102262299353139),(1452,12483256435),(1453,1585318752055590937),(1454,995415378779332754),(1455,824250002012627091),(1456,824246703410618515),(1457,601703846640862854327546560650),(1458,133605831155922),(1459,837755302798901281),(1460,85772108693537),(1461,46524764892700989860755427303318700039),(1462,968361891486474387),(1463,981898531710288010),(1464,73148055835466941607329927),(1465,968370137823658119),(1466,6936818038314403881103),(1467,87420973490319),(1468,4908875494824631247585896018624655),(1469,11677458487),(1470,73146948904731627220058258),(1472,101717107900584),(1473,12416639148),(1474,14631010397),(1475,1982581),(1476,133050571595792),(1477,711654509138894875),(1478,846779545021571211),(1479,8966104026349072146571),(1480,65289410570967669760229521),(1481,10603716663),(1482,12215107647),(1483,6899802946928725049478),(1484,842261101919977606),(1485,7969898747490334834833),(1487,15638143161),(1488,6789226074625692450961),(1489,515043812207750698914360205454),(1490,720663362090942603),(1491,15638077608),(1492,14362542169),(1493,1089987120784113843),(1494,87971601793159),(1495,6862891406993494630427),(1496,851279297364951182),(1497,1022416083205062823),(1498,8929061902373466046630),(1499,86871619870750),(1500,6936818041062713122950),(1501,115459191160925),(1502,4381532844222440085561630317002896),(1503,900812294585450633),(1504,65288783476248604570755208),(1505,792729752087707787),(1506,1094495120403939478),(1507,1099011912090706067),(1508,968358042658816138),(1510,16443654361),(1511,539805937133561809179447034001),(1512,126449676312647),(1513,747785303678107800093986250766),(1514,13825335343),(1515,1094477526070567051),(1516,972895731106341011),(1517,118761685672083),(1518,27179851848),(1519,27381178440),(1520,1040432681274515591),(1521,1040455770481934478),(1522,224853953536044),(1523,14943574134641132404808),(1524,6899911046515666518182),(1525,788217906391629969),(1526,932341891634380939),(1528,828762948562706567),(1530,986402681496125579),(1531,102816082641057),(1533,7896044218846057586715),(1534,291307628951210206546966847748174657339424),(1536,98531549827096999377625094),(1537,6715326495140123959319),(1538,708130115142863273691581767702),(1539,846777896626552977),(1540,119856431865872),(1541,2393596708452654241307068840796182),(1543,133054732361806),(1544,69822365989278953912885386),(1545,1785949),(1546,6493974569610265067601),(1547,837755296490463263),(1548,16241868923),(1549,98967926145169),(1551,12685107228),(1552,9663946783),(1553,127008761061545),(1554,1982583),(1555,9664077871),(1556,9663946781),(1557,1523835),(1558,837748699420696607),(1559,1753177),(1560,99517682008208),(1563,10469253151),(1565,981886985562972214),(1566,113259898937422),(1568,106393072869272050215911456),(1569,102264782659642),(1571,465560446240252278672016477965215078727686),(1574,1753207),(1576,747781677786245809525953519654),(1578,529875213110348089011168854048),(1579,119856968736792),(1580,981868291314917409),(1581,302090618514074454785155268670),(1582,529901507689718623658566156350),(1583,7895755953285668397118),(1584,4422095194198314074096776958689313),(1585,8965959893569615552647),(1588,281782712994191523575688753971519102902294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014635,get4 s2014635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc398c3b507a9 0x49c01d82f50e22 0x43c11f82410816 0xaf43a2813d0ffa) (w 0x304c2c541279856 0x18846158857111e 0x17c02d8a09079a 0x36406784850132)) (q (w 0xed21e6c2bd0e8a 0xbd41ea83cd00d2 0x84c10d878d0076 0xd5409e87fd024e) (w 0x90411f825b06b2 0x21445f0800b0246 0xae2091c40b0b9e 0x1ee2093c40b17f6))) (q (q (w 0x18741f487ed0d6a 0xbf414842b98ffe 0x2f7436e836b0476 0x1d3431985bf0b82) (w 0x20c44e6849d0ea6 0x175c30e860d133a 0x8ee60c87990f4a 0xa4630e867b0f1d)) (q (w 0x60c0bb810f13c9 0xf360f981ed0192 0xcf44de830b0015 0x1274305860d0fee) (w 0x1c8c2c584850ed6 0x4bc4cc430b9062 0x1276502883c825f 0x1d1460c840b0522)))) (q (q (q (w 0x2a82148c247057a 0x122c55e817b0a02 0x91460781070122 0x14063ff813d093e) (w 0x15541e681070489 0xa4457185011076 0xaf43a28c1907aa 0x8cc142859f146a)) (q (w 0xfc2d081230476 0xa1420f833f0816 0x29044ab42918246 0x1afc383874108ea) (w 0x24424582c70d86 0x1ffc09e849f181e 0x1406034800a879b 0x7a22e0c55503e6))) (q (q (w 0x4bc2e0830b0a02 0x1e345718245020e 0x30641ea82dd079a 0x28d412382bd0e8a) (w 0x86c11982850b3e 0x2f841428291083e 0xfc2d081230476 0x20ea148c33f0816)) (q (w 0xa4460c82b9152e 0x48c11d82bd0e8a 0xcfc205803f0b42 0x2ef2091c291186e) (w 0x41c18f4291827a 0x4f41f4817b17b6 0x10c197817c8573 0x1384481430b863e))))) (q (q (q (q (w 0x4f41f4850b02f6 0x8cc0218a30879b 0x12ec12d829107fe 0x295428583590a1a) (w 0x145c3d187fd027a 0x145c27745018a22 0x4f461744ef95c6 0x8dc28884ef06ea)) (q (w 0xf361e68c2e86eb 0x14042e7823706ea 0xdd60918511007e 0x142c1ff80fb0615) (w 0x4f41f48a550a1a 0x14443d185170ffa 0xae46174285850a 0x8dc1e682370a22))) (q (q (w 0x14441ba82850f46 0x255a091c03f0246 0xa162dd849905c6 0xd6401680fb1251) (w 0x4f41f4850d0a16 0x187c33d878a8573 0x218c09e8359048e 0x20ec2b4877a8617)) (q (w 0xb413343758e02 0x4f4277c50d06b2 0x140628885170ffa 0xd6425d827b1461) (w 0x49a2e0c13d0a16 0x16f2093cae70a2e 0x1b6c43e86ef0b9a 0x22c30a861706d6)))) (q (q (q (w 0x16ec52187531056 0xdae30f88310e82 0x90411f82f50e61 0x1d04142878c8b7b) (w 0x30ac403861f1062 0x21437f467b95b2 0x9dc3c683590436 0x128e15e84a284ef)) (q (w 0x14441f286fd0ff9 0xdac23a85d91006 0x1c1c1c087f50332 0x2b64356868510ae) (w 0x1fcc3f58c2b100e 0x36403e8099090a 0xbe40348397019e 0xbd41f8800b07aa))) (q (q (w 0x128c13689d10076 0x8cc33d8ae310a2 0x48c01f840b067e 0x4c3da44a38b9e) (w 0xc2c1ba40138fd2 0x30ac20582bd0a02 0x2b9c2e7812315b2 0x1704093430b8946)) (q (w 0x215c1ba86a90a22 0x2b9c18588070c3e 0x48c56c8c2b0816 0xb82093c4a30b9e) (w 0x20ac41d836b0c92 0xaf401f833f0a02 0x187c41887530e82 0x49c11b85bd100e)))))) (q (q (q (q (q (w 0x30ac20584a30b9e 0x128c61b812315b2 0x145c15c87fc824f 0x2e1c41542b98a22) (w 0x1d4c15e88070572 0x30ac56c810b1062 0x49c2e781230816 0x20ec2b486a68247)) (q (w 0x48e09187c8824f 0xfc09183730f45 0x26cc4d887b2807f 0xae65eb82448247) (w 0xb8641887230849 0xc2e18a83f114cd 0xfc41f382b90015 0x6a44bf42b9862a))) (q (q (w 0xa0c2d8436b8532 0x22644bf437584b6 0xeac1ea8245055e 0x167c1ba82bd04b2) (w 0x24441d5823307aa 0xae4612437586e6 0xaf41b9891117c2 0x145c24f878687cf)) (q (w 0x3521f8c1f1165a 0xfc4242823705e6 0x7ec5c280850d06 0x60c02a805b0376) (w 0xa64357897f06a2 0x1aa412283a90016 0x20c442b8a350e46 0xf9c12c865b0b3e)))) (q (q (q (w 0xaf448882b906ea 0xfc2e7837317c2 0x96615e87450816 0x145c102865b18d1) (w 0x254c087813d0ffa 0xae41f38259047e 0x102c15e891117c2 0x8162e78373007e)) (q (w 0x1fba12cc183056d 0x20c439189d717fa 0x20f424c80bc856f 0x42c4188753017b) (w 0x1e1c5a287b087cf 0xfc608583e70a2e 0xf52185c3730615 0x13ba251c3ab0466))) (q (q (w 0xfc41f3813d0a22 0xabc12c83ae89df 0xaf41b984a305ee 0x215c354837309de) (w 0x814185810b102a 0xaf4205803f0b9e 0xdcc13b84a284b3 0x102c01f8205102a)) (q (w 0x9de2e78259057a 0x9ec51884e102f9 0x4f428883590a16 0x96413b83f107ce) (w 0x814185881506e6 0xaf4205803f0b9e 0x1b1c1d483d482fb 0x9664f18309048a))))) (q (q (q (q (w 0x35a13bc23706e6 0xb8441e8099090a 0xbdc28883cc85ef 0xbd401d84a30016) (w 0x5f411b827713a2 0x42c40a83731222 0x102c01f85cf0616 0x301a0bec205057a)) (q (w 0x196c0be42778752 0xfc15e82050616 0x244415c417d8b9e 0xdd2102c3730e92) (w 0x5f217bc37317c2 0x145c31943099842 0x4f414587fd0b72 0x254c12d82f50076))) (q (q (w 0x20c41fa8753048a 0x187431d8be10bae 0xbdc48887b914f2 0xaf410282170816) (w 0x5f4109830904ee 0x81601f85cf06e6 0xaf401f821304b1 0xbd425187b684b3)) (q (w 0x85c184820504b2 0xfc2e7837302fa 0x2ea462a403f8f92 0x14ea0becb851856) (w 0x15a40e642058c3a 0xf0a0e6c83b107a 0x2da40e68c410ad2 0x1dea0e6c8310e46)))) (q (q (q (w 0x1e7441e42598932 0x67c468425b940a 0x15a4431883a84ef 0x218c41e42f784b2) (w 0x30ac15e881505ee 0x1e4428c87b085ef 0x2da45d482f68613 0x9642b4843285ef)) (q (w 0x1fcc41e430b9086 0xc2e15e88150616 0xdd629182850ef1 0x96641e856904b1) (w 0x194a1d7c745136a 0x1edc1d083cd970e 0x8142c78725119a 0x2da460c87eb075e))) (q (q (w 0x21740054205857a 0x82c107819f075f 0x10ce310883c87eb 0x1e742a8855518b5) (w 0x28142eb8c2b0866 0x2ea40cf820d00be 0x5140a4800b0ffa 0xfc45f822907ea)) (q (w 0x96612c883a89df 0x14063fe8a050865 0xaf43a28c2b16d2 0x200c0c18bc48a77) (w 0x1edc1d087210702 0x1a141ab82f90fd6 0x52450285930e5e 0x13bc5b4803f0a76))))))) (q (q (q (q (q (q (w 0x2104390453b9856 0xbe4382893b13f6 0x2ea40a48357130e 0x14ec28883c31886) (w 0x14ee2778b69007e 0x24ec39088a1144d 0x2e143f5830b0786 0x27d417c84a70982)) (q (w 0x16740a4887106ae 0x2da4615853b05ee 0xc2e1dc803f09de 0xaf43a28c190a01) (w 0x2d840a483f489df 0x8ec11184ee8a03 0x8a4280878d1752 0xc2c01f85a1067e))) (q (q (w 0x30642eb825889df 0xfcc04488ee8a77 0x28140e68c3d14d6 0x524286849f07ca) (w 0x14441e18ba90ad2 0x2da42cf8745040a 0x306401f82bd09de 0x28142c940898616)) (q (w 0x88c142823a839b 0x14045d481cd0f1a 0x1a0401f833f0452 0x42c41887230cd2) (w 0x306415e8089102a 0xdd440c41cd8616 0x1a040e68b6907ce 0x22440a810b0cd2)))) (q (q (q (w 0xee41858c19057a 0x22fc08a83f48113 0x317a08ac22f12f2 0x31744de41cd970a) (w 0x1ebc051820d038a 0x1d14615817d039a 0xee45c28ba9057a 0x81604a8b18839b)) (q (w 0xc2e00582631255 0x81410781490399 0x45445f830b012a 0xdd6044803f045e) (w 0x28421f9c095150d 0x318441d43f5828a 0x13be5d48b8511ee 0x1fa43f1821f165d))) (q (q (w 0x13bc01987990f5a 0x1ff45d488630cda 0xfcc1ac810f0292 0x2c1338095040a) (w 0x4542de8375102a 0x8bc1fa82bd117e 0x2a08ac03f0112 0x8bc5b083f512f2)) (q (w 0x13be01f808906eb 0x1d140be821f0f6d 0x5f65d482bd0476 0x1fb43d682a30fcd) (w 0x5f411dc0330f32 0x8141068b850306 0x8bc3fe800b012a 0x2ddc0a4820e82fb))))) (q (q (q (q (w 0x20ec3b587ae8547 0x19b40c1823b0a03 0x8141f9820d170a 0x2c2d085db012a) (w 0x1ff43ff8ba902fa 0xfd419f8a3f0546 0x8bc27781151832 0xeba044c089007e)) (q (w 0x82c107805b147e 0x2241168135022b 0x2d840054089807e 0x1f320bec03f0452) (w 0x67c1068053114e 0x8a45b0837306da 0x175c3ce84328477 0x23dc1dc8ba9140a))) (q (q (w 0x31644f544338ffa 0x16bc3f9883d1062 0x1a242888b9f0bfe 0x281421980770a1a) (w 0x9c47b835b0bae 0x82c10781a3004a 0x8a411d817d028a 0x1de0448373007e)) (q (w 0x143c15d85ad04e1 0x8ee1e8808882fb 0x1fac019862104b1 0x2ea43fe87451856) (w 0xdcc03b8b69057a 0x2a7400542718112 0x276a219c05b016e 0x16c219800716c6)))) (q (q (q (w 0x9c40a4820b041e 0x8ec03b803f057a 0x1c1338b5e84e3 0x13be260868884cf) (w 0x83c02d81c50016 0xcc17b81490416 0x8ec13882670fa2 0xd7401f82bd00ee)) (q (w 0x1de044837106e6 0x81400581b11559 0x1402138c22f07ea 0x1d145c288f7189a) (w 0x1122d0cba9057a 0x11606780d5085a 0x83c05183b90b41 0x9c411783f5140e))) (q (q (w 0xdcc01f807706ea 0x240e645a18112 0x9c411783730b42 0x22401f807706ea) (w 0x2a0c0be8b5e839b 0x5241518317098a 0x8bc0448373039a 0x1120bec03f00ee)) (q (w 0x25410680551836 0x5f413381cd8016 0xaf403b822f07ea 0xdc41b9836d007e) (w 0x183422a40778112 0xcc3cc87ed0f5a 0x82c219820e82fb 0x2a9c3e642718292)))))) (q (q (q (q (q (w 0x2c0cf820d00a6 0x5f429d437596c2 0x2ea43ff837516d2 0xfc15e8a5104e2) (w 0xdc41b9836d06ba 0x9c611d80770112 0x5241338b1f041d 0x82c0d1825a84cf)) (q (w 0xcc17b8375028a 0x99c5d488150fa2 0xaf411d82710216 0xdcc1b6835d007e) (w 0x1dc60c808906e2 0xcc5b3817c8477 0x8bc1fa837482fb 0x28c2eb850084b7))) (q (q (w 0x2ab40d8820f170a 0x5f41178c19027e 0xdb41b8823b04b6 0xdcc5d4835d007e) (w 0x73403b80890ffe 0xdc411d822f07ea 0x2241b9803f06da 0x11dc0358aba827f)) (q (w 0x142c2eb83e50a22 0x99c07c8a9d0a1e 0x83c475807d170a 0x4fc0a482a30416) (w 0x8ec117825b02fa 0xdb41b9837100ee 0xfc15e808906ba 0x1de22c852080d7)))) (q (q (q (w 0x2312044c3ad061d 0xcfc601413f85da 0x736019838082fb 0xdfa11dc0330705) (w 0x15fc320425b8066 0x89e113897884cf 0x29d210ac3bf0429 0x1c54642718c52)) (q (w 0xbde31183428547 0x2b02187c62f13fd 0x10845d143438c7e 0xdfe2c289a886eb) (w 0x1a6a1c0c5d50e55 0x161445e4383877e 0x10ce2bc8758875b 0xe1222ac3bd0e8d))) (q (q (w 0x19942ef43858066 0x14860198bd288ef 0x1cfa278c57909e1 0xcc558453b8b0e) (w 0xcce01983328aff 0x7da2c2c5dd188d 0x15e436f41f78782 0x168611688868b0f)) (q (w 0x9c22dec2291389 0xef417b42718066 0xa3e2be828e85ef 0xdfa187c3bf061d) (w 0x18bc1c1437f8c5e 0xeb631783ac8707 0x148223bc65908ed 0x15e4501452195b2))))) (q (q (q (q (w 0x13c610b84f08af3 0x161229dc3c10a75 0x17c23c457d8cc6 0x82c5bc820e88f3) (w 0xf2c1c845859626 0xf4418a83570402 0xf3632d83cc8b83 0x132c26e83e1148d)) (q (w 0x2cd440544cb9242 0x196c12c878d0f6e 0x2ea415e87450ffe 0x8bc11482130b9f) (w 0xfc03585c1045a 0x23341cb83cc8b83 0x7c45038725171a 0x82c01181351752))) (q (q (w 0x1e3a2eccb85041a 0x1ff447e84b1050a 0x196c3ff8259060a 0x7c43948681170a) (w 0xc2c15e87451752 0x9640f88305137e 0xaf43a2803f1752 0x12c65c287ff0cb6)) (q (w 0xf541ac885d1395 0x83c15e83cd072e 0x1c94466830b007e 0x7c601f8b8503e2) (w 0x14440bf801b0015 0x12c409a820f03e2 0x17640c181b3035e 0x7c62e0806b007e)))) (q (q (q (w 0xf541c982af0ee9 0xc2e0d083ab041a 0x2ab401184790015 0xf360db820d0416) (w 0x82c10781b3075d 0x7c45b4813511ba 0xfc15e830b079a 0x281a09ac5c100d6)) (q (w 0xfd4106820b012a 0x4d40f8c3f511aa 0x4d62e0806b007e 0x4d445f87490571) (w 0x4d6035803f057a 0xe4215ccb690b9d 0x6841d5820b069a 0x170409a83730572))) (q (q (w 0xfc0f8803f00d6 0x2a0f8c5c100d6 0x2f5c29681af0f9e 0x7c418a8b830752) (w 0x1ac01f85c1026a 0x1741e58392826b 0xd5c189885d0016 0x29ba0f8c86f0292)) (q (w 0x52410181b716e2 0xd641ab831303e2 0x1ac01f83d10292 0x9c57a41f1826a) (w 0x7c42c242038d12 0xfc09a814900d6 0x16cc608839083e3 0xd5c5c183a917ae)))))))) (q (q (q (q (q (q (q (w 0x5240f8831512f6 0xfe01f806b026a 0x1e62035c5bb1549 0x2a09ac7830446) (w 0x2eac40241f1844e 0x52408a42b986ae 0x46e08d89b2822b 0x158a185c3130015)) (q (w 0x97c51a434d85d6 0x1fa40358782875f 0x1f921e6c0330cca 0xcc1e683f58a2e) (w 0x20f41198ba8879b 0xade1098a05056e 0xa6c0df80f106a5 0x6fe1c783910596))) (q (q (w 0xd4e045899d06d1 0x196c4038b870b29 0xda63f58ba90066 0x1fb43c18b350f59) (w 0x183455944798066 0x1f943f687ad0a2e 0x12c61cb80330eae 0x49e4188753024d)) (q (w 0x1e321b4c75706d1 0xf5a2c2c80712aa 0x46c3e343d78ba6 0x1fec3f487a10f6a) (w 0x17062ba87828237 0xf6a2e7c03f0fa5 0x2a1edc5a70032 0x17bc3fa848517ea)))) (q (q (q (w 0x16a22ecc5bb152a 0x91c1a880fb143e 0xc7e1968bb5063e 0x9144d983b30f6d) (w 0xec43db45db8fd6 0x1f243f585db1366 0xd54087814904a6 0x214c2dd831f06ae)) (q (w 0xee43b889630d5a 0x42c6158807160e 0x2004305860e863f 0xe841a1855f0ca2) (w 0x1e84104878a8687 0x2cf2104c233046a 0x8f21a1c343110a 0x21cc31885bf17ce))) (q (q (w 0x1c9434088cd0bd2 0x15d417282e70e52 0x82411a878b1086 0x187c40c83430f6a) (w 0x12644fb42098426 0x1e0c30685bb0a46 0xb963f687e90f32 0x20221a1c2411165)) (q (w 0x29c458b849f04fa 0xe840c281cc893f 0x176e12983548abf 0x20021a1c3710685) (w 0x1fa22eec7e90c86 0x174c3f4406b80d6 0x18c611687a28bbf 0xd641f2824711fd))))) (q (q (q (q (w 0x1e8c09e83730a1a 0x1dc44b185230a22 0xc4c47446418066 0x194e2b486d88ca3) (w 0x198e1c886af1425 0x2fda329c2170ca5 0xf4c1e88bf11106 0x243c11c89110cf7)) (q (w 0x2ee211cc3d107a6 0xd5a34dc14f01e2 0x8dc483869b0616 0xf445f8890f0472) (w 0x19ea11cc3cb07a6 0x8cc34d83570626 0x2fc41e5890f0472 0x281a11cc3d107a6))) (q (q (w 0x173c0a288d50d96 0xb341c483d4828b 0x82c1ac8357041e 0x2e020a2c5cf028a) (w 0xf141b883cf1692 0x173c11c81450617 0xbac1778be8828b 0x176a353c4a904ba)) (q (w 0x1a6c0a783690626 0x6ec5dc43698d4e 0x176e09c89110016 0xbbc2ed834d037d) (w 0x2d1c57941bf87aa 0xf24005829b0f96 0xda44888139037e 0x4e62e78239028a)))) (q (q (q (w 0x94c1a6875707a9 0x8e409c835906ae 0xb2c1c741398b9e 0xbac177856306aa) (w 0x4e41d5814587aa 0x173c18585cf0472 0x94c3ab86628273 0xc5442a8a490e92)) (q (w 0x159c3e541bf8b66 0x5141e48bf10016 0x6fc09c86510cf6 0x4e62e7830b0b9e) (w 0x97c1aa86710eed 0x4e62e781390616 0x51633486810b09 0x42c60c8b070772))) (q (q (w 0x173c17882dd0272 0x1fa42ec8782837f 0x1c5434088570066 0x30ac28b84fb0e26) (w 0x132412e82cd160e 0xd5408784a701ea 0xc34371875f0c12 0x4e43fe88630cfe)) (q (w 0x6fc2e782f105ba 0x4d403542398b3a 0x512035c7831886 0x2c1c61582f105ba) (w 0xdbc03580330fe6 0x4e458382390cfe 0x6fc2e782f105ba 0x206440d85a680d7)))))) (q (q (q (q (q (w 0x4d63b8883d12c6 0xfd4172823308f1 0x51608582130066 0x207410985170179) (w 0x514583810b0ee2 0x201a05ecc190ffa 0x2f410983e70c82 0x4e460c810b0066)) (q (w 0x4e403583d50fd6 0x194c3d640bd960e 0x49c0a2c0330fda 0x49e0858c191752) (w 0x5160198c430289 0xb844108a730901 0x143c28884db01f6 0x258c2d483e50a1a))) (q (q (w 0x91c1a881450ee2 0x16ec2e981271742 0x8bc11b87c90026 0x173c17c80bd046a) (w 0x306403583d50426 0x49a0dfc10b0272 0x1cbc429811b0ba6 0x3d40788bbb0b1e)) (q (w 0x2e12093cba9029e 0x105c2c784251612 0x306442b86a9111e 0x2c1c0308065028a) (w 0x23a4005809705ae 0x8bc11b87c9024e 0xd5c08780bd046a 0x2fc409c810b037e)))) (q (q (q (w 0x1ac1ea82130b9e 0x17a42e48b14817b 0x1ca414b868105ae 0x170412285bb0932) (w 0x1272093c7e90f06 0x145c10981270066 0x51658387fd10c6 0x103425d84271461)) (q (w 0x143428582330156 0xa5c2888c4305ae 0xd441098245024e 0x94c6158145160e) (w 0x2fc418b800b0f96 0x1ac1ea80bd061a 0x304a093c5cf0272 0x20f43418511130e))) (q (q (w 0x8220dfcb070426 0x2bfc00985ff0466 0x2c5405587d90b92 0x91414b82d7014e) (w 0x49c01981bf0c3e 0x2c1c1a882f90426 0x1f2c1298c2b028a 0x281409c83d5061a)) (q (w 0x2f45f883170016 0xab2009c5cf00d6 0x1ca439d89f70d02 0x170417385bb0932) (w 0xcc1e687e90f06 0x1df2053c51710c6 0x216c44782290aea 0x84c15b885704b2))))) (q (q (q (q (w 0x91c0538c2b0a2e 0x1ff4431821306aa 0xf540098357021e 0x29e583813900d6) (w 0x182c39b83410c05 0x16ec42f89f70e46 0x1fa43c187991886 0x266a093c0330cc2)) (q (w 0x4d45db85971606 0x16745814135907a 0x187c3ec80491002 0x49c61581350f8a) (w 0xfa40a48a05160e 0xd540878247014e 0x84c09c801306ae 0x4e05e806b07aa))) (q (q (w 0xc34005813f0489 0x20ac08d4049862e 0x1cbc3938853103a 0x3c43058bbb0b1e) (w 0x2ea40a78bc701ea 0x94c0248357046e 0x4c11a822f1742 0x2fc41ea8213017a)) (q (w 0x29e2e7813900d6 0x20c43e281230fb1 0x1cbc39188530772 0x1824283848314d6) (w 0x1942ce8c2b170a 0x25c58382d7159a 0x43c05388e90016 0x2e84129804906ae)))) (q (q (q (w 0x4c11a822f046e 0xf545f88213017a 0x4e09c85cf00d6 0xfc2024c41f0961) (w 0x30640248b07083e 0x107c573406b8686 0x4e41a1806b0556 0x173c00983c90796)) (q (w 0x177c29a878280d7 0xee4583849c814f 0x218c3fe85170272 0xca205ec1391856) (w 0x46e42883b30762 0x2b2a093c253083d 0xaac05e8ae70236 0xf245f883cb00d6))) (q (q (w 0xc7c035c5cf0026 0x2f62e781390026 0x29a08dc1390771 0xc5c47440a78f8a) (w 0xb5c5a38b8e826b 0x1a142c34145959a 0x1f6439787251002 0x29c41e85930c3e)) (q (w 0x187c39c40a791ee 0xa443cf87930f42 0x46c05385110a46 0xf2c08a83970272) (w 0x1f2c1298a05160e 0x4d45f8800b028a 0x4c1e4806b017a 0x49c1ac40a78b9e))))))) (q (q (q (q (q (q (w 0x29c5738acb027a 0xf2c2e7806b022a 0x15c60a406b8026 0x25c58382d7107a) (w 0x12041ba840e814f 0x2f605282d712b2 0x121405e841f05c1 0x1245838c19107a)) (q (w 0x4e41a188630a2e 0x173c00983c917e2 0xb82024c7fd00d6 0x2f1c05e833b154e) (w 0x29c41e800b090a 0x2e841298bf10796 0x2f63fe85170792 0x203c5e380a51661))) (q (q (w 0xee405380bd0016 0x1ff45f883cb0a2e 0x30ac5d0825310c6 0x4c1e4806b0092) (w 0x173a024c5cf0272 0x4c0248139063e 0x15c1288044814f 0x2c09f809705ae)) (q (w 0x94c05380bd826a 0x2fc41e580491742 0x1ac2e780130792 0x1eb4577857e8093) (w 0xf406a86f914c2 0x246c030806500ae 0x2c1c30382d7051a 0xf241cb813f012e)))) (q (q (q (w 0x2a9a053c2170796 0x4563cc87ad025e 0x46e303812f0489 0xecc53c85950f69) (w 0x2c08a80330236 0x1f2410c8217014e 0xf245f883cb0556 0x218c024806b0026)) (q (w 0x173c09c83431832 0x1f2208ac7fd0a2e 0x2a9c3d340a7814e 0x46e5e388510676) (w 0x94c08d80a70015 0x45461582ab1742 0x2fc41e5813910c6 0x1ac2e780130792))) (q (q (w 0x2c9c1f440498092 0x25c16b8057008a 0x2945d840a78016 0x50c474832d0572) (w 0x94c5f883cb014e 0x94c05e83c91742 0x2fc403580491742 0x173c00983c90796)) (q (w 0xba433f40138272 0x97c1aa887f0eee 0xd4a009c5cf0026 0x4e460c8b070772) (w 0xdcc5d4886306ba 0xd2c15240498026 0xf3c035c00b0f96 0x29c18b82a4814f))))) (q (q (q (q (w 0x12600985cf0092 0x1d4c3d285bb1645 0xd4c41885231032 0x30641dc8b070216) (w 0x4c1b9835d0272 0xf3c03585ce814f 0xaea035c0a70026 0xc5c0a1860509ca)) (q (w 0x1ac05ec4c51506 0x4c1b98049014e 0xb5c15980448093 0x2ea431f883c80d7) (w 0x29e0198acb10c6 0x187c3ec857b1001 0x144447b8337107a 0x29c56d850d0982))) (q (q (w 0x1f400384a9149e 0x203c0568acb004e 0x1f4401980b1140a 0xf3c12e82d9013a) (w 0xd7409c80490b9e 0x209a024c01306e6 0x7a430587a71776 0x3c407582a30c42)) (q (w 0xd6c3fe8ba901ea 0xd7418b80bd16be 0x1f2c1e2837307a2 0xb4c5c1859f0566) (w 0x1241d783cf04be 0x29e00983710b9e 0x1ff45d486211051 0x23ec2ff85b913b6)))) (q (q (q (w 0x9c1ad8acb140a 0x2c254809d015a 0x1f2c1b9835d014e 0xf3c12f859f05b2) (w 0xdc42e78049075e 0x77c06940138026 0x2844e0404981ae 0x156c51684f4813b)) (q (w 0x2f60d0852c814f 0x1544253855513cd 0x8c40bb410b8aa6 0x8c40f44115820a) (w 0x5ec4a081768237 0x4be01e80d0824f 0x1ed209ac06514f5 0x183451741398aba))) (q (q (w 0x18c02d866c827b 0x3dc07c8608827f 0x5161f587488287 0x80a0a4c0b1128d) (w 0x11142a5414f800e 0x77e54d800a837f 0x17ea0dfc1bf134d 0x45b5417d82fa)) (q (w 0x80e0db852c8003 0x16d2104c1471421 0x4cc4a74239804a 0x94e58d86fc84a3) (w 0x120a12cc29b15a9 0x10842844291889a 0xaae0c181cc854b 0x1122156c6230fbd)))))) (q (q (q (q (q (w 0x8c28642b788b2 0x66429f42b9804e 0x26c438d82bb8386 0xb861b288328597) (w 0xb961ee83df0add 0x93431686c10591 0x18b43ed42e98386 0xc362ea87f48617)) (q (w 0x1e8c2d0813713e5 0x223c383848b16b6 0xc5e0e1803310ae 0xe140ff80910525) (w 0x1bcc07480e30d7a 0x10ec21c839f096a 0x27bc15d85870a3a 0x1f243b5828f0332))) (q (q (w 0x23c444787f5062e 0x273442b88530d0a 0xcc2f884ed0d5a 0x70c186837b11ee) (w 0x70c00982ac81c7 0x200c2aa80e301d3 0xa3e04a800a81c7 0x1fd415680330ed5)) (q (w 0x23dc07185110026 0x38e0e1855506f6 0x2182185c30b1001 0x27243d143178802) (w 0xc7e0e18857111e 0x142c57d80f30c11 0x70c45b81f88653 0xaee32182ba865b)))) (q (q (q (w 0xc7a165c6430595 0x21e45e04337855a 0xab44e643418636 0xc544f0434391e2) (w 0x9343c0434b930a 0xc445a6434d8f16 0xd565ec821c86a3 0xe421acca3b1555)) (q (w 0x2b421a8c39306a2 0x21b4499436984c2 0x1a4038829e86df 0x98c0a5897a86e3) (w 0x298c03083668297 0x68448f42638e7a 0xeac11480bc86e7 0xab429d87c8817b))) (q (q (w 0x102443543759616 0x102413085b6875f 0x28ec1b383588793 0xd9e0e18b5486b3) (w 0xd9e1b388910589 0x8741aa80091265 0xd5644d836e843b 0x7541c885ff0d11)) (q (w 0xbbc445828707aa 0x9841e485b50b8e 0x1fac1d583590812 0xbd45968366850f) (w 0xde41f284a305ba 0xa34186821d0a12 0x1eec3e983ab0726 0x2cb41f28366843b))))) (q (q (q (q (w 0x59c16e82f50a1e 0x8cc1bc81e90946 0x1fd410e84e30a5e 0xa341c8830d0bfe) (w 0x1eec3e983ab0726 0x84c1198336843b 0xde461184a2866f 0xe4c02b83190f9a)) (q (w 0x226c1c8831106aa 0x155410e83370756 0xd541c98057061a 0x98c05e87bb1136) (w 0xe4c14c82450756 0x226c1c8831106aa 0xb9414387eb0756 0x8762b980e31616))) (q (q (w 0x741ba80d11595 0xae422e810f0276 0x98e1728973146e 0x143c25383430a7d) (w 0x98c271852f0276 0xc340c181d503ba 0x52c3fa840905ca 0x7560e185551616)) (q (w 0x143c271813b0a5d 0x17fc42341dd93b2 0x1f4c1d581d50722 0x38c3f5814b0f76) (w 0x2f4172840903ba 0x15cc17282870fd6 0x52e401821d01c6 0x128a0eac1a116e5)))) (q (q (q (w 0x84c18f41dd86f2 0xc4433f81dd0f9a 0x14fc0c1839106a2 0x21a45ca89cd11e2) (w 0x16741868359028a 0x1f5a0a2c1c30756 0x1f7a0fbcad703ee 0x7dc048880705d2)) (q (w 0xe4c1c8828d05f2 0x1b4c455853f0306 0x27343b8866911e2 0x21a45ca87c90fa6) (w 0xeac05e81450696 0x15543f5856f08c6 0xc34585857301c6 0x1d744fa84c5094e))) (q (q (w 0x200c0e1814b0b3a 0x201c37d87a281c7 0x70c41c41458386 0x7de0e185908297) (w 0x876311861d0fc1 0x7e2131c1c3104d 0x70c0fe41f98386 0xa1e0e184f683fb)) (q (w 0x163a174c1c30b25 0x70c0fd431f8386 0x7fe0e181fe83f7 0x14fa19bc1c30a81) (w 0x70c29e43438386 0xd560e1858a8697 0x13fa1b3c1c309f9 0x70c27d436f8386))))))))) (q (q (q (q (q (q (q (q (w 0xf360e1854286eb 0x11ca1e8c1c309f1 0x70c23a43e78386 0xfae0e186aa87d3) (w 0x20ea1f8c1c310b1 0x70c2ba44018386 0x105e0e1899c881b 0x20c2210c1c30df5)) (q (w 0x70c41b44258386 0x118e0e186ac8893 0x2732239c1c30ee1 0x70c42b44758386) (w 0xe160e1838488f3 0x20f224ec1c313c9 0x70c54044b18386 0x13d60e189f6896b))) (q (q (w 0x165227bc1c30d05 0x70c10a44f98386 0x13ee0e18762842b 0x29aa22ac1c308a9) (w 0x70c27944fd8386 0x13fe0e18aae89e7 0xfa217c1c3085d 0x70c1a9403f8386)) (q (w 0xf5e0e183d686a7 0x197a091c1c30245 0x70c59e452d8386 0x22e0e1808a8a5f) (w 0x140229ac1c3139d 0x70c00945018386 0x4f60e1813c8027 0x28ba053c1c3014d)))) (q (q (q (w 0x70c48b453d8386 0x15060e185ce8a7f 0x30122a1c1c31815 0x70c08545638386) (w 0x70e0e1889e8217 0x5f63cb817d0f79 0x9a22b3c8bb06dd 0x26c45d74269804a)) (q (w 0x21c0fe457383f2 0x53e011814e8aeb 0x7aa2bfc82d03ed 0x15640fb458580d2) (w 0x6140fd4487890e 0x134c07386ea8b0f 0x135c06f86ea89a7 0x130e26189ba89af))) (q (q (w 0x7e22c5c8ed03ed 0x37e088815d01be 0x11e4088c88f06a9 0x20440c0458f8a2e) (w 0x204406c459183d6 0x214c231459382f2 0x2f0a2cbc1ff0b2b 0x5c406c45a98012)) (q (w 0x5c269417183d6 0x16ce116820a89a7 0x102c2eb82e3102d 0x3c41ca440b83ea) (w 0x2a7c24143138626 0x6e407a89208b77 0x14bc46583668b83 0x11f22e4c6610a32))))) (q (q (q (q (w 0x1c6c1e645cf80ee 0x1c2442981fa879b 0x176e25482108bb3 0xdd2195c32b1231) (w 0xc041a445df9176 0x17662ec83e68bf7 0x14843f484550fa9 0x8ee451823a8a43)) (q (w 0x48e09185730fcd 0x7da148c0050521 0x1c541b745738aaa 0x190604881fe8c0f) (w 0xc7a10ac1870429 0x8c0bc46518ab6 0x36406b81d70ca7 0xeac1c941d7806a))) (q (q (w 0xea41758ae08cbf 0x9a41694663852a 0x1104572426985ae 0x19a6427847f0902) (w 0xba2336c49903ed 0x157419b46718916 0xe44396838e8cf7 0x151407c84c8871f)) (q (w 0x131c506468189ba 0x1a0e5308553134a 0x2d430284e9109d 0x151400581b101ee) (w 0x2d623d84830d06 0x27c01289a50949 0x11ec22e8483016a 0x1aa42c187c8813f)))) (q (q (q (w 0x309c16340b58d86 0x84c0bf8aca8363 0x99413c81b1016a 0x10b44d28745048e) (w 0x29843e987fd02ae 0x1f7c40887bb12c2 0x24054809900b6 0x1f423d809f000a)) (q (w 0x1454379409f8906 0x19424140b58a26 0x11ee2b484f684f3 0x14fa0c7c18f0cf5) (w 0x125c35845158baa 0x108c3aa44938926 0x19d2211c47f0902 0x265a24bc3a3074a))) (q (q (w 0xa6c524825f1572 0x4c1e580da84bf 0x15164ee84628a7f 0xe1631483010709) (w 0x19ee1b388b504e1 0x2e42341c0f114ed 0x171421a469b8462 0x5ec218896a8b8b)) (q (w 0x6940f4443182ee 0x108624584208d4f 0x3621f8c08507e1 0x159c2c146ab846e) (w 0x1d3c1ba46ad8252 0x10044a683748d6b 0x74a35ec4731172 0x165a0e9c8c7115e)))))) (q (q (q (q (q (w 0x17222cbc1f51726 0x47c1b345c9823e 0x2bf448046bf8a32 0x26ba360c02b0536) (w 0x2c0a087fd0a2e 0x1984087802b0d82 0x8b410983e50166 0x1b063e4833f01b6)) (q (w 0xb4361c3d305b1 0x84447181af0016 0x12144ba80b30d82 0x1f2419f80db12da) (w 0xf4c25446c18772 0x1ea2100c2011772 0xf1c10046c79212 0x17243cf42018d8e))) (q (q (w 0xf2c34143c78f66 0x80619f80db0402 0x1afc3c886670ef1 0x1c7444e88b90e46) (w 0x198432e83c7066e 0xf9420287fd170a 0xcfc06d8213086e 0x6bc00585bb0306)) (q (w 0x80410888e3036e 0x36c1178229045a 0x83a100c0b3067e 0xcfe059888901e2) (w 0x1f2436082010771 0x2cca100cb7b0fea 0x1f7a01fc7d3007e 0x1409f42018402)))) (q (q (q (w 0x8060098200827f 0x8bc17885a91111 0x17260098b94878f 0x12020fac20103ea) (w 0x318a100c48308ae 0xac449846c1804a 0xd5c1ad8a6312fa 0x145c18f4315862a)) (q (w 0x8445a98b248d8f 0x1a0e34182108db3 0xdb436dc25f06ad 0x90c32d873d071e) (w 0x6ec585436d874e 0xd5c189800b071f 0xc4e1c5865b0e92 0x6bc2ce81d31569))) (q (q (w 0x196c0dc8143034a 0x9fc15a82d0834b 0x69400586c104ba 0x196c1c58313071e) (w 0x97a0d2c54106da 0xc544be82950e86 0xdb432d8541034a 0xa543a186da834b)) (q (w 0x196c0d2873d06da 0x2a0d2cc2b0a82 0x2d0c11581d3840a 0xbd41bc83d484bf) (w 0xad661b87c884ff 0x84c1c88203035a 0x74a101cc2b1616 0x1f243c68b43127e))))) (q (q (q (q (w 0x87c10b82210f46 0x91458582130f6e 0xe9c1d483ab078a 0xa8a101cc2b0406) (w 0x8dc13f42a38012 0xc4e31f855e84ff 0x236a18ac3c10ac5 0x190c0c74225844a)) (q (w 0xd5e0198586831f 0x23fa1b6c62f0d7d 0x18744a2438b8ba6 0x6fe47c81be871f) (w 0xc5a1d4c8f9134d 0x242e0431787ba 0x157e31786ac8a83 0x14b21ebc61f07ad))) (q (q (w 0xcc2a143c18782 0xcb61df832c8a5b 0x19ea1dfc6210b1d 0x8c40eb45438c4e) (w 0x13ce10c84f283af 0xe2a035c23f00d5 0x18ec1c7438b8c3e 0x4f631d813c871f)) (q (w 0x1672035c2ed00d5 0x1304581850f0812 0x1b9c0fc87fd021e 0xbb6101865b0cba) (w 0x158e3db85170a5d 0x80c17686a10e46 0x6e400581ad0306 0x161e6158b0b0376)))) (q (q (q (w 0x163e1c88a010a9d 0x170635087230a5d 0x4a430fc1fd0a2e 0x24458487f48c77) (w 0x1edc02e80650c76 0x19744cf83951266 0x161c5858c2b0406 0x18ee15e81a50fbe)) (q (w 0x157a31fc8cf091d 0x95233dc3ed010e 0x18fc3c646ad8162 0x2c35687f50cf6) (w 0x201c30484a7098e 0x2c2c101865b0b3a 0xe9c46782450536 0x161c1ca83910562))) (q (q (w 0x1f4c61581a50fbe 0x1f430f463f8c76 0x233c31f825705b2 0x267c1d387b7048a) (w 0x1f4c1c883950562 0x19742c381290c76 0x6943ef8c2b0406 0xebc2fc82d88b0f)) (q (w 0x2c13086890c96 0x18142c781bb0372 0x2c2c581859d0982 0x24ca1d7cc2b0cb6) (w 0x196c4b0839500ca 0xebe1d78c2b1616 0x192c17685110b81 0x6b40dc87b70016))))))) (q (q (q (q (q (q (w 0x80c1d781830376 0x1ff458587df1856 0x69632d81a50b0e 0x24ca0dcc6570dc9) (w 0xe5432d8923159a 0x2c2c0d287c9036e 0x8b410642ed9856 0x161e5008604875f)) (q (w 0x30ac4d5865b1292 0x163e58581a50f92 0x194108810f0215 0x80c32b89330eea) (w 0x6dc1ca89ab0562 0x30ac58581a50f92 0x80e17687fd0a2e 0x2b41d388cf0bb5))) (q (q (w 0x131c101829b0016 0x26ac1ca82b10b1e 0x2c2c0d287c9036e 0x24720d2c65b1856) (w 0x145c13142038346 0xa0c058883e8563 0x2c6203886b07de 0x2bb2176c1070ea1)) (q (w 0x2c84201800507f2 0xc221f7cb1d162e 0x315a184c4b108f6 0xfe617481f70a32) (w 0x71c0e0805503e5 0x188c1b284488383 0x1fc40cc87e2880f 0x16c0e344498f82)))) (q (q (q (w 0x1e1410d87388b1f 0x1f222e0c7c10fe2 0xc9433945db90ee 0x19aa192c349068e) (w 0x223c23c45f9802e 0x139430d461f89fa 0x18fe00988948c77 0x18b63ea862d0fd1)) (q (w 0x187a325c1310229 0xd94210461f90d2 0x7060e081ec8843 0x154a143c3ed050d) (w 0x8232ec5511296 0x8606a80d30462 0x34e1f487030715 0xdbe1a488b506dd))) (q (q (w 0xdd43ee811f0f41 0x4c3ef467b850e 0x1afe25383748d5b 0xa1e33888cb050d) (w 0x5e2353c1050d4d 0x1eb20bcc17f066a 0x2bbc3f381871716 0x120402f81de866b)) (q (w 0x16920efc8491152 0x258407143db87b6 0x196c18881a48b4b 0x12ec292850a8d83) (w 0x1b7620d84d68db7 0x17f630683010bf9 0x1b7e0d188351389 0x962371c0231285))))) (q (q (q (q (w 0xdb212cc0050156 0x262c4fa46e587ca 0x276237dc143098e 0x9845f146ff96ca) (w 0xe3416d47019642 0x2b412e821106b6 0xd6e547858684bb 0xf8a2c3c1370b65)) (q (w 0xbe415547038402 0xa9615289de8557 0x1c0a384c3e90fe9 0x8a45d247038806) (w 0x275425d87028e23 0xa6c49683ba8e07 0xa6e2db82db0056 0x87c28c811f0efd))) (q (q (w 0x1c6e1148b6c8e27 0x1fc08981010dd5 0x170c061815f02c2 0x36a018c0010062) (w 0x172400983b90c62 0x19ac08e8aa280ff 0x39c0c685f88187 0x1a1c23886f10386)) (q (w 0x1bca080c1f50cca 0x30a08ec4d50b7e 0x47405f818b0392 0x19f408084390876) (w 0xe941d182730cea 0x18f40e581d10c9e 0x7d450282130cca 0x1a643ef807f0a46)))) (q (q (q (w 0x199c39288cd0e5e 0x2e14117878d0f6e 0x4c1dc80db0452 0x20a05fc5310b92) (w 0x185c053402f805e 0x20e3358675092e 0x56c256841d1431 0x3f408983430746)) (q (w 0x84c31e818b1656 0x1a643ef807f0a46 0x1c8c44e872f0d3e 0x8bc3c687b70cce) (w 0xee406d8229170a 0x2fc29885c90026 0x10ec0c68686814f 0x29c04140c383ea))) (q (q (w 0x179c01785cd0a46 0x199c397868b017e 0x1fc3c68531170a 0x281411487b70186) (w 0x84c2e481f5045e 0xbe00983b901b6 0x179c01783610061 0x1a2c34c80bf0b96)) (q (w 0x1edc3c686670e5e 0x8a45c282130fbe 0x7d41178a050a62 0x172400983b901b6) (w 0x302017c07f0a46 0x19ac33a849701fe 0xd9400089350226 0x172c17386990d3e)))))) (q (q (q (q (q (w 0x30c1c0872f0b9a 0x1edc3c6866710ca 0x1fc291802f0fbe 0x8bc10981f5140a) (w 0xee406d8229170a 0x629885c90026 0x7f40fc808108a5 0x8ac5cb402f8066)) (q (w 0x267a018c8dd16ee 0x8c40b84033835a 0x15542c583e680ff 0x2062a9854f086e) (w 0x10dc39185730a95 0x60c0fd85d90d42 0x67c36540818102 0x29e1b283468107))) (q (q (w 0x2fe2ea848b08f5 0x30624180650b75 0x118a061c0010f3d 0x3f6405865b0c3a) (w 0x2a07fc40303bd 0x1564358410181f2 0x2c0c40541138aae 0x1de414287a0823b)) (q (w 0x58611784ae82b7 0x202a0b8c8b10d25 0xbec12d418b8c12 0xe6417e81cc831b) (w 0x248407d8b3e8387 0x694436865a81f7 0x1fd20e4c009000e 0x2efc0bd41cb97a2)))) (q (q (q (w 0x9045e08107085a 0x12342bf8574839b 0x111c2b6834e83a3 0xc04160854484e7) (w 0xa161de83850c52 0x98e305855504c5 0x202a160c4c11015 0x180c40542e78622)) (q (w 0xbf6300880a85f7 0x1862188c6051015 0x21b440543618be2 0xe662f8859e8703) (w 0xc721d2c5ff1015 0x17c4266431d8be2 0x10b625d880a877b 0x133a21cc4bf1015))) (q (q (w 0x131c405443b8be2 0x11ee262880a88e3 0x202a190c5f10641 0x27d4405449792c2) (w 0x12be2f88a24895b 0x202a25dc5f11489 0x296440544bf8dfa 0xcc6198880a8983)) (q (w 0x282a262c5f11471 0xc6440544c78be2 0x13362f88b7c8633 0x202a267c5f11711) (w 0x183c40545458a8e 0x155e57d880a8a8f 0x202a2b9cacd1015 0xa8c4054575978a))))) (q (q (q (q (w 0xc162f883048547 0x127a1a9c5f106a5 0x1c14405449f8be2 0x53e2f8814e8b17) (w 0x8720a1c1431015 0x38c405421d8be2 0xd661ac880a81c7 0x202a194c3291015)) (q (w 0x94c405435186a2 0x167e2f8861084a7 0xcaa265c5f10995 0x27c405432b8be2) (w 0x16fe2f88bcc813f 0x14ca2e1c5f11531 0x17c432d45338be2 0x17662f8865c8b97))) (q (q (w 0x202a2d2c5a51015 0x1c0c405435b86b6 0x17e64c3880a8bcf 0x202a2ffc6db1015) (w 0x1bec40546018dfe 0x13be277880a8c07 0x6c207ec5f101f9 0x8a404141b1965a)) (q (w 0x1e7c21088008107 0x1c8c44e83430fb6 0x51c12e442189fa 0x142028a1c84bb) (w 0x292c2e18968880b 0x13f601681b7000e 0x14444df84210fe1 0x62c57684a7170a)))) (q (q (q (w 0x145a3838d09fa 0x2c2c12e82130306 0x9842ce81d50b42 0x10141078007005a) (w 0x2b40a38b73036e 0x2b40a3820f07a6 0x2b40a3820f0d86 0x62e18c8b4e805b)) (q (w 0x62a0eac0010fb5 0x187a0c5c02d0796 0x24b212ecb070b96 0xc6601688e504b2) (w 0x248c26284c701f5 0x2bc4061438d8026 0x2e1412e840583aa 0x4c18c8a05071a))) (q (q (w 0x8b411782290426 0x84c202425d8316 0x8bc5028013045a 0x97424f838d170a) (w 0x13dc114818b0732 0xc34502838d170a 0x172c10e825d093e 0x8a4117818b0732)) (q (w 0x2a0c5c0130426 0xb40c586cb1626 0x97600088028317 0xb601688d50315) (w 0xd1c291817102b9 0x7ba0b8c7df0f46 0x1f7a0c5cadd038e 0x22e423941c78602)))))))) (q (q (q (q (q (q (w 0x10c218cc6270b02 0xc421c6c3e109d6 0x18f427b440581ee 0x192427b44218ab6) (w 0x12141aa44c78c8a 0x1606042845489fb 0x602248c49106a9 0xf5a2d0c881006a)) (q (w 0x2c6c58645c38a2e 0xa142cb45f1800a 0x82400546058bae 0x30a43db4227844e) (w 0x85e10b87b28c13 0x7f2302c6290c09 0x3cc2ba45df8bbe 0x476198811d0286))) (q (q (w 0xc721f7c3ef0c49 0xe440f6832f01de 0xe463a585fc81df 0x5da2fec8cb05d1) (w 0xf7400f4037806e 0x1ac022845f00f6 0xeea00fc36905b2 0x27b2022cbe30166)) (q (w 0x8b4365406b8732 0x1ee47181b31202 0xcfc0d783cb0d05 0x4c03d806b0016) (w 0x98414d406b8166 0x834107839911aa 0x84646a82108537 0xa6e03583d30535)))) (q (q (q (w 0x30c2c685190609 0xfe45c2830903aa 0x150410682130452 0x189c0a98a05035e) (w 0x1ff416c82610422 0x6be18685cb0026 0x7a182c22d1731 0x95c0d7822f136e)) (q (w 0x984108830502a6 0x1ac009807b05b2 0xe64022401f8536 0xe9c12280ad04ae) (w 0xcac1ea4045803e 0xb345ba81af8026 0x2b41cc83bb059e 0x7e035801f008a))) (q (q (w 0x1602022c5330631 0x213c23e406b85c6 0x6641e642118132 0x10e41f1429b9362) (w 0x1b8c1008399134a 0x7aa166c0230b6e 0x11e2167c05900c6 0x8c42c242d98c0e)) (q (w 0xa7c121831c860b 0xdd2121c4c51266 0x43c184c5170bfa 0x1b8c24287fd094e) (w 0x4c31580f502ae 0xcae61087c88633 0x198c12143198632 0x9c41fa80050b42))))) (q (q (q (q (w 0x2324109818106ba 0x1c5436b83750612 0x10e42e5847908c6 0x213c58384db09c2) (w 0x119c0fa862b0632 0x2ec3fe84a7021e 0x15243718485003a 0x55c011802b0906)) (q (w 0xa4166801301ea 0x4c07a81570056 0x93417183f08177 0x90e3ef878d100e) (w 0xa42166c91508f9 0x13241f080230056 0x4c07a81570176 0xa4611981ea8177))) (q (q (w 0x120c171c0f51465 0xda605d85070633 0x172c035c06b0f19 0x86c04283ea874f) (w 0xe9c3ef43cb8f16 0x2c741f787c90796 0x84456987d30e8a 0x119c0fa8369000a)) (q (w 0x12e42838013021e 0x2ec16083990b96 0xe9e29187a286d3 0x1c8c09d8acb05d2) (w 0xe6458b8b07084a 0x2c23381f50b96 0x3d41718481090a 0x2ae458b86250a0e)))) (q (q (q (w 0x4c1cc8369088e 0x12021e6c0bb0582 0x141c1e6884f05c6 0x2ec1b484470972) (w 0x9ae58e826a85c7 0x19413582f117d9 0x1dcc48a80990906 0xe640098aed0052)) (q (w 0x140c28384af07c2 0xb6a014c2e30176 0x48a135c0ab0182 0xb32091c3c1060a) (w 0x7ac18282cf00a6 0xd0c142843e859b 0xb3419a821703fe 0x7d409182130fbe))) (q (q (w 0xa143f5412388ce 0x48c0c181ff0fbe 0x2b6423c86a90e3e 0x140a6826b0fa6) (w 0x129c087846703ea 0x138407a87c91616 0x140c28384af09ba 0xa458b862505c6)) (q (w 0x48e00983990176 0x113400580230905 0x140c28384af07c2 0xb8c07a81230176) (w 0xf8422683188247 0x2ec2818507095e 0x6a416641ff85c6 0x85c0a887b684d7)))))) (q (q (q (q (q (w 0x11e438f821304d6 0x13120a8c46703ea 0x119c0fa849d0306 0xfac03e848300ca) (w 0x2b640a8846703ea 0x1412c814d0fa6 0x2c5c312812303fe 0xe6427084dd0052)) (q (w 0x3d4253810f095e 0x2c2c28385030026 0xa63e480bb05c6 0x214047834d0649) (w 0x7d412c87d3131a 0x1b5c1bd804708ce 0x21a4231849d07d6 0x342042c46703ea))) (q (q (w 0x1641f1803d046e 0x213c04c82110886 0x21658380848247 0x29c40a8c3a50729) (w 0x120c2f380650856 0x54458e41ff83be 0x7fc00280ab00ba 0x17402d898280bb)) (q (w 0x140c0878123010a 0x10b43e482e31616 0x53405d85070052 0x17607a8013000a) (w 0x2a42042c77504f1 0x8440348231025e 0xc2a091c84f0132 0x2b4a0a8c62d0596)))) (q (q (q (w 0xf041a587d3086e 0x1cbc3918853113a 0x1214427880303ee 0x2c2c253815103be) (w 0xb8c4014151885a 0xa402e81510ab6 0x140c28382e30f92 0x54608780130176)) (q (w 0x2c1c1f5807d0901 0x43c23381f501fe 0xa6c3f541df9616 0x129c56984371006) (w 0x16541e041ff9616 0x213c0ff87d30e8a 0x7d402e815103be 0x2c2c281810f08ce))) (q (q (w 0xa421687c905c6 0x19fa02ec0bb0a0e 0x3041678bed020e 0x30820a8c0ab15a6) (w 0xa421687c9109e 0xf2a0efc05d0176 0x2b9c0a887d300d6 0x119c0fa8b070426)) (q (w 0x16409783e282a3 0x4be04c82110886 0x43c0ef80ff02a2 0x1f241718b0b0a06) (w 0x2ec2838029085a 0x84c07a8005029a 0x546009805d0fbe 0x84409184430ae1))))) (q (q (q (q (w 0x77e221856e8247 0x86c3c182bb0f11 0x2b4c3a284790e3e 0x5442aa812303be) (w 0x2c2c253846703ea 0xa421687c905c6 0x140a680bb0a0e 0x48e02e80f50026)) (q (w 0x197c1ac82990109 0x1457383ab0352 0x4be427812e810b 0x4bc04286230245) (w 0x53402e82130fbe 0x141c00980f5000a 0xa605d8029085a 0x2c02ec0230b75))) (q (q (w 0x2ec01482e30a0e 0x232c1e8402981ea 0x1104264408585d2 0x17f40aa40bb87c2) (w 0x1f7c3d18a050a32 0x1524106822f0ffa 0x240405d80af089a 0x4c07a84a702a6)) (q (w 0x3d447341238052 0x28a2097c029028e 0x56a0a8c029028e 0x167417d860b127a) (w 0x10943a08473103a 0x4e41a5415b960e 0xbe41a48925049a 0x1b4c23c871f02b6)))) (q (q (q (w 0x19b209ccb0708e6 0x1e043ed87ab0aba 0x11e43e9888f0272 0x119c0fa8b0715aa) (w 0x235c3a284f68273 0x3fc24283d3170a 0x83411782290272 0x544054806300ca)) (q (w 0x129c087846703ea 0x2c2c0a384370026 0x4bc2818507095e 0x4c15680290246) (w 0x8bc48a877281ff 0x11340548063041a 0xa409780ff07c2 0xbea07fc1230a0e))) (q (w 0xf942d6836f05f2 0x2a41d74123848e 0x4dc05d844d00c6 0x239c07a802901fe) (w 0xa407a80ff0266 0x3d44468b0901ff 0x12f8052 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,745535),(1,220453289410566),(9,183),(15,69823362131477731657113715),(16,515043206896254627164032450700),(20,116012369559703),(22,118210050777247),(23,117578587760862821385158673),(24,842261101920067729),(25,120409074057373),(27,55616823422429918951276679),(31,1425471),(34,539776617804433292611333636118),(36,62871116281940435107168392),(39,1040450275608486038),(46,8043712770122015916167),(53,5313211789011430268959),(59,14832722075),(60,111611974123661),(61,7896048736745309855883),(63,4462667441651053929332178511077516),(64,4442367671264627556832459066957838),(65,96217939026059),(66,26599578134329821912891414),(68,102816485187731),(69,36876591425300724804206648),(73,23575750664013640577925126),(78,788217356233130129),(79,4685783854137226491796772124737650),(83,93696104730988572510986262),(88,127007485976711),(90,224306345467980),(92,927837191354318991),(93,7896156836882275721362),(94,12550660253),(95,4501537022176030621725),(96,981898531509198990),(97,119856968491032),(105,33249260429012892068921358),(109,102816552321087),(110,11585073225236054728730),(111,5801462419665033234209012604674067),(113,995415378846400626),(116,119),(119,544750443698991235197847158899),(125,542280003786554696733849444490),(126,237502230020158),(127,950373334452985888),(128,116008879734918),(133,542278793643015747022061043734),(136,235851418894416),(137,213311497658440),(138,55616380669045303061651592),(139,981897980947685454),(141,56825306493165181198278796),(142,8338914727845095194738),(145,332153975609827248553405373798208833511446),(147,455612715245090992391564951686),(151,8080624277615948259360),(154,114363102224523),(158,517964540588556320),(159,1035945575932190859),(161,124255217016946),(162,1035911482548092960),(164,7637789812264853913735),(165,302093036956009496051142082586),(167,981902925864427635),(170,1540278906819895321),(176,113810125013137),(184,3691774917302146099881141707390996),(188,7969808679346279465096),(190,963870386419859479),(196,914327493124898955),(197,4462669911486872350414054800588938),(198,52174673437100231914691127032965840902),(199,1558295503815794717),(205,27202970889757340920266758),(210,1458299),(215,6936818041613542752371),(216,747778049237899545557428723750),(220,13872505549961329827865),(223,120960977617035),(224,4462669911486872350414054800654482),(225,94905178363248771642662938),(227,100063276130355),(228,12550561915),(229,126457662332999),(230,534853270134576201759936684176),(231,995409330659524750),(232,27808208715940888290967569),(233,8080394567646136377478),(234,119858981756982),(235,534852967607865303783185719431),(238,842269898684211353),(248,716158662213771398),(250,639039),(251,193520221159456),(252,10551816850933027127318),(253,10551816850933027127310),(254,10551816850933027094542),(256,113813212414094),(257,986375740105891990),(258,986376289995858059),(260,968361891486376071),(264,7822351843439678726283),(266,10551947467966604615705),(270,12214788211),(274,87421711753363),(275,7932820615057198170257),(277,87421443252359),(284,1044962120431689863),(285,10588980570453130428442),(286,222104838832168),(289,569507429509225107109078884374),(292,2176963526717933445159),(296,932333094467477639),(297,69823546729544850863652978),(298,792729753027199111),(300,8486434621845811880075),(301,11585104750433446281258),(302,1785919),(303,986376289995923601),(305,9039899956512421249056),(307,1288061931101593622),(308,8486322025807343861928),(312,11437499272096421175318),(313,8080619774019407945867),(315,932333094467510411),(319,103365435662481),(322,2474738731102176432111611260616719),(323,35667112104275346289451040),(327,716152614832693382),(328,8117274542246364086412),(337,134150553231474),(338,8486475169637500330190),(341,11585361507843236659259),(342,1491063),(344,4353954069535602966560),(346,10604478497),(347,121510666289355),(348,118761685377159),(352,120410953375858),(359,8117481711128026448011),(364,302093036955986973104397598742),(368,571996609763960917596508987414),(370,14832845001),(371,102816485367922),(372,193519952724000),(374,6530917609998975705237),(379,1396146124410445865),(382,134155586912370),(383,16443408573),(388,4353823459648381124630),(390,1687663),(391,11437373169657520209951),(392,134154512908402),(393,1414162721943052317),(394,10551893420373096783894),(395,118210990121095),(398,819754100241612915),(399,193520221224992),(400,837769598262722675),(404,68312278770055771986509938),(405,10604380193),(406,292170776262137352172796592150),(408,68312389450507019835555954),(409,87421577379903),(411,12765696388745191309338),(415,932341340871843987),(416,4381461043096104420541146531512456),(423,8117553796212875042955),(424,6936818041063652671602),(425,569489294662722748475073085496),(426,193520221225040),(427,10551803340134145040398),(429,66800900017501816283611250),(432,16443408499),(435,12618104419557713690646),(437,102815948316811),(438,1540278906014588953),(440,783720353943920781),(441,968376734893449369),(442,12618104419557713788950),(447,26296202859679909463449614),(448,842271545871089778),(449,26296202859679909463449626),(450,36876480744811541320515610),(453,196819494158374),(454,8154420248466060157078),(455,203417369329714),(456,284759760121742554147827703863),(460,1859699),(466,124808731189362),(467,1245273),(468,990912328639283339),(470,26599578080272879938953242),(475,1884265),(476,1523775),(477,8523413693231168536710),(478,981901281160478835),(479,4501501000527515353150),(480,708167595791243854139286085654),(481,85772108242972),(483,932341340804620427),(484,1040455773166362759),(485,38218225847892294142580017489393213462),(491,549495785294118968),(493,487303957775044286251988678998708871331912),(499,12322920481182758551566),(500,12322920481182758518798),(505,914318695957930123),(509,1040449725315334286),(510,1040450824827379878),(512,36876591425294127734439968),(514,1098993768202395762),(515,36876517638315632128090137),(517,1360112928807968785),(518,193519952330769),(523,517974436193222712),(527,12684951709),(528,4353927047387613216800),(529,995414828620832910),(530,1860053724233056318),(534,118211795902578),(535,4243246565901516333082),(536,66800678634040638034854036),(537,3357703786014794047517),(540,120410819158130),(541,981902380672106611),(542,3099404326940615180298),(548,8043708259925788049435),(553,1751932692720738310),(554,4501469454986541129742),(557,97318457401482),(560,8117414155484147122321),(561,1945622117153095742),(568,120410684416114),(569,1891578921624649790),(570,1873564523115167806),(571,63229368434776),(572,1927607718643613758),(573,118211661160562),(579,1585317101915709472),(583,792729753027223687),(584,193520221225037),(585,213310893596689),(587,986406529451376754),(590,302093036955874355623305101334),(591,1040455773166624883),(592,14027440272),(593,842274297200484505),(596,96768768532615),(598,124259042738290),(599,8043753311868605218931),(600,36876591425291928174313504),(601,27506272503543844001349638),(602,292187098125999924993035984925),(605,8523377665534265466995),(606,118211795427475),(607,986407080079966322),(608,990912325082046578),(609,8523382168583599734931),(610,6899902032168378056819),(611,35667628712200696452595744),(613,66196584758190690435940467),(614,56826413437437135541125235),(615,79172689879056),(617,230281935322067132098109628426),(619,28110329535413350150782982),(631,986406525491798130),(632,3357703772269288071190),(633,35667370372203175762714649),(634,4353954076132740038688),(635,36876591425294127197569056),(636,549502933126545470),(637,517974436461658172),(638,193528072994904),(639,292170776262191395368325029902),(640,4178562661588183828374031405088830),(650,4501537027124974043168),(653,986401578830520467),(656,747785303826006044842182172686),(661,14564376728),(662,35667370372187780586659862),(663,193519952330781),(665,14630740083),(666,36876591425291926966108189),(668,66497856833787026402918545),(669,36876591285657796515979286),(670,4501528022125346521120),(671,12685107263),(673,284752808613717738307371589654),(674,124256894992498),(675,1099002568590942322),(683,8338874179505261527154),(687,26297162157928485549760526),(689,193524516184096),(691,10588962570899571654678),(693,66196547657538609962229900),(694,121510733349021),(697,986406527370879090),(698,986406526230118514),(700,4353954079431476101180),(701,10551947470165694996494),(702,6937391254905423866044879802122246),(703,157786093256736),(705,10551929453568162258958),(707,118208171557017),(709,8523364149785164693618),(711,8043618172539877081231),(712,4239479217460481894408915371786376),(713,4482848325663525781442146834940040),(715,302093036955842829875822116878),(716,7674638252319962153096),(719,1044962120431878259),(720,65288340659811394471993479),(722,8154429267762761384050),(724,96768768565387),(729,87421510426774),(733,981898531508961418),(734,120407194837134),(735,16443449459),(736,4422075372650132797650074509885502),(737,549495785227010104),(738,69823436013043914066174088),(740,1294399),(741,1007731),(743,8154397743114857177230),(748,8080637785666051260531),(749,1288116358537748494),(750,1035947773545898086),(751,2393542236974973458841201977507854),(752,193520221151264),(753,819750800968704143),(760,571996610391708740530277302411),(761,1819521877274943506),(762,119310837670039),(764,986407080079573106),(765,767558491911644794567489011734),(767,968391028141899890),(768,1017931727379685490),(769,124259511984242),(770,302092128379910232181995421718),(772,10470162465),(786,126456051982451),(789,126458199982199),(797,16443449524),(799,12483543103),(800,86441110967258649601458198),(805,64986551913254707258335368),(808,193520154116128),(809,65287897906425678936473735),(815,102815746990234),(817,12550791341),(820,8523382166934332252302),(821,213856219643910),(823,216055242899462),(824,193519952715808),(825,34456525915544701768908806),(826,213308745809960),(827,34456525915544702910005266),(828,222652312666118),(829,6937153591878675694053589070266447),(830,224853617901608),(831,12081045679),(832,121510397894811),(834,3547451),(836,118211594018951),(840,3318037),(842,3449113),(843,3514649),(844,3547417),(845,65289410557456870878118033),(846,1751930493697449994),(848,3383583),(851,56826413324833400894414988),(852,3514655),(853,7674638252319962136712),(854,54),(855,103366643826827),(856,213310893555784),(857,3187043),(858,2474746160557867057792241581309974),(859,14352026281799475060742),(862,36390740177784071333978485604139401238),(863,12618523270815800811542),(864,12550840443),(866,3547439),(867,193520221216800),(868,3186995),(869,788217906391629963),(870,12617969311018801094687),(871,2892087),(872,2332704912893443004169322554933270),(873,3449143),(875,3547447),(876,6899798440580788371594),(878,230281330858954635311359008774),(879,986376289995956359),(880,3416379),(881,114363102060679),(882,1540340479806595097),(883,10551929453568162258970),(884,3187015),(885,3099395317538511470598),(886,222656742391880),(887,220457719136328),(890,36876296178307006592376863),(892,828759099734991001),(896,127008761045127),(899,3514703),(900,12323352843239727611918),(901,127008760471591),(903,3383639),(904,87421711663243),(905,27808503953935104232103961),(906,3514711),(908,716158662817759366),(909,118208171581587),(911,3514715),(922,64328745680936),(930,1425519),(934,3416435),(938,121510599155912),(939,12685107368),(949,4501537029324601417790),(951,55616491349509745386070151),(970,85221950218374),(979,86871888822305),(983,927827295346475041),(997,96768768655499),(1030,12322920481182758551622),(1031,15436726383),(1032,14832836817),(1033,113813011112078),(1034,15436464239),(1038,3449209),(1041,119311441690777),(1045,206715971493976),(1061,119311240405195),(1062,977397681265098894),(1063,116562259992721),(1065,3547423),(1075,14362787959),(1076,15436529783),(1082,118211527385238),(1083,1288059732078305294),(1084,837771247731761298),(1088,12416549017),(1089,842269349062525062),(1091,968361891486441614),(1092,932341340871843994),(1095,3514721),(1097,968387729405649031),(1102,3383643),(1106,87421711769734),(1108,1040449725382910154),(1110,932332543839166598),(1112,3383607),(1116,3449175),(1120,2547999),(1121,7896026205551691227270),(1125,2892119),(1126,3416445),(1129,932347937941610635),(1130,102815008776326),(1134,842261101920067731),(1136,788217356300238987),(1141,986406526632845459),(1145,121508719665298),(1147,14631256187),(1152,963870386017198219),(1154,66196252509633430609363084),(1161,977394931881607310),(1162,14295900304),(1168,986403780940742794),(1170,8486484158686758821927),(1175,118208171532426),(1179,6383294111765882896523),(1180,1693416687716180024),(1182,206715971100697),(1191,932333094467453063),(1192,1711434936395595805),(1196,103915594293390),(1197,96218677321870),(1198,537328847096122237376208683148),(1199,96217938935951),(1201,3449191),(1202,1040449725315760270),(1203,792729752423358603),(1206,936862535503962271),(1208,968389382498336903),(1210,932356186829086879),(1225,120410617782426),(1226,10603470873),(1231,102816283861146),(1232,4353927047387747532862),(1234,127007620407462),(1237,986391685037965471),(1238,120960976576539),(1239,35666558697445686279143446),(1245,1040449725517127830),(1246,114363102093451),(1247,36875632109031702491562010),(1249,968387730009694353),(1251,100061396852759),(1257,4353927047388150087712),(1258,1040450275608510671),(1260,118761685926023),(1263,8486475169637500305608),(1272,35666706275905724545024022),(1278,986403780672577675),(1282,1179729),(1287,111610229284998),(1290,109411541598346),(1291,103915392925853),(1292,490938543704014888),(1293,118761684885527),(1294,8043712770123626700938),(1297,972895731106177177),(1300,116008611299462),(1301,12081045649),(1307,1040450275608019079),(1310,968358042658750598),(1313,202317522337869),(1323,193519885656144),(1326,127005338452137),(1328,986403230916870298),(1330,53199119357155448965939336),(1332,66800715464475091397607563),(1334,932332544577454225),(1342,208914927550524),(1346,14564376781),(1348,932353985255563403),(1349,86441553801713007995387935),(1351,851282596369686674),(1358,1040449725315375251),(1360,127008761389254),(1364,752189109372567687),(1371,91819355553930),(1375,96218408689806),(1377,1044962121573064870),(1379,59930430832692),(1380,1842004685268148230),(1381,86871620321313),(1385,932356186829086859),(1386,8486322025257252274310),(1387,8486430115490425069607),(1388,15435948079),(1390,8117414157133615882380),(1391,69822439789773195599798429),(1392,846779546095444138),(1393,101166680875153),(1395,86871888756769),(1403,98416425255046),(1404,69520097636387947350704262),(1411,1884271),(1412,986402131404865678),(1413,1785979),(1415,6826015962937036996744),(1417,968376734960574611),(1420,986376289995833483),(1428,1035947225669755014),(1430,927828394320977935),(1435,837766299459616934),(1436,62871706577752443885592712),(1440,788217906391621767),(1445,100067236380735),(1451,102262299353139),(1452,12483256435),(1454,995415378779332754),(1460,85772108693537),(1462,968361891486474387),(1463,981898531710288010),(1474,14631010397),(1485,7969898747490334834833),(1487,15638143161),(1491,15638077608),(1492,14362542169),(1494,87971601793159),(1497,1022416083205062823),(1504,65288783476248604570755208),(1508,968358042658816138),(1511,539805937133561809179447034001),(1514,13825335343),(1519,27381178440),(1522,224853953536044),(1525,788217906391629969),(1536,98531549827096999377625094),(1540,119856431865872),(1545,1785949),(1547,837755296490463263),(1551,12685107228),(1557,1523835),(1558,837748699420696607),(1559,1753177),(1560,99517682008208),(1565,981886985562972214),(1576,747781677786245809525953519654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e624180231159 0xa410380ff0905 0x4bc0da8a15025e 0xc22097c02901ea) (w 0xb643a2896d090a 0x129c087846703ea 0x1ff41f280ff0052 0x219c0978b0b0a0e)) (q (w 0x4e2097c0130a0e 0xa407f812f01ea 0x11342a4820c81ff 0x2bc01584830402) (w 0x3fc10980291452 0x24042838a88815f 0x2bc07f82130026 0x84c544412f8052))) (q (q (w 0x1d1409182da8273 0x234c03088f705b2 0x2a423381f5041a 0x4e420783e50c5e) (w 0x10ec26483df09be 0x84c07a84a7021e 0x4dc3fe80af000a 0x3fc3ef8029025e)) (q (w 0x84c58c41238026 0x48c01480a901fe 0x17ec3ef4029815e 0x1ef412686250fd6) (w 0x1ac3ef40af8f8e 0x11cc36980af0796 0x73409a406b8c4a 0x1abc1c984cd063a)))) (q (q (q (w 0x140d4814d0466 0x2dbc25240af8756 0xac01186e30402 0x2bc03540ff8016) (w 0x14cc583810f01fe 0x119c0fa802913aa 0x3fe054871080d7 0x1ae03581470016)) (q (w 0x20e0a380830015 0xae005802b00b9 0xe5c3f581c704b5 0x15c03281cf03de) (w 0x2b5457c8233051a 0x1405580af029a 0x1ac3e980830056 0x7d458384630d0a))) (q (q (w 0x2754312853308ce 0x9ec37c402b8052 0x8cc17887cb019e 0x17614b888100ae) (w 0x167402e802b0651 0x4c4ea825915aa 0xae0558029000a 0x1ae28285251099)) (q (w 0x19440982730055 0x2ac03589d515aa 0xae01480050026 0x19622381ab0aa5) (w 0x7a2041c0290a11 0xca2091c29106b6 0x4c091412f8b3a 0xc0461641238466))))) (q (q (q (q (w 0xf043ef824d0692 0x1b4c23c86a90796 0x4d6299862508e6 0x1ef43df824d0bf5) (w 0x11cc36981350f8e 0x181209ac6250a66 0x1f7440087e90332 0xe2a09cc5330f8e)) (q (w 0x258c09c87df049a 0x4c312853308e6 0xe4c176811a8273 0x9fc26683d500d2) (w 0x4e41d580af0352 0x7d43e98233021e 0xac40a83e508ce 0x534014806513aa))) (q (q (w 0x2be009800502ae 0xbf425684e903dd 0x6a41c9859d00ae 0xd0418841398756) (w 0x13ac0b181070c36 0x4ba0a3c1ef03d2 0x4c4ea82330272 0x53404180af0052)) (q (w 0x20e009800502ae 0x22a440a813506b5 0x7a414885910756 0x7d43e982330026) (w 0x1bc221806508ce 0x19402d806a80cb 0x208c29284430422 0x14140b3816d02d6)))) (q (q (q (w 0x43c014802b0106 0x4c002814d02ae 0x2a3c17f83108057 0x19600980e30382) (w 0x117417a8a170381 0x1bc57180d1019e 0x20e0d481ab00b6 0x70423283b30ba1)) (q (w 0x2bc2aa8354815f 0x21a44078479111e 0x2814250863f0026 0xe6455040af8a66) (w 0x10bc2cb87be825f 0x2ba09cc5d7165a 0x144403280af825e 0x6a40d5806300de))) (q (q (w 0x208c29282330106 0x38c28880ae80cb 0x241414885270eaa 0x1bc11981e90756) (w 0xbd435540839046 0xec41d982450106 0x1bc03281e90b22 0x59c0b6816b1046)) (q (w 0x8cc0ab85f50a06 0xac0098005029a 0x112438383e880cb 0x175c596813908f2) (w 0x1f4a041c6290c7e 0x14241f280830f96 0xa0450287df0107 0xef40c0803b04f6)))))) (q (q (q (q (q (w 0x38c47b8881048a 0xe5c1d883ab0766 0x1bc48281e90522 0x2be119801307c2) (w 0x14c09a82d10fa5 0x167c148880f00ae 0x43c009850709ba 0x20e08780830c7e)) (q (w 0x11e438383e90b81 0x2cb431188f70c7e 0x14c1f282d50fa6 0x48c284830d00ae) (w 0xf8c3ef8083085a 0xac0878157015e 0x4c002814d00ca 0x15b41d4405391ee))) (q (q (w 0xe5c50280530972 0xa041f184a307aa 0x10401d828904f6 0xac03280af0466) (w 0x5340b4810f02ae 0xcf2020c013000a 0x14e25f832106c2 0x14a041c3bd01c5)) (q (w 0x16941728013098a 0x10c1ef842700f2 0x1a411981ed03d2 0x7a40368057048a) (w 0x55c0b48041083e 0x4c002814d0466 0x2202020c0650056 0x8cc0208181126e)))) (q (q (q (w 0x1940098005029a 0x14e25d81348083 0x189429086c508c5 0x1e63e983990be2) (w 0x1e419882530b39 0x116415b865f1856 0x7bc2eb8b2d00ce 0x2b8c5a587d30172)) (q (w 0x4c175806d055e 0x2be11983d505ba 0x15cc32f8059028d 0x8cc00982c1092e) (w 0x2d2c222807880b3 0x1e62e580130466 0x19a091c1e30aa1 0x1e4091812f853a))) (q (q (w 0x42402c831d0066 0xbbc3e985d705ba 0x5941ea8107048a 0x87202cc0130466) (w 0x29a40f740798026 0x14c1f1412380de 0xb1414683930246 0x14cc03c84630d8a)) (q (w 0x14e119810f0026 0x1b141f48ad7058d 0x1e623c84630e0e 0x177408b824d01a5) (w 0xffc43480791876 0xe4c1f1843507ca 0x15c03784a1140a 0x16402980e303de))))) (q (q (q (q (w 0x1f4c05c85d7165a 0x9fc14182ef1696 0xf5416e80af048a 0x194015823302ae) (w 0x424083816302ca 0x4c002814d0082 0x1e3415f840a80a7 0x2cb40d885210f92)) (q (w 0x18fc2eb84630d8a 0xeac3e9801310d2 0x1641ff85c480b3 0x4ba02cc4a1083e) (w 0xf9c2e0406f888a 0x10dc15684790e0e 0x175c05c829d00ce 0x281431f87d3165a))) (q (q (w 0x1641f1806f0026 0xeac1d980b9034a 0x16745ab854480b3 0x91c08787df0692) (w 0x203c43484730da6 0xbbc0d287cb04ae 0x41c08481e100b2 0x55c015806502c6)) (q (w 0x104002814d083e 0xeac31f8013151e 0xdf433b405980a6 0xb1c1af80e5054e) (w 0x19e1a383490592 0xafc16f818d0fd5 0x92c14585b90bde 0x1f242cb8067048e)))) (q (q (q (w 0x1b4c3a086c50d0a 0x18fc239842508c6 0xe5c15685d704da 0x19e00983ab0fbe) (w 0x11e41f287070e11 0x4c033821d095e 0x33c03e83ab0c7e 0xbd435584850466)) (q (w 0x25c2a887d30bae 0xbd406781a500be 0x107c0f281e100b2 0x42402983ab151e) (w 0x43c020816502c6 0x5341198157008e 0x1940158013000a 0x2cb42cb87c88083))) (q (q (w 0x23dc156830d0fa6 0xa0416880538fbe 0x22040c0803b04f6 0x4c1d9841f03b2) (w 0x6ac02d81830466 0x14a02cc1a900c2 0x9fc1ea82ef0026 0x19e0c1823306f2)) (q (w 0x41c02182e50381 0xbac44082451782 0x1be119800505ae 0xc8419e84e906c1) (w 0x58c12281c101c6 0x35406882f3079e 0x19c02a805b0466 0x1040d581a900b2))))))) (q (q (q (q (q (q (w 0x55c0a6802b00ca 0x1e60878013000a 0x2b8c0668bc10489 0x2c3a04bc23307aa) (w 0x8cc03c809702d2 0x164033805500b6 0x19402081ab0352 0x4c002814d0056)) (q (w 0x1bc0294055821e 0x18402c806700aa 0x60c02d81ab0352 0x53408780650082) (w 0xae0158013000a 0x1b0461540419792 0x15608f80a680a7 0x113c0ae86dd02bd))) (q (q (w 0x11a4095836680b3 0x12240a583370966 0x11e438f87150b12 0xa402740658c5e) (w 0x69c0f6404f93aa 0x204445440678ada 0x65c0fd406f809e 0x8a41134079811a)) (q (w 0x8ec0fc408d8e36 0x11dc24f8c2e812f 0x29e1cc8b07061a 0xf9420186f50ff9) (w 0x2e60e48c2a815f 0x102400581bb1855 0xb042ba850f01ee 0x143a069cb0b034a)))) (q (q (q (w 0x28dc2048aa1074a 0xfc01685c881cb 0xa1c40341178772 0x7c0fa86611752) (w 0x132c25380fb052a 0x1ff40fa84671242 0x6dc06d822d0426 0x172400983b900f6)) (q (w 0x7e12e803f022e 0x9843ab833306a1 0x16bc2db827d01f7 0x95c07d4117803e) (w 0x14644f840fb803e 0x7540618b85023e 0xe944d540c38cc2 0x6dc03d89210a7e))) (q (q (w 0x16d41f280c30247 0x2814114822d0b62 0x1ff411781f508ce 0x4c06d801f005a) (w 0x1c041dd412b81f6 0x4be0fa84670b56 0x4ac0978123022d 0xb40fa846701f6)) (q (w 0x7e12e801f0026 0x129c0db807b1241 0x42b487131002 0xfb43ee87b50f42) (w 0x8a411681f508ce 0x4c01687fd01b6 0x232c33d4001803e 0x2ea40fa866105d2))))) (q (q (q (q (w 0x6dc03d8921094e 0x8b410980010186 0x7d42338a050452 0xb43fe80db045e) (w 0xfc2e4801f0026 0xe8409e40018772 0x1a74089401f8ad2 0x1004354848900f2)) (q (w 0xfe00084790962 0x41a288c103f1 0x36e2aa86c68187 0x93a017c02f0925) (w 0x1c8c32840fb8ba6 0x13a430d41178d42 0x4ae00081f88247 0xd12097c00103f9))) (q (q (w 0x41a341358002 0x4f600083488273 0x26820a3c0010801 0x420b414d8002) (w 0x56e00089d282a3 0x1daa0b1c0010849 0x423141678002 0x5ae000847282d3)) (q (w 0x11e20b6c00108e9 0x424e418d8002 0x6c600084b08333 0x13e20e3c00109ed) (w 0x427d41cd8002 0x7560008578839f 0x31420efc00109e1 0x427941e58002)))) (q (q (q (w 0x7e6000835283eb 0x22a0fdc00107ad 0x429a408b8002 0x7fe000850083fb) (w 0xb82100c0010a29 0x40a542078002 0x84600083be8297 0x1af206fc00101bd)) (q (w 0x420342178002 0x2060008080843b 0x74205fc001017d 0x407e41d18002) (w 0x8be00085c281fb 0x1902118c0010841 0x40b842378002 0x8ee00084c682e3))) (q (q (w 0x152125c0010bbd 0x403240558002 0x1e6000807880cb 0x11204bc001012d) (w 0xbe409a40018002 0xae004802a808b 0x2d720e8c21b03a1 0x188402a40838106)) (q (w 0x6298800080ab 0x1ea127c6210561 0x18740fc407b8026 0x4c0308ad483f3) (w 0x2ac002844712ca 0x94e05584471612 0x5e40be85170109 0x1ff41e9867f0a52)))))) (q (q (q (q (q (w 0x2b9c021854b094e 0x204c1f1884f08ba 0x6ac23f848507ca 0x4c00481b502ae) (w 0x2b4c03085a912b6 0x111c00280ab04a6 0x10c17889148087 0x111c05585a908fe)) (q (w 0x4a42b386e68087 0x111c0218b0880c3 0x204423e40438156 0x111c58440859652) (w 0x2a404c832a8157 0x28140e341798156 0x172c0bc80ab0132 0x189402187d315b2))) (q (q (w 0x1bc0098447092e 0x1be22385510aaa 0x90a0bec55f0fbd 0x5f2121cad9138e) (w 0x264121417d87ca 0x1bc3fe81790156 0x26602187d30026 0x10c04c817d013d)) (q (w 0x1ff40bc80ab00fa 0x1bc00485d90026 0x111c2a98551094e 0x1be05580a90f92) (w 0x18aa04cc11d027d 0x26204fc625023a 0x4c03781bb0b3a 0x1edc18083128133)))) (q (q (q (w 0x5a434286ad0fd6 0x2b640d5809916b2 0x167404f80430fa6 0x1f24009806f0376) (w 0x305a04cc06f036a 0x60c5ac8597050a 0x6ac2eb862f0376 0x1f7c09480430fa6)) (q (w 0x111c04c89650ffa 0x27e009806f00b6 0x13a41c688790621 0x1e9c3348439037e) (w 0x6ec0d5800915ce 0x4c02d89651186 0x111c1098005036a 0x1f22002c09900de))) (q (q (w 0x1bc0da8005013e 0x1bc0da87c8800b 0x1f7c28b83ac813f 0x4c4b287fd0306) (w 0x111c04c848307ca 0x27c002806f00b6 0x1be087812e800b 0x1baa04cc2c10a9d)) (q (w 0x27e09a89390606 0x106c007855909ad 0x57c0ae831f05d2 0x12c36a8697111e) (w 0x86427f81350186 0x65c02c40a98232 0x21dc18f82e9001e 0x1aa4447815f0256))))) (q (q (q (q (w 0x3e08c82190d2e 0x65c2ac85f7137d 0x19ac37785f3060e 0x1a3434786910d92) (w 0x4407084d90206 0x8640af815d083a 0x27c33940ab864e 0x65c00a85590832)) (q (w 0x4ac43b831f05d2 0x1a4c34c86a10e5e 0x18e409c83270156 0x3c3ad86d5127a) (w 0x148c10c81190152 0x123c0568aca801f 0x2840598784813f 0x9dc554800a8153))) (q (q (w 0x17540548785067e 0x88c0ac821316d2 0x38655b81608157 0x84c3d7833f078e) (w 0x9dc070413f82b2 0x98440740e1867e 0x229410640e181c2 0x175409f80a101c2)) (q (w 0x2afa055c2130156 0x88c055878d0142 0x2863a282190f92 0x2843d182250015) (w 0x1e8a055c21304ee 0x28410980ab04a2 0x2ae304832b061a 0x9dc128833f0015)))) (q (q (q (w 0x244245808081c3 0x156c2bf857a8123 0x1543858638827f 0x1c5c38786d70ea6) (w 0xe6410383e506ce 0x5661b28629023e 0x16c42dc830d0115 0xe643148139048e)) (q (w 0x1d4c306863682f3 0x81c20181791162 0x1ff42e583650c52 0x2a0bcc39902b2) (w 0x54418680430986 0xe641e48179021e 0x10e0ac87fd06ca 0x1f4a0bcc1190185))) (q (q (w 0xd940bc417d97aa 0x1054335811282f3 0x14dc40683e7002e 0x1ac20c9c0790326) (w 0x1e434e803f0a3a 0x7fa01fc18d0d52 0x281203cc3c3170a 0x65e5b68355044e)) (q (w 0x6d65b682271811 0x1e40da8523032d 0x265410f82230426 0x188c05081630e46) (w 0x154a03cc0130fbe 0x68c2de86df141e 0x74a0cbc8eb0582 0x23ac0cb8b690412)))))))) (q (q (q (q (q (q (q (w 0x2f43d941978426 0x65c03c88f70c7a 0x74a03cc995043e 0x8720cbc20911d6) (w 0x172c04684cf0a46 0x88c05080130fbe 0x542046c079132a 0x1e404683c306ca)) (q (w 0x4c3ef821f0142 0x1b5c126813880f3 0x1f4c4b281690f6a 0x1eb41e383f30c86) (w 0x5043d988d50016 0x65c1b2820d021e 0x2da4051820902c2 0x87c05082130f4e))) (q (q (w 0x1e400987df0c46 0x2c497894e811b 0x26541098b6d01fe 0x1e63d18079011a) (w 0x1a40f4832f0d5d 0xac005408d8762 0x1c8c609835481ff 0x23dc186862302c6)) (q (w 0x121424d845714c2 0x1fc28885271046 0x7640bf88f303c2 0x774325804102ee) (w 0xbd413f803b06f2 0x84c00987df00f2 0x1cc43a83e280ff 0x5bc0b280cf01ae)))) (q (q (q (w 0x35e1ea81c10212 0x2c0f981730571 0x1fc20f414180e2 0xddc03f824482a3) (w 0x1e4109815107aa 0x29942b6814082cb 0x65e0058035062e 0x15b40b7887501b1)) (q (w 0xac0d581ef03d2 0x1e40b28071032e 0x596109815107aa 0x41403385271735) (w 0x1e40a881650262 0x5d428541518426 0x62c08d859301f2 0x4c4082824500e2))) (q (q (w 0x163c01040098012 0xf8c4278073179e 0x143434d84dd0106 0x2ce2010c1c10a16) (w 0x8441181751022 0x213c06c40218382 0x912041c1e30106 0x20c06b858f0a72)) (q (w 0x4240b9816f0a16 0xf541bb80090042 0xf541bb80090082 0x54403f821300f2) (w 0x2992004c07f083e 0xa640058035029e 0x502010c3ab035e 0xd44498a6501c6))))) (q (q (q (q (w 0x128c010800b0276 0x1a9c0cb83ab06d6 0xddc122807106d6 0x1e400484a30756) (w 0x1dba004c07f0426 0x6a404640218276 0xddc08380210016 0x1e400482131456)) (q (w 0x10404482448083 0x10600482f300fe 0xcf42df842301c5 0x19c56e81e901ee) (w 0xf406380c9019a 0x41c098864b02f6 0x20444de80e280cf 0xc842df833c8107))) (q (q (w 0x7a40f981ab0106 0x2c015806902f6 0xddc083802100ce 0x1e402082450026) (w 0x24179807f0426 0x73a004c07f083e 0x2415a40218746 0xfec035804e8013)) (q (w 0x19e09880fe8083 0x1ae1208a3d024d 0x912004c0090655 0xde09d8881006e) (w 0xde40bb828107a9 0x20e23d840480ff 0x16c104861b0016 0x4dc2ff8587110e)))) (q (q (q (w 0x20042ad83548113 0x58c22a85b50e46 0xf5447b82dd0506 0x91408681d906e6) (w 0x188c03e80371102 0x175c2778027004a 0x22450280ad0fa6 0x20c00582b90a22)) (q (w 0x16c09b85ff0c36 0x151201bc8870b0e 0x24940f2408d8b3a 0x2c2c0b4814b0d8a) (w 0x23418d8373170a 0xdc11f85c70b6a 0x1a243e985d7094e 0x9401384ef062e))) (q (q (w 0x20c00580ad129e 0x16c00986230c36 0x17fc2c38183110e 0x4c3ef81370112) (w 0xde03c80090426 0x1ac19d80c707a9 0x2c076808302ee 0xf52041c37700b6)) (q (w 0x22661881770672 0x20c10480ad0036 0x84c443803706ee 0x1e400481370b0e) (w 0x20e1bb8088806f 0xd745cf85b503f1 0x175c041810d02ee 0x1f4c28885250346)))))) (q (q (q (q (q (w 0x9401382b9029e 0x1c10480ad0036 0x172c2c38887026e 0x2ac56181f88037) (w 0x221c02d80b70bc6 0x4c00d85cb0b0e 0xd741098009006e 0x2e7c288807906f2)) (q (w 0x59c11080a8804f 0x23ac1128b850f6e 0x16c28880270016 0x6c2e58587110e) (w 0xdc00987df0c52 0x9e03c82130012 0x1d45c284fd01b1 0x91439188eb044a))) (q (q (w 0x1f4c2eb81630016 0x208c0ba8027013a 0xf3c080850b0a22 0x161c443805b06f2) (w 0x18a400d81370b96 0x2401b80130fbe 0x1f8a013c21300f2 0xe5c2eb8167085e)) (q (w 0x28c1ea80758fa6 0x2e1409382f3013a 0x23ac11280ed048a 0x161c0c18137110e) (w 0x2c4c314801b0b96 0x161c443805b0016 0xed403f40838036 0x2c589822501da)))) (q (q (q (w 0x221c02d8137047e 0x404511407f8b0e 0x9c03f80830a22 0x6c2c3888700b6) (w 0x2401b80130fbe 0xcf2013c21300f2 0x144404e80a300ea 0x2e140bd806b06c2)) (q (w 0x89407680f7097a 0xddc0058b1311d6 0x16c09b801b004e 0x161c0c18213110e) (w 0x1f7c31480790012 0x2601b85cb0026 0x8f42c482a90ca9 0x1cd437685e90bd6))) (q (q (w 0x17a200dc6151486 0x6c24a82110c92 0x1d4c1b1835f0c66 0x58c04588cd0e82) (w 0xad200dc51702da 0x91415083b1078e 0xf5412b89590eae 0x29417882d7157e)) (q (w 0x84c0558b07061a 0x257c03d86d8804f 0x7741ea82b50712 0x69433182450cfe) (w 0x84c05c8c2b0d82 0x179432a40378012 0x146c005406b8422 0x1edc2de86df0166))))) (q (q (q (q (w 0xe5c0358c130ad2 0x1ff410983d512ce 0xab40b688cd0012 0x17b2035c0270026) (w 0x12641918a57158e 0xbac177878d048a 0x2b7a03ac2dd05e2 0x1ac15a83b10756)) (q (w 0x223c3a0807507aa 0x4c156818d02c6 0x9c00487fd0426 0xe1c1ea406b876e) (w 0x198c122867f14ba 0x1ac61586c1034a 0x307a035c213076e 0x19fc3d183d5043e))) (q (q (w 0x6c61586c1006e 0xab43ef802700d6 0x243fe82130026 0xde404f82548037) (w 0x198c57082451106 0x30ac02983c5079e 0x182200dc01b0172 0x9e10980bd040a)) (q (w 0xdac3c6827f0489 0x1f2415a821b0756 0x26940e54027804e 0x15542b6802513e2) (w 0x7bc0678485109e 0xd422d856b0d56 0x6b43c6839306e2 0xad4094821b0756)))) (q (q (q (w 0x6c32b82130f92 0x1ff428b80130fbe 0x14c013800b0012 0x6e05c8c2b1616) (w 0x2c00d81b71759 0x30ac05c8213004e 0x1eda00dc0531616 0x86410f87c9017a)) (q (w 0x6e615801b0f46 0x1642012c6df03a5 0x9e082811501e2 0x8e011828f02ad) (w 0x1fd42a88c1302cd 0x4240ec884f1096 0x5fc0bb85111022 0x33c06c80270046))) (q (q (w 0x2400988670036 0x9141bc82f50076 0x9e10983b30762 0x200c60983910001) (w 0x136c000c54f0622 0x8c024842907c6 0x1f7c00487fd151e 0xeac3f583970026)) (q (w 0xecc1d8824505ea 0x201bc10f0a22 0x18ec01b80f301ea 0x6040bb8511021e) (w 0x79c0f081db00e6 0x9141bc803b004e 0xeac1d883b30fd6 0x243fe8213072e))))))) (q (q (q (q (q (q (w 0x1fd2000c0130fbe 0xf8c0b3880707fa 0x182c2728555039a 0x3c4132833d08c2) (w 0x219c00d800701e6 0x5dc17880090026 0x3245e08511020e 0x914109837707aa)) (q (w 0x1cc000827f00e2 0x59c42687f4800f 0x219c00d855509c6 0x9e28880090026) (w 0x8dc01bc4810fe9 0x1f2401381ed0306 0xf94003800b0266 0x43c354871506ce))) (q (q (w 0x2f040bb818d0a22 0x31406487d30e8a 0x41c1ea82f10196 0x1a4038824506ee) (w 0x219c00d87fd0426 0x413f80090026 0x8e011895c800f 0x1f2404280af0b9d)) (q (w 0x5dc0b08035018e 0x1d1400987df0046 0x55a011c07705e2 0x4c2d0817b0e32) (w 0x59c3fa402795c6 0x9c28888110046 0x41c08d81f30aaa 0x84c57183d5048a)))) (q (q (q (w 0x2400988670036 0x8e003800104fe 0x9e40881750d55 0xee06a81d70f29) (w 0x21e409482710621 0x67c0d487c90fd6 0x2992024c35d0fbe 0x12400580350ca6)) (q (w 0x1b5c40e86370c16 0x12141aa872f0e4e 0x155434080270076 0x219c109811b03e6) (w 0x145c1ae80070026 0x91417980090ffa 0x413f802306ee 0xf9411c800a804f))) (q (q (w 0x1c1c0f783e900b6 0x59c0c688070aaa 0x1fd45d3830d045e 0x36403e8485109e) (w 0x9c084816f14ca 0xddc122851705e6 0x1ff4109802306ba 0x2400988670036)) (q (w 0x8e003800104fe 0xddc36881230621 0x155400987df06ba 0x9e08d81830d02) (w 0x9c2188a8502f5 0x3c43e488030252 0x1fac0ce81a701ee 0x4143538add0236))))) (q (q (q (q (w 0x84c00080070046 0x4c3ef80090ffa 0x7ac075820a8003 0x6c10981670aaa) (w 0x245d4801310ce 0x1f240ce8a6d0fea 0x1e00087a30432 0x584068801d02a5)) (q (w 0x59c24287f50146 0x1c0128c1306aa 0x8643e48ba90426 0x1e8c050818d111e) (w 0x4c433801b0002 0x11f43fa40078012 0x304c1aa8167090a 0xdb41f2888f1752))) (q (q (w 0x6c050818d0e2a 0x1ff400987df10ce 0x84c012844d0012 0x1a4005809b00e6) (w 0x1e8c10c87c9000e 0x1534609401d8002 0x1fd422581670aaa 0x1cc00e819d14da)) (q (w 0x554253800700d2 0x2843e4818d0e2a 0x43d18ba90432 0x219c3ef801b0ffa) (w 0xd3a000c0090026 0x2c087805f0d7e 0x304c2de86df0406 0x1ff424c83550aaa)))) (q (q (q (w 0x2ac0c6888f0e2a 0x2400988670036 0x1f2411187a3044a 0x43c682130436) (w 0x600487fd0a2e 0xd5424884950879 0x12d40ea888f09aa 0x1f4c3a2818d0296)) (q (w 0x6c0b387f5078e 0x1574004801310ce 0xe84023825f1006 0x8843c6821f0f46) (w 0x43db8213056a 0x8340c181b30fd6 0x1e3415a8213012a 0x1e00087b70442))) (q (q (w 0x2f540c680650221 0x2743fa81830fa6 0x2c09681610416 0x6c3fe822b000e) (w 0x2400988670fbe 0x1e8c12f88030aba 0xad4110878d043e 0x145c00087b70426)) (q (w 0x71a000c0090ffa 0x200c2ae80011616 0x8ac11281f0800f 0x1ff44e187f48013) (w 0x2c2c0008517017e 0x8b400487b704be 0x71200dc013055a 0xc345f5833f078e)))))) (q (q (q (q (q (w 0x6c15681470e8a 0xc400487b70aba 0x412f88031616 0xc42004c22d0026) (w 0xc3430588890556 0x15a41d081fd0a7a 0xdec1168c2b003e 0x4206872f0d0a)) (q (w 0xc3200dc0090f1a 0x30ac3db81b101c2 0xdec11680010036 0x6e004878d0932) (w 0x1e3400084990361 0x6c3a2401d8012 0x6e1bd8c2b003a 0xc340598029041d))) (q (q (w 0x6e116801b0e8a 0x94444480b315f1 0x7e56c880f0fa6 0x28dc011c05b0201) (w 0x221c09b8a230b0e 0x7c2888c2f045a 0xdec11680130036 0x161c15c80228037)) (q (w 0x145c3fe88871446 0x18d200fc511045a 0x8ec5ef85cd17ca 0x41db851f0bd2) (w 0x6c00f801c8047 0x5f200dc37b1856 0x1eda00ec2511682 0x82c0d081b7000e)))) (q (q (q (w 0x4cc00d87eb003a 0x8b412887f5091a 0x2c2a003c0090f1a 0x2f5439181630216) (w 0x17c3e987fd05d2 0x1b2c2c3848d021e 0x6cc3fa85b3041a 0x1c46e800b11a6)) (q (w 0x400d87eb003e 0xab4004878d045a 0x286c0a540078026 0x276403340098332) (w 0x129c1c7401b8a16 0x172c0b6874d0036 0x4c3ef87eb0602 0x1aec17b8292803b))) (q (q (w 0xe7434e86790cea 0xe1421781c3009a 0xd5c0c281250242 0x1eda00fc30104ce) (w 0x43f5801f003a 0x1c3e480130fbe 0x3f434286d710a6 0xe3a00ec5cb01d2)) (q (w 0x129c2e5816d0e9a 0x1442f0843c803f 0x2428f851d08a2 0x56c118864f029a) (w 0xcc4018c130c1a 0x6c253801f05f2 0x1c8c00387c90002 0x172c07481630ec2))))) (q (q (q (q (w 0xd8c31a4009803a 0x147c28e8a19158e 0x430681fd12a2 0x172c0b187610ea6) (w 0x243db85690042 0x2607480130fbe 0x13c186401d960e 0x1fd2004c009003a)) (q (w 0x424f801d8402 0x144407483990b96 0x18340e6401f8012 0x14442e5801f100e) (w 0x6b404c40098012 0x155460987b7023a 0x7e000814703fa 0x141c0813b12e1))) (q (q (w 0x2443fa40218582 0x69458582c10042 0x147437640258002 0x1ccc00f8a430a3e) (w 0x1d044b185a70b36 0x934012816302d6 0x1c3e480130fbe 0x174c2ce800901d2)) (q (w 0x1782013c3b7100e 0x166c1ed848b0046 0x147c28e86b10d66 0x1f7c000801f1486) (w 0x1c8c1db859d09da 0x258c0b187530e82 0x7e40385d302d6 0xf42cc40238026)))) (q (q (q (w 0x21c4ef82a50f1a 0x13d4040851100fa 0x8430587f50916 0x1b0433f82c10a8e) (w 0x1f4c01181a51616 0x1c3e48001004e 0x174c2ce800901d2 0x7a010c3b7100e)) (q (w 0x1674010811d1616 0x7e00480e90026 0x1c8c2968487007d 0x4c40de402182c6) (w 0x17e404c81bf0036 0x155401088030582 0x147c02787f50bc2 0x4c3ef80010a22))) (q (q (w 0x7c00480070f92 0x3a40b187230fd6 0x11042bd88028037 0x104454882300fa) (w 0x80424287f5009e 0x1f24000801b0362 0x1aa43f5801f000e 0x28f200dc0e9031a)) (q (w 0xc3405889bb000a 0x4fa010c2c10e8a 0x10403e80a5140a 0x1f240008745061a) (w 0x84401801f000e 0x1fac00f80090036 0x19fc0c4401b9856 0x2bdc3e9888313fa))))))))) (q (q (q (q (q (q (q (w 0x1b0401281c90276 0x1f2432c81a501a6 0xb0400f801b000e 0x2fc3fa40218012) (w 0x2c01580050f6e 0x1c000813b0262 0x72011c02101d2 0x8c2fc89bb0a22)) (q (w 0x3a400082c10042 0x66200ec01f0012 0x1c1c2ac8193007e 0x63428f81c70d52) (w 0x1fd418682010916 0x267c3db40218002 0x129c4df8183030e 0x144400089bb0b16))) (q (q (w 0x1cbc429806f009e 0x144403e8c13063e 0x2c2c010804f0082 0x7c00d801d1006) (w 0x4c3ef80010012 0x2607480070f92 0x60c1f280c10725 0x160c373836700fa)) (q (w 0x1cbc39188530e1e 0x3a400083ab0ca2 0x4a440181df0f6e 0x4c3ef80090ffa) (w 0x2a2a00dc0070f92 0x6c3f5801d822e 0x1f7c00487fd0002 0x200c00387c90026)))) (q (q (q (w 0x6e00487fd0a2e 0x304c186848b038d 0x3a4000801b0fea 0x1c8c363401b9616) (w 0x86373801f8d42 0x12ac30985130d69 0x11b401780928047 0x4f40fb82c3002a)) (q (w 0x1d9c36b8163111e 0x19e2012c7690ec2 0x1b5c11e813d002a 0xd7c53e872f073e) (w 0x160c01286c706c6 0x840c88195003e 0x172c3f583010046 0x3a400487fd0252))) (q (q (w 0x4c3ef80070f92 0x223c363401f8002 0x400f830f0daa 0x4c3ef87eb0602) (w 0x243fe80070f92 0xba420984d2803f 0x4a42a186cd0043 0x1c541c1837f0096)) (q (w 0xc0418786d5111e 0x1f7c3f580010a2e 0x1ff400387c90026 0x8e00f85650012) (w 0xda012c009185d 0xba41f2846b090a 0x1a8445c872306ce 0x9e03e80010d4a))))) (q (q (q (q (w 0x5433786b901f5 0x63409e826f0586 0x841b340158daa 0x5438a888f0d9a) (w 0x9c3738191032a 0x4a40748001004a 0x1f242e580090ffa 0x1f7c3f58301000e)) (q (w 0x8c00f85650026 0xd9c20982e8802b 0x862b28bdf016a 0x3a400c851706cd) (w 0x1f7c00487fd0252 0x6600387c90026 0x3741cf839b0cf9 0x9bc01080191592))) (q (q (w 0x1b4c45c8723027a 0x1a8c35286a10dc2 0x7c01180150b06 0x3a400087eb0602) (w 0x1f7c00487fd0252 0x5600387c90026 0xeac0d680db01dd 0x1ff400980010466)) (q (w 0x158c00d80150012 0x437386a10e46 0x1f2400987df0ffa 0x51a00cc009000e) (w 0x3a40008517014e 0x7e00485cb0ffa 0x1edc11983ab01dd 0x60c00f85550ad2)))) (q (q (q (w 0x5600980150032 0x91414f82ef03b9 0xe4c0f782b300ae 0xcc1d581ad05ce) (w 0xbbc1ea40198466 0x984169401f86f2 0x1b4159800b04d2 0x4c00f824505d6)) (q (w 0x3004030401f8466 0x1ac456486e90332 0xf8c006841117be 0x129c22380bb0016) (w 0x14ec2a785510fea 0x424082801f0fa6 0x40f681ef020e 0x243fe812901d2))) (q (q (w 0x1c3e480130fbe 0x1fac11985610aca 0x15a43db80191856 0x7e00d80150aaa) (w 0x2b2412580270dcd 0x10440bf8bdf0a22 0x2c1f1800d0072 0x10e401484470176)) (q (w 0x153c2a887f5094e 0x43e9853b0982 0x1edc2aa87fd0252 0x2a3c2a2400d8ad2) (w 0xbbc59b84c11766 0xec41228379001a 0x4c3ef801f0766 0x2407480070f92)))))) (q (q (q (q (q (w 0x6461587eb0466 0x542aa85690f6e 0x9840a4400d8036 0x2c3a2830d160e) (w 0x60c0d581a70332 0x1edc00c8c2b001a 0x4a407480010ad2 0x4c3ef80090ffa)) (q (w 0x5400d80070f92 0x26b41ba400d8aaa 0x1c8c429870f0dce 0x4012831f0e5e) (w 0x243fe812901d2 0x1c3e480130fbe 0x197a00cc00d0036 0x1e3410b8c2b00ba))) (q (q (w 0x74423785771242 0x264c41583f708ce 0x1f4393881d0032 0x19bc37b84a70306) (w 0x12dc26a83d909a2 0x5c02580030e1a 0x39c00a83670b06 0x14c439788530dce)) (q (w 0x1c8c38783750036 0x4a40068001063e 0x1c3e480130fbe 0x6600487fd01d2) (w 0x9340d282f90279 0xc542be83f7042e 0x12dc1ec80190fa6 0x19bc00186f70e1a)))) (q (q (q (w 0x12c00b818301ce 0x160c373837506ce 0x1c8c42986d70e1e 0x3a4000831f0e5e) (w 0x1f7c00487fd0252 0x14c400387c90026 0x145c006801b002a 0xe9c001c0090ffa)) (q (w 0x4d43678670800f 0xab400081a505f2 0x1f7c00187a306ca 0x47c10080098026) (w 0x1e8c3ef80010ffa 0x143fa80070006 0x17e2006c013055a 0x8042e58009021e))) (q (q (w 0x143fa80070002 0x360068013055a 0x172c004810f01a5 0xd942458201028a) (w 0x1f7c00082ad0a56 0x1c00187a30026 0x1600680050fea 0x130c04c82630545)) (q (w 0x2c4021800b153a 0x8040fd87f5100e 0xab400280070002 0x1f7c00187a306ca) (w 0x11418840098026 0x93c397860b0dae 0x13043db400d863e 0x11c400685550ad2))))) (q (q (q (q (w 0x8043fa80b10016 0x14003800102b2 0x1ff408f8365055a 0x1f7c00187a30012) (w 0x8bc403400d8026 0xd9400487fd001a 0x4c3ef80030f46 0x1b1c32381b88013)) (q (w 0x1b54458888f0ea6 0x43fe811f026a 0x1f7c00187a306ca 0x360d282f90026) (w 0x2c00682c10c01 0x14003859d0c06 0x242e58013055a 0x3425480e4802b))) (q (q (w 0x14c05c867f0016 0x240d285cb002a 0x4c0038005055a 0x2c2c0008200800b) (w 0x18c4704007800a 0x2650e89751202 0x9d408985a30d6d 0x1b1c31c841b0022)) (q (w 0x1c8c3a9815f00aa 0x1c5c38786990dae 0xd9408f836d135e 0x10cc00e800e8017) (w 0x2c1f280090f92 0x200c15e800106ca 0xc3d187fd000a 0x1c3fa80130fbe)))) (q (q (q (w 0x1c5437280088017 0x2c0fa818d0f92 0x1f7c3fe80070fea 0x200c00187a30026) (w 0x56a003c0051616 0x2600288030002 0x176a005c0051825 0x4c3ef807d0166)) (q (w 0x2c1a006c0030f46 0x214c00684810806 0x1214005831f0e5e 0x1fd400480070002) (w 0x16ec11a82ce8017 0x213448984e309ce 0x2c1c027840312ca 0xba43978853001a))) (q (q (w 0x1c00280010016 0x2c1a005c7f50012 0x1fac0c7843712ca 0x85400687c9005a) (w 0x1cbc3918853113a 0x2c3db855d063e 0x1f7c00087f50012 0x200c00187a30026)) (q (w 0x41008007000a 0x1e8c29180051616 0x1600982ad0006 0x14000874502b5) (w 0x1e8c2918013055a 0x193418f40078006 0x25c40e8723127a 0x92435286a1034a))))))) (q (q (q (q (w 0x30c196812b05f2 0x2608c852306ca 0x148c00287450439 0xc3d180130fbe) (w 0x1a4c16181628017 0x1a34081815d02e2 0x1f4c000808f08a6 0x148c1b282ad000a)) (q (w 0x1e8c00987df0232 0x162006c1910006 0x4e4174831f0022 0x1a54369872302be) (w 0x148c1b286a50d42 0x185c30a800c801f 0x4bc1bd8c2b0016 0x1f4c0048195001e))) (q (q (w 0x1f2408c82ad000a 0xc3d180130fbe 0x37c0cd40098002 0x12c04786970d52) (w 0x5e409a84ff0daa 0x243f5803305f2 0x1f4c00087c90232 0x1f7c1b282ad000a)) (q (w 0xc3d185230026 0x2600388030f6e 0x54a005c74502c5 0x155430680990982) (w 0x1c8c3a9831f127a 0x82c05e8c2b0016 0x2411481a30dbe 0x1400080071006)))) (q (q (q (w 0x148c00987df055a 0x1e3db80030f46 0x14000874503f9 0x4c0038523055a) (w 0x155a004c0030f46 0xb042ce8143036e 0x172c58580d30aea 0x4643fe87c90012)) (q (w 0x4c3ef810f023e 0x14ba004c0030f46 0xbe409a86d5111e 0x2e2918365034a) (w 0x1ff2006c569000d 0x16e456185b50dca 0x207409c8639048e 0x1c8c39386d70e1e))) (q (w 0xc7c56c8bd50e5e 0x143e9800d028e 0x24005852306ca 0xc3d182ad000e) (w 0x80130fbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h53 h95 h96 h112 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u56 := (R (R (R Z4158 u53 53) u117 117) u120 120)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have u62 := (R (R (R Z4161 u53 53) u117 117) u126 126)
  have good : Claims4 f s2014635 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4127,(R u1 Z8 1),(R u1 Z8 1)⟩,Z751,Z1781,(R (R Z2959 u123 123) u125 125)⟩,⟨Z305,(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z3335⟩,⟨Z472,Z1248,Z2198,Z3680⟩,⟨Z617,Z1470,(R u63 Z2394 63),Z3901⟩⟩,⟨⟨(R u65 Z118 65),(R u48 Z792 48),(R u98 Z1826 98),(R u63 (R u60 Z3024 60) 63)⟩,⟨Z334,(R (R Z1074 u81 81) u117 117),(R (R Z2061 u112 112) u120 120),Z3460⟩,⟨Z524,(R Z1287 u81 81),(R u48 Z2241 48),Z3756⟩,⟨Z647,(R u62 Z1510 62),Z2594,Z3934⟩⟩,⟨⟨Z187,(R u82 Z907 82),Z1880,(R u63 Z3137 63)⟩,⟨Z365,Z1141,Z2102,Z3540⟩,⟨Z551,Z1342,Z2300,Z3826⟩,⟨Z667,(R u63 Z1573 63),(R u60 (R u56 Z2665 56) 60),Z3969⟩⟩,⟨⟨(R u65 Z237 65),Z962,(R u98 Z1948 98),(R u63 Z3243 63)⟩,⟨(R u1 Z414 1),(R u56 Z1189 56),(R u98 Z2152 98),Z3591⟩,⟨Z591,Z1402,(R u62 (R u48 Z2341 48) 62),Z3873⟩,⟨Z714,(R u98 Z1739 98),(R u56 Z2862 56),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4155,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z771 u95 95),Z1792,(R (R Z2964 u123 123) u125 125)⟩,⟨Z310,(R u82 Z1012 82),(R u48 Z2016 48),Z3385⟩,⟨Z498,Z1262,(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨Z624,Z1479,(R u48 Z2450 48),Z3908⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z806 96),(R u98 Z1836 98),(R u63 Z3031 63)⟩,⟨Z341,(R u18 Z1087 18),Z2065,Z3465⟩,⟨Z531,(R u18 Z1303 18),(R (R Z2270 u112 112) u124 124),Z3761⟩,⟨Z652,(R u96 Z1528 96),Z2619,Z3943⟩⟩,⟨⟨(R u1 Z195 1),Z922,(R (R Z1899 u97 97) u117 117),(R u62 Z3194 62)⟩,⟨Z391,Z1155,(R Z2112 u97 97),Z3553⟩,⟨Z557,Z1367,Z2320,Z3831⟩,⟨Z677,(R u128 (R u96 Z1647 96) 128),Z2753,(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z275,(R Z967 u81 81),Z1959,(R (R u63 Z3247 63) u64 64)⟩,⟨(R u1 Z426 1),(R Z1203 u32 32),(R u98 Z2160 98),Z3620⟩,⟨Z599,(R u60 Z1414 60),(R u62 (R u48 Z2345 48) 62),Z3879⟩,⟨Z718,Z1752,(R (R u56 Z2880 56) u64 64),Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z776 u95 95) u111 111),Z1799,(R u60 Z2969 60)⟩,⟨Z320,Z1037,(R u56 (R u48 Z2025 48) 56),Z3418⟩,⟨Z513,Z1268,Z2223,Z3719⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3918⟩⟩,⟨⟨Z158,Z814,(R u98 Z1840 98),(R u60 Z3073 60)⟩,⟨Z345,(R u82 Z1107 82),Z2076,Z3493⟩,⟨Z542,(R u82 Z1323 82),Z2276,Z3765⟩,⟨Z657,(R u96 Z1538 96),(R (R Z2642 u119 119) u123 123),Z3950⟩⟩,⟨⟨(R u1 Z212 1),(R Z941 u17 17),(R u34 Z1917 34),(R (R u62 Z3199 62) u64 64)⟩,⟨Z401,(R Z1176 u95 95),Z2117,Z3574⟩,⟨Z561,Z1381,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨Z695,(R u128 (R u96 Z1651 96) 128),(R (R (R (R Z2801 u114 114) u117 117) u120 120) u126 126),Z4028⟩⟩,⟨⟨Z287,(R u18 Z981 18),Z1979,Z3320⟩,⟨(R u65 Z443 65),(R u96 Z1216 96),Z2174,Z3639⟩,⟨Z606,(R u96 Z1425 96),(R Z2377 u112 112),Z3883⟩,⟨Z722,Z1765,Z2912,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u48 Z784 48),(R u34 Z1811 34),(R (R (R Z3012 u114 114) u124 124) u126 126)⟩,⟨Z330,Z1057,(R u56 (R u48 Z2031 48) 56),Z3439⟩,⟨Z518,Z1280,(R u48 Z2230 48),Z3733⟩,⟨Z634,Z1506,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3924⟩⟩,⟨⟨Z176,(R Z825 u112 112),Z1854,(R (R u60 Z3096 60) u64 64)⟩,⟨Z350,(R u82 Z1121 82),Z2091,Z3500⟩,⟨Z546,(R u82 Z1331 82),Z2286,Z3787⟩,⟨Z663,(R u63 Z1568 63),Z2647,Z3958⟩⟩,⟨⟨(R u65 Z227 65),Z951,(R u98 Z1936 98),(R u63 Z3238 63)⟩,⟨Z405,(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),Z3582⟩,⟨Z565,(R (R Z1392 u95 95) u123 123),(R u48 Z2331 48),Z3861⟩,⟨Z703,(R u34 Z1720 34),(R u63 Z2823 63),Z4039⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z998 82),Z1997,Z3325⟩,⟨(R u65 Z450 65),Z1235,Z2192,Z3651⟩,⟨Z613,(R u96 Z1437 96),(R u63 (R u48 Z2385 48) 63),Z3895⟩,⟨Z747,(R Z1770 u33 33),Z2933,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4128 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z752,Z1789,(R (R Z2960 u123 123) u125 125)⟩,⟨Z307,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3337⟩,⟨(R Z484 u2 2),Z1251,Z2200,Z3683⟩,⟨Z618,Z1471,(R u63 Z2398 63),Z3902⟩⟩,⟨⟨(R u65 Z125 65),(R u48 Z795 48),(R u98 Z1827 98),(R u63 (R u60 Z3025 60) 63)⟩,⟨Z335,(R (R Z1075 u81 81) u117 117),(R (R Z2062 u112 112) u120 120),Z3462⟩,⟨Z525,Z1288,(R u60 (R u48 Z2242 48) 60),Z3758⟩,⟨Z648,(R u62 Z1519 62),Z2601,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z910 82),Z1882,(R u63 Z3140 63)⟩,⟨Z378,Z1148,Z2103,Z3542⟩,⟨Z554,Z1363,Z2302,Z3828⟩,⟨Z668,(R u96 Z1644 96),(R u56 Z2666 56),Z3970⟩⟩,⟨⟨(R u65 Z238 65),Z963,(R u98 Z1949 98),(R u63 Z3244 63)⟩,⟨(R u1 Z421 1),(R u56 Z1192 56),(R u98 Z2154 98),Z3595⟩,⟨Z593,(R u60 Z1403 60),(R u48 Z2342 48),Z3874⟩,⟨Z715,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2865 56),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4159 u53 53) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z773 u95 95) u111 111),(R Z1794 u97 97),Z2965⟩,⟨Z314,Z1021,(R u56 (R u48 Z2019 48) 56),Z3399⟩,⟨(R Z509 u66 66),Z1264,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z625,Z1481,(R (R u48 Z2456 48) u64 64),Z3912⟩⟩,⟨⟨(R u65 Z129 65),Z808,(R u98 Z1837 98),(R u63 Z3035 63)⟩,⟨Z342,(R u18 Z1089 18),Z2067,Z3467⟩,⟨Z532,(R u82 Z1316 82),(R (R Z2272 u112 112) u124 124),Z3762⟩,⟨Z653,(R u96 Z1529 96),Z2623,Z3944⟩⟩,⟨⟨(R u1 Z205 1),Z934,(R (R Z1901 u97 97) u117 117),(R u62 Z3195 62)⟩,⟨Z395,Z1156,(R Z2114 u97 97),Z3559⟩,⟨Z558,Z1369,(R (R Z2323 u111 111) u125 125),Z3833⟩,⟨Z692,(R u128 (R u96 Z1648 96) 128),(R u62 (R u56 Z2767 56) 62),Z4017⟩⟩,⟨⟨Z276,(R Z969 u81 81),Z1965,Z3317⟩,⟨(R u65 Z434 65),(R u96 Z1210 96),(R u98 Z2161 98),Z3632⟩,⟨Z600,(R Z1415 u32 32),Z2362,Z3880⟩,⟨Z719,Z1754,(R (R u56 Z2881 56) u64 64),(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z777,(R u34 Z1800 34),(R u62 Z2971 62)⟩,⟨Z323,(R (R Z1046 u17 17) u53 53),(R u48 Z2026 48),Z3432⟩,⟨Z515,Z1273,(R u48 Z2224 48),Z3721⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),(R (R u48 Z2460 48) u64 64),Z3919⟩⟩,⟨⟨Z159,(R u96 Z815 96),(R u98 Z1841 98),(R (R u60 Z3092 60) u64 64)⟩,⟨Z346,(R u82 Z1108 82),Z2077,Z3495⟩,⟨Z543,(R u82 Z1325 82),Z2282,Z3773⟩,⟨Z658,(R u96 Z1540 96),(R Z2644 u123 123),Z3951⟩⟩,⟨⟨(R u65 Z221 65),Z948,(R u34 Z1918 34),(R (R u62 Z3200 62) u64 64)⟩,⟨Z402,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3575⟩,⟨Z562,(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3858⟩,⟨Z697,(R u128 (R u96 Z1652 96) 128),(R u63 (R u56 Z2811 56) 63),(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z288,(R u18 Z983 18),Z1982,Z3321⟩,⟨(R u65 Z446 65),(R u96 Z1222 96),Z2180,Z3641⟩,⟨Z607,(R u96 Z1426 96),(R (R Z2378 u112 112) u126 126),Z3884⟩,⟨Z723,Z1766,Z2919,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u48 Z786 48),(R u34 Z1812 34),(R (R (R Z3017 u114 114) u124 124) u126 126)⟩,⟨Z331,Z1063,Z2041,Z3445⟩,⟨Z519,(R Z1282 u81 81),(R u60 Z2233 60),Z3735⟩,⟨Z643,(R u62 Z1507 62),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3928⟩⟩,⟨⟨Z184,(R u18 Z894 18),Z1867,(R u63 (R u62 Z3125 62) 63)⟩,⟨Z351,Z1126,Z2093,Z3524⟩,⟨Z547,(R u82 Z1332 82),Z2295,Z3789⟩,⟨Z664,(R u63 Z1569 63),(R u60 (R u56 Z2652 56) 60),Z3963⟩⟩,⟨⟨(R u65 Z231 65),Z952,(R u98 Z1938 98),(R u63 Z3239 63)⟩,⟨Z406,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3585⟩,⟨Z587,(R (R Z1393 u95 95) u123 123),(R u62 (R u48 Z2332 48) 62),Z3863⟩,⟨Z705,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2824 63),Z4040⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z3327⟩,⟨(R u65 Z452 65),Z1236,Z2193,Z3654⟩,⟨Z614,Z1447,(R u63 (R u48 Z2388 48) 63),Z3896⟩,⟨Z748,Z1777,Z2934,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,Z755,Z1790,(R (R Z2961 u123 123) u125 125)⟩,⟨Z308,(R u82 Z1010 82),Z2011,Z3339⟩,⟨Z486,(R Z1256 u17 17),Z2205,Z3684⟩,⟨Z621,Z1473,(R u63 Z2401 63),Z3906⟩⟩,⟨⟨(R u65 Z126 65),Z804,(R u98 Z1828 98),(R u63 Z3029 63)⟩,⟨Z336,Z1076,(R (R Z2063 u112 112) u120 120),Z3463⟩,⟨Z529,(R u18 Z1290 18),Z2253,Z3759⟩,⟨Z650,(R u62 Z1520 62),Z2615,Z3937⟩⟩,⟨⟨(R Z191 u66 66),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,(R u62 Z3182 62)⟩,⟨Z382,Z1153,Z2106,Z3543⟩,⟨Z555,Z1364,Z2309,Z3829⟩,⟨Z669,(R u128 (R u96 Z1645 96) 128),Z2683,Z3971⟩⟩,⟨⟨(R u65 Z239 65),(R Z964 u81 81),Z1955,(R u63 Z3245 63)⟩,⟨(R u1 Z423 1),(R u56 Z1198 56),(R u98 Z2157 98),Z3596⟩,⟨Z594,(R u60 Z1404 60),(R u62 (R u48 Z2343 48) 62),Z3875⟩,⟨Z716,Z1746,(R u56 Z2871 56),Z4054⟩⟩⟩,⟨⟨⟨Z88,(R (R Z774 u95 95) u111 111),(R Z1795 u97 97),(R u62 (R u60 Z2966 60) 62)⟩,⟨Z315,Z1023,(R u48 Z2020 48),Z3412⟩,⟨(R Z510 u66 66),Z1265,(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z627,Z1490,(R u48 Z2457 48),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z809 96),(R u98 Z1838 98),(R u63 Z3036 63)⟩,⟨Z343,(R u18 Z1094 18),Z2071,Z3488⟩,⟨Z539,(R u82 Z1319 82),(R (R Z2274 u112 112) u124 124),Z3763⟩,⟨Z654,Z1532,Z2636,Z3945⟩⟩,⟨⟨(R u1 Z206 1),Z935,(R (R Z1903 u97 97) u117 117),(R u62 Z3196 62)⟩,⟨Z398,Z1161,(R Z2115 u97 97),Z3560⟩,⟨Z559,Z1370,(R Z2324 u111 111),Z3835⟩,⟨Z693,(R u96 Z1649 96),(R u62 (R u56 Z2768 56) 62),Z4022⟩⟩,⟨⟨Z281,Z970,Z1968,Z3318⟩,⟨(R u65 Z437 65),Z1211,Z2170,Z3633⟩,⟨Z601,(R u96 Z1421 96),Z2364,Z3881⟩,⟨Z720,Z1763,(R (R u56 Z2883 56) u64 64),Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z778,(R u34 Z1801 34),(R u62 (R u60 Z2977 60) 62)⟩,⟨Z328,Z1051,(R u56 (R u48 Z2028 48) 56),Z3434⟩,⟨Z516,Z1274,(R u48 Z2228 48),Z3722⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2461 48) u64 64),Z3922⟩⟩,⟨⟨Z172,(R u96 Z817 96),Z1850,(R (R u60 Z3093 60) u64 64)⟩,⟨Z347,(R u82 Z1113 82),(R Z2088 u33 33),Z3496⟩,⟨Z544,(R u82 Z1328 82),Z2283,Z3774⟩,⟨Z659,(R Z1551 u126 126),(R (R Z2645 u119 119) u123 123),Z3955⟩⟩,⟨⟨(R u65 Z225 65),Z949,(R u34 Z1924 34),(R (R u62 Z3201 62) u64 64)⟩,⟨Z403,(R Z1178 u119 119),(R u34 Z2125 34),Z3578⟩,⟨Z563,(R (R Z1389 u95 95) u123 123),Z2329,Z3859⟩,⟨Z701,(R u96 (R Z1653 u95 95) 96),(R u63 (R u56 Z2814 56) 63),Z4034⟩⟩,⟨⟨Z289,(R u18 Z986 18),Z1983,Z3323⟩,⟨(R u65 Z447 65),(R u96 Z1225 96),Z2186,Z3642⟩,⟨Z611,Z1428,(R (R Z2379 u112 112) u126 126),Z3885⟩,⟨Z724,(R Z1768 u33 33),Z2920,(R (R Z4109 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z788,(R u34 Z1815 34),(R u63 (R u60 Z3019 60) 63)⟩,⟨Z332,(R (R Z1071 u81 81) u117 117),Z2044,Z3456⟩,⟨Z520,(R Z1285 u81 81),(R u60 (R u48 Z2235 48) 60),Z3737⟩,⟨Z645,Z1508,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3929⟩⟩,⟨⟨Z185,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1875 u33 33) u53 53),(R u63 (R u62 Z3127 62) 63)⟩,⟨Z352,Z1129,Z2094,Z3525⟩,⟨Z548,Z1337,Z2297,Z3791⟩,⟨Z665,(R u63 Z1571 63),(R u56 Z2653 56),Z3964⟩⟩,⟨⟨(R u65 Z232 65),Z960,(R u98 Z1942 98),(R u63 Z3240 63)⟩,⟨(R u1 Z408 1),Z1182,(R u98 Z2148 98),Z3586⟩,⟨Z588,Z1394,(R u48 Z2333 48),Z3866⟩,⟨Z706,(R u98 Z1735 98),(R u63 Z2826 63),Z4044⟩⟩,⟨⟨Z300,(R u82 Z1000 82),(R Z2006 u111 111),Z3328⟩,⟨Z460,Z1242,Z2195,Z3661⟩,⟨Z615,Z1464,(R u63 (R u48 Z2390 48) 63),Z3897⟩,⟨Z749,Z1778,Z2935,(R (R Z4119 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4153 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z761,Z1791,(R Z2962 u123 123)⟩,⟨Z309,(R u82 Z1011 82),(R u48 Z2013 48),Z3341⟩,⟨Z497,(R Z1260 u17 17),Z2211,Z3686⟩,⟨Z622,Z1478,(R u63 Z2402 63),Z3907⟩⟩,⟨⟨(R u65 Z127 65),Z805,(R u98 Z1829 98),(R u63 Z3030 63)⟩,⟨Z340,(R u18 Z1077 18),Z2064,Z3464⟩,⟨Z530,(R u18 Z1297 18),Z2258,Z3760⟩,⟨Z651,(R u96 Z1527 96),Z2616,Z3940⟩⟩,⟨⟨Z194,Z917,Z1893,(R u62 Z3183 62)⟩,⟨Z385,Z1154,Z2109,Z3546⟩,⟨Z556,Z1366,Z2311,Z3830⟩,⟨Z670,(R u96 Z1646 96),(R (R (R Z2699 u114 114) u120 120) u124 124),Z3975⟩⟩,⟨⟨Z244,(R Z966 u81 81),Z1958,(R u63 Z3246 63)⟩,⟨(R u1 Z424 1),(R u56 Z1201 56),(R u98 Z2158 98),Z3613⟩,⟨Z595,(R u60 Z1410 60),(R u48 Z2344 48),Z3878⟩,⟨Z717,Z1751,(R u56 Z2872 56),Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z775 u95 95) u111 111),(R Z1796 u97 97),(R u60 Z2968 60)⟩,⟨Z317,Z1025,(R u56 Z2021 56),Z3417⟩,⟨Z512,Z1267,(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R (R u48 Z2458 48) u64 64),Z3915⟩⟩,⟨⟨Z146,(R u96 Z811 96),(R u98 Z1839 98),(R u63 Z3037 63)⟩,⟨Z344,(R u82 Z1103 82),Z2074,Z3489⟩,⟨Z541,(R u82 Z1322 82),(R (R Z2275 u112 112) u124 124),Z3764⟩,⟨Z656,Z1534,(R (R Z2641 u119 119) u123 123),Z3949⟩⟩,⟨⟨(R u1 Z211 1),(R Z940 u17 17),(R u34 Z1916 34),(R (R u62 Z3198 62) u64 64)⟩,⟨Z400,Z1167,(R Z2116 u97 97),Z3572⟩,⟨Z560,Z1375,(R (R Z2325 u111 111) u125 125),Z3840⟩,⟨Z694,(R u128 (R u96 Z1650 96) 128),(R (R (R (R Z2800 u114 114) u117 117) u120 120) u126 126),Z4024⟩⟩,⟨⟨Z282,(R u18 Z972 18),Z1977,Z3319⟩,⟨(R u65 Z440 65),(R u96 Z1213 96),Z2173,Z3637⟩,⟨Z605,Z1423,(R (R Z2376 u112 112) u126 126),Z3882⟩,⟨Z721,Z1764,(R (R u56 Z2884 56) u64 64),Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u48 Z781 48),(R u34 Z1810 34),(R u62 (R u60 Z2978 60) 62)⟩,⟨Z329,Z1052,(R u48 Z2029 48),Z3437⟩,⟨Z517,Z1277,(R u60 (R u48 Z2229 48) 60),Z3724⟩,⟨Z633,Z1500,Z2488,Z3923⟩⟩,⟨⟨Z175,(R u96 Z820 96),Z1852,(R (R u60 Z3094 60) u64 64)⟩,⟨Z349,(R u82 Z1115 82),(R Z2089 u33 33),Z3498⟩,⟨Z545,(R u82 Z1329 82),Z2285,Z3784⟩,⟨Z660,(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z950,(R u98 Z1932 98),(R u63 Z3237 63)⟩,⟨Z404,(R (R Z1179 u95 95) u119 119),(R u34 Z2135 34),Z3579⟩,⟨Z564,(R (R Z1390 u95 95) u123 123),(R u48 Z2330 48),Z3860⟩,⟨Z702,(R u34 Z1719 34),(R u63 (R u56 Z2815 56) 63),Z4038⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z997 82),Z1985,Z3324⟩,⟨(R u65 Z449 65),(R Z1231 u120 120),Z2191,Z3644⟩,⟨Z612,(R u96 Z1432 96),(R (R Z2381 u112 112) u126 126),Z3886⟩,⟨Z735,(R Z1769 u33 33),Z2922,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u48 Z790 48),Z1824,(R u63 (R u60 Z3023 60) 63)⟩,⟨Z333,(R (R Z1072 u81 81) u117 117),(R (R Z2058 u112 112) u120 120),Z3458⟩,⟨Z522,(R Z1286 u81 81),(R u60 (R u48 Z2240 48) 60),Z3739⟩,⟨Z646,(R u62 Z1509 62),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3930⟩⟩,⟨⟨Z186,(R u82 Z906 82),(R (R Z1877 u33 33) u53 53),(R u63 (R u62 Z3128 62) 63)⟩,⟨Z353,Z1130,Z2096,Z3536⟩,⟨Z550,Z1341,Z2299,Z3823⟩,⟨Z666,(R u63 Z1572 63),(R u60 (R u56 Z2664 56) 60),Z3965⟩⟩,⟨⟨(R u65 Z233 65),Z961,(R u98 Z1944 98),(R u63 Z3241 63)⟩,⟨(R u1 Z411 1),(R u56 Z1186 56),(R u98 Z2151 98),Z3589⟩,⟨Z590,(R u60 Z1398 60),(R u62 Z2339 62),Z3868⟩,⟨Z711,(R u98 Z1736 98),(R u56 Z2860 56),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨Z304,(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3333⟩,⟨Z471,Z1247,Z2196,Z3670⟩,⟨Z616,Z1469,(R u63 (R u48 Z2392 48) 63),Z3900⟩,⟨Z750,Z1780,Z2958,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
