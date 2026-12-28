import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107859607) (lf 1859683) (lf 133050571571216)) (node (lf 97316511015049) (lf 1745101) (lf 132507057627309) (lf 113262180548666)) (node (lf 120409073868939) (lf 62128917192777) (lf 712759) (lf 133057014022256)) (node (lf 129205167022219) (lf 123709622509721) (lf 3490127) (lf 129205167022219))) (node (node (lf 13356032135) (lf 16711622837) (lf 7047274535) (lf 136349643374616)) (node (lf 14161207443) (lf 5973286983) (lf 1080992568866095278) (lf 15369617486)) (node (lf 1261710) (lf 1728595) (lf 2072701) (lf 1261710)) (node (lf 1433647) (lf 1558296054712647754) (lf 3162467) (lf 1433647))) (node (node (lf 13624270987) (lf 1548349) (lf 66528037642281) (lf 16643981347)) (node (lf 12282159251) (lf 120410416455883) (lf 134706483585203) (lf 123159932829786)) (node (lf 1482925) (lf 14564368595) (lf 3350935) (lf 1482925)) (node (lf 11879686289) (lf 68725718605909) (lf 3408241) (lf 11879686289))) (node (node (lf 9731956871) (lf 16980091061) (lf 15906726115) (lf 136351119769646)) (node (lf 1269787) (lf 14832738445) (lf 139104933028053) (lf 15436914790)) (node (lf 7046832169) (lf 118761685926038) (lf 3506479) (lf 7046832169)) (node (lf 133603213598867) (lf 15101305037) (lf 3506557) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 101167352037526) (lf 1089997568963535010) (lf 95667712540696)) (node (lf 936828446616682632) (lf 1630279) (lf 9298226494919463764140) (lf 15369453626)) (node (lf 14832607387) (lf 132506252353743) (lf 8121032793) (lf 138554706460786)) (node (lf 1417261) (lf 136904298930389) (lf 3342675) (lf 1417261))) (node (node (lf 92919001391241) (lf 9150418326558640242840) (lf 128108608643271) (lf 12214255651)) (node (lf 10268876947) (lf 14564270279) (lf 1657386792527724592) (lf 133054732320846)) (node (lf 319523) (lf 118211795902611) (lf 1711436585662906428) (lf 319523)) (node (lf 1360112928808026126) (lf 121510733439179) (lf 3178857) (lf 1360112928808026126))) (node (node (lf 1207006484530044938) (lf 12685107373) (lf 136904835915945) (lf 102266258800686)) (node (lf 14429642887) (lf 981897982156300426) (lf 134156727763122) (lf 131956025983066)) (node (lf 1368103) (lf 14832836821) (lf 3195149) (lf 1368103)) (node (lf 16174686377) (lf 123709890978005) (lf 3506545) (lf 16174686377))) (node (node (lf 11745222795) (lf 12617973936) (lf 15772442795) (lf 113261912113206)) (node (lf 1269899) (lf 1504246261309063238) (lf 9150688575524852891828) (lf 16644874360)) (node (lf 12416589993) (lf 1777753) (lf 3473723) (lf 12416589993)) (node (lf 7852236853) (lf 9298167940976811344076) (lf 10939924496) (lf 7852236853)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 958565) (lf 117657945423896)) (node (lf 936845489248239752) (lf 127008023060679) (lf 1974479) (lf 133053390143546)) (node (lf 120958896783508) (lf 132506252353737) (lf 136905641238713) (lf 120958896783508)) (node (lf 15906218155) (lf 123709622395033) (lf 3539291) (lf 15906218155))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 15504007367) (lf 14362632278)) (node (lf 954862087250813074) (lf 15638077641) (lf 16175145137) (lf 123159664394326)) (node (lf 1466531) (lf 133605361344659) (lf 139104597410012) (lf 1466531)) (node (lf 1450033) (lf 120960977617098) (lf 3342697) (lf 1450033))) (node (node (lf 13758472331) (lf 12685107373) (lf 9150634525732254580904) (lf 119858445107246)) (node (lf 84122774184073) (lf 14027432139) (lf 68727329415221) (lf 15369764960)) (node (lf 127005875314855) (lf 14832803989) (lf 3260709) (lf 127005875314855)) (node (lf 1466419) (lf 139103053766869) (lf 3424633) (lf 1466419))) (node (node (lf 13892968591) (lf 581699) (lf 62129722712141) (lf 12214640694)) (node (lf 14698111123) (lf 114912858267791) (lf 991335) (lf 131956831289446)) (node (lf 15637749897) (lf 66526426882073) (lf 3178821) (lf 15637749897)) (node (lf 12685090997) (lf 1585320401323032608) (lf 113259361976336) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 2007269) (lf 126454038577176)) (node (lf 10134659219) (lf 127008023044231) (lf 1925295) (lf 16912449603)) (node (lf 10403111055) (lf 8855378520966094717072) (lf 136905574121656) (lf 10403111055)) (node (lf 12684992653) (lf 8265118743802991411352) (lf 3473761) (lf 12684992653))) (node (node (lf 11476770955) (lf 103366643826858) (lf 1908841) (lf 15436374118)) (node (lf 14429659287) (lf 15638012041) (lf 7718330451) (lf 131955757547606)) (node (lf 1417379) (lf 1744981) (lf 3195139) (lf 1417379)) (node (lf 62125695639569) (lf 1810525) (lf 3506539) (lf 62125695639569))) (node (node (lf 1171471) (lf 16980091061) (lf 1630362445917470794) (lf 126455514972206)) (node (lf 972861642219094152) (lf 14832771277) (lf 136905641320661) (lf 133055940280416)) (node (lf 6715398561535624495238) (lf 119311441748119) (lf 3326247) (lf 6715398561535624495238)) (node (lf 133602945179827) (lf 16980353243) (lf 3375485) (lf 133602945179827))) (node (node (lf 82209907429036952849072140) (lf 11953940565911115726914) (lf 139104127639725) (lf 131953610063926)) (node (lf 14698111123) (lf 62128917192783) (lf 942167) (lf 131957099724906)) (node (lf 102815948431499) (lf 136903762043093) (lf 3342663) (lf 102815948431499)) (node (lf 16443220149) (lf 123709823844560) (lf 15369109520) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 106994141352965631956762658) (lf 136349106503696)) (node (lf 114910844559503) (lf 1876173) (lf 139104127393965) (lf 117660227125306)) (node (lf 12684845205) (lf 62128917192721) (lf 2039929) (lf 136355548954736)) (node (lf 6862972516324592599178) (lf 136903762043081) (lf 3539279) (lf 6862972516324592599178))) (node (node (lf 40133852274697) (lf 12416524441) (lf 6913024071) (lf 138548666662936)) (node (lf 12013756563) (lf 5973352521) (lf 1974385) (lf 126457662455886)) (node (lf 1228942) (lf 63228026183699) (lf 68727329235005) (lf 1228942)) (node (lf 1360113478899417126) (lf 1558296054712647706) (lf 3260771) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 68723570860085) (lf 108807751456828358694338600) (lf 16644333688)) (node (lf 14429642899) (lf 129207314784459) (lf 133605898215603) (lf 15369715802)) (node (lf 1876141) (lf 14832804051) (lf 3482023) (lf 1876141)) (node (lf 16174686381) (lf 68725718605901) (lf 3441009) (lf 16174686381))) (node (node (lf 113809185431687) (lf 16980091053) (lf 15906726091) (lf 138550143057966)) (node (lf 50031738707987) (lf 15906480269) (lf 139104933028021) (lf 15705350250)) (node (lf 11879653543) (lf 972895731106496662) (lf 3522863) (lf 11879653543)) (node (lf 6863008549520194945170) (lf 16980386013) (lf 3539325) (lf 6863008549520194945170)))) (node (node (node (lf 1335435) (lf 100617260679318) (lf 1089999767986790562) (lf 100065759117336)) (node (lf 7674638247921714299016) (lf 47834058006599) (lf 9298240007367613317292) (lf 126456320278586)) (node (lf 12684796045) (lf 132506252353741) (lf 66528306077785) (lf 138555109113976)) (node (lf 4094042157) (lf 123709622493337) (lf 3359067) (lf 4094042157))) (node (node (lf 110511187435657) (lf 1531963) (lf 15638257863) (lf 12215148598)) (node (lf 12147925139) (lf 15638012103) (lf 1657386792259289136) (lf 136353267253326)) (node (lf 811043) (lf 133605361361107) (lf 1711436585126035516) (lf 811043)) (node (lf 11879702695) (lf 121510733439131) (lf 3211625) (lf 11879702695))) (node (node (lf 9731940491) (lf 1548475) (lf 136905372803273) (lf 11677491246)) (node (lf 14429905047) (lf 1053955576194228362) (lf 1099011914909499570) (lf 133055537627226)) (node (lf 30239724216359) (lf 16443449557) (lf 3522833) (lf 30239724216359)) (node (lf 132503030800529) (lf 123709890977997) (lf 3539313) (lf 132503030800529))) (node (node (lf 13892706443) (lf 1540280) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 1532059) (lf 1504246261309063182) (lf 9298262528114529304756) (lf 16912449637)) (node (lf 11879653513) (lf 53332287348821) (lf 3522875) (lf 11879653513)) (node (lf 12416622771) (lf 1843297) (lf 95667175669776) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 12416639145) (lf 1876195) (lf 119856968712216)) (node (lf 1204243) (lf 118210990497927) (lf 1974447) (lf 136351925076026)) (node (lf 120958896783500) (lf 123709085524113) (lf 136905641107641) (lf 120958896783500)) (node (lf 12685025453) (lf 136904298930329) (lf 3318163) (lf 12685025453))) (node (node (lf 5033287691) (lf 1414162721943142426) (lf 15504007335) (lf 14631067738)) (node (lf 10268893331) (lf 14027399305) (lf 1085497268139327664) (lf 15369683030)) (node (lf 1859747) (lf 981902380739747986) (lf 139104597409980) (lf 1859747)) (node (lf 62125695688745) (lf 120960977617050) (lf 3359083) (lf 62125695688745))) (node (node (lf 13758505101) (lf 139100906021037) (lf 9150666052578913616040) (lf 123156980039726)) (node (lf 101715094462613) (lf 14832738507) (lf 68727597867061) (lf 126458870415456)) (node (lf 100617059360903) (lf 1761367) (lf 3309861) (lf 100617059360903)) (node (lf 32439284441139) (lf 14832853205) (lf 3449251) (lf 32439284441139))) (node (node (lf 7600842263877932630150) (lf 680003) (lf 68727060930605) (lf 15369420854)) (node (lf 12550627467) (lf 13893198023) (lf 991319) (lf 133056342933606)) (node (lf 58827831894059) (lf 53332287234073) (lf 3195205) (lf 58827831894059)) (node (lf 12416622741) (lf 1585320401054597152) (lf 117657408552976) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 1892455) (lf 128653061865496)) (node (lf 10403094675) (lf 963883583378350214) (lf 1892559) (lf 117661569302606)) (node (lf 10335993998) (lf 8855446076609906966672) (lf 136905573990584) (lf 10335993998)) (node (lf 15906349229) (lf 9150593986187708924056) (lf 3490145) (lf 15906349229))) (node (node (lf 13624254603) (lf 103366643826842) (lf 66528037642343) (lf 15704809578)) (node (lf 100615582834823) (lf 1663051) (lf 7718330419) (lf 133055269191766)) (node (lf 1417385) (lf 5973385299) (lf 3260675) (lf 1417385)) (node (lf 11879702701) (lf 53332555817045) (lf 3539307) (lf 11879702701))) (node (node (lf 43433863553039) (lf 1548461) (lf 1630362445917470762) (lf 128654538260526)) (node (lf 972878684850667668) (lf 15906513101) (lf 136905641320629) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 119311441649815) (lf 3359023) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 139103322218709) (lf 3391869) (lf 102816619585683))) (node (node (lf 82209907429036952849072136) (lf 1679561) (lf 130307900154029) (lf 133053121708086)) (node (lf 12550627467) (lf 53331750412305) (lf 942135) (lf 133056611369066)) (node (lf 129205167038635) (lf 119311441764505) (lf 3359055) (lf 129205167038635)) (node (lf 1499191) (lf 15101296856) (lf 126453501706256) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 101167352135846) (lf 133606435250403) (lf 138548129792016)) (node (lf 114910844559501) (lf 1876181) (lf 9298240007368016167084) (lf 119859250413626)) (node (lf 14832328853) (lf 123709085573325) (lf 8121131113) (lf 138554572243056)) (node (lf 8633859947400709554314) (lf 119311441666201) (lf 3277139) (lf 8633859947400709554314))) (node (node (lf 84122371432583) (lf 16711622825) (lf 6912794663) (lf 11677319203)) (node (lf 14161240211) (lf 7047159881) (lf 1657386792527921232) (lf 128656685744206)) (node (lf 10335993998) (lf 102158438002440724053245970) (lf 1711436585663037532) (lf 10335993998)) (node (lf 1360113478899417102) (lf 1558296054712582170) (lf 3309923) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 68723570860077) (lf 136905372803303) (lf 16912769148)) (node (lf 118209782145171) (lf 120410282221707) (lf 134156727894226) (lf 126458467762266)) (node (lf 1876149) (lf 16443416787) (lf 3547567) (lf 1876149)) (node (lf 132503030833297) (lf 68725987057749) (lf 3457393) (lf 132503030833297))) (node (node (lf 11745239183) (lf 12685090993) (lf 15906726059) (lf 102266795671606)) (node (lf 50031738707979) (lf 8707854109071898132620) (lf 136905641074869) (lf 16108003440)) (node (lf 12416524455) (lf 118761685827734) (lf 3359035) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 16980353237) (lf 3383707) (lf 8929043885775664726162)))) (node (node (node (lf 1335443) (lf 1515577) (lf 827491) (lf 102264782405656)) (node (lf 936845489248256140) (lf 98531217821732469624815622) (lf 1974507) (lf 128655343566906)) (node (lf 103364428988556) (lf 123709085556881) (lf 13872496542763149099064) (lf 103364428988556)) (node (lf 11879686315) (lf 136903762026649) (lf 3391835) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 33539064422427) (lf 15638257831) (lf 12483584058)) (node (lf 12147957909) (lf 13490512009) (lf 16175177905) (lf 138552290541646)) (node (lf 1368227) (lf 133605361377491) (lf 139104664395965) (lf 1368227)) (node (lf 11745452199) (lf 121510733373595) (lf 3260777) (lf 11745452199))) (node (node (lf 95117487743115) (lf 16980091067) (lf 136905372803241) (lf 113261375242286)) (node (lf 118209782145159) (lf 1053962173398212746) (lf 133605831098546) (lf 136354072559706)) (node (lf 88859811120682653817520134) (lf 14564368533) (lf 3178789) (lf 88859811120682653817520134)) (node (lf 16174686353) (lf 139103322218715) (lf 3277173) (lf 16174686353))) (node (node (lf 11745222791) (lf 1540272) (lf 1941613) (lf 119858981978166)) (node (lf 1794203) (lf 1504246261309030414) (lf 9298276040562678857908) (lf 16913309820)) (node (lf 15637815465) (lf 66526963769431) (lf 3350935) (lf 15637815465)) (node (lf 12685058227) (lf 1585320401323098192) (lf 100065222246416) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 12416639129) (lf 1908965) (lf 123155503644696)) (node (lf 5570256915) (lf 127008023109831) (lf 1925351) (lf 138550948364346)) (node (lf 990895282450497676) (lf 132505178546321) (lf 136904835801273) (lf 990895282450497676)) (node (lf 11879686285) (lf 136903761928345) (lf 3375457) (lf 11879686285))) (node (node (lf 9597722763) (lf 103916399648939) (lf 15503777959) (lf 15033720928)) (node (lf 10268893319) (lf 15638143177) (lf 1990771) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 1089988771796639890) (lf 139104597278908) (lf 10773348927599370633250)) (node (lf 62125695688721) (lf 120960977551514) (lf 3391851) (lf 62125695688721))) (node (node (lf 13758734477) (lf 16980091067) (lf 59930565173291) (lf 11677769774)) (node (lf 119309428007061) (lf 15906480331) (lf 112434528969722038816768052) (lf 128657893703776)) (node (lf 127005875364007) (lf 5973401671) (lf 3326245) (lf 127005875364007)) (node (lf 102816619602099) (lf 139103053766861) (lf 3187075) (lf 102816619602099))) (node (node (lf 1187857) (lf 811075) (lf 132507057873101) (lf 126456051843126)) (node (lf 14698111115) (lf 1712209) (lf 991287) (lf 136354877866086)) (node (lf 58827831861259) (lf 66526963769369) (lf 3293509) (lf 58827831861259)) (node (lf 16443187381) (lf 12986944727638820388896) (lf 119856431841296) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 7047274595) (lf 131951596797976)) (node (lf 10403111059) (lf 1035941177416278150) (lf 1892527) (lf 119860592590926)) (node (lf 10335993998) (lf 8855446076609906933904) (lf 136904768684216) (lf 10335993998)) (node (lf 15906218125) (lf 1794139) (lf 3514795) (lf 15906218125))) (node (node (lf 10403045515) (lf 103366643761306) (lf 62129454243913) (lf 16107462768)) (node (lf 118207768879239) (lf 58829979639883) (lf 134706483716307) (lf 136353804124246)) (node (lf 1482921) (lf 6241853525) (lf 3293443) (lf 1482921)) (node (lf 11879702697) (lf 53332555817037) (lf 3285391) (lf 11879702697))) (node (node (lf 9731956875) (lf 16980091053) (lf 1630362445917274154) (lf 131953073193006)) (node (lf 972878684850667656) (lf 14027432077) (lf 139104664576213) (lf 138553498501216)) (node (lf 1384489) (lf 118761685926086) (lf 3408175) (lf 1384489)) (node (lf 133603213631667) (lf 15101305045) (lf 3416479) (lf 133603213631667))) (node (node (lf 79724190736521) (lf 1745097) (lf 139104396091597) (lf 136351656640566)) (node (lf 14698111115) (lf 62127843434513) (lf 843863) (lf 136355146301546)) (node (lf 102816082649227) (lf 123709622509769) (lf 3408207) (lf 102816082649227)) (node (lf 3691405351) (lf 15101296848) (lf 128652524994576) (lf 3691405351))))) (node (node (node (node (lf 1335431) (lf 101167352135830) (lf 1053968771944571042) (lf 10939990040)) (node (lf 792713258540826760) (lf 125358554317000) (lf 8855504637150434525356) (lf 123157785346106)) (node (lf 12684845197) (lf 123709085573321) (lf 8121131097) (lf 136355683172466)) (node (lf 8633913990596238000266) (lf 136903762043033) (lf 3293523) (lf 8633913990596238000266))) (node (node (lf 92919001325703) (lf 16711622809) (lf 15638257891) (lf 11678277678)) (node (lf 14161436819) (lf 14027399367) (lf 1657386792527921200) (lf 131955220676686)) (node (lf 53328528744465) (lf 133605092925651) (lf 1711436585663037500) (lf 53328528744465)) (node (lf 1360113478899384334) (lf 1558295504352788506) (lf 3342691) (lf 1360113478899384334))) (node (node (lf 1155085) (lf 12685107381) (lf 136904835915977) (lf 100067235512366)) (node (lf 12282159239) (lf 129207314768011) (lf 134156727894194) (lf 128657491050586)) (node (lf 1026919682631073954) (lf 14295916693) (lf 3383707) (lf 1026919682631073954)) (node (lf 11879653521) (lf 68725987057741) (lf 3482023) (lf 11879653521))) (node (node (lf 13892722831) (lf 12617973936) (lf 15772442827) (lf 12214362166)) (node (lf 1269907) (lf 1695823) (lf 9298276040563618513076) (lf 16242221170)) (node (lf 15637749927) (lf 118211594469526) (lf 3391803) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 16980353229) (lf 83572547584016) (lf 8929061900174174208146)))) (node (node (node (lf 89070240874630) (lf 12416639157) (lf 860261) (lf 113259898847256)) (node (lf 936845489248256136) (lf 118211393167559) (lf 1974503) (lf 131953878499386)) (node (lf 120956615032972) (lf 132505178579089) (lf 136905641238745) (lf 120956615032972)) (node (lf 12684992683) (lf 136904298930377) (lf 3473755) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 1414163272303001642) (lf 128108608413863) (lf 13825761358)) (node (lf 14295441557) (lf 14564335817) (lf 16175145169) (lf 119861129461846)) (node (lf 1400995) (lf 133605092909203) (lf 139104127525053) (lf 1400995)) (node (lf 792729753094504590) (lf 120410684874907) (lf 3309929) (lf 792729753094504590))) (node (node (lf 11610988683) (lf 139100906021045) (lf 8855486620552901755048) (lf 117659421818926)) (node (lf 7896026202252887867526) (lf 1679437) (lf 2007157) (lf 138553095848026)) (node (lf 100617059377319) (lf 16443482325) (lf 3195173) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 15101305051) (lf 3309941) (lf 8855234388183685070992))) (node (node (lf 13892706439) (lf 1507504) (lf 68727060930667) (lf 123157516910646)) (node (lf 12550627475) (lf 1504245711217672206) (lf 991347) (lf 128658296356966)) (node (lf 15637881001) (lf 53332287348761) (lf 3547567) (lf 15637881001)) (node (lf 16443154611) (lf 1585320401323098144) (lf 102264245534736) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 16711622839) (lf 1941733) (lf 15369175064)) (node (lf 5570453523) (lf 118211393151111) (lf 1925327) (lf 15435874371)) (node (lf 120958896734348) (lf 8265082710607389065360) (lf 136905574121688) (lf 120958896734348)) (node (lf 15906250925) (lf 9150593986187843240136) (lf 3408225) (lf 15906250925))) (node (node (lf 10403029131) (lf 103916399648923) (lf 1044962122311188646) (lf 15435874339)) (node (lf 12282175639) (lf 14564270217) (lf 7852679267) (lf 128657222615126)) (node (lf 1384611) (lf 1089990970819895442) (lf 139104060407996) (lf 1384611)) (node (lf 62125695672337) (lf 120410617757850) (lf 3457387) (lf 62125695672337))) (node (node (lf 918828891648401546) (lf 1548469) (lf 59930564976683) (lf 15369355310)) (node (lf 828746454143238280) (lf 13758980237) (lf 139104933028083) (lf 131956428636256)) (node (lf 127005875298439) (lf 5839151175) (lf 3162407) (lf 127005875298439)) (node (lf 100617462112403) (lf 14832853197) (lf 3219847) (lf 100617462112403))) (node (node (lf 44532435656719) (lf 696393) (lf 139104127639757) (lf 128655075131446)) (node (lf 12550627475) (lf 53331750412365) (lf 942183) (lf 138553901154406)) (node (lf 102816082665643) (lf 123709622509781) (lf 3211591) (lf 102816082665643)) (node (lf 12685058197) (lf 123709890961617) (lf 123154966773776) (lf 12685058197)))) (node (node (node (lf 13355901063) (lf 12416622745) (lf 7047274567) (lf 133051108442136)) (node (lf 12013723795) (lf 1646665) (lf 1695919) (lf 123159127523406)) (node (lf 1261718) (lf 8855446076609772716176) (lf 1121530463204868280) (lf 1261718)) (node (lf 8707709976289488486540) (lf 51133398212635) (lf 3539297) (lf 8707709976289488486540))) (node (node (lf 11476787339) (lf 102816283967642) (lf 66528037642313) (lf 16241680498)) (node (lf 118209782161559) (lf 50033081278475) (lf 134706483716275) (lf 138552827412566)) (node (lf 1876137) (lf 7852466261) (lf 3326211) (lf 1876137)) (node (lf 16174686383) (lf 68725987057755) (lf 3375473) (lf 16174686383))) (node (node (lf 113809185431691) (lf 2072765) (lf 1630361895557480490) (lf 133052584837166)) (node (lf 972878684850651272) (lf 15906611405) (lf 139104664576181) (lf 15435874405)) (node (lf 7046766631) (lf 972895731106496662) (lf 3457327) (lf 7046766631)) (node (lf 133602945163411) (lf 139103322218701) (lf 3473789) (lf 133602945163411))) (node (node (lf 97316511015053) (lf 1876169) (lf 139104396091565) (lf 138550679928886)) (node (lf 14698373275) (lf 62128917192781) (lf 843831) (lf 138554169589866)) (node (lf 129205167055019) (lf 136904298930391) (lf 3457359) (lf 129205167055019)) (node (lf 101717107957911) (lf 15101264080) (lf 131951059927056) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a386c32d06b9 0xba2387c5f7036a 0xabc143471185f2 0x17462e985d08e27) (w 0x156a2e9c385050d 0x17942b2455b8bca 0x1bc418185fa8acb 0x1c5e16887128e2b)) (q (w 0x16fa38cc5e50b7d 0x2d4091471b8ab6 0xc0c09383f28e3b 0x1c8605e83648e3f) (w 0x1c8e27884f30d69 0x1c8c37a84fd0d79 0x1984279864e8e47 0x13cc280867c8e4b))) (q (q (w 0x1af427a866a8e4f 0x13d433a47278e4e 0x13fc37a472989e2 0x692394c7290cfa) (w 0x784007472b82e6 0x32c092472d8262 0x1cc60fa84ec8e5f 0x134e26982430a4d)) (q (w 0x6ce0d98441094d 0x1cce15382af06c9 0x78a39ac43506c9 0xd0438b473783d6) (w 0xed41d983fb07fa 0x1cee1c980de8e73 0x48a39ec0b9023d 0x1cf4327473f8172)))) (q (q (q (w 0x2dc05c866a8e83 0x18c40074743823e 0x18ac034800e8e8b 0x151c2ec47478c8e) (w 0x1d2e2ce859a8e93 0x147a2bfc5c70afd 0x106437482270726 0x724137451f882a)) (q (w 0x1d3e18883fe8e9b 0x16023a8c38f07fd 0x1d4e2b085818b3a 0x1d5607880f5001d) (w 0x16543abc5e50b15 0x1d6e12f81168eb3 0x3a2b3c5dd0acd 0x1d5c2ec46338c66))) (q (q (w 0x1d7e322800e8ebb 0x3a31ac635001d 0x39c074862d8c5a 0xf6c143476181d6) (w 0x65c136476387be 0x1d9e12e85370ecb 0x157a1bdc37b0ba5 0xc14143455f8a86)) (q (w 0x105c20c85308ba7 0x1afc279870a8ed3 0x1aac27a86688ed7 0x18ae315800e8edb) (w 0x1dbe10a80b701ad 0x9b22b1c5450ac5 0x1dce12e87718376 0x176a3bac3d5050d))))) (q (q (q (q (w 0x13cc36d47778bba 0x1ac09047798d62 0x51a3bec0fb0ef7 0x18c40a3477f8376) (w 0x106429946318d66 0x19140a34781882e 0x13cc34946458dda 0xe4c39347838d06)) (q (w 0x15042aa47858702 0x1a40904541826a 0x3dc059811e8aab 0x1e2626b851a8f0f) (w 0x82a3bfc1bd0efd 0x4923c5c12d0262 0x13d436d478d80d2 0x135c263478f8cde))) (q (q (w 0x1d263a4857a8f23 0x15ea3c9c0f9023d 0x1e5e2ca87958bca 0x1cea2c6c5dd0b19) (w 0x5b40a3473b844e 0x64c28d851d03f2 0x1e6e0e1826c8f33 0x1e7609681310409)) (q (w 0x140c1c9851f0f32 0x147e10a826b04de 0x5543bf81ed0409 0x13cc359477f8f3a) (w 0x40c08f47998dd2 0x85413580b70ede 0x1e7e313800e8f3b 0x3a3c5c78b001d)))) (q (q (q (w 0x1064262462f8c5e 0x4b40ad47a18826 0x13f427b86ba82b7 0x91c0ea82388f47) (w 0x105420c85188f4b 0x150e2a185c48f4f 0x1716327836d0cc1 0x1ea620b82db0915)) (q (w 0x8a22d9c5e50b65 0x4822f2c13b0282 0xb4c16547ab81da 0x17623d6c3b3076e) (w 0x39c08f47af8b66 0x3a3d9c0c30f63 0x8ea3dac0c90186 0x1e4a3dbc1eb03e2))) (q (q (w 0x30c08f47938186 0x1eee060811e8f73 0x47a016c2b70059 0x1ddc2e042b7802e) (w 0x1a4c0b986608f7b 0x1f0607f83b28f7f 0x15aa3e1c24104d5 0x32409145458a8a)) (q (w 0x1f16050811e8ad7 0x102609984130811 0x48a3e3c5650bb1 0x1c642bd47c980de) (w 0x10c01f81208af7 0xf461e887748e33 0x16da3bac3ab0479 0x5cc22e45b78b8e)))))) (q (q (q (q (q (w 0x16d62ee85b48b8f 0xeca3e5c21304d1 0x1c6c0d247cd81da 0x1f3e1ec83b48e37) (w 0x14da3e8c2550479 0x38408f47d3869e 0x1bc038879e8fab 0x1c76037871c8faf)) (q (w 0x12a23ecc24d0a69 0x11bc29547db8362 0x1f7e19683b68fbb 0xa1a3f0c46f0951) (w 0x841b347e38796 0xd2414347e5803a 0x1fa61a582868fcf 0x1fae1bb837d050d))) (q (q (w 0xa1a3f6c29706cd 0x1fac1b247ef871e 0x1fce1a182868fe3 0x145c28e81f509d5) (w 0xf261e487e28feb 0x10e43fbc4cf0a2d 0x146c0b7844e8ff3 0x5b428e47fb8a2e)) (q (w 0x174e18385d28ffb 0x1d923ffc0ed023d 0x56a3d4c7a90336 0x82c400c20702ca) (w 0x181e303800e9007 0x9b2402c34306b9 0x73c403c26f03e2 0x14aa404c13d0282)))) (q (q (q (w 0x43a2a3c5470bb2 0x7b4135480b8162 0x101a406c73703c6 0x13b2407c49d0932) (w 0x482296c52d03f2 0xd0c1fd481181d2 0x3a40ac3611027 0x5a41144137826e)) (q (w 0xa1a114c26d04d6 0x17409048178622 0x206e12d81169033 0xfea40ec1dd0415) (w 0x14c240fc3ff05b2 0x2086143834b090e 0x8fa411c3dd0ba5 0x92411e482583ba))) (q (q (w 0x9bc0c9826a904f 0x1ce61e787389053 0x20ae1fe82af07f5 0x1464414816d039d) (w 0xac41ff482d84de 0x101e2098406905f 0xfca14dc2a90535 0x16742e448318606)) (q (w 0x20ce19683608b3b 0x1312390c37b0e41 0xcac1d98835869e 0x20e61e68534906f) (w 0x20ee28b816f0a35 0x20f61db82d30765 0x81a41fc1dd0999 0xc341fe41d783ae))))) (q (q (q (q (w 0x210e0cd85309083 0xecc1d880450595 0x122616f84888597 0x151e1d085470b15) (w 0xbe4175879707d9 0x211623784588b17 0xe461c8838b050d 0x205a3f7c3890fdd)) (q (w 0x5401748178616 0xd9a423c091011a 0xefc1d24849852a 0xe8c3ac83ee9097) (w 0x213e0338122909b 0x131a2cdc59d0b35 0xc04252459d83ba 0xcb43284301887a))) (q (q (w 0x21463cb82e8887b 0x16408d485387e6 0x215e112814690ab 0x56a42cc2f90cb9) (w 0x97c135485b82c6 0x217e2cb83ee90bb 0x8221b1c29d06c5 0x92c13542198432)) (q (w 0x218e065836090c3 0x1312432c0cb0245 0xd74433c34b08c2 0x21ae27e864e90d3) (w 0x21b61a5834f07f5 0x125c14e886910d5 0x189c3aa48698cb2 0x21be02081208eab)))) (q (q (q (w 0xd82438c76307f5 0x219c439c35d003e 0x21d61a583fa90cf 0x193c43bc4fd0cb1) (w 0x219e434886710f3 0xfb2434c21d0a35 0x9b243dc4a50b36 0x3ac11e487d8482)) (q (w 0x1c442bd84a490ff 0xda41fd488185f2 0x219e24a88669107 0xfb421c83690a39) (w 0x125c32682f9094a 0xa741ae4885844a 0x1704442488790e6 0x51c2ed85dd0b2e))) (q (q (w 0x7bc29284ed0bb7 0x189c26284cd099e 0xd9a2eec6630cae 0x86c28e48858196) (w 0x11b423085dc9113 0xefc23a865d08f6 0x219c14384770cc6 0x7ac42b44758cae)) (q (w 0xda443d84390a32 0x197432b86270ff6 0x215e1bf87fa8bbb 0x194a445c37f07f1) (w 0xb7c16d847507fa 0x11d64338657050e 0x814103801d02b5 0x11d41d88650911b))))))) (q (q (q (q (q (q (w 0x219c14382df05aa 0x13042ee44758cae 0x136c2ed85248bbb 0x176e32b8627099e) (w 0x176c23085dd098d 0x11b424b864d05f2 0x18222edc65d08ea 0xefc2ed45dd843a)) (q (w 0x11ee23b847b0cc6 0xa1c1a083450ff5 0x11ee23a865708f6 0x11ec2edc4f10cc1) (w 0x11ee24686530cb2 0x1944433c32d10d5 0x11ee32c847508f6 0x223e16d82df07f9))) (q (q (w 0x9e42d085d50ae1 0x223e447847a8ae3 0xa1c409c3411025 0x11ec23a8657111e) (w 0x11ee109820488eb 0x11d2447c0a1040d 0x7642634475892a 0x1774323489189b6)) (q (w 0x14922eec50106de 0x141c449c4a50f7a 0x85c10445078a12 0x191c14e88848a13) (w 0x142244ac65909fe 0x191c44a87e5019a 0x8f2284c65909fe 0x125c28447e58496)))) (q (q (q (w 0x225600d81228a13 0x14c204bc0970745 0x16541f8489789ae 0x189e31387b49133) (w 0x4823dac513040d 0x227602c889b81d6 0x227e16183cb0761 0x142632c850910d5)) (q (w 0x14740b3c167089d 0x228e17a83fc9143 0xe6a452c1670411 0x229e1ae8367017e) (w 0x19622bac57504f1 0x22ae33088a989e2 0x7bc27645098a12 0xa72456c4c5099a))) (q (q (w 0x97c29b4895912a 0x40608083b6915f 0x221a458c25b04d9 0x28c08f48b386ee) (w 0x22de1ed8530916b 0xee41df85310cc5 0x22ee125826c9173 0x142245ec7630a61)) (q (w 0x22fe4098509892a 0xccc05080a5023d 0x47c01e81229183 0x23161f082869187) (w 0x2302463c2170c8d 0x231245fc509117e 0x142445f8657064e 0x231612685369183))))) (q (q (q (q (w 0x23041fd837f1155 0x19642848867117e 0x22fe02282c890cf 0x101a460c2170a35) (w 0x4c40f344078266 0x566096815883cf 0x13aa274c41909d1 0x4cc20544eb8832)) (q (w 0x79609881e48817 0x61a0c1c12f0305 0x4bc0c24187825e 0x139e20c84e6830b) (w 0x1cc20f1c13103c5 0x106427647318832 0x121e20b848689db 0x114a227c415089d))) (q (q (w 0x105c2454453882a 0x121620b84848917 0x1cda228c41508a1 0x1ac3eb47378262) (w 0x203e099880e8faf 0xa32296c34f0a59 0x103c221427184e2 0x104620884d4851b)) (q (w 0x532139c2730649 0x4ac20141298252 0xc96098880c829b 0x2201c2650efd) (w 0x14fc00044438a7a 0x14e629c800089ab 0x4d2000c53b0001 0x153c09a453b8a9a)))) (q (q (q (w 0x14fe2a881348a7b 0x9e209ac5530269 0x15bc2a542798ae6 0x15362ea85a08a97) (w 0x15222a7c5d50aad 0x175c29c45498bae 0x14f62eb853c8a73 0x168a13cc5d704f1)) (q (w 0x16f42d645518b7a 0x62de80008aa7 0x161a29fc5bd0a7d 0x164c22145578b26) (w 0x15be2c985748887 0x13522acc56d0ab1 0x4b400744d58ada 0x4ce099800e825b))) (q (q (w 0x3a097c12f001d 0x4e400741318262 0x15b631c800e8273 0x3a2b9c63f001d) (w 0x190c00745758c7a 0x164e31d800e8b0f 0x51a007c5e9001d 0x2c0a34007800e)) (q (w 0x3600681468017 0x51e20682750299 0x203a0a6c4130815 0x106429642758826) (w 0x14b61a083fa8817 0x29c09882990665 0x168e24a88668b43 0x168c203886d0989)))))) (q (q (q (q (q (w 0x16f62c6857c8b5b 0x1cda2eac0cb0c8d 0x16b414345d783fe 0x195c14388130cae) (w 0x17a63e385268b5b 0x4c231cc0a7098d 0xcca31dc00b000e 0x128231cc4c50c72)) (q (w 0xf841fe830b060a 0x216a2d6c5a30b5a 0x18f61038205018e 0x200a31fc0430309) (w 0x612321c0050142 0x1dfe11f823b031e 0xa1a3e3c22d08b9 0x203e32b880d87ba))) (q (q (w 0x20d2409c25f0a69 0xd1426648358686 0x8dc1924867898e 0x9bc13680a303fe) (w 0x1640d881210246 0x16042e082eb0952 0x11bc42285b90b6a 0x198c3b3882090db)) (q (w 0xff41fd82f510da 0x195c14383dd0cb6 0x16b4247865d0b46 0x208443a84c89043) (w 0xb9c1658651057a 0x196c32b828707ba 0x1932410c4010b46 0x16b4410886d8936)))) (q (q (q (w 0x208443a84c49043 0x208632b828707ba 0x14d443ac19b090d 0x208245bc8b71193) (w 0x195c14383dd0a5a 0x48401a810e8a5b 0x207c296482181d2 0x16cc20084589197)) (q (w 0x233e0508332919b 0x2c2468c4010999 0x43c089809903ee 0x55c1044099823e) (w 0x51c26a85a691a7 0x235e1f0884091ab 0x133c25487bd0a4d 0x894137882d0362))) (q (q (w 0x45c120825b000e 0x39c3cf88090162 0x195c1c9809901d2 0x16f41d348d98cba) (w 0xd9c02c832105d6 0x1e7c14c80c90246 0x26407080e901ce 0xb7446c87250702)) (q (w 0xf8445188d707fa 0x232c29682810b5a 0x196c15e865d08de 0xe062d6886d0b46) (w 0x16b22d1c4d50b11 0x1e7a1c0c381091e 0x16b6005800d000e 0x198c1ef82db115d))))) (q (q (q (q (w 0x23422dec52d0702 0xff2451c1d10642 0xe0433183df0b7a 0x30410343818a5a) (w 0x1e7a465c1df0b7b 0x1162468c20502ae 0xcb439248d98b6a 0x19441e582d10762)) (q (w 0x1e7a46dc52d0702 0xff246ec0c5019a 0x14b41c086510796 0x58c10248db91b6) (w 0x20a441681cf0982 0x191c416c21704de 0xb4418583b10a02 0xf2c1fe83cb1082))) (q (q (w 0xcb416883b09083 0x193a46fc3cb1116 0x194446d88df1082 0xd9a1c0c52d0702) (w 0x6c443e452d8532 0x236e14482e89083 0xaf4292874905d1 0x23642be474988de)) (q (w 0x11bc15e854691b3 0x88411285ac91c3 0x15fc17748e38cae 0x12942bd82e88aff) (w 0x203e40783fa91cb 0xd723edc46d0fb5 0x13bc33048e791b6 0xe04475c65f11d3)))) (q (q (q (w 0x23be030812291db 0xecc04e80450f3d 0x23c61b088730762 0x9bc1358193039d) (w 0x23d63e1852691e7 0x203a47bc46f0949 0x195c14388ed0712 0x13844648530901f)) (q (w 0x2326267889289c3 0x190a476c213039d 0x8541354643814e 0x23ee0d8826c91f3) (w 0x45c089809b0161 0x23fe00d836691fb 0x22e429a847510e9 0x195c14384dd0772))) (q (q (w 0x9cc00985a290eb 0xe941758175012a 0x117c17486490742 0x196c20081dd057a) (w 0xc9c28484c50992 0x13d439284f30c8e 0x16543ca87570b66 0xce426e887507da)) (q (w 0x18943258657050e 0x197417c865f0cc2 0xd942d0820a82eb 0x168606588c30e6a) (w 0xa0427a864710c6 0x9ca2d1c6611152 0x15e42c4827104ee 0x4c018809509aa)))))))) (q (q (q (q (q (q (q (w 0x162638883a1074a 0x168e32885a302e9 0x1c9239ac4950cb5 0x204a2d1c64d0b46) (w 0xc841ae48138772 0x230e38883a10512 0x16b2480c7950eae 0xf9c29b45ad8cae)) (q (w 0x241624786589207 0x2426330890789e2 0x1314485c48f080d 0x198c48485a2921b) (w 0x9c600982708b47 0x243e17c82eb0e22 0x198432984ef0b45 0x4c26a85788b47))) (q (q (w 0xbac48783230062 0xbe41d083a50e22 0x135605c83608647 0xf961f283e7050d) (w 0xe8c17680e110a9 0x15e61b283210512 0x191c26a83270b41 0x182427884f50cb2)) (q (w 0x22541b245a186ea 0x19842d085c490ab 0x194c2d188e90cbe 0xa2419083668b43) (w 0x196c15e87110742 0xa041cd80bf092a 0x1c940ba86590c8e 0x1d5c3ca84f109ea)))) (q (q (q (w 0xbe41f684ef0b2a 0x198432e865306d2 0x51c46c41758cc6 0x15bc2bb85a5121e) (w 0x16409145a384f2 0x16fc3ca82eb112b 0x2fc2d1843f094a 0xaf427884f50c8e)) (q (w 0x195423684750cb6 0x197417c86610c96 0x86223ac65f06a6 0x13d432380bf02a2) (w 0x137c13188a90b5a 0xe5c23a88b90a6e 0x197c43a82810736 0xee41de83bb11d2))) (q (q (w 0x1934330865302ea 0x19442d089090cc6 0x866237852482eb 0xe741f582e702e9) (w 0xd74050833688eb 0x21d614885a186ca 0x135407083210745 0x73413648d98e82)) (q (w 0x49c2f5825f121f 0x244e05f83649223 0xd9248ac0b906c9 0x191c05f84750522) (w 0xda427884f50cb2 0x19841ba86090b8a 0x1964237873488eb 0x198423a84f10a0e))))) (q (q (q (q (w 0x169223ac65d05f2 0x2540a382730aae 0x16cc42583a108b2 0x141e29285d90eae) (w 0x9c6175827105d1 0x162a23ac90908e9 0x125432d82bd0b12 0x165432c87950eae)) (q (w 0xbe41f684f109e6 0x23a433086250c96 0x1014456447588ea 0x4c04a88d48b13) (w 0xe941d084590062 0x16cc17488d585d6 0xfb42ca87950eae 0x242432e4917857a))) (q (q (w 0x9dc138447588ea 0x14e42c2857704e6 0xc400980950002 0xba417583a50742) (w 0xfb42ca87950eae 0x137419384c48003 0x19642d187348027 0x131a018c64b0caa)) (q (w 0x168e0ec853989be 0xc439ac2bd0e69 0x5d42368659053e 0x23a41ce83eb05ce) (w 0x11d41df83bb077a 0x197433084f309e2 0xefc33188af1212 0xed2018c4750772)))) (q (q (q (w 0x95c005417581da 0x11d619687cc8777 0x33429647cd8772 0xecc474c7550a5b) (w 0x1964323865f065a 0x198427884f509de 0xc432887250772 0x23c619688f09213)) (q (w 0x1f7a48cc5410b61 0xa441ae491b81ea 0x162413e8508923b 0x141429245898cae) (w 0x162432d846f094a 0x16642cb85430eee 0x241c32e82f907da 0x13c432c89090a42))) (q (q (w 0x1984277865f065a 0x162601886510e4a 0xa0415d88db114d 0xb9c16583b104f6) (w 0x16543ca849507b2 0x123c32e82f907da 0x197c19685890cc6 0x13d427786590c8e)) (q (w 0xfac330872509e2 0x162648480310ca2 0x20ca453c2c71235 0x13bc323865f017e) (w 0x17141ba860909ea 0xc4328858906d2 0x5c3cf40318cc2 0x236e14c83648b13)))))) (q (q (q (q (q (w 0x8f211fc72d047d 0x24260c0890781e6 0xcd61da80a50669 0x8f248fc81707f9) (w 0xfea490c24902f6 0x1682491c91f06ee 0x21d2492c27d054e 0x13d42ea487584fa)) (q (w 0xdf433083ff0e66 0x194c39288eb0702 0x77410240318062 0xf5c1e982868bab) (w 0x1c9606488da87a7 0x1962474c3ab11d1 0x197c27b88eb892a 0x17409385ea924f))) (q (q (w 0x1d0409086270c12 0x19623a0c64f023e 0x85c134492989ee 0x28402085889257) (w 0x1ffc1d983b50242 0x79a050c65101da 0x1626105820903d6 0x1972496c0c702ae)) (q (w 0x24c617c892f891e 0x16c4146829f07a5 0x5840c584d10a82 0x129425485250a56) (w 0x189432a865708de 0x165c3bb85990a86 0x1d02268c3b907e2 0x123c32e84d111d2)))) (q (q (q (w 0x13e427d864f0c8e 0xc4281841b1262 0xf6449486630cb6 0x194c32f89270142) (w 0xde414340a18ca2 0x33446d44d18706 0xf141b583ec8b63 0x23a6113826e86d7)) (q (w 0x1c4e1a482d90e25 0x24ce13e844b0fe9 0x239a49ac4470fe9 0xec2473c2bb0752) (w 0x8040ac4335866a 0xd9421b801d02ca 0x138c108851882b3 0x11e412985368403))) (q (q (w 0x8f405181e4926f 0x125420441e58472 0x9f415887f49273 0xf3c1fd80a09277) (w 0xff249ec0a10ca2 0xf2c1c483350e2e 0xdfc32886570fde 0x2860508031127a)) (q (w 0xcd6065857906c1 0x150c29287f90949 0xf2e2cb87770b32 0xcd22bcc2110a35) (w 0x14da19ac7950eae 0x16b238bc47904c6 0x112444447f98436 0x24f6112851c9113))))) (q (q (q (q (w 0x24fe13e8281101d 0x12dc4a0c5b31089 0x11bc25288930b7e 0x1964222865d05f2) (w 0x197c018843909ee 0x2841df865b057a 0x13ec463851c896f 0x251632f80311287)) (q (w 0x249c3298663096e 0x98413185ac896f 0x454027848684c3 0xd1c19482810f3e) (w 0x3841ae85a10b62 0x16cc22c84b9074e 0x129414485bf0eae 0xaf41ce846d1102))) (q (q (w 0x196427c864f0cb6 0x197c27d864709ee 0x98429b865d05f2 0x112422284390772) (w 0xca632f84f70cb2 0xa843ca87570645 0x2204252887b0b7e 0x218a191c2f9057a)) (q (w 0x15f42c683a10642 0x9e419c85a0868f 0xfb415082710aee 0xa24461858d0b2e) (w 0xc8c23883470e22 0x111432e82f90652 0x13ec32786590c8e 0x195421c84f909ee)))) (q (q (q (w 0x197c1ce86250c96 0x284493865b057a 0x251401884b70ca6 0xa2417a88e484e3) (w 0x193c1f085a11116 0x111432e846f09f2 0x24d43fa880f0872 0xaf41ce865f0cae)) (q (w 0xc405089270cb6 0x24a43318271127e 0x9c432b88710cbe 0xfea138c031088e) (w 0x9c44a142798772 0x197c49480310cbe 0xc84144888484e3 0x193c150c3a105d2))) (q (q (w 0x1e5427d864709f2 0xbe41f685950eae 0x1e543ab82a08647 0x193c1df83ed0b2a) (w 0x197c27d864709f2 0x9c4498873506d2 0x98429a42a18142 0x197419183298772)) (q (w 0x28428784450892 0x194c150866306d2 0xce613880310cbe 0x54421b835b0411) (w 0x14d424185130b5a 0x13441dc825f0a6e 0x24ba1a3c2010cae 0x191c1b483470646))))))) (q (q (q (q (q (q (w 0x53427c864f09f6 0x198c0508339092a 0x9c432f86530542 0x24a405087350062) (w 0x13e432740a18cbe 0x197c13880a106fe 0x123445240a18062 0x13fc327864706b2)) (q (w 0x195c24a865909fa 0x9c615a85090a2a 0xa8632784fd11d5 0x1462191c7b5098d) (w 0xc8c2608339842e 0xd1e1c1850906b2 0x86c0ad80190249 0xd1c26182070416))) (q (q (w 0x16543ab83a301c2 0x123432e82f907da 0xc8427f864706d2 0x193c1c1850906b2) (w 0x9c424a865909fa 0x10f41df80a10062 0x13f432783830a12 0xc405084950cb2)) (q (w 0x10f6155835c868f 0x136c2bc44718a12 0x142610b826e896f 0x163c2a184ab0362) (w 0x1d0419a88988aef 0xc842bb83a301c2 0x123432e82f908e2 0x198c1df834706a6)))) (q (q (q (w 0x196427f86470872 0x19644358031092a 0x13fc4754335892a 0x1474238c2170c8e) (w 0x198c1a38031066a 0x15de27f8646866b 0x12541b0865911ba 0x1944150832d114e)) (q (w 0x194c3318347066a 0x13fc46343358142 0x14642bcc659068f 0x9c626b8271092a) (w 0x98e23c82630a65 0x9c441d84b70b5a 0x196427f864709ae 0xc40508335092a))) (q (q (w 0x4222885884e3 0xcd6312864b0cb2 0x168617c846f10f5 0x17aa2d8c359040d) (w 0xfb417d8055108e 0xe842d6858d0b2e 0x1314263832103b2 0x101c32384b1095e)) (q (w 0xe1c19a841b09fe 0x12d432b835309a2 0x143c15a82bd0142 0x10e42d0865d089a) (w 0xc432d8369077e 0xcd42228878866b 0xc421c85a10cba 0xcd61df83690cb6))))) (q (q (q (q (w 0x192c32c89310001 0x605084b50c4a 0xfb420e89410b29 0x117a257c2f90b42) (w 0xe942948423045a 0x1d5c2d9877705d2 0xfb42ca85970f2a 0xc2116c3bf057a)) (q (w 0x71425944238672 0x3843a044818902 0x1d5c3a583a507de 0x11b429285d90bc2) (w 0x12042d681cb0966 0x8b417a82fb0bd6 0xaf41df84af0cba 0x20fc0ee85b0845b))) (q (q (w 0x136c289822d0c92 0x13440508423099e 0x427f86470cae 0xda41df83530062) (w 0x420d8407057a 0xda432d82bd06a6 0x245a116c335077e 0x24bc1df82f908de)) (q (w 0x189425a865b06d2 0x13f432c80a10c96 0x9c4331822d0c9e 0x244442f422d8ca6) (w 0xda41d084a10b1a 0x11f425043358642 0x101c26283351172 0x196c15e82e70836)))) (q (q (q (w 0xcd44098000866b 0xd4c26883870c12 0xda432d82bd0cae 0x6050803109ae) (w 0x1d5c38883570741 0xbe41f685950f2a 0x112432e8329066b 0xce427e8659088a)) (q (w 0x135c32d82bd06d2 0x140432380310142 0x9c411680010c9e 0x66c29a40018ca6) (w 0xca64608030845b 0x11bc25289010b7d 0xd5e1df82bd05f2 0x81c10280cd02b5))) (q (q (w 0xca428888870982 0x112c32c84ff0c8e 0xd5c32e8445089a 0x196c01880a105ce) (w 0xcec1d043298872 0xfb42ec85070eae 0x1d241e58525083e 0xaf417c846f06ae)) (q (w 0x19721abc353077e 0x145c2678357120a 0x12d432d86630652 0x14741a380310142) (w 0xca633183290062 0x11bc19a835511c9 0x10e4222865d05f2 0x13f432c83bf057a)))))) (q (q (q (q (q (w 0xd1e10b851c866b 0x140432383350062 0xc433183290c9e 0x233441a43298cb6) (w 0xb7c25282870b7e 0x98429a853308da 0x191c27f8659088e 0xaf432b82f9042e)) (q (w 0x145c21c883b0a36 0xcd601880a109ae 0xcd432e84450af1 0x135c28d85170cb6) (w 0x401880a10652 0x101a000c2710ca6 0x1684262865d088a 0xda432d84390a1e))) (q (q (w 0x104413b828c8653 0x101c2e685ab0836 0x62c262853f0a7a 0x14ac0b084cf03d2) (w 0x150c3bb84a90a4a 0x16841f685990b2e 0xcd625a82f908de 0xa241b380f511b9)) (q (w 0xfb42ca879505d2 0xec21aac0a1065a 0x16b21abc2df05aa 0x12cc2f581cb0902) (w 0x1492225c2f505f6 0x15143bb823308ae 0xfb41aa859f0b2e 0x7440ee86490896)))) (q (q (q (w 0x101c27f84cd0c8e 0x133c26d848f0cb2 0xca419a865d121a 0x196c28186250caa) (w 0xd5c41e80e106d2 0xcb432b803109a2 0xf5444b43298142 0x13441ab83290cc6)) (q (w 0x2840188657065a 0x11142d0865c8653 0xa7c14643558872 0x14f410e85ab0732) (w 0x62c26781e90a32 0x12a4292852b02c2 0x16642cb85430eee 0x168419a83ed0682))) (q (q (w 0xda428182f908de 0xa7e10b80308317 0x189432a818b125d 0xd5428086470142) (w 0x193c27e86590cc6 0xda400086510652 0xc432982710cb6 0xbe4236887a8317)) (q (w 0x11141e8865d112e 0xda432b8439056a 0x19640c584d70672 0x193c28084fd0c8e) (w 0x9c432980310652 0x62e05080010ca2 0x21141458571028d 0x5d2145c46f11ca))))) (q (q (q (q (w 0x16fc2d9828b0576 0x192c32a8439094a 0x13f41e383c5096a 0x62c1dc84750c9e) (w 0xbe405080010ca2 0x9c432d846f0ca6 0x1e7c05d88d282eb 0x9ec07a80f10732)) (q (w 0x144c26c82cb0766 0x140432382e70846 0x11d432784fd0cb2 0x4328818b0772) (w 0x5d401880a104e2 0x193c28088c68177 0x62c1dc84750597 0xc405080010ca2))) (q (q (w 0xa1c1ca880a8653 0x3d402783b5058a 0x5440ab85ad0f3e 0x146426d84c1040a) (w 0x2ec1a083310652 0x196428086470cae 0xee423a864f09fa 0x28400086510316)) (q (w 0x45a05dc1750062 0x2ec4974175832a 0x11d432784fd0cb2 0x432880a10cc6) (w 0x134205dc18b0772 0x982162c32d06ae 0x1fe428c43298892 0x191c32c83290402)))) (q (q (q (w 0xb14327850109fa 0x135c44b85350336 0x195c0c583b90176 0x28400086510062) (w 0x131423788c88177 0x24c422284290cba 0xb9c21c82ab110e 0xd741dc86630cb6)) (q (w 0x1e54473891a8317 0x133c29286270bb2 0xd8447883b90a2e 0x198c23782f9065a) (w 0x13340ff86468403 0x123c32c840709fe 0x62c100865d0a3a 0x196c478832d06c2))) (q (q (w 0x133c43486088317 0x10e41aa889306de 0x111432e846f05f2 0xaec1dc83b08403) (w 0x195410083c70516 0x16cc05084b50c96 0x17243a5836b0b7e 0xbe421c846f094a)) (q (w 0x196401884450cba 0x44c07a88d08517 0x133c26085270482 0x16b41dc80550a36) (w 0x1ddc22484b70402 0xcac14383310b82 0x129410b8657088e 0x197417c843908de))))))))) (q (q (q (q (q (q (q (q (w 0x284018828b088a 0x77411d40f58cb2 0x3d414f851c8403 0x193c27e85010c8e) (w 0x198c01880a10316 0x10f41e840f58cb6 0x62e32b88f1065a 0x16b41e8822d112d)) (q (w 0x191c32c84b7088e 0x62c327850109fa 0x3d426b85171076 0x9c400086510176) (w 0x194c01880a10cae 0x2ee17c88f68003 0x14ca07ac0ff0479 0x11fc299418b84aa))) (q (q (w 0xa1c23e8896845b 0xe041c7882e84e3 0xa2e01880a10002 0x223214fc24904d1) (w 0x11c401842c583ba 0x41c0838f0a3a 0x2352194c0310142 0x17643ca87570b66)) (q (w 0x1d244498525083e 0xca432d846f057a 0x198c25a86250c96 0xe3c1458517099e) (w 0xc400080a10702 0xa9c1ff43298ca2 0xe3c1e788f08657 0xeda150c2a10702)))) (q (q (q (w 0x23c447388730eaa 0x17643ca82cb065a 0xa8432d846f0a4a 0x147428b84cf0cc6) (w 0x2841c0838f0516 0xa2e00083290062 0x4150c7510701 0xa2c17a80310142)) (q (w 0xa2c3a7865c8517 0x40508381071e 0xe041c782790062 0x9e601880a10002) (w 0x145c15883e307f1 0x2841c0838f09ae 0x613c80010062 0xc600084970c99))) (q (q (w 0x28607080670241 0x48a13cc16d089d 0x17ac07480670c4e 0x24a2145c1270e82) (w 0x197c000864d0936 0xca624d86588597 0x146a145c3530515 0x17c3cf433589ca)) (q (w 0x4436405f80c6 0xce6270828680c7 0x12a21aac2b10a2d 0x93411c43578b36) (w 0xe060d884a686d7 0xe5628c82690872 0xf1606587d70249 0xcbc328884d01c2))))) (q (q (q (q (w 0x13143238321065a 0x126c32c840709fe 0x165c3bb8525099e 0xca21e3c65b08de) (w 0xf1c194c64f09fa 0xf1e33180010c9a 0x23621eac21704d5 0xa2c3288609070e)) (q (w 0x13f4262864f065a 0xf1c24d8659080e 0x1d5c3bb8525099e 0x432685950b2e) (w 0x198c32d846f0cc2 0x15bc2e78410878f 0xa5c014815a87f3 0x2fc1b2820901ba))) (q (q (w 0xa2c3048387043a 0x126c32c8577043b 0x17ac19480010c9a 0xf1c1f783ed0606) (w 0x194c000864d0062 0xca6330865d0596 0x13fc07083c50c8d 0xcb419786510746)) (q (w 0x196420384c50642 0x19342ca87570936 0xca401884d70002 0x2221e2c2cb0cc2) (w 0xcbc299805f033a 0x131447182610572 0x146c28b883b0ff6 0x126c2f58387080e)))) (q (q (q (w 0xa2c17a83030c12 0x195c1e283ef07da 0x135c32e80010c9a 0xb2c33083290062) (w 0x18c43b405f8ca6 0x17e02f82618c9e 0x17e02f80631151 0x7a60f4833f07f1)) (q (w 0xc04295852505fe 0x125c32d846f0796 0x19841b4864b0caa 0x165c3bb85990a86) (w 0x197425a80010c9a 0x17c03186590cc6 0xd82180c6530596 0xd82194c32f018a))) (q (q (w 0x87430480bf105a 0x7a429240bf8516 0x2841d141e98a56 0x1f7a050c8630642) (w 0x1c3414b82f30eaa 0x17643ab80a10ca2 0xc0c17f85eb03d2 0x11bc05f83f10546)) (q (w 0x191c32784970cb6 0x192c32a84ff09fa 0x19841b4865d096a 0x198c03183010cb2) (w 0xb2c32980010c9a 0x7fc1b240a180be 0x13fc15584c70c8e 0x18c32c87fb080e)))))) (q (q (q (q (q (w 0x194c32b85dd0c9e 0x28426b85170a36 0x198402f83690596 0xa5448940318062) (w 0x13c427a86590c8e 0x140c2e283750c12 0x17c000864d06d2 0xd82018c0310ca6)) (q (w 0x1244326405f865e 0x78a018c0310002 0xb4c3f9406383da 0x2fe22385168143) (w 0x7a6252859b07e5 0xefc32887cd0595 0x98432980310cc6 0x9861a08336843b))) (q (q (w 0xa2e052809d1091 0xc610e88130061 0xb2c10e84d71155 0xa561408486843b) (w 0x193424d821d0061 0x166c25540318002 0x245210ec3031062 0x95c086429786f6)) (q (w 0x174c15082ca8547 0x193432b8031127e 0x126c32c85db0002 0xd72000c0010c9a) (w 0x812018c32d051e 0xf8c1fd428f83a2 0xb2e2c085b88543 0x14ca179c3050fdd)))) (q (q (q (w 0xd2c27542ff832e 0x20c2182c5190603 0x79a19fc30306ae 0xd5e10282090182) (w 0x48c0b5808111e5 0x66404643c581ba 0xf1e073862a8333 0xf1a1e5c0eb023d)) (q (w 0xf8440643c781d2 0x34005862a87f3 0xcbc42444118ce6 0x10460038410883f) (w 0x108e1a583410989 0x1f8a078c0f10c55 0xd04467443d8692 0x115e3ac83a08897))) (q (q (w 0x1e5c175447187de 0x1046339841088eb 0x9aa240c22304dd 0x22c2257c257043e) (w 0x95c13544b18382 0x96c12b8410896f 0x5c415c884689c3 0x142c29240918122)) (q (w 0x48c00d836482e3 0x8f405182388573 0x87c111841089cb 0x27c00b81308a0f) (w 0x1f840b9871a8a17 0xb4616883168a7b 0x14fe14383490765 0x18d22b8c26106c9))))) (q (q (q (q (w 0x27c09845778192 0x13140f781e28af3 0xaa414e45a1899a 0x16c61b383610b5b) (w 0x13322e2c32d0999 0x173619684c503de 0xcb42e681e30999 0x4d60db81348b9f)) (q (w 0x8220dbc83d0a7d 0x125c36a453f82aa 0x184406186068bb7 0x17ae1ec81128bbb) (w 0x81a304c291050d 0x56c09e816503ce 0x166c1fa41658b12 0x6d42f743f58fc2))) (q (q (w 0x189e3d386e88c4b 0xd92324c49b0dc1 0x16b2325c2b50556 0x16b61b383610036) (w 0xb0c1da82df08d5 0x59400c85888c9b 0xd8414881b682cb 0x3b43e741b786ce)) (q (w 0x31c06087448ca3 0xc00480ce8ca7 0x8bc0a4828e8cab 0x5262b185450346) (w 0x82410280c70af1 0x74c121822e851f 0x30445a820683a7 0x196617983fc8caf)))) (q (q (q (w 0x167232dc06b1021 0x8d40f1459d89ae 0x14cc16981ed08d6 0x11aa32ec4770a62) (w 0x14c429983a9046a 0x14be29787748753 0x14bc29a82370769 0x1cdc1d4846308ca)) (q (w 0x134415a86390a32 0x1314053865d050e 0xea621184d7098e 0x51420b818b03c5) (w 0x131c26280a70752 0x94c299418b89ae 0x7ac20a863b08f2 0x146c41d85170e6e))) (q (q (w 0x131c26280a70316 0xbf4255418b89ae 0x145411a82688753 0x113c09e81e302da) (w 0x131c26280a7056a 0x7a617c81e8846b 0xb8e16f82e3021d 0xed617c847507e5)) (q (w 0x11ac16982d7021d 0x18e41c380b105c6 0x29c227813d0c9a 0x108c15a8287098e) (w 0x9a216bc415098a 0x4f40f182d7046e 0x113c0b684c7014e 0x131415a82350a2a))))))) (q (q (q (q (q (q (w 0x8de27f86e0846b 0x13f416bc4ff0cd5 0x1ad4280867485c7 0x119627f866888c7) (w 0xcb4231c2e308c5 0x89431d4475898a 0x1cda297c1eb1242 0x11d431c83590796)) (q (w 0x131405382350a32 0x123424a8423098e 0x3ec0648130846b 0xf2e39b819b047a) (w 0x192c1e58251033d 0x5ec24684950ff6 0x146c0f5863b0e6e 0x131c26280a71076))) (q (q (w 0x94611a8517082a 0x64c23588bf0479 0xb221e5c17b032e 0x9440ce846b0076) (w 0x9ec24b832d0796 0x5ec24684950ff6 0x146c0f5863b0e6e 0x131c26280a71076)) (q (w 0x94611a8517082a 0x14ba1e5c2f905d5 0x29c39b8415075e 0x11ac0cd80f4875f) (w 0x9f41288639075e 0x5ec24684950ff6 0x1cdc0f584150c76 0x8d428d883b0a2e)))) (q (q (q (w 0x3d626384c5014e 0x1b9c00580070ae5 0x6f40dd8006846b 0x6f40dd863a84a3) (w 0x61e0c78186875f 0x1a2400580070c59 0x2cc3d84475801a 0xeac1a183368a5f)) (q (w 0x14cc1a784e88757 0x1cc2330c5370cbb 0x24da388c4c710ce 0x197612984790cba) (w 0xcca0f2c25303c9 0x1f4c274471b8686 0x1cd6051820a8e63 0x1a9a273c73109cd))) (q (q (w 0x16b2398c2fb0606 0x9d4263452d8a5a 0x1146325845084eb 0xf1a2d6c46b0941) (w 0xbaa3a0c1210192 0x15bc09a47498f2a 0x15042d38146826b 0xba615e82e88a83)) (q (w 0x45a3a8c2bd05d5 0x1d561f083fd05ba 0x1ee23acc32f0b61 0x1b4092477581ee) (w 0x15fc2c747b18192 0x1e2a2bfc3a10512 0x89400347b58196 0x1843c547b98442))))) (q (q (q (q (w 0x8f23e6c0cb00ba 0x1f3e07d8121007e 0x1eda3e9c48d1215 0x142c11d47d781d6) (w 0x135c299450b8242 0x11ac246848a8fc7 0x122e020803f0c9a 0x17b2285c7cf0a15)) (q (w 0x91c135464d80b6 0x1fd616f84868fe7 0x15a3fcc16b01ad 0x202e086811105c2) (w 0x1eb600487c50f59 0x14d23e2c22504dd 0x220a3fac5330fea 0xc4c143480d8772))) (q (q (w 0xad40b3480f861a 0x2282409c5190a36 0x204c275834b04fa 0xc6c13d831c8697) (w 0xc7617c83f08637 0x9a2204c4bf0811 0xf9429b44eb849a 0xe9615e83a4905b)) (q (w 0x114a18ac315050d 0x5be28a816f056a 0xa1a229c17308b5 0x85c14f4515888e) (w 0x20c610784b6905f 0xa3a424c0e70f75 0xdc430a484d825a 0xdbc36d436d86da)))) (q (q (q (w 0x18421b6c36d0c42 0x9ba1b7c6b106ea 0xdd60de83718426 0x185606087350f75) (w 0x7bc26080a703cd 0x9f414083188e6b 0xdb41b786bc8f77 0xdbe0f7820486db)) (q (w 0x21661ae82ab110d 0x217e0dd825d04d1 0x218e13d83910e9d 0x1ee4005800d0b25) (w 0x21a611282210dc6 0x21ae1ae82ab0a39 0x8ec11e817d0af1 0x7240e1841082fb))) (q (q (w 0x19e417c86688af3 0x7040e3841090db 0xff41bb85d290e3 0x21e63f583fe90ef) (w 0x21ee40b880f039d 0x10f22f5c0ed0bd5 0x2d4315443d86fa 0xd6422548818166)) (q (w 0xeae05283aa8897 0x59a244c4170911 0x32c3294167882a 0x141e10a85068ca7) (w 0x18ea440c0b71101 0xabc492463b801a 0x221613f89329107 0x21aa32ec1410cb9)))))) (q (q (q (q (q (w 0x1e84456486b8706 0x2266002892c9127 0x14b2409c7a71025 0x3e43d6452d802e) (w 0x122e01e848a8f5b 0x131a23ac68908e9 0x23fa276c86709da 0xf1c08f48a1802e)) (q (w 0x22a611084b6914b 0x202a0c3c187035d 0x2412b80ab01ce 0x6be10782688157) (w 0x56a0ebc0c103ad 0x8220f3c1e7000a 0x554409480b802e 0x116e237845a9157))) (q (q (w 0x822456c00b0259 0x75c00648b99156 0x22fe034881083af 0x48a461c25b0c61) (w 0x2dc08f48c780ca 0x233612f85329193 0x2132467c9190519 0x7e428c48d1818e)) (q (w 0x17dc17e869e91a7 0x14640f7820691ab 0x2c006856c91b3 0x23760de81bb04a2) (w 0x1c005800d0b0d 0x83c10b88e38dd2 0x1ac2472c1690376 0x9aa473c6d909f2)))) (q (q (q (w 0xaf422f48eb84b2 0x20be0e1882e91e3 0x5043d2863f0475 0x7243e5463f848e) (w 0x1f2e0ee87108f4b 0x23fe2768151080d 0x8b623f84e70459 0x1752273c3e10fd5)) (q (w 0x4ca162c2c502c6 0x104c003800b001a 0x242e0ea863a920b 0x1aa2486c00d0259) (w 0x1312488c60105fa 0xcb44394913865a 0x4061638100922b 0x1ef63ee87bd0fc1))) (q (q (w 0x8e248bc93908d5 0x74103491983ba 0x1f8248dc1dd0baa 0x1f9a490c3f10b36) (w 0x1f9e1b083670552 0x9240bd89190cb9 0x249617e87e08cbb 0x1fd4330829509d1)) (q (w 0x13a600c880a852b 0x202e15882af0a39 0x249e14a81970cc1 0x1134182c305068d) (w 0x1464180851c9253 0x1462496c2250892 0x884482492f844a 0x2412497c519125e))))) (q (q (q (q (w 0x8ea10dc2110436 0x21bc1db4931849e 0xd4c06485dc90df 0x2c006860686a7) (w 0x177630b80070c2e 0x164a30bc8430a69 0x1b8c006800b000e 0x34003812e9087)) (q (w 0x84c48284ec9267 0x1c3174935842e 0x24de350800d0016 0x1f1249cc4d70a31) (w 0x13ec2b9493f8392 0x3400387911283 0x1044482800b0c76 0x85c110841708fe))) (q (q (w 0x15b24a1c85d044a 0x89410b841109fe 0x10424a2c85d0442 0x89410b894789fe) (w 0x1c370885d0442 0x21741128221128a 0x251411b800a928b 0x88411282170822)) (q (w 0x1064466423790ba 0x8844a18237001a 0x8de247885d044a 0x8dc3cdc25d0f35) (w 0x233627f86f2846f 0x250e33281730ced 0x2c00680070c69 0x44401b8056928b)))) (q (q (q (w 0x1d443344037822e 0x2c00740578cee 0x251636889448223 0x2c00680070ad9) (w 0x8d24a5c6e11293 0x1d4c1754235801a 0x1f9c1d94753834a 0x1c324a6c32d107a)) (q (w 0x24624a7c2a7055e 0x57c146417b82f6 0x85c102415f8842 0x254e224893c92a3) (w 0x255627d85010d75 0x105620c84150a2d 0x24624abc46f08a5 0x13224acc24902f2))) (q (q (w 0x704136495b83ba 0x1dc04685f292bb 0xee4089407785ea 0x484074874492bf) (w 0x142e285811e92c3 0x68c0d280110251 0x5c60b883ec8253 0x1da4b1c0ef0e89)) (q (w 0x12c086407780b2 0x14ec2a7812892cb 0x255420286b48a77 0x194090454f89fe) (w 0x25a61df83f092cf 0x142a40cc0e91031 0x1462285c24b01d6 0xf74407496b888a)))))))) (q (q (q (q (q (q (q (w 0x25be1ff896d87f6 0x2ce05980e70235 0x46e26688670665 0x9b440387c51185) (w 0x230e12b88c28667 0x19ac24e84ff0d69 0x136c110851a92e3 0x25a6181896892e7)) (q (w 0x45a4bac1950219 0x135c29a4977869a 0x25ee24a86b492f3 0x9aa4bec25d0c61) (w 0x8ba4bfc6310442 0x15940d1898183fa 0x230c4bf49838ab6 0x25fe19981c90386))) (q (q (w 0x1abc1df87dd0d72 0x19ac27f897a930b 0x17640d8898292f7 0x23a24c1c9850666) (w 0xbe429e80cf0362 0x1ae400b869b0f5a 0x123c08f849b00b2 0x38435b89830242)) (q (w 0x260e33584ff0d6a 0xc0c1dc81271241 0x70435c81130be6 0x184431881c3032a) (w 0x6c41108227044a 0x260c120826d04d6 0x3844bd86b702e6 0x1ac44b8864f0d06)))) (q (q (q (w 0x1ae2490c7270d7e 0x260e35a87dd091e 0xccc02c81b10349 0x260c1df86af0f56) (w 0x157c2ec897b0d6e 0x193c11885690aca 0x1ada0d2c66b09fe 0x193c0d28173092a)) (q (w 0x69633584ff0d6a 0x1d2c3d589690d5d 0x1f8429e85c900b2 0x17cc18186b7024e) (w 0x70c0e086b9092a 0x89c11286110c62 0x9b413581b10442 0x1ad449081a50482))) (q (q (w 0x193c335868309fe 0x1c9c35886bf12e2 0x174c3f783fe834b 0xcca2afc3dd07c2) (w 0x1adc0b981a30362 0x1c9c27f86b5092a 0x25c432786830cd6 0x17260da87e08667)) (q (w 0xc2c18686b90be6 0xfec1fe87ef05ea 0x150c2ec89830772 0x193c35985690aca) (w 0x195418680729243 0xff43c287ef05e6 0x1ddc4c183b907f6 0x47c19980170aba))))) (q (q (q (q (w 0x8bc07081fd0242 0x1afc35989210462 0x1ad424a86b702e6 0x694335872709fe) (w 0xbce4b8864f0d06 0xff41ff83e10fdd 0x7f60fe82329243 0x1514090833301c2)) (q (w 0x14f42e580590ac6 0x1ae449082f50fc2 0x90413681b112fe 0x125435b817305e6) (w 0x1acc39384ff0d6a 0x1afc4b8864f0cd6 0x62a0d2c1a50d06 0x62a179c66b0a9e))) (q (q (w 0x9644be418b880a 0xccc224892e8667 0x1dc1f6454f84ba 0x1d2c1b481a907de) (w 0x16ec2dc85170ac6 0x114c0cb819d088e 0xd0c2368487050e 0x14d43f183b905be)) (q (w 0x1e4426484010a9e 0x135c35a82370d66 0x1f8a03bc6b702e6 0x10042a7845308da) (w 0x20d419c419d89ae 0x14d20d4c27d0502 0x24e412c844707a2 0x29c31c873703c6)))) (q (q (q (w 0x16dc0ce84c50352 0x1acc0e8822f0ad2 0x1adc0b984d7046e 0x193c34181a50316) (w 0x15144c041a992e2 0x1e4403b819d0b76 0x62c35b81730352 0x1ac416b86b50cd6)) (q (w 0x1a0c4b8864f034a 0x1de33589550e4e 0x25e416f8765090d 0x8dc4aa82f30fc6) (w 0x9040d2866b0e4e 0x2fc203407780ee 0x1d8c1ed86390fde 0x25e441c84790906))) (q (q (w 0x89419986310fc6 0x62e26b86b30442 0x18e4262833103c5 0xccc22484070f22) (w 0x22f44bc847704b2 0x1fbc1c7838907be 0x135c0c587891272 0x1c9c03b81a50d66)) (q (w 0x1dc4aa866a80ef 0x62e187831480ef 0xd2a0cec173045d 0x14ca0d2c81303de) (w 0x1aea0d4c1f503e2 0xad413c42d789de 0x1caa13cc7891272 0x812179c563112a)))))) (q (q (q (q (q (w 0x171a187c1ed03e2 0x53c1ab4315857a 0xcce20e84a68663 0x18c219cc7ef07f5) (w 0x83c10988c312ba 0x71c461448380ee 0x120e241826b04de 0x85c22281bf1119)) (q (w 0x13cc27c8706890f 0x17c417c85fe8a9f 0x63441345698e62 0xad41cc429f853e) (w 0x16de28d85190692 0x18ea2dcc00b1265 0x1b9a0e2c1c50396 0x1b9c11a41cb8f42))) (q (q (w 0x18141df85f4846b 0x193e0a883568b8f 0x2232335c4450a39 0x3cc4b146839216) (w 0x2c48589308d77 0x1c00681108e63 0x1d963df86fc8223 0xb5e2a782d70d79)) (q (w 0x153e1a4835101b1 0x1af6352846f0d4d 0x1e8c35a84f90de5 0x1c00685748d6b) (w 0xefc36347a38016 0x29c39b48278dfe 0x110a41cc4c5098e 0x1462071c0e301ca)))) (q (q (q (w 0x12fc28c40e589b6 0x1d763ae8524912b 0x250245ec18d0b71 0x1044003800b001a) (w 0x24ce27b86749263 0x233433d494189f6 0x72431d48cd9282 0xa561268781052a)) (q (w 0x258e12e82591209 0x88c28384f511c5 0x13d43364971843e 0x9643fa497b8d9a) (w 0x70c458497d8282 0x181429e85fe9163 0x1c2a4bfc5ef0bfa 0x14f24c0c67f09ea))) (q (q (w 0x1a7c2fb88d500b6 0x1896312868e9307 0x261635381b50be1 0x25724c3c4f30d55) (w 0x13d438149898492 0x13fc30c498b8cf2 0x1c31946198c16 0x1e8a4c6c00d0016)) (q (w 0x1b0c4c647a38dca 0x23ae10788ea931b 0x242c4c7c5b906d5 0x84c13549918f02) (w 0x2656109885c9327 0x184630881270be5 0x2572088c5f90221 0x7343d145f984ba))))) (q (q (q (q (w 0x13cc318495d8382 0x26660e387c4932f 0x58c0b685d50609 0x1d324cdc213027a) (w 0x261c34d474d8426 0x1b3427986ae930f 0x1a7402d85f48d5f 0x184c1df86228d9b)) (q (w 0x180a4cec5c7024e 0x18442798621024e 0x267e27782348c43 0x268635c84f30e05) (w 0x14aa4d1c30f06ad 0x2c2295c6ad0d7a 0xd46086811306a2 0x26960e081c30ad1))) (q (q (w 0x99a4d3c6270c75 0x95c4c649a98382 0x18ec3c849ab84b6 0x185c12c8963135b) (w 0x108a30bc4d712f2 0xad44bc839912c6 0x135c49c87890b6e 0x926124817a8847)) (q (w 0x16de4a884330999 0x1c3244ac4271129 0xd9a215c3470856 0xd6c21b4435886a) (w 0x244c215850f0406 0x10ae19685b7112a 0x24d2287c25b12e9 0x26a22dbc20f0c76)))) (q (q (q (w 0x95c456489584b6 0x45244ac89504d6 0x1a4a027c25b009e 0x11ea08ac68b09e2) (w 0x24d2456c13d11fe 0x10cc20348ff841e 0x81c40e82170f96 0x267c47147cb83ba)) (q (w 0x13bc27886f2926b 0xeee12d83ba8de7 0x236610b88d90609 0x13de38384f70de9) (w 0x25d62c481570f15 0x1a0a327c13d0c9d 0x1a0e10b87a7105e 0x18fa27bc6f309ed))) (q (q (w 0x4f4494463f83aa 0xbec3a446f38426 0x1ccc41647498b2a 0x11fe23f81c30966) (w 0x200e31d80071005 0x168c401825d08fd 0x123c11b84510fa6 0x2c003890c88a3)) (q (w 0x1314215844a88ff 0x10b421384230412 0x135c49c87890892 0x10c4009839a8847) (w 0x4e1b083670552 0x131217fc2ff0fe9 0x10ae26b87890896 0xd841b382a90735))))))) (q (q (q (q (q (q (w 0x84c48d812e8553 0x168c41f85b90c86 0x1e04250824908d2 0x24640ee823b0086) (w 0x58c4854249849a 0x1e0427582070412 0x84c40144eb849a 0x7c1ad829a8b47)) (q (w 0x12fc24d8437003f 0x112410489510a32 0x73a321c15112a6 0x7e41ea4803832e) (w 0x69c21282ec905b 0x172c2df85630f2a 0xd5a1d4c1b50752 0x2232212c7a70696))) (q (q (w 0x840ad482f83da 0x22340f38356921b 0x246e27886e083cf 0x24a610a827911d1) (w 0xe1c31c83d10c2d 0x11242238427071a 0x24e43c484d71252 0x6d410e438d842a)) (q (w 0x18fc21984ec843b 0xf4624a81dd0baa 0x223431d891b134d 0x9ac137825b0392) (w 0x1ada219c1a1096e 0x10ca2eac6ef09fa 0x13cc35b4433891e 0x52439587650c2f)))) (q (q (q (w 0x4842cf80590ac6 0xa3c2b480e907e6 0x9ac12084950936 0x32c3c1826f0362) (w 0x23cc32181510412 0x14f430e491b8342 0x49c30686230c36 0x6c424a897f1236)) (q (w 0xfac10480cb06da 0x48402c849b0ad2 0x190c137828f01d2 0x68421988f302a2) (w 0x190e3ee86c88c1b 0x2084090848b07d1 0x2c413d828f01d2 0xd1c26c84090732))) (q (q (w 0x96c25b88cb0a32 0x1c8c10480cb04d6 0x824065847b0c1a 0x9bc0b683eb02c6) (w 0xe660d0843311e6 0xe64250865b051d 0x183413788f302c6 0x1ae21ccc1a10866)) (q (w 0x60a245c6f109fa 0x58c1ab460d8e32 0x68425b826f11e6 0x21321ccc3990866) (w 0x47c09180e909d2 0x1bf42a185c88867 0x13cc2cc86030e06 0x10ca2e4c3f30ed6))))) (q (q (q (q (w 0x10ca38cc8490196 0xa3a465c8cb11a2 0x23ba468c84d02ae 0x2064426491b818e) (w 0xe661cc88491236 0x10ca494c7cd10c9 0xe661cc8849016e 0x1e2c09981ff0e21)) (q (w 0x21241cc8433842e 0xd4412d88fe8e23 0x47c09081ff006a 0x212410a820f01d2) (w 0x172417986b692ff 0x70c1f686210b3e 0x96c13681b1134a 0x1abc24a8007077e))) (q (q (w 0x1c8c3b587830f32 0x3b43e48213041e 0x25fc38880c7023e 0x85c10a83eb06da) (w 0x5d413642f38732 0xfa4003817584b6 0xe6c058827b04fe 0xbcc1b288a1064e)) (q (w 0x85c10a820f07d6 0x47c07688490426 0x1c4406381230036 0x2532179c39912fe) (w 0x172619680fd0f42 0x1e2a261c4c3086d 0xa2e01e80730516 0x56e002815b0c29)))) (q (q (q (w 0x246c42488190865 0x234159802e8c43 0x1884179408d810e 0x13bc2c342f38732) (w 0xa2c09146218ae6 0x24d2388c0cb023e 0x48401a835104b6 0x2264424862101d2)) (q (w 0x84c10b8215041e 0x48a310c2f30732 0x1e66065815b02ca 0xe6410b862109ed) (w 0x16c35542f385e6 0x2e41a943998c06 0x1886113897086a7 0x237248dc1c712b9))) (q (q (w 0x50405548dd8dc2 0x24b609e892c8157 0x1bca243c44d090d 0xf6c45b46f3846e) (w 0x24ee13f893a916f 0x8b2207c40f119d 0x85c182422d8282 0xd2e3d3834a860b)) (q (w 0x218a0d2c7a70349 0x137445b427f84fe 0xabe157893a89bb 0x2342431c2fb05d5) (w 0x142c17948b78016 0x47c0ff823a85e7 0x15c2467c0eb0496 0x8e22b8c8a10036)))))) (q (q (q (q (q (w 0x19840cb8185052a 0x16e214ac24d0c7e 0x18ec4c741918322 0xa54109820f0cba) (w 0x1f3c135826d07aa 0xbcc0d0824d0f02 0xdb405b83c4852b 0x22da05bc26f06d2)) (q (w 0xd5c0b181e703ae 0xf54137825904ba 0xa5416b82170f4e 0x17ca0ebc2f30342) (w 0x261c1cc805b09e6 0xf1630b86fc852b 0x17bc340805b10c5 0x17cc27986028c2f))) (q (q (w 0x19764cb88e28be7 0x1ae4431c1b50e55 0x218c37e48b78d6e 0x17cc45b84f30e06) (w 0x101a431c783052a 0x6340c248b788c2 0x93448c826d0f9e 0x167c2b188628f9f)) (q (w 0xdb410a80b69277 0xdb60e38370816f 0x126c2b4893b07d9 0x73c3b383b90e46) (w 0x2174109825f04da 0x75c3e783eb016e 0x9b205bc1a105e6 0x123c39141cf895a)))) (q (q (q (w 0x197205bc0b706e3 0x23ac05b85f906da 0x125439140b785e6 0x9e205bc0b7095b) (w 0x1e9c137838d0846 0x75c05b8217046e 0x13aa05bc2f307d6 0x75e12687810b46)) (q (w 0x75c09d84510459 0x9343c0863f091e 0x1f3447641d7891a 0x1dd4135826d032e) (w 0xe36475824d0cc2 0x1e640b282130cad 0x320b2c0cb0246 0xdb410a82a9050a))) (q (q (w 0xa2c32b80a50bf2 0xe340b2889912ea 0x47c091803d11d6 0x200c13642a98196) (w 0x82c260825f0a66 0x1f343c588a10032 0x32c08f8123007a 0x56a00cc7190426)) (q (w 0xaa400c832f0026 0x1c6410a82130196 0x84c24787988027 0x42429942a98e32) (w 0x114420c84170ed2 0x47c00981d70552 0x4e38c82130196 0xbcc05b8719042e))))) (w 0x5bc1a107d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,9335169517164353216686),(12,76473524289227238493503634),(15,119310837670039),(22,977373487780929670),(24,8966104026902922125513),(27,8117486230121823240336),(39,990887036113289355),(43,827014676003959742973000204302),(47,1094493471136465043),(49,851282596369686674),(59,117660227911766),(70,53198934853679317580349574),(72,8597119583838369095820),(75,12765561280203929632787),(76,990908476590063756),(80,1026942225236975816),(85,12147908752),(89,10268860558),(91,12281716783),(93,111225787599529900205940815),(95,1121530463137759433),(113,122407096840672632358789126),(114,1121529913448792245),(120,8080493644638378311734),(122,9187577560622870315190),(128,1058466323049701515),(136,810742502202146832),(138,136354878406714),(141,8966135553199758000274),(148,747804643539490373091471999016),(150,91819019944070),(151,94018043199622),(152,98416089710726),(153,124804368777350),(154,153824246902122092289668271055942659096593),(155,92918531571846),(156,95117554827398),(163,194621209362531),(164,1072111691360620170398830813226),(166,16242262243),(172,574474002033400409435051335854),(173,1035928531287474323),(175,1621361843598065703),(178,8929260077799701930158),(179,1080992019110232231),(183,131957033476281),(184,7708187196958688130282974519984208),(186,14765367444),(189,8966176069101918019757),(190,6936818041062713122950),(193,837765199746654346),(194,1053937981860438154),(195,579413066993516285054074077322),(197,1085492868750647441),(200,1067478468093370536),(204,7674696811761380761742),(206,11585037196439035723823),(210,623997044361407791257462661287),(212,139104060121269),(215,103366375415984),(217,13577348635934796931113),(219,69823878784448976383066262),(226,8892357563211104788625),(229,15369650290),(231,16175177916),(233,11585118260682304167978),(241,837769598330101906),(242,76473487157030168680571050),(243,599232499111769452597506064552),(244,34156139369260888915304480),(254,11584821020907001929754),(256,1094478076094898330),(268,14020088509751939129436),(269,1121521114201645228),(270,34155991763778151293124625),(276,1116996073896181912),(278,9335169527061702738093),(282,1089970077414260850),(283,16980582641),(287,8965959886421984624774),(292,626471110977417104378448765102),(296,1026919682966675591),(304,1089990971155439762),(305,139104597401773),(312,626472924476876542457211945160),(313,12470512451469814947858),(314,134156727500975),(316,76473745663680668939780273),(319,132506252288153),(325,4685768987975204993897372616614022),(326,13282196222757367775272),(327,101167352037514),(330,9150548944139556610063),(331,1026938926232289433),(333,977398780709625990),(335,102816686645402),(336,16980386008),(337,99516138291340),(343,1135044011537080521),(347,10335936647),(348,118761685434503),(354,73450729886136926427553966),(357,2974031),(360,8265082710607321956496),(363,16644980950),(369,14362787943),(372,12322906976431257542726),(377,138550746816559),(383,9335151511563211866289),(384,1135041812513890484),(386,9298280542513306984628),(391,103916131229862),(394,109411771653779054783848495),(397,1080987069898670224),(398,12987016787981905813536),(401,75264598406563314047271062),(402,102266796662930),(404,1094493471136735379),(405,123709555286215),(408,73146875104243433854066857),(409,13577312604388663779376),(410,1121515068766748853),(412,1121521666642116812),(415,34156139337730741036646417),(419,136904768684215),(421,623997044361407791257462669479),(424,6936786504320315179148),(425,118207634554904),(426,1121530462131069129),(427,8929061902373466046630),(433,569517707998579937309006938246),(437,139100771729578),(438,12282306705),(439,1103483076057931942),(440,16644972758),(442,12282355881),(445,1026940026482163865),(448,1657421977235587176),(456,1026944424662892697),(458,111230362982076266950041708),(460,9150512881256066572303),(466,12765628834750780792858),(468,279805884750195533073965260814),(469,133055739748507),(471,8412526043962652614802),(474,34155733468823776722681870),(477,125357010518155),(482,136355147071594),(483,100065961099318),(484,1026944424931451080),(485,12322934001327489499150),(488,623996742166805819711441789102),(489,125359158419656),(490,16711647415),(498,139103523545288),(506,2535581007247682056356713288040480),(508,125359426871496),(513,8523422686684984516783),(515,15705358563),(516,134705611301043),(517,136355885326525),(519,297137347494716228791800496162),(520,819754099772031030),(522,16711983320),(527,8966158069548157419667),(530,5111783787408652625982233968566452),(533,76473745663672971553079447),(537,76171292586608007025082502),(538,1040449725516800150),(542,8412728729038447386839),(545,14942159955973048975366),(549,119861331779735),(551,1080992019110232232),(553,13355929156955920621615),(555,1589821252104241226),(557,13356005721448725102634),(561,15436791990),(562,113261912318030),(568,29319845736440270149992480),(570,837768498281513018),(573,100617260703910),(575,1026919682631073959),(576,11812544665),(577,117660227608662),(578,1135039063399415980),(579,9187564044322940010673),(580,1135037413930541228),(581,131956832125040),(598,16644923606),(599,1482905),(600,1417361),(603,1507509),(609,73450803871286449283686566),(616,1121521666105204940),(617,14020088512500382261301),(618,118761685926041),(622,76473524289237686672859340),(624,103916064014390),(626,103366643761299),(627,1026944424931434711),(628,101167351849095),(630,9298276039463032750258),(635,16644980966),(643,101716369547318),(644,16711606448),(645,187),(647,97318390153364),(650,9187528014429429596364),(655,136904298651801),(661,940910601039015841510602686524),(662,7933045820878834753671),(663,1253523),(668,1139544311555596466),(669,411078048925814595148352666896638757109794),(670,309519165923712734181814820878),(671,1040432681274695830),(672,282281160255261575416230772770),(673,3481969),(674,3547451),(675,37782916774058281973399612),(676,3219725),(677,3547409),(678,3187043),(679,995412625906122888),(680,3285347),(681,3285353),(682,11745312907),(683,3318099),(684,3350823),(685,3383599),(687,1121521666642125007),(689,3547439),(690,3383611),(691,3416379),(692,1080977169931051089),(693,14429569159),(694,1035908187906162790),(695,14942313105852063088706),(696,73148055835457595490033799),(697,1089951383434608754),(698,1080944184179867760),(699,8265109701964690702432),(700,1085467577835462710),(701,3023183),(703,60147454136610015368790030),(704,3514703),(707,1116972981198831736),(708,8929061901822569136274),(709,34155733486843123370377230),(710,3416411),(713,1053922586415644778),(717,3023201),(718,9335174031210079281335),(720,8966135548799832473746),(726,594282553966859995758321844394),(728,8486470663288824971398),(729,3383659),(730,3416427),(731,76171292780263892996948136),(732,1026919682631098536),(734,101167352135827),(738,1094498968963571890),(739,9298140877039728304144),(740,1094495120403906699),(742,1094498968963571893),(743,73450582456316567458594962),(744,3449209),(745,1026944424327389391),(746,128658297241706),(747,837771247530205330),(749,123159194714208),(750,810742502202212376),(754,1116994424628682904),(756,1418702609883955260),(757,139102919295116),(761,136353804320784),(764,16979959953),(771,684627416971264024),(772,8523422700980582056135),(774,102266259734699),(776,7895891089862395871265),(778,12282282131),(779,827006212785181544132687380527),(780,126456052252696),(784,12416549017),(786,8855274904080005603375),(787,15369437304),(789,819735405792378934),(790,837749804301860922),(791,927821796849270862),(792,963869287847886934),(793,981864992377716826),(794,1008886590141939808),(796,9003105606939157643476),(797,1026919683100868776),(798,8486331036855090684078),(799,1053945129424298158),(801,940906973449409311594649436220),(802,1135006073687965820),(804,15369625702),(805,128107534688406),(806,6715263404610951700495),(807,8929264565456276480169),(808,16980336842),(809,100615448510550),(810,963870386017198219),(811,12349530259),(812,9187505493132221030607),(813,1695883),(814,1117010367413059752),(816,9335169527061367193780),(821,1121528813870317752),(833,75264524637584925044097192),(855,136354073329754),(858,16242229462),(861,963873134997454934),(862,8855491110951476633678),(870,8043708236831480209423),(889,1121529364296949929),(902,1094495120471548102),(903,8264925050529462878257),(904,8523364136590689566854),(905,125359158403281),(906,8855473062466563088465),(907,139103993299117),(908,14429913271),(909,995415378779332754),(910,13892788359),(911,12987016787981636935697),(912,8412683683694915035271),(913,16644882646),(914,127008090284167),(915,16644751542),(916,16644882614),(917,11142315338119512449038),(918,1094477525801844870),(919,118209782169742),(920,626466575550026989830371754123),(921,118211527385238),(922,134704335896755),(923,837771247731761298),(924,125359426855066),(925,1121520012542247048),(926,14429667481),(927,14429659278),(928,968373985577386038),(929,84672663699510),(930,963850593868234838),(931,6715272446999947296814),(932,13023838208638473871374),(933,3514721),(934,16174735529),(935,132506252411081),(936,12322906976431257542670),(937,24181431311148993462222862),(938,123708816982164),(939,3383643),(940,73450730012249808406995078),(941,139102986076300),(942,1562817797959811164),(943,1134987379708313724),(944,10402971706),(945,1139536065151606984),(946,9150639005139001606187),(947,16980345005),(948,16980418780),(949,138555109851260),(950,136353267761230),(951,100615582810248),(952,12617900205),(953,16979976365),(954,14429937811),(955,3416445),(956,136354475982944),(957,13892796555),(958,13893066891),(959,8633918497494601515146),(960,16980418748),(961,136353804664890),(962,123709622239385),(963,12550611091),(964,1139547611231617208),(965,824241204979908742),(966,96217603424395),(967,136354475720800),(968,1139547611231699122),(969,14698602643),(970,3383631),(971,2892111),(973,16980517037),(974,12282175624),(975,783706608773414958),(976,16309330130),(977,1080962878159519856),(978,132503769112745),(979,16711983288),(980,138554573168849),(981,1794190),(982,128657558978707),(983,3121515),(984,118209245298823),(985,1761427),(986,968374534997622918),(987,102816753819802),(988,1121521663957368967),(989,1080981022584717456),(990,37783101309053563100954672),(991,9150422825756194070571),(992,120960977617083),(993,1507389),(994,16711549097),(995,109411771653769707727052827),(996,13892763783),(997,9298253516514476351638),(1000,139100771664026),(1001,1974499),(1002,1228827),(1003,12550873269),(1004,139104597278907),(1005,1657454966879428688),(1006,14020088508102268911676),(1007,1094495120404332698),(1008,13577366650333239574576),(1009,1139547611231781052),(1010,12550750362),(1011,8412710711340798935190),(1012,1103507267595632840),(1013,1026944424662982860),(1014,968389382498336903),(1015,1121521666642092236),(1016,8412728725738905714838),(1017,12550865077),(1018,9335151511563211866284),(1019,136904768684149),(1020,6789199049178161004692),(1021,75264635363109006095352008),(1022,1121515066820534441),(1023,1794198),(1024,69519986937908557633470598),(1026,995414279334830278),(1027,1482928),(1028,131953543463056),(1029,136903225057464),(1030,15100256345),(1031,1026944424327389329),(1032,1163403),(1033,9187577558973266985127),(1034,1013428677844312214),(1035,1085492869623087313),(1036,1187979),(1037,120957890101388),(1038,1094477526070509718),(1039,15101264077),(1040,14765162635),(1041,1026944424931369167),(1042,1094477526070542490),(1043,9298212975316300472413),(1044,1507501),(1045,15101296841),(1046,136905640829109),(1047,69520208325863988654358696),(1048,1499317),(1049,1094495120471548054),(1050,133605831188693),(1051,1094498968963555482),(1052,9003105606937009922230),(1053,136905573990569),(1054,120410617782426),(1055,1094498968359362743),(1056,499761),(1057,1053941280395296874),(1058,13356005721448725102666),(1059,62871522110316104501043340),(1060,1499283),(1061,12765709902292852490266),(1062,828762946549137542),(1063,13892763793),(1064,1589814654229102662),(1065,29319698112943136233275424),(1066,8486475169637231820950),(1067,616567892894588977933727752392),(1068,8597218685024632193230),(1069,1035925232752582790),(1070,2072760),(1071,139100570378413),(1072,1532088),(1073,6125901791106473233636248844894255),(1074,14429905038),(1075,133605831123122),(1076,1121524962492252266),(1077,1121514518809747640),(1078,8855364996965891448886),(1079,120410617364619),(1080,819754100107386934),(1081,118761685926023),(1082,8929264583050610270409),(1083,8412728728488557338831),(1084,1026944424528707788),(1085,564568667813847565138505597096),(1086,1441853),(1087,12617998506),(1088,84122774093878),(1089,1089990971021205705),(1090,9298280542513911234761),(1091,8486475169637500305608),(1092,1121523315305275561),(1093,1121520017039089872),(1094,8486331036855090659496),(1095,950360688727310483),(1096,1121529913046130869),(1097,9298276039463033012434),(1098,68915560876549544491491462),(1099,1139547611231781084),(1100,1089998115900416135),(1101,1532046),(1102,1531919),(1103,1058469622188753101),(1104,118211594018951),(1105,133597307232307),(1106,100065625554998),(1107,1094503916765896843),(1108,2039989),(1109,75264635363083714307678375),(1110,76171477315285562537951401),(1111,16980476124),(1112,1974445),(1113,69521536631065378811396296),(1114,12013715603),(1115,15906685155),(1116,75264635363083714307678358),(1117,1532080),(1118,1026919682966642856),(1119,1433739),(1120,136905573990583),(1121,117660429123670),(1122,139104060407995),(1123,11745280145),(1124,12282183833),(1125,133603012305034),(1126,16242229430),(1127,12550873271),(1128,1040432681274458250),(1129,1121523863249158325),(1130,8265069165717538734161),(1131,15101173905),(1132,9298280542513306984598),(1133,1040450275608019079),(1134,1035926882221416550),(1135,9187573047126564462797),(1136,309519165923766794971811274812),(1137,1116991675178483832),(1138,833266548257185912),(1139,133055941099616),(1140,16711549081),(1141,16980041909),(1143,10067517575),(1144,13355924648408021327914),(1145,1080965077316993168),(1146,1711469021860102252),(1147,13577366650333239771216),(1148,12617965721),(1149,1540145),(1150,8117522258919379107980),(1151,9298253489576172994732),(1152,8377170021389043374715695199281226),(1153,139104060285116),(1154,124806650757288),(1155,103366643761291),(1156,129205234262155),(1157,8412557571359201657000),(1158,1035937327380496551),(1159,16174776465),(1160,8929151952371149840465),(1161,1099011914909573335),(1162,1094495120471548039),(1163,1090000867967975594),(1164,1094478076094898346),(1165,98967925956720),(1166,1040450275608510665),(1167,1085492869623152852),(1168,136904500322512),(1169,1085492869623152855),(1170,111225787599529898527817745),(1171,626472622208523650349258932401),(1172,118209782104209),(1173,136901815623856),(1174,1135044011537260713),(1175,1121530463204958380),(1176,8929251052458102587560),(1177,126456051949622),(1178,1117025760575848616),(1179,927840490828922958),(1180,1139547611231748280),(1182,136904768684201),(1183,16712081577),(1184,15436529779),(1185,8633913996085943459883),(1186,1008905284121591904),(1187,819754099772031079),(1188,8486529193589024817254),(1189,1035926881885814886),(1190,8966144560948835467414),(1191,1094495120404390089),(1192,136901480038566),(1193,136904701575337),(1194,16242098231),(1195,109412398870107956040917039),(1196,1094477526070567051),(1197,1099011913835569335),(1199,103364428922973),(1200,963850594136670294),(1201,139103456174248),(1202,846761402274291851),(1203,11745312913),(1204,106390084321065885076029457),(1205,1121530463808970936),(1206,1026944424595824785),(1207,125359426830481),(1209,136905506881717),(1211,990911229328851084),(1212,1139547611231649980),(1213,136354073067610),(1214,1139544862251368629),(1216,138555109589116),(1217,37222562414920511100912505753277169711),(1218,8855364976073895190575),(1219,136353804828750),(1220,12550774929),(1221,136355549462640),(1222,981883686357368922),(1224,76471494908670757804802216),(1225,12617965737),(1226,16980041897),(1228,16711491729),(1229,9298280512273448837289),(1230,76170370100764090078830625),(1232,136355549724784),(1233,8929075414271926919334),(1234,927838841628008529),(1235,6789212565475876470904),(1237,119859452379226),(1238,626472924476817994559859818664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24920ebc46f0da9 0x126c35c869b036a 0xaa624a86b7091e 0x9aa1c6c3cd0c71) (w 0x2342211c24b119e 0x193c47944518cae 0x168e40c863489d7 0x1ca31cc20f0fe5)) (q (w 0x25dc1fd4657807a 0x95c47146b987ba 0xe461c883fe8f33 0xe2e1fd838b123d) (w 0x2c006812d12a1 0x91c4cd89a7000e 0x64c10b87a70a06 0x4f40b68304825b))) (q (q (w 0x1c00688948f9b 0x10b418747cf86ae 0x7b444681f90a32 0x64c09688f30f9e) (w 0x9bc3e683d50f4e 0x10b616b81a1042e 0x7b40fc84870a31 0x11140f34487842e)) (q (w 0x1f342168487060a 0x85c1ea826f025a 0x47a182c1a105ae 0xdaa216c1230cae) (w 0x249c23c81911216 0x11fa0c8c7810cc2 0x93412e835702c6 0x85c3d383d504de)))) (q (q (q (w 0xb5e18288eb05ae 0x77448c818d11fd 0xdae2068540860b 0x11bc4ab81b309a6) (w 0x111624d8722881b 0xa5423cc2fd0a79 0x1adc2228541930e 0x1c8c24a876b0f06)) (q (w 0x126c2a044458be6 0x1e0c22284f30dfa 0x17cc39184950ed6 0x264c32e81c11342) (w 0x9b418281b1041e 0x1972182c2d704d6 0x9ac136820f0386 0xb12182c993060a))) (q (q (w 0x13cc3b242c587a2 0x159c2df822f0552 0x126c431855d0ab6 0x58c2f9847b03a2) (w 0x1e0c39181a106da 0x8bc12b865c845f 0xb140c982410ed6 0x68416b830504ca)) (q (w 0x96c32e422f895a 0x8bc1378213100e 0xaf41e2422f860a 0xdc4117426585d6) (w 0x2642154c995045f 0x93448c826d031a 0x160413242c591d6 0xf3417e85610d5e))))) (q (q (q (q (w 0x261c14a88630be6 0x268424d81c10ece 0x9b439187790cba 0xaa416288eb016e) (w 0x8bc12f82d7045e 0xe343b44265895a 0x247a14ac419050a 0x34433811b079a)) (q (w 0x1f4c4a282950c76 0x23ac132879b0e9a 0x46e16b80b7045e 0x2098c1db0261) (w 0x6ec3cc41db8926 0x8be137826b037a 0x1c8a132c25b0ee1 0xa5608d8001093a))) (q (q (w 0xaa637881b50bf5 0x79e1ab816303cd 0x9ac0f3813d105d 0x1c6414a41e784de) (w 0x5260b9814885af 0x1b1407180970465 0x18dc26785231226 0x203428640978d2e)) (q (w 0x169422180970a4a 0x114c22e81470066 0x170c3ab85b30ba2 0x14ec0d984410b7e) (w 0x151439581a30022 0x1a5c31b84b50ac6 0x11bc26981730dbe 0x172c2064011848a)))) (q (q (q (w 0x12d412280110b76 0xe7c22e40118c6e 0x16fc2a285b30462 0x244c25386c50b96) (w 0x1f7429384cf0a0a 0x5cc23784f10022 0x4a42ac85a68023 0x150c22981b3028e)) (q (w 0x17642ef85630b66 0x5cc36980110bc6 0x23742378001016e 0x13c437b868b0dde) (w 0x101c14a81fb0362 0x83427b84b50846 0x2522008c2d7041e 0xce370826d04b6))) (q (q (w 0xca04bc25b1295 0x84c107801109e2 0x164432401185ae 0x4427886f08067) (w 0x420e89568023 0x11bc0d888e5094e 0x172c199895681c7 0x6c400081490b76)) (q (w 0x9ac137822f0482 0x1c2c381846f0d26 0x16d42df80e28253 0xcc395855d0ab6) (w 0x9b40d888e50002 0x83c10988e304b6 0x1bd434986fd0252 0xa54008870b0e06)))))) (q (q (q (q (q (w 0x13c436940118846 0x227c3f588868067 0x4f419840e3865a 0x96c0dd82688253) (w 0x6ce13281648293 0x2c400d87550fe1 0x32c4248123085a 0x12c413681950d72)) (q (w 0x1b844a5820d84b6 0x854107849709e2 0xcc14a84990426 0x405b82950e32) (w 0x16da019c0110932 0x83c10a8213041a 0x8bc0f3420d8e32 0x84c0d988e283cf))) (q (q (w 0x108c14a81e7041e 0x83436d41b38066 0x126424b8001016e 0x4401986e90366) (w 0x6d423c4011852a 0x6ce109864e8067 0x13b448289590865 0x18fc1e880cd018a)) (q (w 0x77424e87cb115a 0xcb41d840c5892a 0x14b413088da83cf 0x48c49480ff0516) (w 0x8360658775023e 0xc3440787eb1029 0x31424d820c842b 0x1e2a062c011052a)))) (q (q (q (w 0x32c424811f01d2 0x31400882951132 0x5bc261820a818b 0x228446d81570532) (w 0x47c07481230f16 0x5be06587191092 0x82e34389830da9 0x312106c91d050d)) (q (w 0x1274008829502de 0x226438840118022 0x198c05b86dc818b 0x238c278894a82df) (w 0x1d344588831045f 0x4424780110463 0x4a610981288023 0x18e413582130321))) (q (q (w 0x646008824d04da 0x125c0c2813b0589 0x2464124823b0086 0x44126819103ba) (w 0x8b44758990830b 0x1e94162824d0f4a 0x616008824d030a 0x9341368639124d)) (q (w 0x64600881850932 0x6b40bb847b1321 0x77448c84070a72 0x61424981910932) (w 0x46a0bbc011049a 0x5960bb800102ca 0x241420b863b098d 0x46a0bbc2630a66))))) (q (q (q (q (w 0x620c2c0010e32 0x46c0c2821302b6 0x56e00881650002 0x8ba0b2c259035d) (w 0x56c475877306ea 0xb120adc2310022 0x9b413589270426 0x25120c2c8eb049a)) (q (w 0x17e449a41918962 0x408d88eb018a 0x6140ad81b30022 0x316008815b092a) (w 0x6419784350c29 0x408d80c50196 0x56c24e801102b6 0x2072008c15b091e))) (q (q (w 0x1cc200cc1dd1002 0x1cc2062c23d04a6 0x35a062c0c502f2 0x161a016c0db005a) (w 0x223a06dc0f701f6 0x29426640f7814e 0x841b240a38146 0x56e00285708237)) (q (w 0x10520c2c4d910ad 0xabc18c41ad86fe 0xce02d8032835f 0xff2116c0c911dd) (w 0x30c02f422f87f2 0x8c6304870c80bf 0xfea119c8410fc1 0xfe41fd423b86fe)))) (q (q (q (w 0x98606482b88493 0x4ba145c2a706b9 0xbc41b242958302 0xb1606487c88573) (w 0x1b3a082c10501b1 0xb5e37f86ad074a 0xd92178c6430d8d 0x1a8a182c01b002e)) (q (w 0xa72186c6ab09e2 0x32c3978365060a 0xe6427a85ec8663 0x16442b1872b00b6) (w 0x1bf2199c2bd0742 0x25ea1b8c67709ea 0xcce3b683710666 0x402c89850a79))) (q (q (w 0x20642aa88110ad2 0x1a94353862f01d2 0x21043ee438d8d3e 0xe7e093861a8733) (w 0xf1627f848f0d15 0x141449b82210d55 0x6c41fa84a7134a 0x904135826d02d2)) (q (w 0x150c3bb852b0a4a 0x1af41f785990b2e 0xf4635286a70d5a 0xdc2119c23305e1) (w 0x266442142f18022 0x1f1c1d243f58962 0x10362d98757057a 0x1ddc1ccc3990fc1))))))) (q (q (q (q (q (q (w 0x10762cc85970a86 0x1ba2216c74f07f1 0x10b4370841509e2 0x9f41f4442d891e) (w 0x228c1d0443384f6 0xaf40b9819d08be 0x10d62d987570aca 0xfc2220c30500e5)) (q (w 0x110e17d805b0e92 0x47c09180e90881 0x6c440344418172 0x44192833309da) (w 0xcce203822b0002 0x3c15e81270885 0x17744c68843128a 0x24fc49b80070016))) (q (q (w 0x17c22083331152 0x123c24980011162 0x1cf4048400b891a 0x73413684b30212) (w 0xa0c16c82e10016 0x221c41a832107d2 0x123c2468489080e 0x10b421983b91162)) (q (w 0x138448785ec8017 0x76e17981da8123 0x17ec4a581cd100d 0x22c40ed809109fe) (w 0x22a44a24091927e 0xd8a0e6c93f1162 0x19b2141c005013e 0xa0c39b433389fe)))) (q (q (q (w 0xd3c26488c10a36 0x1e8410642838686 0x1e5414482e8841b 0x1f7419085d906ba) (w 0x262c1b882f911c2 0x23ec3f042e98f1e 0x151c2c782410a86 0xffc19082f50742)) (q (w 0xaf41ee83e1041a 0x1ca44c5846f0eda 0x2c1dc801105e2 0x17c130838c86c7) (w 0xe3624e800084c3 0x1a7c186876d05e6 0x5c4320840e861b 0x12943f082a502c2))) (q (q (w 0x16542df85d907da 0xbe420d846f081a 0x262c1b88243048a 0x44174878f0e52) (w 0x2c1dc8363061a 0x5c6008897a82c3 0x104c276416182c2 0xcbc0f14243828a)) (q (w 0xba624a8728848b 0x20220b0c1610022 0x44394430d9032 0x105428a851686c7) (w 0x2482207c3dd07c2 0xd421aac85706aa 0x176220dc4db0e7a 0xfe2216c7dd086a))))) (q (q (q (q (w 0xcae06583650656 0x19da222c4650d45 0x175a229c6ef09fe 0x21ac266845d813e) (w 0x1d741d2445f86c2 0x32c42a446588de 0x106c0c7860c88f3 0x10543fd418f8932)) (q (w 0x20d421385168837 0x12f40ac447b869e 0x122622382911016 0x11ec143820d081e) (w 0x63a253c415093a 0x126423580730072 0xaec15e812108a6 0xe8c1d0844501c2))) (q (q (w 0xc8411583b90eae 0x11bc3d14039897a 0x894250826510d2 0x4e4074850e895b) (w 0x9b4256849910f6 0x176429485250482 0xd7406480b10072 0x1ccc2678225044e)) (q (w 0xd54407880b054e 0xcac1ee88a907f2 0x207c1ff87a9094e 0x17c20a800b0772) (w 0x109c263403982c2 0x129e4608517064a 0x12c4113839f0bf9 0x1b54421831d1052)))) (q (q (q (w 0x178421a874b0df2 0x15d21cfc5290bb2 0x3a4392859308ca 0x9ac113835101c2) (w 0x129c267839f0482 0x413083e905c2 0x254c24e849508f6 0x22a402f822b0772)) (q (w 0x114c0c7846a84c3 0xe8422280e1057a 0x8ac1dc87570746 0x11aa0c7c4bd0642) (w 0x9b411284ad117a 0x14a4292824104d6 0xb7c170818f0bb2 0x133c1f484bd0142))) (q (q (w 0x106c1418479110e 0xe421988a904c2 0x2c11583b900be 0xffa01cc161082a) (w 0xfe4207820d0912 0x1312050c3dd07c2 0x9120c7c5170852 0x146c26284c70442)) (q (w 0xac449042619182 0xd5620a8354873f 0x11ee37884ff0cf1 0x122611287fd0f89) (w 0x282253c4ff0bd9 0x584050c49d082a 0xac41a38332895b 0x12b436283f907fe)))))) (q (q (q (q (q (w 0x12b60b080390d86 0x65411380e906a1 0x9b41358633131a 0x26ac02f87251152) (w 0x12ce01c816112a6 0x9b4132818d0b59 0x12f424489ab131a 0x106c26d8039110e)) (q (w 0xfa416982df0016 0x58421984b30506 0x56201cc4ad0456 0x26020acc51d093a) (w 0xe405081618022 0x110409386228143 0x3a440c85550c0a 0xc7402f87250ebe))) (q (q (w 0x1bfc15e89010b2a 0xee405086dd092a 0x1ab400587050d9e 0x13fc33f400b8072) (w 0x1bb437b832b0143 0x282141c00b0072 0xa0c21986f708f2 0x78a005c0390016)) (q (w 0x90c01cc32f0022 0xdfc27381450f42 0x1b5a121c00b0456 0x10b436a41d783ae) (w 0x443c742838dae 0x8940c8820a8657 0x904136826b0362 0x1b5c34f822b0506)))) (q (q (q (w 0x6f43e24191839a 0x41328945039b 0xee419588a90322 0xc8445041918d82) (w 0xa0e1d283a30b26 0x262c1d2c48f0e51 0x1d5c2ca83ed05f2 0x25ec008876d0506)) (q (w 0x47c07080e901ce 0xe6c008873f0172 0xd2421983690772 0xa0e00582430322) (w 0x22a449f88b1126d 0x266425889368737 0xe6c1e881270be2 0x252a1cdc8a90c1e))) (q (q (w 0x24fc45881db128e 0x266442341db891e 0x21f2216c91b07a3 0x16542ff84351236) (w 0x10d615e83ef0886 0x10d4093842d0bfd 0x13fc378849d0002 0x22a430e86f90cf2)) (q (w 0xc562378314885b 0x57c02485490b55 0x1e415f802308e6 0x16c03d84a9034e) (w 0x158c0da8443043a 0x16642a1859f0a96 0xfd2011c2f907da 0x49c01140499152))))) (q (q (q (q (w 0x186c02485fd0047 0x16542d98503062a 0x1f72024c2f907da 0x1274229846f081a) (w 0x165c3bb80490002 0x10b417c83ed0b2a 0x1ee10b87188093 0x22a41cd81db0092)) (q (w 0xb8416c82cf0772 0xd241f4843306d2 0x8ca024c3870322 0x16642cb85430eee) (w 0x76c36482f907da 0x1a7436383b91152 0xda40c882830092 0x19ba024c00b0486))) (q (q (w 0x1b4c03d819189fe 0x90c024849506c6 0x2664258894a80f7 0x8ce2fd821d9152) (w 0x13fc2f6887107a1 0x11ec30c80230466 0xe1c2818369088a 0x1b12011c0b71152)) (q (w 0x2dc01182838666 0xb8424c848d0002 0x12541b1807b059e 0x90c21983e905b2) (w 0x1241dc800b0692 0x12615e88448047 0xb5a03dc02302c1 0x1654090875701c2)))) (q (q (q (w 0xbe42c583ed00b2 0xee445481db0e0a 0x1ab436786ff057a 0x5bc050416186d2) (w 0x58424a86f70932 0x8c12186dd00f6 0x27c266400b8016 0x131a011c3610b42)) (q (w 0x51420987a10072 0x97c0e740398ec6 0x2c12f853300f7 0x97c17f826c82c3) (w 0x4120b0c00b02c2 0x2e414b811f055a 0x4161f283e70452 0x106400584df0816))) (q (q (w 0xa1a0b0c01102c2 0xf6c1ef80390832 0x4fc20c81768073 0xc34099416f828a) (w 0x8c12f805f020a 0x5bc246822b10e6 0x584005849904be 0x6a4230853882ef)) (q (w 0x5bc42e8105064a 0x5840bb832f04be 0x416008822b0016 0x111c2148805050d) (w 0x98c3f1840705be 0x984110890512c6 0x1e2420a85171076 0x2c115810509ae)))))))) (q (q (q (q (q (q (q (w 0x5861be8762820b 0x217403d81a90451 0xdf401c407b84be 0x2c082822b0656) (w 0x124c009807a8073 0xdec005803907d6 0x2c12f878107ce 0x137c17f4013820a)) (q (w 0x4412f826d0452 0x97c3c0837b0026 0x4e005810507ce 0x6a40f58461098d) (w 0x97c42e822909be 0x97c0b7837b0022 0x414005801307ce 0xe612f87808027))) (q (q (w 0x4c1c1800b07ca 0xd0c459400b820a 0x207408d80188027 0x1ee15e84428033) (w 0x15fa082c72d0efd 0xda41b083650642 0x55c066881c8237 0x5de225832282df)) (q (w 0x142c005848f0229 0xdfc40b83fe822b 0xbcc1e286648353 0x1a2400081a90d0e) (w 0x6460c886d2839f 0x101c41a850b039d 0x4540058493091e 0x73e2858684822b)))) (q (q (q (w 0x5620edc2f90df1 0x12f41fc84470522 0xdfc207820d082a 0x8e20acc3dd07c2) (w 0x3be39680ef025e 0xbbc17682bd03b5 0x75e0eb86dc825f 0x77410d81510409)) (q (w 0x3be07980ee83b7 0x3ce0ee8177107d 0x5de34984f50cc9 0x1edc0bc86210451) (w 0x9ac0778105047a 0x179443d40ef8496 0xf74273872107fe 0x1ba20bcc16907c2))) (q (q (w 0xa640bc867309ea 0x92c136826b01de 0x3be008849d02ee 0x1a1c00082f302ed) (w 0x2c077849d0a16 0x12c43ca861681df 0x5a43f084750b7e 0x22a4136826b0362)) (q (w 0x18920bcc68105f2 0x96c3de84751332 0x445481790482 0x1a1c15e82f9093a) (w 0x1a0434686950d1e 0x73c0ac83b90a16 0x3be08a800b01de 0x1a1c17a84e707fd))))) (q (q (q (q (w 0x163c2a180bb094a 0xaf4237843b0742 0x1a5434786930d16 0xee434486810d1a) (w 0x5e607587b08177 0x454005850b0175 0x101c41a88930642 0x192a05dc17101de)) (q (w 0x146c28b873703fe 0x176429284cf098e 0xc8419783a10eae 0xee41bf83f908be) (w 0x83627f866482e3 0x40a4837508e9 0x83410b889105e6 0xaf423781710d0e))) (q (q (w 0x1a3434a868f0d16 0x142c20386890d02 0x2ec07781150016 0x1a2a05dc00b039e) (w 0x45633280ef89fe 0x2c05d8011092a 0x5e42aa823e82e3 0x5e605d817f01d6)) (q (w 0x256a0b8c50b02e1 0x4520bfc343069e 0x8360ac81cf8016 0x63423584090471) (w 0xd5443d82c9032e 0x1224484826d1242 0x8340bc824b0352 0x5641f083dd0176)))) (q (q (q (w 0x5660b8837f082a 0xfe40ac839f068d 0x5660b8837f082a 0x5e644384bd0835) (w 0x142c05d8495039d 0x33414a846a8353 0x6600c81790652 0x11a448c81091049)) (q (w 0xb7c219801901e6 0xfa4246849905a6 0x56424a81a902fe 0x200cc0bb02e2) (w 0x6434382f30932 0x2ec00581590352 0x2ee00581768033 0xf9426880bf01dd))) (q (q (w 0x6405d84d707ce 0x142c00586650d12 0x2fe0b482788177 0x2462066c9051359) (w 0x5ea021c2010086 0x4405d40ef84a6 0x94c0ed890481e7 0x5bc0998043049e)) (q (w 0x135c4ad832f0b3a 0x1e2422582068087 0x10c20380ef0436 0x135c2ce81dd12b6) (w 0x10ac24c84068087 0x2dc00088b9093a 0x8dc46081610d0e 0x135c0218689042e)))))) (q (q (q (q (q (w 0x2c00c80bb01e6 0x13d427d87068017 0x10e277867c8033 0xe9a05dc0190cf6) (w 0x113449e40ef81c2 0x566110833481e7 0x269a0b0c76904e1 0x5c0ad416f83b2)) (q (w 0x7ec24d88cc82b7 0x5de0fc893082e3 0x374479808111d1 0x89c1c380b90e7e) (w 0x19ac4a981a101bb 0x644aa8387044e 0x5da0bcc1fb119a 0x254c474826b0376))) (q (q (w 0x89c28d81fb119a 0x400c8955070e 0x220a0bbc6e702f2 0xffc3b18179879a) (w 0x15ca0bdc6e707f6 0x204409180c90186 0x21a0bfc05912aa 0x15cc02681c100ba)) (q (w 0xbc0ac80c31262 0x21d41438319042a 0x207c1ff87250912 0x7ec46686e706fe) (w 0x644aa817702e2 0xfec15783c8805f 0xd420acc3ff02f6 0x1bea0bdc0ed0f26)))) (q (q (q (w 0xefc22182bd092a 0x5ec365802f0db2 0x197c300826d032a 0x24c413284b104b6) (w 0x23343738709125a 0x5dc0b886a903f6 0x6445489550946 0xaf40b9875282f7)) (q (w 0x79436586910343 0x63432f89110bd6 0x24c43b985f9032a 0x1bec13682250362) (w 0x5ec24a825f10ba 0x7ec46686e71152 0x640bf81710d52 0xdfc0ac802e82e3))) (q (q (w 0x644aa84a30dce 0x26642588930805f 0x1b6409386011152 0x643738171005e) (w 0x660bb861f03f6 0x233400c848f0e01 0x4c491401983f6 0x22143738309102e)) (q (w 0x123c35a837f046e 0x123c35a837f07fe 0x8441b7851a8027 0x13ac126812c805f) (w 0x3fc2c44159842e 0xa740528021066e 0x215c1a285d30662 0xd9400986e70e66))))) (q (q (q (q (w 0x6433d80cb06c2 0xdfc1ff86b506fe 0xf422840218d6a 0x19ec10b811f0246) (w 0x10da0b8c0210032 0x5de22488890536 0x9bc201881902b1 0x3042b9821707aa)) (q (w 0x4c3738171018e 0x4401080190cf6 0xfc2009c0190cf6 0x8d2010c2f7077a) (w 0x81c0d281ef10be 0x2dc00082090a7e 0x19ec10b80130db2 0x127435a40c18032))) (q (q (w 0x1b6405b838c82b3 0x5c600c867b0026 0x113c28c80cb0181 0x128c0b886b50706) (w 0x5c600c867b042e 0x4104814f0181 0x85c00986d9016e 0x128c06580190cf6)) (q (w 0x56400c867b1182 0x4c36c80b70002 0x5c2060c0190cf6 0x2dc00080c1039a) (w 0x4c36c80190cf6 0x64008867a8183 0x562060c0c102b3 0x30438081bf0a12)))) (q (q (q (w 0x6433d80b70002 0x14d2009c0130db2 0x21408b401983ea 0x12c074810e8183) (w 0x11dc12f8902821f 0x5c62bd82ea82b3 0x14d20bbc15102ed 0xb4c164417b83e2)) (q (w 0x63607083a282ff 0xff20d4c497080d 0x3ec06241bb901e 0x91c3eb826a818b) (w 0x71c45d41bf8906 0x120c4c481bf0c62 0x18440598960837f 0x1da059c1bf0d62))) (q (q (w 0xf401f88c90fca 0x184429780b30e8a 0x23e2059c1bf0d62 0x5403b876f0206) (w 0x2d408f812301d6 0x6fc35886110166 0x3ac15b889a8167 0x7361ea8010816b)) (q (w 0x13a20e7c0b500ee 0x48c0e788c30426 0xc05a80770ca6 0xfdc3dd8098816b) (w 0x1ac00889210a3a 0x1d14408803d006a 0x6fc359879d1092 0x5ac3a680b50166))))))) (q (q (q (q (q (q (w 0x230c109826f02da 0x22f443f40b3839a 0x2cc03b86b30442 0x736136826b02d2) (w 0x2d43c389070e89 0x1acc11488bd00ee 0x9b413581690166 0x2ac06741cd839a)) (q (w 0x73410f86bb023e 0x1dc05a81bf04d6 0x2cc03b824b0166 0x9fc1fc838a8157) (w 0x1adc28086768167 0x33e0f888d2816b 0x1da072c22101c9 0xbe41f940778a16))) (q (q (w 0x50427187f4837f 0x25ac180866a839b 0x76e036856a839f 0x85c1ea812d04dd) (w 0x79615a844e825b 0x1a0a0b8c1710951 0x235c19c41f98de6 0x31c098420187f2)) (q (w 0x7740e781f8818f 0x8dc0ff849303aa 0x73e3be80c68263 0x7fc0ea829f0c75) (w 0x12820fcc0c701f6 0x4c4096824d02fa 0xc0fc817701f6 0x32c0ee814d018e)))) (q (q (q (w 0x4c60ff81cf0f4e 0x4c40c087d10259 0x1b5a063c0c701f6 0x23207dc56911aa) (w 0xd5a026c003009a 0x2482046c163017e 0x4b2098c6690ba6 0x1a6a096c3d5049a)) (q (w 0x127c35185b109fa 0x22e429f81530e6a 0x4410b8209040e 0x4410b8148829b) (w 0x22ac416893682a7 0x54c0088217029e 0xebc18783d482a7 0x254404f82170f4e))) (q (q (w 0x85c0a9826f0022 0x53624f814d0022 0x85c24d885b04dd 0x268a00ec01d0022) (w 0x71c0e083d502de 0x254410b850304de 0x9040ce85da82a7 0x54c00841778d0e)) (q (w 0x60626b82fe82fb 0x5dc36e81d70bd1 0x9044a881d1016e 0x19620bbc011092e) (w 0x24820e7c5290772 0x122c2ea87e105ea 0xdfc0e785df0a86 0x1bdc27e86be839f))))) (q (q (q (q (w 0x126c0bb837f039e 0x125c28c8939099e 0x9044d181b102da 0xf5413788f30912) (w 0x85c3d3801d02fa 0x269a00ec0010022 0x140c13781630326 0x81c10483d503da)) (q (w 0x7600e8011042e 0x23ca0bbc25f07a9 0x1a8a0bec26f02c6 0x12fc21b869b09fa) (w 0x82428c801f06fe 0x5f44d1816d0912 0x1a7c10b83d511e6 0x53400080b7003a))) (q (q (w 0x7e00885090022 0x85c00f817d12a1 0x24da00fc14d0022 0x9bc1b681931062) (w 0x53400e801f07aa 0x59a00ec011042e 0x25cc0728951056a 0x124400e401f83b2)) (q (w 0x121c0e18936829b 0x85c3a683d504de 0x760a6801d0022 0x83c31f84950c79) (w 0x720a6c16503aa 0x10bc0b3401d8846 0x2544063820882cb 0x13120b3c217018f)))) (q (q (q (w 0xa0426e417d89ae 0x13609d804c839f 0x612096c12d02a5 0x19cc098415384fa) (w 0x61617e83a88263 0x6120a9c28502a5 0x8dc048418580b6 0x88c10f80068123)) (q (w 0x3e414c813283a3 0xcb42e4894d06ce 0x1b9c005853083ab 0xd420ebc419082e) (w 0x3844af41d9806a 0x2320eec3a70742 0x23609e8011042e 0x85c22489390365))) (q (q (w 0x11fc10241b38022 0x85c2818627134e 0x6cc04641ed8022 0x5961558164811b) (w 0x7b20d9c05b0bfd 0x9bc1ea81931062 0x232a0fcc011042e 0xfe400882171042)) (q (w 0x2c41c785030c4e 0x147c1c4813d013e 0x58c10487cd12a2 0x7e4244821704de) (w 0x5de00881770022 0xf520fcc5090021 0x23447581ed04ba 0x312046c1f90022)))))) (q (q (q (q (q (w 0x31c0b185030c4e 0x23400881f9042e 0x18d405b879e818b 0x22f42728157018a) (w 0x189c0bb81ab029a 0x85c06381630a06 0x23412681f90022 0x24241d6817e818b)) (q (w 0x231406284a1122e 0x7b43e88919032e 0x58c0d5814d117a 0x7e404680c7049a) (w 0x140c313801d05ce 0x1ac2046c011042e 0x80c1b380c589fa 0xd2c446890d0982))) (q (q (w 0x2dc36981410276 0x204c0bb808d0002 0x692063c011042e 0x85c281888d02de) (w 0x9ba0a6c08d0022 0x85c063814d02c6 0x4410b828f0022 0x4410b828e818f)) (q (w 0x5941b388e6829b 0x2dc10181df11b2 0x3dc04681770002 0x18d42de8011042e) (w 0x2dc063814d02ae 0x5dc00882170002 0x146207bc499018f 0x4a40f7802f03ca)))) (q (q (q (w 0x12740468217084a 0x440b38951018e 0x9440c3892a805f 0x140c31384e901ee) (w 0xbc00f8167042e 0x213400880c7093a 0x85c4a88209013e 0x5240f6402f8022)) (q (w 0x53c0088217003e 0x7e063849d005e 0x23400f882d0695 0x4424e82171026) (w 0x204a00fc0c7005e 0x81c10485b10e6a 0x85c00e82e70196 0xbe00f80030022))) (q (q (w 0x405b80c50da5 0x7c0bb80e90aaa 0x42017c423005e 0x125410540c5825a) (w 0x1b7406280c78e1e 0xb9c00080b70dae 0xbc0468177003a 0xbc24e801102ce)) (q (w 0x7417380c6818b 0x405b86dd0dae 0x23401780c502aa 0x140c313889502ee) (w 0x240018011042e 0xbc0628151003e 0x121c1ea40038846 0x7e40e181c903da))))) (q (q (q (q (w 0x1322001c0030022 0x13640c7401188ba 0x7e25385fa803b 0xbe19781e10999) (w 0x1bda046c0410599 0x1f6c13440a18142 0x66c44b40b78a6e 0xb2c17540c592f2)) (q (w 0xc03b40c788b2 0xa1c23e85368197 0xc4c10040f787ca 0x1fac4b641299242) (w 0x20ea096c8d710f2 0x97c114414989ae 0x7d40bd414d8006 0x5463ef800a829f))) (q (q (w 0x332002c0050eb1 0x1e240a4841503e2 0x20e428d414992f2 0x55e19688a082ab) (w 0xec20a4c0c50291 0xcb418b82d105b2 0x7dc0894163929e 0x596004804b0162)) (q (w 0x59e07682b70f55 0x1540cf82df0225 0x32406185868227 0x3e407f85ce82df) (w 0x21ba0bbc94d03aa 0x5dc0b780fd065a 0x4c39484f50dd2 0x7ec280807709f6)))) (q (q (q (w 0x5fe00583fa82f7 0x161a0c3c1fb05d1 0x5ba0c7c0e901ce 0x140403b81231022) (w 0x1a4a0cbc4f503f6 0x31c0d0846d118a 0x6ec30182fd036a 0x1aac0058001057a)) (q (w 0x1dc0e7849b093a 0x25ec37487290a02 0x61c37e81fb02f6 0x4c0cb805909ea) (w 0x23120cdc4a309f6 0xaf417c80c708da 0x140403b86ab0016 0x5ec4bd84fb0026))) (q (q (w 0x16427a81870dfa 0x7ec0cd878f032e 0x1ac06d8104833f 0x4c0cf807100de) (w 0x65c0c384f509f6 0x5bc20f858680e3 0x47a06dc06f00d6 0x1a4036816f031e)) (q (w 0x15f42da88f10f7e 0x66c3c780710796 0x36c35582bd00b2 0x140403b8729032e) (w 0x25ec27a81870dfa 0x13ec00981fb02f6 0x161c051811e80e3 0x1c420084f502de))))))))) (q (q (q (q (q (q (q (q (w 0x4c0fd850100ee 0x11543a9410589f6 0x417e81b502e2 0x174034818f8c06) (w 0x1840c7406980b2 0x1c40348105093a 0x36c35582bd00b2 0x13ec0098729032e)) (q (w 0x61c37e850100ee 0x7ec0bd897b09ea 0x1c4247898a80e3 0xe92038c1fb0e52) (w 0xbc349410583f6 0x16d442283150802 0xd9c14482ef0afa 0x40b78587065e))) (q (q (w 0x164032806100ba 0x65c06d86ab057a 0x1dc27d80130e52 0x25ec0c386fd0a02) (w 0x7ec038898102f6 0xbe27a81050e06 0x9cc032c7d5074d 0xa342c382770126)) (q (w 0x155c2d488f700da 0x5bc2c685bf0002 0x6e40da85a50a9a 0x51c034857d0f2a) (w 0xbf4063875102e2 0x1c0c237802f0c06 0xaf40388981020a 0x65c02c80db0d56)))) (q (q (q (w 0x5ec4bd81870dfa 0x1dc27f84f50e52 0x13ec00981fb0a02 0xbd444580fa80d3) (w 0xefc08d858a80e3 0x24e0fd850100ee 0x1b543f0849d0e1d 0x128c03884ff0da6)) (q (w 0x13ec009839d0016 0x7ec280807705ce 0xbac3ca85bf0476 0xe7400584a300e2) (w 0x1dc17384fb0026 0x31e04981fb0a02 0x1dc1b0832100c9 0x1b4a032c1fb0a02))) (q (q (w 0x1dc27f837f092a 0x31c04981fb0a02 0x15f42c6806500d2 0x2c251807105d6) (w 0xb9c27d8013073a 0x7ec280807700d2 0x5241fd86dc80cb 0x5c2049c4fb0026)) (q (w 0x1274063c46d0e1e 0xdfc36e86d3112e 0x128c03884ff0126 0x13ec009839d0016) (w 0x7ec280807705ce 0x267412f89788127 0xda41c383b50b16 0xb9c27d80130016))))) (q (q (q (q (w 0x36e0fd850100ee 0xb9424a808d0249 0x40da817108da 0x1d7c070878d00a2) (w 0xa641488287074e 0x18143768321064e 0x5241b083650dee 0xfac18d80db00be)) (q (w 0x163427f80650126 0x128c03882eb0afa 0x13ec009839d0016 0x140403b806905ce) (w 0x57c0d3405183f6 0x2032c1b50956 0x3a42d780650aaa 0xc7419e83730ade))) (q (q (w 0x188c093871f0042 0x181437586990ebe 0x158c27a80db0292 0x1e542df85950b06) (w 0x2c251807105d6 0xb9c27d8013073a 0x860fd850100ee 0x24e27f849d0ded)) (q (w 0x36e24e837f0da5 0x1dc27f80930292 0x13ec00981fb0a02 0x225c1bf80c68127) (w 0x1c427d80130292 0x140403b82e70946 0x8ec36e40c783f6 0x2c0108093018e)))) (q (q (q (w 0xb9c27d8013073a 0x860fd850100ee 0x1c3c3f084950da9 0x1c411d84ff0da6) (w 0x140403b82e70946 0x1274369409383f6 0x24c27f83fb018f 0x1c417587950b7e)) (q (w 0x140403b82e70946 0x13fc04980db03f6 0x1c417587950b7e 0x140403b82e70946) (w 0x49c007409383f6 0x36e06180c906a6 0x6d403282a50955 0x17ec24a85fc80cb))) (q (q (w 0x36c2aa800100ca 0x15442a981470092 0xcec04a82730b0a 0x162c18e83a101c2) (w 0x8404983bf1096 0x14406480b90186 0x16342da85950b7e 0x160c2be87950ac6)) (q (w 0x13d4251807105d6 0xb9c005806909fe 0x7ec2808077073a 0x8a010c4fb0026) (w 0x1b841e983830fa6 0x1ca427f822b065a 0x7ec2808077091e 0x146a024c4fb0026)))))) (q (q (q (q (q (w 0x124400540118022 0x4c28080770092 0xd82024c1fb09f6 0x4619384d90022) (w 0x55426d80f31295 0x8ac27d80130fa6 0x13fc24781fb0e52 0x196093809080a3)) (q (w 0xa0c1df82bd08e2 0x12443518321065a 0x1bdc1c3861906d2 0x13ec009837902c2) (w 0x140403b83830092 0x123422984ff0e52 0x12038c48f03f6 0x162d084cd013e))) (q (q (w 0x140403b87d300e2 0x123c11584fb0026 0x8ca038c49103f6 0x1c43694091824e) (w 0x12428080771116 0x13fc24781fb0e52 0x19430c405180a2 0x23a2032c1fb0e52)) (q (w 0x22c402840938386 0x256193888680a3 0x4161bf88170622 0x25613e83790129) (w 0x252a08dc28b110d 0x1944b980f30126 0x1ca427d801309fe 0x1234229406583f6)))) (q (q (q (w 0x16543ab83a1057a 0x46c190806507e2 0x1240a486f7077e 0x41436982f50d46) (w 0x13ec00987290922 0x1b84028850100ee 0x1c424784ff03f6 0x1b8402881050da6)) (q (w 0x123c394849109fe 0x140403b84fb0026 0x58c141404983f6 0x41404a818b0092) (w 0x1ca4370849100a2 0x140403b84ff091e 0x12627d801303f6 0x134416183d703cd))) (q (q (w 0x1420384ff0dc2 0x4c1158729065a 0x7ec280807709f6 0x229c02f856c80a3) (w 0x142038051122a 0x140403b832d0456 0x13fc27d801303f6 0xcb40d48022800b)) (q (w 0xb041e981e68047 0x14011838309a2 0x1dc37087290456 0x13ec00981fb0a02) (w 0x2c408b400589fe 0x9ac4a58227032a 0x25a011c26d0912 0x25402f80230912))))) (q (q (q (q (w 0x140403b80050016 0x13ec00984db09fe 0x8a028c1fb0e52 0x252c42c825b065e) (w 0x2544b9883b0a2e 0x1dc002800b00a2 0x1ca427d80130a02 0x1e2011c4ff03f6)) (q (w 0xaa402d82e5008e 0x3d400088b708ce 0xc6c1cc84530932 0x4c005821d0466) (w 0x152c37084d109f6 0x165c3bb85990a86 0xa0c1df83ed0b3e 0x11ec17c8369000a))) (q (q (w 0xdfc36986a30092 0x140403b87290046 0x14a2023c4ff03f6 0x11c26785130f86) (w 0xefc1f685970eee 0xbe41b480050506 0x1b4c351804908f6 0x1dc394802306fe)) (q (w 0x11e27f81fb0a02 0x13fc1bf80910da5 0x1dc39483870c32 0x912028c1fb0a02) (w 0x10e40be84c7019e 0x11b423b81e9080e 0x28444b897909ae 0x13443698051008e)))) (q (q (q (w 0x2c011836906fe 0x4c28080770d46 0x12423d822b09f6 0x13fc37081fb0e52) (w 0xcbc0314023800a 0x11e26b817d098e 0x101c23b83e5112d 0x13ec009822b008e)) (q (w 0x140403b84d10706 0x7ec39484ff0dc2 0x18c1f2897880c7 0x1b8428080770706) (w 0x1ca427d801309fe 0x6a40aa406383f6 0x8c115806300cb 0x1ca427d801309ae))) (q (q (w 0x174c1ff406383f6 0x4a038c37f02a6 0x1ca411584fb00ca 0x1cda032c02303f6) (w 0x9041ca84c5065e 0x101c23787dd098e 0x150c3bb849708a6 0x1441f785990b2e)) (q (w 0x1b4c1df806506d2 0x4c280807700e2 0x12423d822b09f6 0x1414186e10e52) (w 0x18c37b802303f6 0x19c0cc406589fe 0x8944a581c104da 0x8c02483f10e2a))))))) (q (q (q (q (q (q (w 0x13ec009806509b6 0x1414183bf0e52 0x13fc03186f703f6 0x13fc048861880e3) (w 0x89c03cc1fb0e52 0x147403881fb0e52 0x14942f0874b0e52 0xa0c1ff86d3077e)) (q (w 0x19426781fb000a 0x1c627f80630dee 0x11bc048c49708a5 0x12423d80710127) (w 0x13fc03186f70046 0x24c23d407183f6 0x18c37b80230092 0x9ba049c1fb09fe))) (q (q (w 0x14942ef85430702 0x133c024847b0126 0x1ca403885110872 0x1414183bf00ca) (w 0x13fc03186f703f6 0x1c41ff86d280e3 0x864048407189fe 0xfc4048c5970eee)) (q (w 0xbd4267804908f6 0x1c42e986d3077e 0x4c394806509b2 0xa0c01186e109f6) (w 0x18c37b81fb000a 0xae439f409389fe 0x1b4c04980790172 0x140403b80710ba6)))) (q (q (q (w 0x136401184ff0dc2 0x4c0fd872900ca 0x2441f7407189f6 0xdfc02886d3077e) (w 0x194267807106d2 0xa0c01180630dee 0x13fc23d8729000a 0x1240fd850100ee)) (q (w 0x2c40058820800b 0x134426d8133107a 0x46419284c90b42 0x3241ac8379070e) (w 0x204409940238186 0x30c06483590b42 0x1a4002849b0046 0x1dc27d80130456))) (q (q (w 0x132a011c1fb0a02 0x514209841903c6 0x1dc1ac80c30046 0x13ec00981fb0a02) (w 0xefc1cc40238456 0x165c37685430eee 0x6fc17c81d70b32 0x1b8c3728913131a)) (q (w 0x4fc20c81430d42 0x78c2634051828a 0x8c115811f01ce 0x18e0fd84fb0026) (w 0x121417280830635 0x9bc046825b020e 0x144c08f812304d6 0x13441bf806309ae))))) (q (q (q (q (w 0x125402881770016 0x126c011804906d2 0x140403b800500d2 0x22a427d801303f6) (w 0x15440d405180d2 0x12f4058892f00ab 0x3942188367065e 0x754268800b084e)) (q (w 0x126c01180510826 0xe1c00284fb0026 0x140403b806906f2 0x3f4099402383f6) (w 0x5dc41e80c90186 0x25e2028c413065a 0x30c0db4047808e 0xcb42e780f90f42))) (q (q (w 0x12c44cc894480c7 0xcc2fb88a900cb 0x1a7c00580470dba 0x12436b80010936) (w 0x8ac00280630daa 0xdfc01184fb0026 0x7ec280807700d2 0x12038c005093a)) (q (w 0x1942fb4079893a 0x19634f86d50066 0x1b7426b80c5125d 0x421380e500ca) (w 0x126c028800b00f2 0x1427d801300e2 0x1b4426880490dae 0x140403b837f0046)))) (q (q (q (w 0x1424a806903f6 0x13602e804c8047 0x116c0e9812b06d5 0x151427d84ff02e6) (w 0x1962df85b30b96 0x1344143801d06b9 0x1c61328474803b 0x432041c43f0269)) (q (w 0x3b439c408d83e6 0x24e237833e8123 0xc6204ac1d90241 0x25e16c81af02f2) (w 0x206411687b30c0d 0x43c1a681648143 0x171400940c581d2 0x1f7c27d8012819f))) (q (q (w 0x1eac07686070082 0xc30581670f26 0x19b403d864681cb 0x19dc2f686690cde) (w 0xf7440b892080f7 0x195400b807281cf 0x5e001811f0242 0xc22e88b50e6d)) (q (w 0x3e60c0801281e7 0x732082c4df12f9 0x21c4326410f846e 0x181a08bc0030cd2) (w 0x64c47e411b824e 0x7043664125832a 0x7f40d1412b931a 0xc542dd85630a8a)))))) (q (q (q (q (q (w 0x20443af862f01c2 0x32c3d9856b0242 0x4d60b980590a02 0x11d20a3c50100ed) (w 0x6c4095889d026a 0x71c48d8843022e 0x4ae02c87ab0382 0x68a09ac1b30d4d)) (q (w 0x172c03285630296 0x207c43c406582e6 0x3ee17a80fb06fe 0x227434080650fc2) (w 0x50c0d886a50d5a 0x140403b81350312 0x13ec00981810006 0x1640a08117032e))) (q (q (w 0x52e0e181930382 0x1f84032850b0bdd 0x16c2fe860501f6 0x1dc00981810296) (w 0xc280819709f6 0x6240a180590362 0x4d40a081170326 0x7a032c1c10386)) (q (w 0x704032805b092a 0x125422240fb8006 0x196001806501f6 0x1a9435681270125) (w 0x4d42f8869f0c1e 0xdfc1c384951272 0x5a40e481c706d2 0x24e0d8895302da)))) (q (q (q (w 0x1dc04988a9126d 0x19a4222876d0a02 0xf1a049c0650006 0x1a42f68121045a) (w 0x16400188a90e4e 0x5fa07dc09300b6 0x252c4a2806306fe 0xc0e389050a16)) (q (w 0xdfc4a9414b80ca 0x52c088801f0bee 0x1a427f805b00ca 0x45c28080770126) (w 0x23d20a5c00301f6 0x1f8423785c10eee 0x4d42fe84cf0c0a 0x125428c89390ad2))) (q (q (w 0x7c0b681690392 0x16c03281b10222 0x3ec08b809300d2 0x4aa049c14b0006) (w 0x18c0058495008e 0x71c482850b1296 0x13fc03480770126 0xc07d81170a02)) (q (w 0x22a408b404780ca 0x11c00980bb09f6 0xcb400940478006 0x24e263801280cb) (w 0x4a07dc4c90025 0x12d419b4111880a 0x4ae26b8012822f 0x4a09ac1e10025))))) (q (q (q (q (w 0x20dc009414b8fbe 0x556449801282a7 0x4a0afc8970025 0x20d4009416191be) (w 0x596386801282c7 0x4a0b4c4b5055d 0x173c00940318062 0x5ce2e6801282db)) (q (w 0xeaa07ac0f50025 0x1e440094177896a 0x5ee13a801282f3 0x4a0bfc9150025) (w 0x1f8c00941819226 0x62625a892c830f 0x4a0c5c94f0025 0x12d448b418f929a))) (q (q (w 0x38e07180128327 0x4a0adc4b502b5 0x12d405d40a38146 0x2e00580128177) (w 0x4a0cac1e70025 0x17c00941978462 0x2fe05f801280bf 0x4a0bec17d0025)) (q (w 0x334009419992e6 0x5460a88012819b 0x4a031c0630025 0x524009401d803a) (w 0x4600880128293 0x4a0cdc8330025 0x55c009405180a2 0x25e25a809682af)))) (q (q (q (w 0x31a009c1050025 0x1ed431540c789fe 0x67e11685a2820b 0xf1c1b382991281) (w 0x13e403b417782ee 0x2620bbc1770343 0x2ea0d1c28705ba 0x3240d041a58712)) (q (w 0x48c0ad81a08357 0x19cc04883c70356 0x20ac1fe81a50346 0x10a0d2c7850ce6) (w 0x19cc0d287131242 0x6ae270826c834b 0x206431541af9332 0x1c9c0d9c22d0f66))) (q (q (w 0x21c40dcc8a9036f 0x49c2f6825f04da 0x6ec1f1866e8377 0x236c1e341bb8c16) (w 0x1d0c33a80b9070a 0x19f427984f100ee 0xf940dd885d044e 0x6443841bb8ce6)) (q (w 0x6ec12f885d04da 0x7d406a814c8033 0xfec29a87550a26 0x1d9c28341c384be) (w 0x70c33741c78c16 0x17b40dd81c7024e 0x14d20e1c85d0032 0x97c41583fb0fd2)))))))) (q (q (q (q (q (q (w 0x19bc09381c6839b 0x19cc42e81c3039a 0x6600c85ed0376 0x21c20ddc88101ad) (w 0x12c0dd81c3815a 0x99a044c089011e 0x21402581bb0216 0x30412b88708097)) (q (w 0x70c33980df0e26 0x12e044804b010e 0x18602e80610c55 0x1740dd40858152) (w 0x12e02580850096 0x12e02584b10a0d 0xa1c315803f0225 0x19cc08680af0152))) (q (q (w 0x2b4151405d89c2 0xac1e3805d0822 0x1f40408029004a 0xa4270402b8096) (w 0x259444040298096 0x941e3811d01a2 0x96014802b0096 0x1204410816b0375)) (q (w 0x141a014c26b09c2 0x5c2014c02902ea 0x19da015c46f057a 0x17633a804b892a) (w 0x16c0da84f10056 0x141c33e82650c8e 0xacc33680df0e76 0x19e418d8319079e)))) (q (q (q (w 0x942f680190cfe 0xb64339871305ea 0x141a015c6690052 0xc5c15980df1162) (w 0x1c4c012802b0166 0xae01482d90ce6 0x22c420885790901 0x1ac440407d895e)) (q (w 0xacc21980d90f56 0x1f416c8019063e 0xac41186730e26 0xae01480250ce6) (w 0x18aa03ec3e10721 0x20638e83c70ef6 0xcc02e40858a5e 0x72433c805d89fa))) (q (q (w 0x92c24080878cca 0x1d0c01a810d09c2 0x22fc07488110c8e 0x21433480190cfe) (w 0xe5a044c0250bda 0x153c11381770016 0x5421980d701b2 0x18ac08f81230ffe)) (q (w 0x14bc04280891102 0x19cc014802b00fa 0x236c03b40158032 0x19f4278867509e6) (w 0x18ac135822701aa 0x47c00a81030152 0x21c27040299102 0x34c135886104de))))) (q (q (q (q (w 0x3a4323811f0e86 0x6433f8029117e 0x19a400a80250bda 0x5600a80a90102) (w 0x1c9a012c673045d 0xa6339812d0252 0xae33984e70e4d 0xe64025c04b0e51)) (q (w 0x17642df80190cfe 0x247c1a080fa80fb 0x14a4267807d0cf2 0x69400c867f0ce6) (w 0x1f62ec83fd05ea 0x1f1401589230e4d 0x206339826d09c2 0x23dc3f084d30105))) (q (q (w 0x1ca424a867708de 0x176403e83c30782 0x199c31486710b7e 0x19fc33980910cda) (w 0xbd433e815d0032 0x1642b5407d87fa 0x126c0d18057078e 0x1e5424a872706ee)) (q (w 0x19e4278807d0cea 0x20ac1fe82f50102 0x1994079867d0056 0x904270824b0f8a) (w 0x244336826d04de 0xae33980150bda 0x19f4278849b0ce9 0x6433f80330cd2)))) (q (q (q (w 0x6f433286470096 0x19e411484e10496 0xa42f6802b0af2 0x174323404b802a) (w 0x104407581bd0cca 0x1dc09281a30262 0x24841bf838907f2 0x15e433c804b071e)) (q (w 0x19cc01485ed0056 0xae00a80190cfe 0xffc025c1690491 0x157c00582e280bb) (w 0x125433a83fb079e 0x64015867300ba 0x86415887f680bb 0x17041dc83f90eee))) (q (q (w 0x1f617a87e107f6 0x6c433f805d0cee 0xac339801907fe 0x6407386788033) (w 0x66015867307f6 0x13bc0de800b002d 0xc1c11484e10212 0xffc33e83f9079e)) (q (w 0x19cc00c896f07f6 0x1c9a00bc02b002a 0xf3c18384ef0016 0x19cc1fd83ff07f2) (w 0xae01580198cfa 0xac13687c509c1 0x6bc0db4017802e 0x19bc09385ed10e2)))))) (q (w 0x5e00a860b002e 0x95c13582210085 0x6e400b402b802e 0x182c09385ed0087) (w 0x5ea00ac66f002a 0x12dc0fa81eb0056 0x2b802e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,183),(2,15435522103),(3,1026919682631073927),(5,995415378846400626),(6,1026919682631073939),(7,657604719695413264),(8,9187451444438664429682),(9,1139542662825025650),(10,123157516566561),(11,100067638165537),(12,1117016417143013430),(14,616563963442885808728456102002),(15,126456052187152),(16,43525498880158310414606350),(17,119300971487264),(18,1013424278790914102),(20,123707273125942),(21,100067302621217),(22,55616786497414924738887814),(23,16644186167),(24,8080646800015688802418),(25,37783101309046414865981457),(27,8117486230121823240336),(28,2072805),(33,100065289355297),(35,113261576314895),(36,16173719607),(37,76171514141214769959018611),(38,792728652374745227),(39,990887036113289355),(40,69823841890960828628648050),(42,120960037789844),(43,827014676003959742973000204302),(47,118761685409906),(48,819735406262214710),(49,69823804997472679934476402),(50,120410953375858),(52,2031671),(56,837768498482839610),(59,14362787926),(60,11744534583),(61,38884462676264130780145822292454588448),(62,5050884559977227357052002355732528),(70,846778446919188620),(72,15302664411),(73,134155586650226),(74,6936786504320315179147),(75,5050914270538354700687120524247155),(76,990908476590063756),(80,118207701721112),(81,124255217016946),(85,14362001441),(90,128657223237738),(91,111230510447942465569562704),(93,16644489331),(95,76473745650164368942637170),(98,990911225234858123),(99,123157047148599),(101,1753174),(102,76473745596093685287944306),(103,1017933926738837618),(109,7932780074412939157537),(110,9187559530827103928473),(113,4766935778193287563827619626025074),(114,120410952892440),(115,1121528813669064925),(119,1558330689328922698),(120,8080493644638378311734),(122,9187577556224219463794),(123,9335137994165783691452),(124,76473745650166568704155762),(128,1058466323049701515),(130,968354193495605302),(135,1139547610627408053),(136,129208120270962),(138,126456320933946),(139,981901281160478835),(141,45944568216195854193926161),(149,139104933027954),(150,125359426822289),(151,827016490425324027076103684110),(152,9187491975183962062902),(153,124804368777350),(154,102816350888050),(155,92918531571846),(156,95117554827398),(163,14362787895),(164,1139547609688113266),(165,986406529451376754),(166,139104865386648),(167,139102986379445),(168,8154429267762761384050),(169,1017933926604423282),(170,9298276030116244635762),(171,986406525491798130),(172,16980467917),(173,981902925864427635),(175,1139547610761887858),(176,9187491979034468393074),(177,124259646742642),(178,986407080079966322),(179,1794183),(182,68312389450507019835555954),(183,1117010915222438008),(185,1017933926738862194),(188,1139547610090455154),(190,1139547610090717298),(191,986407080079450226),(192,1099002568590942322),(193,837765199746654346),(194,4169432591649756012561),(195,1139547610761625714),(196,1135044010798555251),(197,986406529921523826),(198,1558330689396105298),(199,8412701704137785655410),(200,126458871070816),(201,1062978718233084019),(202,990912328974811250),(203,571997215002210520882378014834),(204,136903694655602),(205,986407080079573106),(206,11585037196439035723823),(207,1008924523830059104),(208,14362787955),(209,68916889240304328551645336),(210,1013429225384730678),(212,15436898511),(213,100067370663990),(214,136904567431383),(217,118209714987062),(223,12987016787981637378080),(226,8892357563211104788625),(229,15369650290),(232,1026922431410020487),(237,14429839495),(238,12765993652708876894282),(278,14429593735),(283,16980582641),(296,1026919682966675591),(306,1433773),(336,16980386008),(354,14430101639),(376,16644915306),(386,118761685377159),(394,896306371543924372040243961903),(398,12987016787981905813536),(402,102266796662930),(424,6936786504320315179148),(440,136355146809450),(466,16644972726),(477,125357010518155),(483,100065961099318),(489,125359158419656),(508,125359426871496),(515,15705358563),(520,819754099772031030),(522,16711983320),(526,13023964328121953124432),(542,8412728729038447386839),(545,29319845682389375690997777),(549,119861331779735),(553,128658296979562),(555,1589821252104241226),(561,15436791990),(562,309520072839559989372977274906),(570,837768498281513018),(576,11812544665),(580,16711876777),(599,1482905),(600,1417361),(603,1507509),(616,1121521666105204940),(618,118761685926041),(624,103916064014390),(627,1026944424931434711),(645,187),(663,1253523),(673,3481969),(674,3547451),(687,1121521666642125007),(689,3547439),(693,14429569159),(694,1035908187906162790),(699,8265109701964690702432),(710,3416411),(713,1053922586415644778),(717,3023201),(729,3383659),(732,1026919682631098536),(739,9298140877039728304144),(750,810742502202212376),(764,16979959953),(784,12416549017),(789,819735405792378934),(790,837749804301860922),(791,927821796849270862),(793,981864992377716826),(794,1008886590141939808),(797,1026919683100868776),(802,1135006073687965820),(804,15369625702),(808,16980336842),(813,1695883),(905,125359158403281),(907,139103993299117),(909,995415378779332754),(912,8412683683694915035271),(914,127008090284167),(915,16644751542),(916,16644882614),(917,11142315338119512449038),(926,14429667481),(927,14429659278),(928,968373985577386038),(931,6715272446999947296814),(933,3514721),(938,123708816982164),(939,3383643),(941,139102986076300),(943,1134987379708313724),(944,10402971706),(947,16980345005),(953,16979976365),(962,123709622239385),(969,14698602643),(970,3383631),(971,2892111),(977,1080962878159519856),(981,1794190),(982,128657558978707),(983,3121515),(985,1761427),(988,1121521663957368967),(992,120960977617083),(994,16711549097),(996,13892763783),(1001,1974499),(1004,139104597278907),(1006,14020088508102268911676),(1008,13577366650333239574576),(1010,12550750362),(1011,8412710711340798935190),(1014,968389382498336903),(1015,1121521666642092236),(1020,6789199049178161004692),(1027,1482928),(1032,1163403),(1035,1085492869623087313),(1036,1187979),(1040,14765162635),(1043,9298212975316300472413),(1045,15101296841),(1054,120410617782426),(1057,1053941280395296874),(1058,13356005721448725102666),(1063,13892763793),(1064,1589814654229102662),(1065,29319698112943136233275424),(1070,2072760),(1078,8855364996965891448886),(1083,8412728728488557338831),(1084,1026944424528707788),(1085,564568667813847565138505597096),(1104,118211594018951),(1106,100065625554998),(1108,2039989),(1111,16980476124),(1112,1974445),(1115,15906685155),(1119,1433739),(1123,11745280145),(1133,1040450275608019079),(1144,13355924648408021327914),(1145,1080965077316993168),(1154,124806650757288),(1168,136904500322512),(1172,118209782104209),(1175,1121530463204958380),(1177,126456051949622),(1179,927840490828922958),(1184,15436529779),(1185,8633913996085943459883),(1189,1035926881885814886),(1193,136904701575337),(1201,139103456174248),(1203,11745312913),(1204,106390084321065885076029457),(1228,16711491729),(1230,76170370100764090078830625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xac43d88790e4d 0x1d54021803707ba 0x95c45484b703e6 0x5c0a0813d0ce6) (w 0x5600b8807002a 0x21e200bc87707f5 0x5c1fc83e1060e 0xae3398727002f)) (q (w 0x19cc01281190345 0x19cc27383670e82 0xde393837706fa 0xaf408f858d01dd) (w 0x125402b86770afa 0x9409182f500b2 0xc84032844b0cda 0x6940158669006e))) (q (q (w 0x96393837d0e52 0xd6c39482991149 0x643c28727004a 0x9443dc826e8033) (w 0xcc32388a904ca 0x199423184950cee 0x26433983c701d6 0x4c433c815f0cfe)) (q (w 0x1c4c18582db05ba 0xe4c1bf87ef0712 0x6449080290bda 0x127432340258ce6) (w 0x125433b807d036a 0xa8433f80290bda 0x24841fd80e70cf2 0x19d400c80250ce6)))) (q (q (q (w 0x157c005807709fa 0x64048802507f6 0xa8402540258ce6 0x644908025034a) (w 0xf3c00540198ce6 0x48c06d8634804b 0x30c2bb40298ad6 0x28c04f818e8057)) (q (w 0x1ca201bc16d019e 0x19441e867309a2 0x17b40e2808a8087 0x19cc17c82fb0cf2) (w 0x12c42883f08097 0x64337404b802a 0x19a4020803b0096 0xc43158289055a))) (q (q (w 0x62c021817f02ca 0x20f414383b90576 0x1940a983b30296 0xdc067813502e6) (w 0x1f02018c673080e 0xee339803700ca 0x65c31581010061 0x19441e84d102fe)) (q (w 0x19cc01b80cf026a 0x19cc07f80368063 0xc41ec81548087 0xec021816300ca) (w 0xbe424686788063 0x101c071866f10a6 0xa2414982990cd2 0x19cc00a83670fda))))) (q (q (q (q (w 0x65415d803100ca 0x3c4064817f06d2 0x1940ca83b3008a 0x10e33983d30077) (w 0x211439481110ced 0xf6433c84010cfe 0x6fc2ca85b30062 0xda4334843d0cde)) (q (w 0xec0218383002a 0x412022c6790ce6 0x54404e80c901fa 0x9ec3f380450576) (w 0x19cc01d80650086 0x4ca021c0310fa6 0x126c0d440458186 0x18aa021c0310086))) (q (q (w 0x66c0bf809d01fa 0xb1c022404b8086 0x5fc018804b0296 0xf4a022c0430336) (w 0x59401884070522 0x11401d86730086 0x2ec26880768063 0x22ba01dc67309f2)) (q (w 0x1944021c3e705aa 0x15a022c67f0076 0xbec02d83f30f2e 0x544a0849b0cd2) (w 0x12e33f81590c8e 0x15e33c848f1281 0x1760d2866f05f2 0x24ca03bc49b1281)))) (q (q (q (w 0x17403ec6690936 0x10c0c1819280bb 0x10e1f384770e2e 0x12e40ce824103b9) (w 0x250c15e88f10976 0x19a406280430cee 0x15143ab85b300ee 0x1741f9859f0b2a)) (q (w 0xe1c02585ed00a6 0x1994022866d0176 0x694337801506d2 0xec33f83e70c8e) (w 0x150c05b40438342 0x5417c81bf0b32 0x1f64289807d0cfe 0x9ec14080f70cf2))) (q (q (w 0xda40d2866f0ce6 0x19fc1f3804304aa 0x250201dc0bb0076 0x6240d54043892a) (w 0x19dc2a187e10362 0xbe40df80430b32 0x250402b80770cd2 0x694337801506d2)) (q (w 0xee05d803b0a42 0x1ecc082404583b6 0x68401d8045117e 0x116280866e8077) (w 0x1aca013c02701ad 0xee418e404b835a 0xaf422b83ec80a7 0x1b8c17c83bf06d2)))))) (q (q (q (q (q (w 0x3d435086c3082a 0x1ba432483210302 0x13d427f81cb0d66 0x106420984fb0a02) (w 0xe432280030ce6 0x1b940a28143027e 0xc27f86728073 0x50c09f848f1296)) (q (w 0x1a201cc039028a 0xc33985010096 0x45201cc0390da2 0x166c4b4404b800a) (w 0xeea02bc3030fc2 0x45c005405d8072 0x1f601c812c80ef 0x205a040c0390e41))) (q (q (w 0xe400640838072 0x1e01c8006801b 0x18ea042c03909a1 0xe43dc40878072) (w 0x22e01c85b88113 0xfe2047c039032d 0xe40e840918072 0x27601c80cc8133)) (q (w 0x68a00ec0390039 0xe400b409f8072 0xde01c8036802f 0x1a1c00180490cdd) (w 0xc063866e8073 0x324061875e8147 0x2b63d989288153 0x2be1dc8149104d)))) (q (q (q (w 0x12a059c3e70eb5 0xc270404b83f6 0x3060018324816f 0x1c6a061c259021d) (w 0x2404a407780ee 0x250401b84628013 0x31608d800e812b 0x8b43af83bf0c65)) (q (w 0x31e3d985c71032 0x32600180690029 0xedc01b80410265 0x3b43d581670a16) (w 0x3363c980650006 0x33e42e814f0299 0x34600780db0f91 0x12008c3790021))) (q (q (w 0x196c06840058936 0x1d8409040d18f66 0x344033822d000a 0x19e0938003002a) (w 0x22c23a80eb0fc9 0x3244cc88a90962 0x9b403f83508117 0x1f743d7831480ff)) (q (w 0x12424a87a30b26 0x33431980c70096 0x90412f875f09f6 0x4844b3800100fe) (w 0x22a44cc84b10456 0x1fe11687b31032 0x164c23284cf0125 0x12543d1875f018e))))) (q (q (q (q (w 0x13ec0258049013a 0x22a448280870456 0x3b4024c7b30c66 0x206449b807f01c2) (w 0xc00a88a90962 0x26641168067024e 0x36a043c0c90116 0x17fa045c1231022)) (q (w 0x17f415e8021091e 0x7c06684950bea 0x22c02c800309f6 0xc00a80870be2) (w 0x5200fc067024e 0x22010c00309f6 0x1774062825b007a 0x22c3d98489060a))) (q (q (w 0x16600f88a90142 0x19e32d806f0189 0xfb42ca87570745 0x41c0598613133a) (w 0x47c190826b01c2 0x31406d88a10112 0x214058882100aa 0x22a402c836906f2)) (q (w 0xbec07280210016 0x1ecc04580670c1e 0x1a400f80a10bce 0x67a00fc003002a) (w 0x1f2431a40218f66 0x1663d9865b0056 0xac01a808d0011 0x97c42e811f0242)))) (q (q (q (w 0x3e400580ce806b 0x1b4c24a815b0072 0x16412f826d09fe 0xe401986d680cf) (w 0x64201cc6870daa 0x19c36e8039092a 0x18d4014806d0002 0x5407580ed01d2)) (q (w 0x842fb87b30006 0xa600f80590d3e 0xc00a84ff0da5 0x842fb8039092a) (w 0x22fc00080350dba 0x1a7c014811f0056 0xfc3f2801f00b2 0xa408f81210056))) (q (q (w 0xa603e801f803e 0x20ac1fe8377013d 0x1ac020815107f6 0x13ec00f80e90242) (w 0x1a2015c003002a 0x13bc0b7403586fe 0x1dc153809706be 0x24401283cf0106)) (q (w 0xd41fd83ff07ba 0x5401587b3002e 0x5e014801f0006 0x2f404c8027000d) (w 0x1cc0ab800a800f 0x120411187f8803f 0x18b2006c09b001a 0x8b403a80e10092))))))) (q (q (q (q (q (q (w 0x123c06e402580d2 0x4dc27f80690ada 0x8b439e803d001a 0x12c405c88c70e7e) (w 0x23cc06a8054804f 0x6c04088b10276 0x1cf401e8027003e 0xc1403680b90f92)) (q (w 0x40c135401b8e7e 0x1cf400d80070132 0x9ac081802c800f 0x3409b86210037) (w 0x9c39e873f007a 0x5400b80070172 0x14bc09c400d8006 0xc00a8007001a))) (q (q (w 0x5c39e873f007a 0x342578016801b 0x36001801509f6 0x5e01789990049) (w 0x1605680050c55 0x266403f80630049 0x1d4017804b09f6 0x2b431580b90266)) (q (w 0x1ecc31680050c5e 0x162588819045a 0x213c07680170c5d 0x18ac2588005023e) (w 0x8b43d98819015a 0x1a040118668800b 0x7e00180b4802f 0x2942c94025801a)))) (q (q (q (w 0x135439e88db007a 0xdc41c3873f0172 0x9e0018453016a 0xa6001849d08a5) (w 0xae001849b08a5 0x21400e827d011d 0x8c028808e803b 0x114c01b801109f6)) (q (w 0x7c285868d09f6 0xb60018677004a 0xbe001848f08a5 0x4600880b1009d) (w 0x11c02d804d0bf9 0x63400840358d4a 0x4bc144835d0642 0x16543ca8757006a))) (q (q (w 0x6641f888430b26 0x2bc4a9872500be 0xbe4285868d0046 0x114c005802f0df2) (w 0xc33b802509f6 0x1a940148001004e 0xb400f86c70056 0x17407480088023)) (q (w 0x4600882f08013 0x7e12e80f904d9 0x7603281610039 0x9611380b704d5) (w 0x302008c0110da9 0x9e0bc817d014e 0x252014c49b0095 0x1ecc315402b880e))))) (q (q (q (q (w 0xc23182c50cb6 0xbe0da8056805b 0xb6014849b0059 0xd642e8223019d) (w 0x61c4b180bf0f89 0x32a01bc027116e 0x125402540218042 0x109c00f892e807b)) (q (w 0x7e013812b006e 0x9e01e84fb00d2 0x13ec06685010195 0x2e4003801a807f) (w 0x1e45482270e7a 0xbc2f881c10099 0x449b80dd0c5e 0x664244805f0e4a))) (q (q (w 0x1ab434e801700f2 0x12c00186810d4e 0x1a00bc5010196 0x236a003c3870912) (w 0x1a54054875f0046 0x6e28080cb0096 0xbe342802f0bdd 0x8c0198725001d)) (q (w 0x1404065804b005e 0x403c8070801f 0x3e004801b001e 0x8c000802f0d29) (w 0x3c3e28953037a 0x1ecc00288a90096 0x2007c5010196 0x1e415e83bf0886)))) (q (q (q (w 0x1a3c38286c90bfe 0x32c0028007001e 0xfc03480170a02 0xf400884fb005a) (w 0x1140104005804e 0x1b7400080390bee 0x9c00280a30d3e 0x1601e802d0006)) (q (w 0x16002848f0095 0x18aa003c0030085 0x2601287b30012 0x1ca2007c03108c5) (w 0x3a00bc003006e 0x69a007c003092a 0x6140da805b0842 0x6c0d985ec8037))) (q (q (w 0x12642cf80010ac6 0x19b41df8463063a 0x19d400b867f001e 0x19bc33c8007092a) (w 0xc002802d0cd2 0x14c3b34007891a 0x11c39585610e96 0x17b41368001036a)) (q (w 0x10442fc825d0ee6 0x250405d80c312a6 0x19a433786650cf2 0x6001803b0022) (w 0x1c00082370175 0x6001802d000a 0x62445487250011 0x250427c80bb0196)))))) (q (q (q (w 0xc00280010076 0x1d9c01a84108003 0x13cc06580310016 0xc009801f0cfa) (w 0x18401985ec8013 0x1eb43d581670e8e 0xc72007c0030cd2 0x3c33683bf083a)) (q (w 0x19e443680090cfe 0xc334866f0cca 0x8dc1d240098022 0xaa007c0090006) (w 0x6cc03d4011891e 0xefc247849308c6 0x3c33f80110cda 0x19bc00380010012))) (q (q (w 0x6001802d000a 0x161bf800b07f5 0x4280800d0155 0x1c00a8000800f) (w 0x740a340018006 0x1a4025800309f6 0x140a340078002 0xc014800709f6)) (q (w 0x400c800100d2 0x50b0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h78 h79 h96 h97 h111 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1375,Z2488,Z3915⟩,⟨Z385,(R u98 Z1739 98),Z2795,Z4053⟩,⟨Z664,Z2028,(R u63 (R u59 Z3037 59) 63),Z4162⟩,⟨Z1069,Z2256,Z3686,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1433 96),(R u59 Z2603 59),Z3938⟩,⟨(R u65 Z447 65),(R u34 Z1801 34),(R u119 Z2855 119),Z4107⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2064,Z3177,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1129,(R (R Z2297 u47 47) u61 61),Z3765,Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2665,Z4013⟩,⟨(R u79 Z550 79),Z1880,Z2948,Z4124⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3328,(R u82 Z910 82)⟩,⟨(R u96 Z1222 96),Z2335,Z3827,(R u96 Z1222 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1545 78),(R u119 Z2727 119),Z4032⟩,⟨Z618,(R u98 Z1949 98),Z3003,Z4142⟩,⟨(R u18 Z983 18),(R (R Z2219 u111 111) u123 123),Z3542,(R u18 Z983 18)⟩,⟨Z1280,(R u78 Z2370 78),Z3878,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1392 u95 95) u123 123),(R Z2538 u97 97),Z3922⟩,⟨(R Z401 u80 80),Z1746,Z2804,Z4058⟩,⟨(R u78 Z707 78),Z2045,(R u59 Z3079 59),Z4166⟩,⟨Z1076,Z2261,Z3706,Z1076⟩⟩,⟨⟨Z184,Z1444,Z2623,Z3983⟩,⟨(R u78 Z486 78),(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),Z4111⟩,⟨(R u18 (R u1 Z833 1) 18),Z2094,(R (R Z3200 u61 61) u64 64),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2307,Z3793,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z272 u2 2) u14 14),(R u96 Z1528 96),Z2682,Z4018⟩,⟨(R u79 Z556 79),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),Z4129⟩,⟨Z917,(R u98 Z2154 98),Z3373,Z917⟩,⟨(R u96 Z1226 96),Z2356,Z3831,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z340 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u119 Z2739 119),Z4038⟩,⟨(R u79 (R u78 Z646 78) 79),(R (R Z1979 u47 47) u55 55),Z3015,Z4150⟩,⟨(R u82 Z1007 82),Z2223,Z3594,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),Z2376,Z3899,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨(R Z405 u80 80),Z1780,(R u127 (R u119 Z2840 119) 127),Z4062⟩,⟨(R (R u78 Z720 78) u80 80),Z2054,Z3112,(R (R u78 Z720 78) u80 80)⟩,⟨(R u82 Z1109 82),Z2267,Z3741,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),(R u119 Z2632 119),Z3996⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),(R u119 Z2892 119),Z4115⟩,⟨(R u82 (R u65 Z864 65) 82),Z2109,(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R Z2323 u111 111) u125 125),Z3800,Z1182⟩⟩,⟨⟨(R u78 Z282 78),(R u78 Z1534 78),Z2697,Z4024⟩,⟨Z593,(R u98 Z1932 98),Z2972,Z4134⟩,⟨Z952,(R u98 Z2161 98),Z3493,Z952⟩,⟨Z1235,Z2361,Z3860,Z1235⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1663 1) 34),Z2756,Z4042⟩,⟨(R u78 Z651 78),Z1991,(R u63 (R u59 Z3023 59) 63),Z4154⟩,⟨(R u82 Z1012 82),Z2233,Z3632,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),(R (R Z2459 u47 47) u64 64),Z3906,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨(R u65 Z434 65),Z1792,(R u127 (R u119 Z2847 119) 127),Z4101⟩,⟨(R u79 Z761 79),Z2060,(R (R Z3119 u123 123) u128 128),(R u79 Z761 79)⟩,⟨(R u82 Z1119 82),Z2271,Z3761,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1495 u95 95) u125 125),Z2647,Z4006⟩,⟨(R u79 Z545 79),(R u98 Z1841 98),(R u59 Z2926 59),Z4120⟩,⟨(R u82 Z902 82),Z2117,Z3319,(R u82 Z902 82)⟩,⟨Z1201,Z2329,Z3808,Z1201⟩⟩,⟨⟨Z300,(R u96 Z1539 96),(R (R Z2721 u55 55) u61 61),Z4028⟩,⟨(R Z613 u80 80),(R u98 Z1942 98),Z2994,Z4138⟩,⟨Z964,Z2200,Z3506,Z964⟩,⟨Z1265,(R u78 Z2365 78),Z3873,Z1265⟩⟩,⟨⟨Z377,(R u34 (R Z1729 u2 2) 34),Z2788,Z4046⟩,⟨(R u79 Z657 79),Z2019,(R u63 (R u59 Z3030 59) 63),Z4158⟩,⟨Z1057,Z2252,Z3651,Z1057⟩,⟨(R u82 Z1332 82),(R (R Z2482 u111 111) u128 128),Z3911,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,Z2512,Z3916⟩,⟨Z389,(R u98 Z1740 98),Z2799,Z4054⟩,⟨(R u78 Z703 78),Z2031,Z3071,Z4163⟩,⟨Z1070,Z2257,Z3688,Z1070⟩⟩,⟨⟨Z159,(R u96 Z1437 96),(R u59 Z2608 59),Z3939⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),Z2859,Z4108⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2083,Z3196,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3771,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1507,Z2671,Z4014⟩,⟨(R u79 Z551 79),Z1886,Z2958,Z4126⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3335,(R u82 Z912 82)⟩,⟨(R u96 Z1223 96),Z2337,Z3828,(R u96 Z1223 96)⟩⟩,⟨⟨Z333,(R u78 Z1546 78),(R u119 Z2729 119),Z4033⟩,⟨Z637,(R u98 Z1950 98),Z3004,Z4144⟩,⟨(R u82 Z997 82),(R Z2220 u123 123),Z3543,(R u82 Z997 82)⟩,⟨Z1282,(R u78 Z2371 78),Z3879,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1393 u95 95) u123 123),(R Z2539 u97 97),Z3923⟩,⟨Z402,Z1751,Z2805,Z4059⟩,⟨(R u78 Z714 78),Z2051,Z3085,Z4167⟩,⟨(R u18 Z1087 18),Z2262,Z3733,(R u18 Z1087 18)⟩⟩,⟨⟨Z185,Z1447,(R u119 Z2626 119),Z3984⟩,⟨(R u78 Z491 78),(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),Z2096,(R (R Z3201 u61 61) u64 64),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1162 119),Z2309,Z3794,(R u119 Z1162 119)⟩⟩,⟨⟨(R u78 Z275 78),(R u96 (R u78 Z1529 78) 96),Z2690,Z4020⟩,⟨(R u79 Z557 79),(R Z1901 u97 97),(R Z2962 u123 123),Z4130⟩,⟨Z922,(R u98 Z2157 98),Z3399,Z922⟩,⟨Z1227,Z2357,Z3832,Z1227⟩⟩,⟨⟨(R u79 Z341 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2751 u125 125),Z4039⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1982 u47 47) u55 55),Z3016,Z4151⟩,⟨(R u82 Z1008 82),Z2224,Z3596,(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),Z2435,Z3900,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1425 96),(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z406,Z1781,(R u127 (R u119 Z2841 119) 127),Z4063⟩,⟨(R (R u78 Z721 78) u80 80),Z2055,Z3113,(R (R u78 Z721 78) u80 80)⟩,⟨(R u82 Z1113 82),Z2268,Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1473 u31 31) u61 61),(R u119 Z2633 119),Z3998⟩,⟨(R u79 Z539 79),(R u98 Z1838 98),(R Z2911 u128 128),Z4117⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,(R (R Z2325 u111 111) u125 125),Z3801,Z1189⟩⟩,⟨⟨(R u78 Z288 78),Z1535,Z2699,Z4025⟩,⟨Z594,(R u98 Z1936 98),Z2978,Z4135⟩,⟨Z960,Z2170,Z3495,Z960⟩,⟨Z1236,(R u78 Z2362 78),Z3861,Z1236⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1668 1) 34),Z2768,Z4043⟩,⟨(R u78 Z652 78),(R u119 Z1996 119),(R u63 (R u59 Z3024 59) 63),Z4155⟩,⟨Z1038,Z2241,Z3633,Z1038⟩,⟨(R u82 Z1328 82),(R (R Z2460 u47 47) u64 64),Z3907,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,Z2594,Z3935⟩,⟨(R u65 Z437 65),(R Z1794 u97 97),(R u127 (R u119 Z2849 119) 127),Z4103⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2061,(R (R Z3120 u123 123) u128 128),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1120 82),Z2275,Z3762,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1496 u95 95) u125 125),Z2652,Z4008⟩,⟨Z546,Z1852,(R u59 Z2927 59),Z4121⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3323,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),Z2330,Z3809,(R u96 Z1210 96)⟩⟩,⟨⟨Z310,(R u96 (R u78 Z1540 78) 96),(R (R Z2722 u55 55) u61 61),Z4029⟩,⟨(R Z614 u80 80),(R u98 Z1943 98),Z2995,Z4139⟩,⟨Z966,Z2205,Z3536,Z966⟩,⟨Z1273,Z2367,Z3874,Z1273⟩⟩,⟨⟨Z378,(R u98 Z1735 98),Z2789,Z4047⟩,⟨(R u79 Z658 79),Z2020,(R u63 (R u59 Z3031 59) 63),Z4159⟩,⟨Z1058,Z2253,Z3680,Z1058⟩,⟨Z1341,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3912,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u95 95) u123 123),Z2525,Z3917⟩,⟨Z395,(R u98 Z1742 98),Z2801,Z4055⟩,⟨(R u78 Z704 78),Z2039,(R u59 Z3073 59),Z4164⟩,⟨Z1072,Z2258,Z3703,Z1072⟩⟩,⟨⟨Z172,(R u96 Z1438 96),(R u59 Z2614 59),Z3981⟩,⟨(R u65 Z450 65),(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64),Z4109⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2088,(R (R Z3198 u61 61) u64 64),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3773,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1509,Z2678,Z4016⟩,⟨Z554,Z1887,(R (R Z2959 u123 123) u125 125),Z4127⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3339,(R u82 Z914 82)⟩,⟨Z1224,Z2341,Z3829,Z1224⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1643 96),(R u119 Z2730 119),Z4034⟩,⟨Z638,Z1955,Z3007,Z4146⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3589,(R u82 Z998 82)⟩,⟨Z1285,(R u78 Z2374 78),Z3881,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨(R Z403 u80 80),Z1770,(R u127 (R u119 Z2834 119) 127),Z4060⟩,⟨(R (R u78 Z718 78) u80 80),Z2052,(R Z3097 u64 64),(R (R u78 Z718 78) u80 80)⟩,⟨(R u82 Z1103 82),Z2265,Z3735,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1455,(R u119 Z2627 119),Z3986⟩,⟨(R u78 Z497 78),(R u98 Z1829 98),(R u119 Z2889 119),Z4113⟩,⟨(R u82 (R u65 Z859 65) 82),Z2102,Z3222,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1168 119),Z2311,Z3797,(R u119 Z1168 119)⟩⟩,⟨⟨Z276,(R u96 Z1530 96),Z2691,Z4022⟩,⟨Z558,(R Z1904 u97 97),(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z941,(R u98 Z2158 98),Z3488,Z941⟩,⟨(R u96 Z1228 96),Z2358,Z3847,(R u96 Z1228 96)⟩⟩,⟨⟨(R u79 Z343 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2753,Z4040⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1983 u47 47) u55 55),Z3017,Z4152⟩,⟨(R u82 Z1009 82),Z2229,Z3613,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3901,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1426 96),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨(R u1 Z424 1),Z1789,(R u127 (R u119 Z2843 119) 127),Z4064⟩,⟨(R u78 Z722 78),Z2056,Z3117,(R u78 Z722 78)⟩,⟨(R u82 Z1114 82),Z2269,Z3758,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1478,(R u119 Z2639 119),Z4000⟩,⟨(R u79 Z543 79),(R u98 Z1839 98),Z2912,Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1192,(R (R Z2326 u111 111) u125 125),Z3803,Z1192⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1536 78),Z2707,Z4026⟩,⟨Z607,(R u98 Z1937 98),Z2989,Z4136⟩,⟨Z961,(R u59 Z2178 59),Z3496,Z961⟩,⟨Z1262,Z2363,Z3866,Z1262⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),Z2782,Z4044⟩,⟨(R u78 Z653 78),Z2011,(R u63 (R u59 Z3025 59) 63),Z4156⟩,⟨Z1043,Z2242,Z3639,Z1043⟩,⟨(R u82 Z1329 82),(R Z2461 u64 64),Z3908,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,(R u59 Z2596 59),Z3936⟩,⟨(R u65 Z443 65),(R Z1795 u97 97),(R u127 (R u119 Z2850 119) 127),Z4104⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2062,(R (R Z3122 u123 123) u128 128),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1121 82),Z2276,Z3763,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),Z2653,Z4010⟩,⟨Z547,Z1866,Z2946,Z4122⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3325,(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),Z2331,Z3823,(R u96 Z1213 96)⟩⟩,⟨⟨(R u79 Z328 79),(R u96 Z1541 96),(R (R Z2724 u55 55) u61 61),Z4030⟩,⟨(R Z616 u80 80),(R u98 Z1944 98),Z2997,Z4140⟩,⟨Z970,(R (R Z2217 u111 111) u123 123),Z3538,Z970⟩,⟨Z1274,(R u78 Z2368 78),Z3875,Z1274⟩⟩,⟨⟨Z380,(R u98 Z1736 98),Z2793,Z4048⟩,⟨(R u79 Z659 79),Z2021,(R u63 (R u59 Z3035 59) 63),Z4160⟩,⟨Z1063,Z2254,Z3682,Z1063⟩,⟨(R u59 Z1356 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3913,(R u59 Z1356 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1390 u95 95) u123 123),(R Z2537 u97 97),Z3921⟩,⟨(R Z400 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z4056⟩,⟨(R u78 Z705 78),Z2042,(R u59 Z3074 59),Z4165⟩,⟨Z1074,Z2259,Z3704,Z1074⟩⟩,⟨⟨Z175,(R u96 Z1439 96),(R u119 Z2621 119),Z3982⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z4110⟩,⟨Z795,Z2093,(R (R Z3199 u61 61) u64 64),Z795⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3774,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z247,(R u96 Z1527 96),Z2681,Z4017⟩,⟨(R u79 Z555 79),Z1898,(R (R Z2960 u123 123) u125 125),Z4128⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2152 98),Z3341,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1225 96),Z2343,Z3830,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u119 Z2738 119),Z4036⟩,⟨(R u79 (R u78 Z645 78) 79),Z1958,Z3013,Z4148⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3591,(R u82 Z1000 82)⟩,⟨Z1286,(R u78 Z2375 78),Z3895,Z1286⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1421 96),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨(R Z404 u80 80),Z1777,(R u127 (R u119 Z2837 119) 127),Z4061⟩,⟨(R (R u78 Z719 78) u80 80),Z2053,Z3111,(R (R u78 Z719 78) u80 80)⟩,⟨(R u82 Z1107 82),Z2266,Z3738,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1469 u31 31) u61 61),Z2630,Z3994⟩,⟨(R u78 Z498 78),(R u98 Z1836 98),(R u119 Z2891 119),Z4114⟩,⟨(R u82 (R u65 Z862 65) 82),Z2106,Z3223,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2320,Z3799,(R Z1176 u95 95)⟩⟩,⟨⟨(R u78 Z281 78),Z1533,Z2696,Z4023⟩,⟨Z562,Z1905,Z2965,Z4132⟩,⟨Z948,(R u98 Z2160 98),Z3489,Z948⟩,⟨Z1231,(R u78 Z2359 78),Z3848,Z1231⟩⟩,⟨⟨(R u79 Z344 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2755,Z4041⟩,⟨(R u78 Z650 78),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63),Z4153⟩,⟨(R u82 Z1011 82),Z2230,Z3620,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R (R Z2458 u47 47) u64 64),Z3902,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1427 96),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R u1 Z426 1),Z1790,(R u127 (R u119 Z2846 119) 127),Z4091⟩,⟨(R (R u78 Z723 78) u80 80),Z2059,(R (R Z3118 u123 123) u128 128),(R (R u78 Z723 78) u80 80)⟩,⟨(R u82 Z1115 82),Z2270,Z3759,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1479,(R Z2644 u123 123),Z4005⟩,⟨(R u79 Z544 79),(R u98 Z1840 98),(R u59 Z2914 59),Z4119⟩,⟨(R u82 Z901 82),(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128),(R u82 Z901 82)⟩,⟨Z1198,(R (R Z2328 u111 111) u125 125),Z3806,Z1198⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u78 Z1538 78) 96),Z2710,Z4027⟩,⟨(R Z612 u80 80),(R u98 Z1938 98),Z2992,Z4137⟩,⟨Z963,(R u59 Z2184 59),Z3498,Z963⟩,⟨Z1264,(R u78 Z2364 78),Z3868,Z1264⟩⟩,⟨⟨Z362,(R u34 Z1720 34),Z2787,Z4045⟩,⟨(R u79 Z656 79),Z2013,(R u63 (R u59 Z3029 59) 63),Z4157⟩,⟨Z1051,Z2250,Z3644,Z1051⟩,⟨(R u82 Z1331 82),Z2472,Z3909,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1432 96),(R u59 Z2602 59),Z3937⟩,⟨(R u65 Z446 65),Z1799,(R u127 (R u119 Z2852 119) 127),Z4105⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2063,(R Z3123 u128 128),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1126,Z2285,Z3764,Z1126⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2664,Z4012⟩,⟨Z548,Z1867,Z2947,Z4123⟩,⟨(R u82 Z909 82),(R u34 Z2131 34),Z3327,(R u82 Z909 82)⟩,⟨(R u96 Z1217 96),Z2332,Z3826,(R u96 Z1217 96)⟩⟩,⟨⟨Z330,(R u96 (R u78 Z1542 78) 96),(R (R Z2726 u55 55) u61 61),Z4031⟩,⟨(R Z617 u80 80),(R u98 Z1948 98),Z2998,Z4141⟩,⟨(R u18 Z974 18),(R Z2218 u111 111),Z3540,(R u18 Z974 18)⟩,⟨Z1277,Z2369,Z3877,Z1277⟩⟩,⟨⟨Z382,(R u98 Z1737 98),Z2794,Z4049⟩,⟨(R u79 Z660 79),Z2025,(R u63 (R u59 Z3036 59) 63),Z4161⟩,⟨Z1064,Z2255,Z3684,Z1064⟩,⟨Z1370,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3914,Z1370⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
