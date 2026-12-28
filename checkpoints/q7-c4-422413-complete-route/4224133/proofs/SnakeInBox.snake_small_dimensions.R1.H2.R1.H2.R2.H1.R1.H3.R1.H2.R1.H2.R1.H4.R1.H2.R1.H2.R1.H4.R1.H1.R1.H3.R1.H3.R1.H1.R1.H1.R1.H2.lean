import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2073597 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483035194) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849681) (lf 136903762026649) (lf 1007727)) (node (node (lf 82209907429036952849072140) (lf 16644874360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 66524279136309) (lf 1908841) (lf 3260741)) (node (lf 12684845205) (lf 1540272) (lf 7584211047) (lf 3539313)) (node (lf 32438747504683) (lf 44535523139655) (lf 139104664330421) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 100617462112403) (lf 68725987057755) (lf 3326211)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 128108608430249) (lf 3359063)) (node (lf 1368227) (lf 1630279) (lf 111225898279995991730552880) (lf 3187075)) (node (lf 8633859947400709554314) (lf 62128917192781) (lf 66528440393833) (lf 1335392))) (node (node (node (lf 5033287691) (lf 786518) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 106994141352965631956762658) (lf 3260709)) (node (lf 10256632912558071889926) (lf 103916399648923) (lf 130307900334283) (lf 3490145)) (node (lf 56628540203047) (lf 99135754527527676485877768) (lf 111830139851395719213367378) (lf 10939924496)) (node (lf 15906250925) (lf 133604958691475) (lf 8389615731) (lf 102266258800686))) (node (node (node (lf 43431850270727) (lf 16912449626) (lf 43431850270727) (lf 43431850270727)) (lf 34638307581975) (lf 57731273482279) (lf 3424567)) (node (lf 119309428007061) (lf 139100906021037) (lf 110016824868412175078228012) (lf 3391851)) (node (lf 3825606697) (lf 129206375243915) (lf 66528306159701) (lf 138548129792016)) (node (lf 96768768688270) (lf 48934106587207) (lf 114852675792889672658288700) (lf 12214452278)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 11879653521) (lf 67626206978131) (lf 909375)) (node (node (lf 936828446616682632) (lf 131956831289446) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416639157) (lf 66527500755017) (lf 3211591)) (node (lf 120958896783508) (lf 614467) (lf 7449960527) (lf 3473779)) (node (lf 58827026554891) (lf 44535523106831) (lf 9298276040562678857908) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 704590) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 16980353229) (lf 3514795)) (node (lf 14161240211) (lf 1531963) (lf 136904835670185) (lf 3490135)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 132506789224625) (lf 3416479)) (node (lf 4094009387) (lf 132505178546321) (lf 113643749955258445950943288) (lf 15435874339))) (node (node (node (lf 11476787339) (lf 15704342614) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 1089997568963535010) (lf 3309867)) (node (lf 12282175639) (lf 102816283967642) (lf 129758144315562) (lf 3260771)) (node (lf 127005338443943) (lf 14564335817) (lf 111830139851395168316571698) (lf 9664225296)) (node (lf 1433647) (lf 6241853525) (lf 8255332459) (lf 11677679662))) (node (node (node (lf 9961593089371192508422) (lf 15704342624) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 93696104730989123407757334) (lf 108203214782563847118798918) (lf 3277113)) (node (lf 972878684850667656) (lf 1548461) (lf 132507057873069) (lf 3178861)) (node (lf 11879653543) (lf 7315497035) (lf 68727597867061) (lf 100065759117336)) (node (lf 62125695688749) (lf 12618104419557713788950) (lf 139104127525053) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 8855234388183685070992) (lf 50033349713947) (lf 8658067553)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 16711622839) (lf 108807456308923179341512744) (lf 3359055)) (node (lf 1237135) (lf 11953940565911115726914) (lf 7449731119) (lf 3309941)) (node (lf 129204361732267) (lf 12322920481182758518798) (lf 8121147447) (lf 12483584058))) (node (node (node (lf 92919001391241) (lf 1876046) (lf 92919001391241) (lf 92919001391241)) (lf 8929061901273753084066) (lf 12987084341976316444752) (lf 3522833)) (node (lf 12147957909) (lf 33539064422427) (lf 1925227) (lf 3440987)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 132506990543024) (lf 3383707)) (node (lf 7315365933) (lf 50033618231379) (lf 136905641238713) (lf 16107462768))) (node (node (node (lf 13624500363) (lf 16912449622) (lf 13624500363) (lf 13624500363)) (lf 12685058197) (lf 860261) (lf 3457327)) (node (lf 1253401) (lf 1423205656064065580) (lf 68727060930667) (lf 3408231)) (node (lf 100617059360903) (lf 14564270217) (lf 133605898215603) (lf 9664462864)) (node (lf 91277957943850287122169870) (lf 14564368595) (lf 8255266875) (lf 126455514972206))) (node (node (node (lf 11745239183) (lf 16912449632) (lf 11745239183) (lf 11745239183)) (lf 101717107859607) (lf 128108608643239) (lf 3473723)) (node (lf 50031738707979) (lf 16980091053) (lf 139104396091597) (lf 3342701)) (node (lf 12416589993) (lf 14832738507) (lf 136905641320661) (lf 10201251864)) (node (lf 11879702701) (lf 53332287348821) (lf 139104060407996) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 786499) (lf 4764852231) (lf 4764852231)) (lf 63225878470707) (lf 12765696388194831515674) (lf 3162371)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 12416622745) (lf 132506789404873) (lf 3490127)) (node (lf 319523) (lf 1745101) (lf 62129722695729) (lf 3408249)) (node (lf 129205167055019) (lf 53331750412361) (lf 7986798679) (lf 704547))) (node (node (node (lf 1138699) (lf 16241279054) (lf 1138699) (lf 1138699)) (lf 4094074931) (lf 106390194929469984315408416) (lf 3522841)) (node (lf 47830433718279) (lf 94905178124558541550665754) (lf 109412288176133265261609034) (lf 3375457)) (node (lf 1368103) (lf 5973286983) (lf 67627817787443) (lf 3506559)) (node (lf 11611234445) (lf 63228026183699) (lf 136905574121656) (lf 16644333688))) (node (node (node (lf 1171471) (lf 15704342618) (lf 1171471) (lf 1171471)) (lf 31339772796967) (lf 1908965) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 16980091067) (lf 68726792478765) (lf 3539303)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 1099011914909499570) (lf 128652524994576)) (node (lf 97318524510351) (lf 14832836821) (lf 68727329366077) (lf 136351119769646))) (node (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 1044962122311188646) (lf 3547567)) (node (lf 12550627475) (lf 12685090993) (lf 8855504637150434525356) (lf 3441009)) (node (lf 15637881001) (lf 15906513101) (lf 134706483601589) (lf 15369175064)) (node (lf 97318524493969) (lf 66526426882073) (lf 1056887) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 11879686289) (lf 136903761928345) (lf 1007679)) (node (node (lf 82209907429036952849072136) (lf 16912449637) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 66524279136297) (lf 66528037642343) (lf 3293509)) (node (lf 14832328853) (lf 1507504) (lf 7584211023) (lf 3359091)) (node (lf 58827026571307) (lf 61028331806795) (lf 9298276040563618513076) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 133602945179827) (lf 68725987057749) (lf 3350935)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 16711622809) (lf 136905372803273) (lf 3408215)) (node (lf 1400995) (lf 47834058006599) (lf 132507057856721) (lf 3219847)) (node (lf 8633913990596238000266) (lf 62128917192777) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 2885902347) (lf 827478) (lf 2885902347) (lf 2885902347)) (lf 7852171285) (lf 106994141370980030466244642) (lf 3309861)) (node (lf 10256777027746147745798) (lf 103366643826858) (lf 130307900334251) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 111830139851395719213367346) (lf 95667175669776)) (node (lf 12684992653) (lf 14228807826) (lf 8389615723) (lf 11677491246))) (node (node (node (lf 43433863553039) (lf 827488) (lf 43433863553039) (lf 43433863553039)) (lf 93696104730989123407855654) (lf 61029942616135) (lf 3473719)) (node (lf 828746454143238280) (lf 16980091067) (lf 110016824881924623227781164) (lf 3457387)) (node (lf 7046832169) (lf 13691871370) (lf 66528306159669) (lf 10200834072)) (node (lf 96768768655502) (lf 65426915254343) (lf 114852675792889672121417788) (lf 12214517814)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 16174686377) (lf 51133398278171) (lf 14093889000144529899582)) (node (node (lf 936845489248256140) (lf 133056342933606) (lf 936845489248256140) (lf 936845489248256140)) (lf 136901614297269) (lf 66527500754985) (lf 3342663)) (node (lf 120958896783500) (lf 680003) (lf 7449960495) (lf 3506547)) (node (lf 58827831861259) (lf 61028197556295) (lf 8121147507) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 737358) (lf 13356032135) (lf 13356032135)) (lf 133602945163411) (lf 53332555800657) (lf 3547567)) (node (lf 14161436819) (lf 34638710399027) (lf 8855486620552901755048) (lf 3539287)) (node (lf 1417385) (lf 56630151012359) (lf 132506990739664) (lf 3441021)) (node (lf 7315234859) (lf 131955422757064) (lf 113643749955258445950812216) (lf 15436374118))) (node (node (node (lf 13624270987) (lf 16107044950) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 1089999767986790562) (lf 3359023)) (node (lf 12282159251) (lf 1548349) (lf 1062978719843958954) (lf 3309923)) (node (lf 100616656707719) (lf 15638077641) (lf 134706483716307) (lf 9664315408)) (node (lf 26941189349415) (lf 7852499029) (lf 8255332443) (lf 11677728814))) (node (node (node (lf 9731956875) (lf 16107044960) (lf 9731956875) (lf 9731956875)) (lf 93696104730988573316399126) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 972878684850651272) (lf 16980091053) (lf 139104127639757) (lf 3244397)) (node (lf 12416524455) (lf 6241787981) (lf 112434676543674628493180980) (lf 102264782405656)) (node (lf 62125695688745) (lf 12618104419557713690646) (lf 139104597410012) (lf 15369420854)))) (node (node (node (node (lf 2617319431) (lf 639043) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 12765696388745191374922) (lf 8658034801)) (node (node (lf 3422724115) (lf 133056611369066) (lf 3422724115) (lf 3422724115)) (lf 101717107875993) (lf 108807751456828358694338600) (lf 3408207)) (node (lf 10335993998) (lf 1679561) (lf 1974385) (lf 3342709)) (node (lf 129205167038635) (lf 12322920480632667160590) (lf 7986896999) (lf 1335363))) (node (node (node (lf 900803498022609030) (lf 15435874382) (lf 900803498022609030) (lf 900803498022609030)) (lf 8929043885775664726162) (lf 12987084341976316444704) (lf 3162391)) (node (lf 14295441557) (lf 67624059232283) (lf 59930565173323) (lf 3473755)) (node (lf 1876141) (lf 127007083520135) (lf 132506722107568) (lf 3408255)) (node (lf 7315234829) (lf 63228026200147) (lf 136905641107641) (lf 16241279011))) (node (node (node (lf 9731940491) (lf 786522) (lf 9731940491) (lf 9731940491)) (lf 16443220149) (lf 893029) (lf 3506479)) (node (lf 31338296188951) (lf 12685107381) (lf 62129722712141) (lf 3424615)) (node (lf 127005875364007) (lf 15638012041) (lf 134156727894226) (lf 9664503824)) (node (lf 91277957943850287122137102) (lf 14832804051) (lf 8255135803) (lf 128654538260526))) (node (node (node (lf 11745222795) (lf 15436914790) (lf 11745222795) (lf 11745222795)) (lf 100617327796375) (lf 127008828350631) (lf 3522875)) (node (lf 1269907) (lf 4228341815) (lf 139104396091565) (lf 3285391)) (node (lf 11879653513) (lf 15906480331) (lf 136905641320629) (lf 10201284632)) (node (lf 97318524526737) (lf 53332287348809) (lf 1139544861982818492) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 63225610002451) (lf 1810525) (lf 3187075)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 16711622837) (lf 132506789404841) (lf 3162451)) (node (lf 352291) (lf 1876173) (lf 111225898279995991999184976) (lf 3424633)) (node (lf 129204361715851) (lf 62128917192783) (lf 7986798647) (lf 1335382))) (node (node (node (lf 5033271307) (lf 16643981390) (lf 5033271307) (lf 5033271307)) (lf 7852171315) (lf 1859683) (lf 3244321)) (node (lf 47832447000599) (lf 94905178124558541550600218) (lf 109412288176133265261609002) (lf 3408225)) (node (lf 30239724216359) (lf 7047028807) (lf 64329148555347) (lf 3539327)) (node (lf 15906218155) (lf 102157552558725185994768402) (lf 136905573990584) (lf 16912449571))) (node (node (node (lf 25839664226315) (lf 16107044954) (lf 25839664226315) (lf 25839664226315)) (lf 31339772796951) (lf 1941733) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 12685107381) (lf 68727060930637) (lf 3211625)) (node (lf 8486322021408760414342) (lf 50033081278475) (lf 133605831098546) (lf 131951059927056)) (node (lf 97318524477583) (lf 16443449557) (lf 68726792364093) (lf 138550143057966))) (node (node (node (lf 18143082831881) (lf 16241279077) (lf 18143082831881) (lf 18143082831881)) (lf 101167352037526) (lf 1044962122311188646) (lf 3178821)) (node (lf 12550627467) (lf 12617973936) (lf 9298226494919463764140) (lf 3457393)) (node (lf 15637749897) (lf 15906611405) (lf 139104933028053) (lf 126454038577176)) (node (lf 132503030849705) (lf 66526963769429) (lf 1056879) (lf 12482887738))))) (node (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 16174686381) (lf 119311240331416) (lf 974959)) (node (node (lf 114910844559497) (lf 16913309820) (lf 114910844559497) (lf 114910844559497)) (lf 66524279136281) (lf 62129454243913) (lf 3342661)) (node (lf 12684845197) (lf 12617973936) (lf 7584210991) (lf 3391859)) (node (lf 32438747488267) (lf 44535523139599) (lf 9150688575524852891828) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 68725987057741) (lf 3449251)) (node (lf 14161207443) (lf 136901614182553) (lf 136905372803241) (lf 3424599)) (node (lf 1466531) (lf 56630151028807) (lf 132507057856689) (lf 3375485)) (node (lf 1417261) (lf 62128917192721) (lf 66527500640313) (lf 1335397))) (node (node (node (lf 5033385995) (lf 1876054) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 133606435250403) (lf 3326245)) (node (lf 10268893331) (lf 103366643826842) (lf 129758144512202) (lf 3539297)) (node (lf 100617059377319) (lf 14564270279) (lf 111830139851395719213236274) (lf 100065222246416)) (node (lf 15906349229) (lf 1744981) (lf 8389615707) (lf 11677581358))) (node (node (node (lf 43433863536651) (lf 1876064) (lf 43433863536651) (lf 43433863536651)) (lf 93696104730989123407855638) (lf 61029942616103) (lf 3506487)) (node (lf 972861642219094152) (lf 1548469) (lf 139104396091627) (lf 3506539)) (node (lf 7046897705) (lf 1679437) (lf 68727329415221) (lf 10939990040)) (node (lf 96218677297294) (lf 65426781003847) (lf 139104664527069) (lf 12214550582)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 67626206978123) (lf 8658067577)) (node (node (lf 936845489248256136) (lf 136354877866086) (lf 936845489248256136) (lf 936845489248256136)) (lf 12416639145) (lf 66528037642313) (lf 3375433)) (node (lf 120958896734348) (lf 811075) (lf 7449927759) (lf 3539315)) (node (lf 90067113590792198824411146) (lf 12322920481182758551622) (lf 8121147495) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 786510) (lf 13745036271623) (lf 13745036271623)) (lf 133603213598867) (lf 53332555800609) (lf 3383707)) (node (lf 10268876947) (lf 33539064487979) (lf 9150634525732254580904) (lf 3359067)) (node (lf 1482921) (lf 98530627489893313900199942) (lf 132506990739632) (lf 3539325)) (node (lf 4094042157) (lf 114912656949392) (lf 113643749955258445145505848) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 16241279062) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 1876069) (lf 3408175)) (node (lf 12282159239) (lf 68723570860085) (lf 129207784521898) (lf 3342691)) (node (lf 127005875314855) (lf 14027399305) (lf 134706483716275) (lf 9664380944)) (node (lf 25841409253391) (lf 6241820693) (lf 8255332411) (lf 11677769774))) (node (node (node (lf 96216999387275) (lf 16241279072) (lf 96216999387275) (lf 96216999387275)) (lf 101717107957927) (lf 108203214782563847118569510) (lf 3391803)) (node (lf 1269787) (lf 2072765) (lf 139104127639725) (lf 3260781)) (node (lf 11342766217) (lf 7315628109) (lf 112434676557187076642734132) (lf 10201096216)) (node (lf 62125695688721) (lf 12618104419007622332438) (lf 139104597409980) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 704579) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 12765696388745191374874) (lf 8658034785)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 136901614297257) (lf 108807751488355205353373736) (lf 3440975)) (node (lf 53328528744465) (lf 1745097) (lf 70926084186217) (lf 3252619)) (node (lf 129204227498123) (lf 1712209) (lf 7986896983) (lf 639011))) (node (node (node (lf 900812294115631238) (lf 15704342606) (lf 900812294115631238) (lf 900812294115631238)) (lf 8929061900174174208146) (lf 12987084341976316379168) (lf 3277079)) (node (lf 1237015) (lf 32439015923739) (lf 59930564976683) (lf 3490139)) (node (lf 1876149) (lf 13423403142) (lf 1990771) (lf 3441023)) (node (lf 11879686315) (lf 63228026216531) (lf 136904835801273) (lf 16241680498))) (node (node (node (lf 11611021453) (lf 1876058) (lf 11611021453) (lf 11611021453)) (lf 1499191) (lf 958565) (lf 3522863)) (node (lf 48930482233367) (lf 12685107373) (lf 62129722712109) (lf 3457383)) (node (lf 127005338427527) (lf 1663051) (lf 134156727894194) (lf 15369109520)) (node (lf 91277957943849737030778894) (lf 16443416787) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 11745222791) (lf 15704342629) (lf 11745222791) (lf 11745222791)) (lf 828762948696850582) (lf 127558852821190) (lf 3277117)) (node (lf 1269899) (lf 4228341807) (lf 132507057627309) (lf 3375473)) (node (lf 15637815465) (lf 13758980237) (lf 139104664576213) (lf 10201333784)) (node (lf 132503030849709) (lf 66526963769431) (lf 1139544861982818492) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 53332555817045) (lf 3260675)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 136901614280857) (lf 136904835915977) (lf 3293523)) (node (lf 417827) (lf 1876181) (lf 111225898279995991999184944) (lf 3449251)) (node (lf 129205167022219) (lf 53331750412305) (lf 7986667575) (lf 1335386))) (node (node (node (lf 1812062219) (lf 16912449614) (lf 1812062219) (lf 1812062219)) (lf 4094107701) (lf 63229100089443) (lf 3178789)) (node (lf 47832446984211) (lf 94905178124557991190806554) (lf 109412288176133265261412394) (lf 3440993)) (node (lf 56628540153895) (lf 7047094345) (lf 64329148424243) (lf 83572547584016)) (node (lf 12685025453) (lf 102158438002440724053245970) (lf 136904768684216) (lf 16912769148))) (node (node (node (lf 43431850270731) (lf 16241279066) (lf 43431850270731) (lf 43431850270731)) (lf 34638441930775) (lf 2007269) (lf 3359031)) (node (lf 101715094462613) (lf 139100906021045) (lf 68727060930605) (lf 3309929)) (node (lf 1384489) (lf 58829174300683) (lf 2007157) (lf 133050571571216)) (node (lf 96218744414351) (lf 16443482325) (lf 114852675792889672658419804) (lf 102266795671606))) (node (node (node (lf 26940249612303) (lf 16242221170) (lf 26940249612303) (lf 26940249612303)) (lf 100617260679318) (lf 127558852591782) (lf 3195205)) (node (lf 12550627475) (lf 12617973936) (lf 9298240007367613317292) (lf 3482023)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 139104933028021) (lf 128653061865496)) (node (lf 11879702673) (lf 66526963769417) (lf 1056831) (lf 12482953274))))) (node (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 51133398278219) (lf 974911)) (node (node (lf 792713258540826760) (lf 128658296356966) (lf 792713258540826760) (lf 792713258540826760)) (lf 11511308765289616048152) (lf 62129454243881) (lf 3162439)) (node (lf 103364428988556) (lf 581699) (lf 7449960551) (lf 3424627)) (node (lf 58827831894059) (lf 61028331806791) (lf 9298262528114529304756) (lf 11677319203))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 16980353237) (lf 3482023)) (node (lf 12013756563) (lf 9150418326558640242840) (lf 132506789159081) (lf 3473751)) (node (lf 1859747) (lf 56630687948871) (lf 132507057660081) (lf 3391869)) (node (lf 3288703019) (lf 132505178579089) (lf 113643749955258445950943320) (lf 1876131))) (node (node (node (lf 10403045515) (lf 15435874390) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 1053968771944571042) (lf 3162407)) (node (lf 10268893319) (lf 103366643761306) (lf 129758144512170) (lf 3162467)) (node (lf 96218610196615) (lf 15638012103) (lf 111830139842387969061830706) (lf 102264245534736)) (node (lf 15906218125) (lf 7852433491) (lf 8389615675) (lf 11677646894))) (node (node (node (lf 43433863536647) (lf 15435874400) (lf 43433863536647) (lf 43433863536647)) (lf 93696104703966975552176150) (lf 57731273252903) (lf 3522871)) (node (lf 972878684850667668) (lf 16980091061) (lf 132507057873101) (lf 3539307)) (node (lf 7046766601) (lf 5436448843) (lf 68727597867093) (lf 95667712540696)) (node (lf 1450033) (lf 12618104419557713788998) (lf 139104664527037) (lf 12214599734)))) (node (node (node (node (lf 89070240874630) (lf 136351925076026) (lf 89070240874630) (lf 89070240874630)) (lf 16174686353) (lf 51133398212635) (lf 8658067569)) (node (node (lf 936845489248239752) (lf 138553901154406) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416639129) (lf 66528037642281) (lf 3342667)) (node (lf 1269903) (lf 630857) (lf 7449927727) (lf 3277173)) (node (lf 102816082665643) (lf 12322920481182758551566) (lf 8121147479) (lf 12482723875))) (node (node (node (lf 84122371432583) (lf 827470) (lf 84122371432583) (lf 84122371432583)) (lf 6863008549520194945170) (lf 53332555735073) (lf 3326223)) (node (lf 12147925139) (lf 33539064487963) (lf 9150666052578913616040) (lf 3391835)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 3359103)) (node (lf 7315267629) (lf 1728595) (lf 136905641238745) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 16643981398) (lf 13624369291) (lf 13624369291)) (lf 16443187381) (lf 827491) (lf 3440943)) (node (lf 819738705199775878) (lf 68723570860077) (lf 1941613) (lf 3359079)) (node (lf 127004935774343) (lf 15638143177) (lf 134706483585203) (lf 9664413712)) (node (lf 91277957943850287122169894) (lf 7852433429) (lf 8255266907) (lf 15369355310))) (node (node (node (lf 9731956871) (lf 16643981408) (lf 9731956871) (lf 9731956871)) (lf 101717107957911) (lf 108203214782563297027211302) (lf 3440955)) (node (lf 50031738707987) (lf 16980091061) (lf 130307900154029) (lf 3309933)) (node (lf 15637749927) (lf 14027432139) (lf 139104933028083) (lf 10201186328)) (node (lf 11216124826914660876304) (lf 1777753) (lf 139104597278908) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 737347) (lf 2617368583) (lf 2617368583)) (lf 32439284424723) (lf 12765696388745191309338) (lf 8657969249)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 136901614297241) (lf 136905372803303) (lf 3457359)) (node (lf 158331889188880) (lf 1876169) (lf 62129722695761) (lf 3375481)) (node (lf 102816082649227) (lf 53331750412365) (lf 7986896951) (lf 1335374))) (node (node (node (lf 900812294652502150) (lf 16107044942) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482805) (lf 12987084341976047943712) (lf 3293463)) (node (lf 30238247673875) (lf 94905178124558541550665770) (lf 61030076801099) (lf 3318163)) (node (lf 1026919682631073954) (lf 1646665) (lf 65428794531939) (lf 3473791)) (node (lf 12684992683) (lf 50033618214931) (lf 136905574121688) (lf 16643981347))) (node (node (node (lf 918828891648401546) (lf 15435874394) (lf 918828891648401546) (lf 918828891648401546)) (lf 34638441930803) (lf 1876195) (lf 3244337)) (node (lf 48932092911641) (lf 1548475) (lf 68726792478797) (lf 3506535)) (node (lf 6715398561535624495238) (lf 50033081294923) (lf 134156727763122) (lf 126453501706256)) (node (lf 97318524510375) (lf 14295916693) (lf 68727329366109) (lf 133052584837166))) (node (node (node (lf 783705509597364358) (lf 15705350250) (lf 783705509597364358) (lf 783705509597364358)) (lf 101167352135846) (lf 127558852821158) (lf 3350935)) (node (lf 1532059) (lf 4228309039) (lf 139104127393965) (lf 3408241)) (node (lf 12416524425) (lf 14832771277) (lf 139104664576181) (lf 10201374744)) (node (lf 11879702697) (lf 53332287348761) (lf 1056891) (lf 138550679928886)))) (node (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 102816619602099) (lf 53332555817037) (lf 3293443)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 12416524441) (lf 136904835915945) (lf 3342675)) (node (lf 811043) (lf 125358554317000) (lf 111225898279995991998988336) (lf 3506553)) (node (lf 6862972516324592599178) (lf 62127843434513) (lf 2039929) (lf 786467))) (node (node (node (lf 2885804043) (lf 737366) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 106993846205060452603936802) (lf 3227941)) (node (lf 47832446984199) (lf 103916399648939) (lf 109412288176132714901618730) (lf 3473761)) (node (lf 30239724199943) (lf 5436416009) (lf 63228563054643) (lf 9663963152)) (node (lf 11879686285) (lf 102158438020455122562727954) (lf 1121530463204868280) (lf 100067235512366))) (node (node (node (lf 25839664226311) (lf 16643981402) (lf 25839664226311) (lf 25839664226311)) (lf 65424633258023) (lf 1892455) (lf 3408183)) (node (lf 101715094462601) (lf 12685107373) (lf 110016382146554406048989228) (lf 3359083)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 68727597867123) (lf 136349106503696)) (node (lf 96768768688294) (lf 16443416725) (lf 114852675792889672658419772) (lf 12214362166))) (node (node (node (lf 44532435656719) (lf 16643981413) (lf 44532435656719) (lf 44532435656719)) (lf 1515577) (lf 127008761233574) (lf 3227973)) (node (lf 12550627467) (lf 1540280) (lf 7584211051) (lf 3506545)) (node (lf 1400875) (lf 15906480269) (lf 136905641074869) (lf 131951596797976)) (node (lf 16174686383) (lf 66526963769369) (lf 1007735) (lf 12482986042))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22963a881ed0f95 0xe32453c45309c1 0x20ca454c39b0a06 0xc7a455c5010a06) (w 0x163423448ad8692 0x222428287d0915f 0x140428787d49163 0x1cc436748b19162)) (q (w 0x22d638e864e9167 0xffc3bf48b78da6 0x1c6a45cc89b10d6 0x1c7437c48bb8e3a) (w 0x111423a48bd8e36 0x192e398864a917f 0x1c6c460c71d0d79 0x16ac462c4371187))) (q (q (w 0x120c2c685a6918f 0x18b4397860a9193 0x232e39887168c5b 0x2336312871b0b55) (w 0x1cba467c7310d71 0x182c35c88d18e62 0x1c5a46ac43711a7 0x232423488d79166)) (q (w 0x23662c685010906 0x1b52335c7310cd5 0x237623788db8c4e 0x182c468c8d10e2d) (w 0x1976465865c91bf 0x1bd2465c16f095d 0x238e39788e18e62 0x1baa472c6290e3d)))) (q (q (q (w 0xc44270867f0e2a 0x23a60cc81e491cf 0x1bd2475c141039d 0x1ce430548ed8c96) (w 0xe9408a843691df 0x173c2e887fe91e3 0x16342c7884691e7 0x13fc283888891eb)) (q (w 0x22342cc884e91ef 0x163c3e348f591ea 0x16743fa48f98fb2 0x16443f148fb8b1e) (w 0x1fb247ec8fb109e 0x223247fc58d0b22 0x23fe47f87f50b36 0x3a480c18703a1))) (q (q (w 0x1622481c125045a 0xb342ef4905849e 0x1472483c60d0ad2 0xda0f5c1eb091e) (w 0x23843674909803e 0x243602584c89217 0x17b2487c245045d 0x14aa488c1b70376)) (q (w 0x54c23b491389ca 0x245e2b78556922b 0x4da48cc4e50989 0x7fc181491b8532) (w 0x1c9c39486ba923b 0x24863cd800e923f 0x1a5a491c6c30d81 0x249e39b89258dfa))))) (q (q (q (q (w 0x1a62494c20b0605 0x194e32986998d86 0x3a495c6250cc1 0x1ab2496c0f901f6) (w 0x24c635c892f8e62 0x24ce3ff85c51021 0x3a49ac7290cd9 0x3e407d879d8f3a)) (q (w 0x24de3de800e81f3 0x3a3d0c7a1001d 0x188c34249398f22 0x182a49dc6450622) (w 0x704180493d8e6a 0x250617585f1127f 0x194248dc29f1235 0x1e9c00749438c4e))) (q (q (w 0x16aa4a2c31f0f4f 0x18a433248e591ca 0x116c22e85ea928f 0x252e38e86a49293) (w 0x1c5c4a6c7310d41 0x21442c788a2929f 0x254e3c6800e92a3 0x182c32886fd0e6d)) (q (w 0x18ac32a465183a6 0x239647286a88cab 0xc024aac94b0d29 0x2566175895783e2) (w 0x9f24adc59d0fed 0xfd43fa495d82a6 0x1ae24afc7e70fc6 0x1ca43934961929a)))) (q (q (q (w 0x21042c7886e92c7 0x18a4360843492cb 0x22143de891a8c53 0x4da4b3c2d505b2) (w 0x1ef43ed896983e2 0xb5448d496b910a 0x1e363ee87eb0f1a 0x246c17b81f10f81)) (q (w 0x1e463c888050fba 0x1f6a4b6c5c10bc1 0x4da4b5c96b03ee 0xc423cdc8450f36) (w 0x494161496f8cf6 0x11742f649718246 0x25c448d897388b6 0x22143de813692e3))) (q (q (w 0xa6414f89710f7b 0x1ff42c7880e92eb 0x4a4311864492ef 0x19162b785ba8c47) (w 0xb0a4b4c1f712d1 0x25e616a82fd036a 0x115c4bdc45d0aa9 0x25fe16c82c492fb)) (q (w 0x2606162804d0585 0xbf24c1c0730f89 0x247c21c498583fe 0x261e2b78554923f) (w 0x1a424c4c445098d 0x263635c898b8e62 0x1ca4357498f8722 0x223c24b889c8d5f)))))) (q (q (q (q (q (w 0x212c24b88469323 0x1844306886e9327 0x184c30b886e932b 0x52424d847c932f) (w 0x1f9c30a87f49333 0x1f4424b87d49337 0x22d645a8660933b 0x16f41298175026d)) (q (w 0xc024cfc1bd0b76 0x49413b49a1840a 0x91c13b49a38242 0x20242e98858934b) (w 0x26944b448f391e6 0x21124b4c9a302a6 0x215a4d1c8810b1e 0x3a4d2c88b076a))) (q (q (w 0x143442349a78f12 0x1e5c00749a99052 0x219c30a888c8f2f 0x115c22e85529357) (w 0x5660908158935b 0x14c4296834b0959 0x141c2808890935f 0x16642c9884c9363)) (q (w 0x26d636187389367 0x265c43586151135 0x116422e85b8936f 0xd241a785329373) (w 0x189e31386fa9377 0x1bee448850b0fa9 0x1bec28284ff0fa5 0x13c264844a8df7)))) (q (q (q (w 0x1f1c1fa87d8937b 0x1f2c2858868937f 0x6dc0e284c89383 0x1b7e39886de9387) (w 0xa9a4e2c8bd0b59 0x1c1a4e3c12b0262 0x1cc438147078e3a 0x14b41bc84fa8e07)) (q (w 0x272609781790a66 0x272e3f2814110ad 0x13ea4e6c7170b59 0x93416244fb88b6) (w 0x258c38c49cf848a 0x22d645a826293a3 0x18f44e9c7210c31 0x6244eac1290002))) (q (q (w 0x12042d441838306 0x275e0f383028313 0x1c124ecc3ff0b55 0x1ca436849db8e52) (w 0x1b462a4846f0e0a 0x24eec2cb0bbd 0x3a30cc61b0c32 0x1caa30dc0cd0196)) (q (w 0x6d417e472b919a 0x277e4b186f6919b 0x177a4f0c1ff0a65 0x157c2a249e38aba) (w 0x9a432e85ac93cb 0x279e0da81a28cbb 0x19b44f4c7290c99 0x203c0c387d88cdb))))) (q (q (q (q (w 0x27b616582fe93d7 0x16aa315c62b0ce5 0xa144ec4673850a 0x27be0a0846e93b3) (w 0x112609384570891 0x27c6026804f0999 0x27ce024804b0999 0x131a4fac8c30b59)) (q (w 0x238434849f789ca 0x27164e2852091c3 0x7424fcc4e50bd5 0x8642a449fb80b2) (w 0x1c164f4870493fb 0x27fe20d855d0bdd 0x17aa371c6fd0dc5 0x782500c5f104a6))) (q (q (w 0x782501c1b7037a 0x86415c4a0582d2 0x28260c384bc940f 0x197c505c7290dc1) (w 0x283e26785f0941b 0x14aa508c62b056d 0x23b40e84a138932 0x285609c847891db)) (q (w 0xb1a370c9e90dc1 0x198413149e985c6 0x14aa312c2130c4a 0xf742f84661899e) (w 0x22d60a088b4942f 0x16aa34dc7210d35 0x157c41e4a198aba 0x287616c85ee9437)))) (q (q (q (w 0x1bd250fc4d10bc5 0x134428f4a21929a 0x289638e86d29447 0x14ac29881750959) (w 0x28a61e9831e944f 0x16dc2de824f0b0d 0x28b639486a29457 0xb22517c3f90b55)) (q (w 0x12042de4a318426 0x16ec0bc84aa9467 0x5d42de4a358b6e 0x28e60cd81e4946f) (w 0x3a51dc6e30979 0x93418047658eca 0x148251fc303147b 0xdc0444a418df2))) (q (q (w 0x290e035808b0412 0xc4400089d30cf5 0x274e12382fe8cf7 0x2752522c90f045e) (w 0x4da523c215042e 0x5c41534a4982e2 0x9f2525c30105fe 0x8a41644a4d8452)) (q (w 0x294616a82c6949f 0xbfa49dc93b0251 0x115c223499f933e 0x294e1a28334888f) (w 0x1bfa52ac3a5086d 0xf742a94a578d86 0x16dc0bc85ba94b3 0x29762f787da94b7))))))) (q (q (q (q (q (q (w 0x156a4ecc59113b1 0x88413c4a5f8452 0x182c46885aa94c3 0x298e2c5855f11a3) (w 0x1cca532c8d30865 0x182c2098a678d5e 0x29ae308842114d3 0x29b61ab835b0cf5)) (q (w 0x29be1a5834308f9 0x4da538c1c50bd5 0x296c2f5824d038a 0xad42a44a738b76) (w 0xed43f14a75897e 0x82c2964a778fca 0x29ee4c6843094f3 0x170c27f84d10971))) (q (q (w 0x29fe24b853294fb 0x2a061f58961086d 0x16f451585731491 0xec433d4a498b6e) (w 0x94c1614a83876e 0x23142d64a858496 0x105a462c48307fe 0x792543c5c50842)) (q (w 0x1b0c3854a05940a 0x1a3a544c6b50a82 0x41af86210cee 0x1a3e52b86c086bf) (w 0xb1c29985e709f9 0x55c117812b02d2 0x13b42c44a578496 0x9b409b85bd1517)))) (q (q (q (w 0x156c1258a57029a 0xd0c1e184770aa6 0xcd45298315068e 0x12ba52bc445098e) (w 0x15c409b8a8d89d2 0x16ec5464a8f8af2 0xf44111826d026e 0xc7c54785530aaa)) (q (w 0x2a2c09b4a8d82de 0xf0c2a9855b0496 0x55c5468315093a 0x1e2423a847f02de) (w 0x13c52b84450f9e 0x1e2426684c706c2 0x295e00484450f9e 0x156c0ce8579045d))) (q (q (w 0x1e242228a570aa6 0x84c2ab4a8b8012 0x4dc17384fc951b 0xbfc18189c3041e) (w 0x2a4e03581129523 0xce00480cf0066 0x10dc54ac98d0719 0xc60188a90952f)) (q (w 0x9944a3c9470d51 0x1f3c3c480309533 0x5cc18140318632 0xcc01880351537) (w 0x246c4e1893e8067 0xcc0bb80371237 0x44a019c7cf0f12 0x1a541c98a9d80b2))))) (q (q (q (q (w 0x2ec1f586a50e3a 0x1f1c067832707f2 0x1f4428680090ece 0x2a7e3df85911516) (w 0x21c04485270755 0x246c05980e28113 0x222550c7cf0f12 0xe743a18aa380a6)) (q (w 0x1a9438e8695071a 0x2a8405a811107d6 0x1f1c3e58327137e 0x143418c8033153e) (w 0x167c3e28a8b0fa2 0xb1a019c7bf0b22 0x10842f187c10596 0x9943ed860305e6))) (q (q (w 0x1f54261821309ca 0x157424185530aae 0x1c9433289d90b5a 0x1aa439886c30e2e) (w 0xfe405d83eb0d42 0xa143e387cb064e 0x2a2c3e884cf0ece 0x1f6a54fc7bf0b22)) (q (w 0x37c0184aa189ca 0x5dc54d40319526 0x1f2454f8031006a 0x1ac55140318f8a) (w 0x10dc03d8390806b 0x1a3435c86950682 0x1b3c36987310e3a 0x1adc365844308d2)))) (q (q (q (w 0x4536861f0912 0x164428680bd017e 0x1f6a03dc39d064e 0x10c417683418842) (w 0x1cc435c891b05fe 0xe7403d83eb0d42 0x26fc01880350e86 0x2a7c3e383270f96)) (q (w 0x1f0c2cf85910066 0x1f3c3e687890f0e 0xf1418c84b10a6a 0x1f143e887bf0072) (w 0x4da018c7c91516 0x28d4122803389d2 0x4da03dc5bb14b6 0xb1c4e1868d8542))) (q (q (w 0x12042dc8245121e 0x1aa436186d708d2 0x166c3e7878907d6 0x2ec3b3491b8f7e) (w 0x1f1c193891b0802 0x10ec261807b07de 0x1e242b885530aae 0x1f4428687bf0f9e)) (q (w 0x2a6e55087d49237 0x10ca54fc6130c1a 0xc2460c6a51182 0x1f1448d87d9153e) (w 0x16e2018ca8b0012 0x5ee01b817b02ee 0x2a2e30b86111535 0x2a6a550c39b0a35)))))) (q (q (q (q (q (w 0x182c45785c50906 0xc239cc7390dae 0x126c23b403181ea 0x4dc27e814d1547) (w 0x154c0ca85790aea 0x1f3c3c4844514ae 0xffc21941958632 0x2a9e1048302954b)) (q (w 0x2e45414a919522 0xfac1f3841f0732 0x1ae43538433086e 0x1b3c36a87310dfa) (w 0xa442dc848108d2 0x16643e687870f86 0x1d0a05cc3270a1a 0x1f2405c8115006a))) (q (q (w 0x10043e5876702f6 0x155c21d807b07de 0x1f3c3c485710aa6 0x1f1c3e880390632) (w 0xd601881950f8a 0x1cc43488a9d0721 0x1d0c1ce84370d72 0xc9c28680b51526)) (q (w 0x13941a084328073 0xe6c39887d50d72 0xe41f58a810d42 0x1f1c3e283270b32) (w 0x1f2c4df87c90073 0x5660b4815882f7 0x1d9c147830304f6 0xd065498743022a)))) (q (q (q (w 0xdc0bb80850605 0x1d0c02980891486 0x3240888767022a 0x21618c80538682) (w 0x226365844308d1 0xd40bd80850f95 0xc601881950fa2 0xc201ac2ed05fd)) (q (w 0x2a2c3e5403181ea 0xfaa018c031010b 0xc9c4df85ab04ba 0x1a8c30587c70f96) (w 0x1c9c39487190e66 0x8bc16382cb0bbe 0x163428687890f7e 0x14c01c41118fb2))) (q (q (w 0x2a7c3e88319137e 0x171408887cb0fb2 0x15d43ec87db153e 0x1f442ae85790ae2) (w 0x1f2452b85530ab6 0x14402784c10f8a 0xc626780090062 0xe630589b50d51)) (q (w 0x14e193850d07d6 0x2ec3e485d30f8a 0xfbc20082f30ece 0x1ec2ce87d10f82) (w 0x155c3e384451206 0xc43e785710aa6 0x130c16441118f12 0x29b20bdc9030ab6))))) (q (q (q (q (w 0x1641c883930732 0xfac05a80bf0226 0x1c7437e86a50d2e 0x174c30587350e6e) (w 0x1f0c4df87c905e6 0x16441e287cd0f0e 0x1f2c3e287c70fb2 0x1f043e283270a1a)) (q (w 0x1e24007809102f6 0x182a0bdc7c70fa2 0x1ca417981958e66 0x177449687270f82) (w 0x1f243c485c50842 0x14343e587d90b22 0x15742ba87db0f8a 0x1f440bd80a70aae))) (q (q (w 0x1e24018800f099e 0x6ec0cf41118222 0x5ee2ad84cd1206 0xe5413b81590a65) (w 0x10c413f87d50902 0x1aec2d588c90b4e 0x177439387290e32 0x1f442c685c50842)) (q (w 0x1f2c3ec89bf0f92 0x15742b885750fb6 0x4443df822b0aae 0x133c0bd8445010a) (w 0xd8c3c48031001e 0x1f6a018c0310632 0x2974088c42105c6 0x149404641598842)))) (q (q (q (w 0x1f543a18023003e 0xe6c1ce827b0b72 0xd6c54b8291072a 0x186c193850d0172) (w 0x2a4205cc7890006 0x1e2408a87430522 0x2e43e3417b8f9e 0x5ec3e487c50f96)) (q (w 0x2e63e585530876 0xb04150893f026d 0x12042dc8245121e 0x1aa436186d708d2) (w 0x1efc48d80bb07d6 0x1f1428683270172 0x16641f784010ece 0x155c3e3843b00f6))) (q (q (w 0x1f3c3c485710aa6 0x1f4401880050632 0x52c149827a80f7 0x5ee2108a648173) (w 0xbfa0acc41b02b1 0x1ca4399429385ae 0x1774160c60b0e4e 0x15d43ed85c50842)) (q (w 0x270c09b43418aba 0x155c0a582c30af2 0x297c1148a4d0986 0x1a1634283108983) (w 0x9fc06980e70ecd 0x1a8c2d5843307d6 0x1c9c39487190d76 0xf7c3ed84210bba)))))))) (q (q (q (q (q (q (q (w 0x1a5e2ae83db0aea 0x9ec274828d026d 0x11bc24181390faa 0x16343e7878908d2) (w 0x10841cd8a9a9237 0x105a496c433086e 0x29b4076838d085e 0x16b403784890226)) (q (w 0x1f0c08a80d30e86 0x163400887cd0f0e 0x270c17f40d38a1a 0x1d9c05c828f026e) (w 0xfac1db892d01a6 0x1a9c359869507ce 0x1bf438e86b90e2e 0x1b3c36a86d30e62))) (q (q (w 0x155c21d82231236 0x1f042e986970aa6 0x1e243e4861b0982 0xc1e284cf0f9e) (w 0x1f1c193850d0b1a 0xfaa05cc7bf0f8a 0x177405a8727145a 0x1f6c30184210d2e)) (q (w 0x34e2ae85750682 0xbc046820d026d 0x1f543a184e900de 0xe541cd839d0ece) (w 0x1b041f584310176 0x1e2439c86c30d52 0xc9c286858d0f9e 0x11bc13083ea8683)))) (q (q (q (w 0x1b0c39886d70d42 0xc0a260c6c10d72 0x1bc09b808d02ee 0x1f543a184e9041e) (w 0x10c41ca839b073a 0x56411283410982 0xc9c06987cf0f12 0x2914267858d0a1a)) (q (w 0x34c2a985570876 0x1426787890f92 0x1f1c193850d0b1a 0x26fc05c82550f8a) (w 0x1c942ef40b98fb2 0x1ec05c87ca82ef 0xd8a03dc7d10062 0xc4001807b0632))) (q (q (w 0x13f40a78aa280f7 0xac23b40b9826e 0x2e40958a8f08ea 0x11142a985790aea) (w 0x21403d40b98632 0x1f3c3c480310172 0x1ee2e2817a8063 0xce52d80331469)) (q (w 0x21639788cf0861 0x2e628d890b08d1 0x5ee28684830736 0x240a1a0c6c30d51) (w 0x240cf461b833a 0xe541c64697845e 0x1b56315873a8d53 0x146a37ec60b057a))))) (q (q (q (q (w 0x22c424188c9117a 0xc0a39cc7d10faa 0x199a45ec1e704fe 0x99439d86678cf2) (w 0x2ec14288cf8c16 0x1f541cd87389217 0x146c34784308e73 0x24b610583009237)) (q (w 0xc0a4dac2cb0601 0x3dc1634a2d82f2 0x2916333826a9487 0x1f2a526c6170f95) (w 0x2a2e3ed8a5d8c22 0x10c424083ef0b79 0x2a3e3e2839b0a36 0x1f40f3808b0e85))) (q (q (w 0xe6c28f407d80b2 0xafc17e87c503ce 0x182c17987c10542 0x1c9c39487330dee) (w 0x92c2ee8589026e 0x1e242a984cd0aba 0x1efc3ed860f0f9e 0x16e4122868c8e67)) (q (w 0x28d41f7891b0902 0x22c43ea87cf0f12 0x120c4df891a9523 0xe6c5488a938fb2) (w 0x166c399854d0f8a 0x1f443ea860f0f7e 0x1f6c21085c51162 0x1aec37b8a8e8e67)))) (q (q (q (w 0x177414a87270e52 0x183c2a9855d0b12 0x1f3c3c481370fb6 0xfbc240891a951f) (w 0x2a4c51a82950b72 0x2a3c2a687c50736 0x1e243998223026e 0x183c2778373099e)) (q (w 0x139c45887d10faa 0x13ac3ed84210b8a 0x1cce3e78031063e 0x1f642b9868d0b79) (w 0x146c1f784810906 0x1bdc3e2839b0862 0x177439387290d76 0x108439985570aba))) (q (q (w 0x183c27784cf0f12 0x139c45887d10faa 0xc7c27587db0b8a 0x2322346c7cf0062) (w 0x1a343e546f791be 0x1cce24080b88d1b 0x1a5a346c68d0f91 0x11dc015814d0c36)) (q (w 0x4dc2c4849f08ea 0x154c2ad84cd0496 0x13ac277868d088a 0x1e24018831f06e6) (w 0xfbc21840318f9e 0x146c51083e68d1b 0x1a5e30b839b064e 0xce2dd829b0065)))))) (q (q (q (q (q (w 0x3b408448df8f12 0x1ac42f184150596 0x1a94398871d0e4a 0x1f1419383e70d42) (w 0x147c03e83909443 0x1ae437a8695086e 0x1a8435287310e3a 0x1cca547c39b07ce)) (q (w 0xa9436585bd0886 0x15cc34181370d6e 0xfc451a87670622 0x182a399c3f307ee) (w 0x16643e348e391c6 0x1ccc4df4a918fa2 0xe6c1938a8f07de 0xde4277837f0f8a))) (q (q (w 0x1e243c387c306ca 0x12c429a87cf0f9a 0x1f4401883af099e 0x1f5430b8a911162) (w 0x1adc38847338f8e 0x2a3e188856b0d06 0x26fc24186970f89 0xf441ea8a350fb2)) (q (w 0x1f3c3e38733063e 0x1f4401883af099e 0x1a5e54888b10faa 0x1f2a399c17104f5) (w 0xf4446f46978d2e 0x1a5c273831f07aa 0x288246fc0310f9e 0x133c21088df137e)))) (q (q (q (w 0x17141e983d7075e 0x166427287db0f92 0x1a5c273831f0f8e 0xf5e3e880310f9e) (w 0x1f2a46fc28d04ed 0x14343e243d787ae 0x2a7c01987d89443 0xc7c1e883d507ae)) (q (w 0x1f3c3c4869709ce 0x5ac2de40338062 0x4da1ebc49f08ee 0xf542b9831f09de) (w 0x11141eb85bb09df 0x2a4e12281368d2f 0x155254dc19f0999 0x17ba551c5730446))) (q (q (w 0xc7c1e883d314e6 0x1d0a539c4eb0ade 0x1aec21883a5011e 0x10842ee87270e52) (w 0x19fc188408f8b8a 0x5b40b4808e8cff 0x127c1bc837f08ee 0x15741ea84ef063e)) (q (w 0x1f6c0198445099e 0x1e243e7803114e6 0xdfe1cd87c4811f 0x1cc435c84ef8862) (w 0x13341aa84130d5a 0xf0c18c84fd0376 0xebc04785550156 0x17143ea8033088a))))) (q (q (q (q (w 0xc453987db0842 0x1d9a047c7890f9e 0x2aa61fb86ad8546 0xfbc34b8aab8f8e) (w 0x1f3c0188033011e 0x23e3e487cb0f12 0x1a5e28d89df0bb9 0x2ab623b802b0669)) (q (w 0x232c23f4aaf88ea 0x120428d48cb88ea 0x1f1455785030736 0xf9c35087310dea) (w 0x133c3e388f9137e 0xc843ea8031075e 0xcc222808f1196 0x16da047c7cb0f9e))) (q (q (w 0xd8c54d4ab1892e 0xcd40ab847e9537 0x88c1128a9b0006 0x1114557849b026e) (w 0x139c18f83d50aaa 0x1f3c3c4808f09d2 0xce01984450062 0x2a7c3ec8a731515)) (q (w 0xc43e787890066 0xce16b82c68063 0x12aa047c56f0bd5 0xa8c2de830302ea) (w 0x222539c3f70ece 0x187c24280898d6e 0xedc00a80011506 0xe441f383eb06b6)))) (q (q (q (w 0x1b5c34886a11152 0x1b0435c86c30e62 0xe6c19385990862 0x2a2e0b784aa890b) (w 0x88c2ab4a9b8b7a 0xfbc5394a9f8ae6 0x1f0c3e58421090a 0x1f443e787cd0f0e)) (q (w 0x1f143e388b10faa 0xd94258853514e7 0x1f5452687cf063e 0x2ad64b084309567) (w 0x2acc3e44ab787d6 0x1f2c24287c49567 0x28d420d83ef0f92 0x2acc3ed856f011e))) (q (q (w 0x1e1c3e18a4d0f8e 0xc425885350f9a 0x1f3c18f83650fa2 0xc42526c8b10faa) (w 0x1adc1928ab38d06 0x4a421d8643115e 0x159c2b481610aa6 0x23242d685210aba)) (q (w 0x1b0c38f86d70dfe 0x246c21884dd0d82 0xe6c241858d0c26 0x2ae621d85529193) (w 0x92c2c44abb8aba 0x290255ec5530ab6 0x1c6c270871d035e 0x1c842d387390dd2))))))) (q (q (q (q (q (q (w 0x110c2a986c70aba 0x1f343c387c30876 0x184c45884b10a6a 0xe6c3e884830b1a) (w 0x106c2f544e18faa 0x157439886b90862 0x22c445788d90d9e 0xe6c3e884830c26)) (q (w 0xc9c27086cf8faa 0x6bc47344e18f8a 0x108446487c48e37 0x1f443e687870f86) (w 0x1f6a473c7d906ca 0x1f444df88e709c2 0x1f6445887d506ca 0xc7c52687cb0f8e))) (q (q (w 0x13863e480310f9e 0x182a1d3c3a70a61 0x129409b4085810a 0xddc12389c30a56) (w 0x23c2ab85ed06e2 0x263421a48e78ade 0x224341498d871e 0xec429583110902)) (q (w 0x10c41f383950732 0x1c7435c86a50da6 0x143439787350e62 0x9ea044c3270b32) (w 0x9842a987bf0b62 0xfac21d8139016a 0x1b5c350846908da 0x1b0435c86c30e62)))) (q (q (q (w 0x1d0a130c4810b32 0x984218839d041e 0xc9c286852b0a62 0x4dc152827a8d4b) (w 0x292454f8139080a 0x1b5c0da87bf08de 0x10ec361852d0982 0x132405a86c104c2)) (q (w 0xdbc55b8431098a 0x22430586a5072a 0x14d43e687870f86 0x18442e283650962) (w 0x239c3ed87cb0842 0x1e243e78031063e 0x1f1c19385990a1a 0xc0c151899e8113))) (q (q (w 0xfbc1fb87670546 0x1f2c3e287c70112 0x1e243e784e10fa2 0xedc1d88a6c8113) (w 0xe341f384890036 0x1a4435088af08de 0x1ae436187310dae 0x16342188ab70d82)) (q (w 0x1a4619386150a1a 0x1f6c350c2ed0be1 0x1f1c4df86910842 0x1f1426287cb0876) (w 0x289c1ca836f06ee 0x1e1c3e180890fb2 0xc7c3e880310f9a 0x10da044c4e10f9e))))) (q (q (q (q (w 0x2243e444e1931e 0x1ad636186b48113 0x22a2360c6d50c15 0xc9c1cd835714f6) (w 0x28d41f787c514e6 0x1f4429a87cf0faa 0x1b0e21087c70ae2 0x14ac2db83950d19)) (q (w 0x1ae436984690902 0x1cbc39a87310e3a 0x8340da8a928d1b 0x10c4130852d0b72) (w 0x1e243528395075a 0x1f1419385570f9e 0xfdc35685ba84c3 0x182c13086ad87de))) (q (q (w 0x10ec3e283270d1a 0x17143e885990aa6 0x2a5421842618842 0x1ab419386a5072a) (w 0x1f14193868d0c16 0x1b0c13084c906aa 0x10ec18c80310962 0x166404485710aa6)) (q (w 0x10842e287d10f8e 0x9863e587d11442 0x9843ed8427011d 0xc02130c0890062) (w 0xbac09b468d85d2 0x17b41ec824714b6 0x1e2452e87db011e 0x1a962b885570f9e)))) (q (q (q (w 0xc435282610f91 0x22c437b42618112 0x136c24246a58faa 0x1a92242c50d0842) (w 0x246a352c7d10b1a 0xbcc3e046ad89b6 0x1b4e02883628d87 0x169a36ac4c7098a)) (q (w 0x14bc39484810e32 0x4dc2f0820d0e4e 0x1bbc26f81a50362 0xc443a186830d6e) (w 0xe541cc8397073a 0x121421d87d50d22 0x1e1c3e187c50daa 0x12c43e787cd0f12))) (q (q (w 0x121621085c50b1a 0x1ab226fc6c10571 0x14be24188c90736 0x14bc0bd85d711b1) (w 0x1f2a0bdc58d064e 0x1b3c3ed452f8c2a 0x1e1c3e187d502f6 0x154c21d852f0f9a)) (q (w 0x5ee3e883270a1a 0x106c21085eb0fb5 0x1e1c3e186910baf 0xe543e486838f9a) (w 0x1f2c4df817b144e 0x1f643e887cf0f8a 0x9842a9843b0f8e 0x1214069417b8062)))))) (q (q (q (q (q (w 0x16341e283190a6a 0x1f6c2bc855d0a5e 0x1f14193850d0aea 0x1f2c4df87d10f92) (w 0x2243ec87c702f6 0xb12044c2610062 0x299c20a40d381ee 0xb5c180417b8c16)) (q (w 0x3dc16b82c484c3 0x14be20d8430890b 0x22a2356c3270719 0x6dc0cf46c1864e) (w 0x12042d346cf857e 0x1f6447c8aaf137e 0x262418c86d28def 0x2240188445098a))) (q (q (w 0x16c446681368da7 0x92c3e78789093e 0x154c2f88abd155e 0x26242ad80510d9e) (w 0x1b4c18f83710f12 0xc422284c50f9e 0x125c29540898112 0xbcc24287c08da7)) (q (w 0xa443df47198f7e 0x1c9e493860a8e3b 0x1ca613c802704ed 0x2422397c2bb0f81) (w 0x49c223416d82da 0x8d60928234888f 0x16120abc12102ad 0x11742c3458588ba)))) (q (q (q (w 0x112e093844a8b0f 0x67a119c1250465 0x48c0d1419f8246 0x68609181a08347) (w 0x160a0adc12102b5 0x494118458388ba 0x8be092822e8463 0x1622398c45d1209)) (q (w 0x116c27c458988ba 0x12ae22c84aa89f3 0x13f2257c459095d 0x116425644fd88b6) (w 0x1cd6092890e895b 0x1b3a3c4c12313cd 0x114424846cf824a 0x15ae22a856a8923))) (q (q (w 0xcc2457c5c7120d 0x11442494331860e 0x125622884948927 0x8722b6c4550ad9) (w 0x114c271421d823a 0xefe18583be89c7 0xef21ddc30b0775 0x46c0c643bd8616)) (q (w 0x50e08c8142831b 0xcb2197c307065d 0x47c220432d860e 0x10fe08f843e8883) (w 0x1e3208fc11f0885 0x18544ec4443851e 0x23260398a388f1b 0x7aa466c61711e1))))) (q (q (q (q (w 0x259c4ba41eb8c26 0x1e46147879091b3 0x25a2473c61714a9 0x171453548f185f2) (w 0xd7e184835e920b 0x60a483c1271379 0xc24536411b8236 0x24261858a828307)) (q (w 0x2e2487c6171235 0x185446240b98a02 0x242e2ce890a918b 0x2348c3f50d21) (w 0x1884000461f8c3e 0x630e80008c43 0x4a230ec63d0251 0x1904094463d8c7e))) (q (q (w 0x4a632181288c7f 0xc42320c67d0621 0x1cec30543118d02 0x182e39b860a8c87) (w 0x18e2318c6790c61 0x1c8436346398cf2 0x19f639086868cf3 0x191a319c7210c65)) (q (w 0x1c8c32046478e42 0x18f638a863c8c83 0x1b2233fc7150cfd 0x1bcc37646818de6) (w 0x637980008d0f 0xc4231fc6f30c7d 0x1adc31b43118de6 0x1a7635b869c8c6f)))) (q (q (q (w 0x2aca30fc6b70c3d 0x19dc31746b78d6e 0x196e33b865a8c5f 0x3a310c6770c41) (w 0x49c00741218242 0x48e091800e824f 0x3a092c125001d 0x1e9400746778f26)) (q (w 0x1b263d5800e8d8f 0x3a376c7b5001d 0x1ee400746f38f62 0x1c863d7800e8e2b) (w 0x4da007c741001d 0x2c09b4007800e 0x3600681368017 0x10fa09bc30d0881))) (q (q (w 0xc3408f443f861a 0x4de2278136823f 0x47a21fc44f087d 0x115c225411f889e) (w 0x7ae28281ea8883 0x241a225c2d912e1 0x184403d4723809a 0x1cde2c688c480f7)) (q (w 0x1ab2260c59d0981 0x1a4a356c50706b2 0xbcc38e473b8d5e 0x1e4e05585548e83) (w 0x1e9600580070249 0x1e4e2a987930785 0x147a3d5c04d0341 0x253c1f447af91c6))))))))) (q (q (q (q (q (q (q (q (w 0xbb42f747b18b56 0x1ee601e89088f6b 0x156a462c3d314b1 0x6321eac55507aa) (w 0x70427d418d81de 0x182a483c52b0a66 0x1bec53e891b8dc6 0x1862493c7d30faa)) (q (w 0x1adc4b78649031a 0xca419181ab06da 0x12fc2098419007e 0x1ad41c7838d0972) (w 0x182c47789250dc6 0x173c3c387c30f9a 0x13e20c6c3590a12 0x253e2f78649838a))) (q (q (w 0x259e19483230cf5 0x25a606680cb024d 0x25c636f843b0971 0x25d609b86210d99) (w 0x263e28f89df0bbd 0x2c0068007134d 0x26f61d78556933f 0x276611580cb04f1)) (q (w 0x60a3d7c4d10f5d 0x1cec20949df8772 0x279e190838c8e77 0x1ec2510c7250bc1) (w 0x9fc17f47b18176 0xa6c150899e946b 0x1d043e04a398f9e 0x146c470838c8e83)))) (q (q (q (w 0x232c3e84a418a06 0x292613f82fc9197 0x482526c0bb07d1 0xf420c4a558046) (w 0xa143d84a59871e 0x297619181828f63 0x1b72533c55d0a81 0x139436a46dd8d6e)) (q (w 0xc8419388ca94d7 0x5d451648cb8f9e 0x137426d893a94db 0xc0c0f385209277) (w 0x842539c27f0b46 0x29ee18182ff037a 0x1bd438b8a730b59 0xc02539c7170b4e))) (q (q (w 0x146a541c20505aa 0x253c2f54a9389a2 0x2aba54ac57b129f 0x13a42964a9f892e) (w 0x2afe12985f09567 0x104a560c2530b09 0xbfa544c5cb1512 0x79c1804ac3851e)) (q (w 0x169c240852a958b 0x2b1e20986b11176 0x2b062f58ac10be1 0x175c2f780310c91) (w 0x1f3c18f85750836 0x1ae447c862c8c93 0x140c3eb86490862 0x2422324c7d50736))))) (q (q (q (q (w 0x22a41c78329007e 0x1f341ac818d097e 0x654505839b0f0e 0x63628188ef0d32) (w 0x6343e984450ded 0x107435b86cb026e 0x248c2d38431091a 0x23e449e88ef1176)) (q (w 0x1f643e187cd0f8e 0x1f141cd85030fae 0x1f543ec86a508be 0x1f143e4864906ca) (w 0x192620d87b486cb 0x140c47789230862 0x1312352c7d50736 0x23e435247b586e2))) (q (q (w 0xd963e283650aba 0x13c4352c41b0d41 0x10c41ca852a9593 0x23bc49184f11592) (w 0x2b2e3e287d30a12 0x1b6c223845f0921 0xe5c1d786410aa6 0x19242188413067a)) (q (w 0x2b2c18f83c50aea 0x248c2d3848102ca 0x23bc46888bb0d5e 0x14241ac893d032a) (w 0x1f0c3e687cf0fa6 0x144c3eb87c90f8a 0xbc40cf84c68923 0x175c2f8854b0222)))) (q (q (q (w 0xdbc56345758836 0xe54341464986aa 0x11142a587d1144e 0xc43ec87cf0876) (w 0x15d432446838112 0x1a0c36a84c506c2 0x12440188089075e 0x1f5c3e487c50fb2)) (q (w 0x259a1b0c8f90f8e 0xebc15c83e701de 0x10ec1ea85530426 0x12f425c831f0316) (w 0x133c27887c10596 0xf2c2eb81590bde 0x1f343e7841b083e 0x14242ae87870f86))) (q (q (w 0x6ac27142b986b2 0x10ec37584bf0972 0xe641cb85530cfe 0x104c21883af0762) (w 0x1abc50589230572 0x654477862b1296 0x14241ac8643127a 0x144c3ed87c30f9a)) (q (w 0x1ed436a42b98aba 0x1f4c018868313f2 0x23e41b0855d0572 0x1f6c3e487c50f8e) (w 0x1f3c4cf43618fae 0x27e22bac1bd0923 0x11142a58a2706ee 0x1f6c1b083648c93)))))) (q (q (q (q (q (w 0x106c08885f086c3 0x1f4422288ca8223 0x2241d783e7064e 0x1ae44a687c706cb) (w 0x1b6e3ea839b0862 0x27e424d85770921 0xdc40c98a270a56 0x1b5426284c706de)) (q (w 0x27e2375c0310f9e 0x1bac2a586491452 0xc404481110db6 0x174c2e787c10fa6) (w 0x1f143e783610bfe 0xd863eb87db0f92 0x106402180950c41 0x1882324c359097a))) (q (q (w 0x152404b818314b2 0x1a842678649087e 0x107435b86850d96 0xc8c194841b083e) (w 0xf9c1f48431064e 0x1abc50586991246 0x654477894b0e0e 0x1f54281839b127a)) (q (w 0x1f143c387c30f9a 0x1f1c1da85cb0b16 0x107c32486848db7 0xfa420983230652) (w 0x252c3578a0b07ce 0x14241ac893d032a 0x139418f87d3078a 0x1f343e784cf09e2)))) (q (q (q (w 0xeb21e2c7870f86 0x126c296852b041a 0xed41e286a4841b 0x1f143ec858b0b96) (w 0xd6453443c58f96 0xe04218499f8a12 0x1abc49183e70826 0x24f40ca88ef1296)) (q (w 0xf9c1c38430944f 0x1ac4357894b0d76 0x10c44b083e69453 0x28a420983830716) (w 0x1b6c1e28a27944e 0x1f143e587c7076a 0xf162e587d90b16 0x22a4198c0190661))) (q (q (w 0x1b6e1cd8503071e 0x1f0416581a70575 0x158c0ac85ef0252 0x172c3c387cd0aba) (w 0x101c2a041598836 0xd64207843f02b2 0x1adc34486cb0db6 0x120c247848d0c82)) (q (w 0x1f0c3e6851b0a3e 0x18ac1cd841d083e 0x1a6449e87070c86 0x140c31686f511de) (w 0x12420acc5cb0b16 0x160418c82f1041a 0x140c1cd8084834f 0x103e10783ac841b))))) (q (q (q (q (w 0x289a1e2c3c50fb5 0xf141b04a29876a 0xcc21b0c7c90f96 0x12e41c7838d087a) (w 0x1f5427287d306b2 0x1a6435284cf02b2 0x162c0ca88ef1416 0x1a920acc5cb0fb2)) (q (w 0x1f543e9833189ca 0x1a240ac85030a12 0x1f3420f842b0c82 0xfec1fa83fd0f86) (w 0x188434541598fb2 0x1b6c1dc803d0032 0x104c20b88a9071e 0xc7a1e2c39b0b96))) (q (q (w 0x104a213c4270852 0xebc320c4c506aa 0xd82344c089088a 0x23ba1b0c7cb137e) (w 0x832352c58b0b96 0xed43e346db91f2 0x12e2534c99f14b3 0x173c0ca8a0b1572)) (q (w 0x81c2484ab986b2 0x29d653a8418958f 0x123c29081610b51 0x16a4241843e9597) (w 0x4a411c823d0a86 0x136c35b86cb1596 0xfec2ee896d09ba 0x22ec4b1862707fa)))) (q (q (q (w 0x654305820d0e0e 0x140c2c5855f127a 0x13442ee42398736 0x258c210855f0472) (w 0x8e62c58503032a 0x1f0c3c387d906c2 0x26fc10644db8f9a 0xc02566c7d90b16)) (q (w 0x147c0f38acf85da 0x189c29a8ac1099e 0x162c26d83150c16 0x2b3420d85030736) (w 0x1e1c3ec82390fb6 0xc0211cc7cd0f86 0x28a43e344db841e 0x1f642c589bf159b))) (q (q (w 0x10840ac87da95a3 0xc54560415995a2 0x19243e9436186c2 0x1e1c3e184cf09ca) (w 0xca4191868506c2 0x1f1c1da83e907ce 0x6541a086b51416 0x14d43e187cd0d4a)) (q (w 0x107c20d87d90b16 0x2b4421087db083a 0x5660ac82390faa 0x17ac2f88315034d) (w 0x1f443e984e51582 0x1f6c0ac850d0a12 0x1f54568841b0842 0x1b520acc5350472))))))) (q (q (q (q (q (q (w 0xd2c29641a78626 0x69c34442398a62 0x26fc36d4361888a 0x1b6e10785328c93) (w 0xe4a55ec4451579 0x60c30c8417007a 0x47c1f5846f0036 0xe5c35b896f0d96)) (q (w 0x1abc34c89230862 0x654477894b144a 0x289c1d883b7127a 0x1f44560c50d064e) (w 0xc5419b8abd15a3 0x1f3c25884e50062 0x1f5c3c387c30f9a 0xebc32487d502b2))) (q (q (w 0x19264df87c7144e 0xca41f580150725 0xe641cb890915a7 0x105c25e84310086) (w 0x1abc50586991246 0x24f40ca88ef1296 0x19243e9850906b2 0x289c3c387cd099e)) (q (w 0x1f42324c9bf0f8e 0xcdc36a8ac1088a 0x1f3425880890626 0xebc3eb87870f86) (w 0xc9c09b4ac1944e 0x10c56ac393097e 0x1b2c5698619007a 0xe641cb86b712de)))) (q (q (q (w 0x1a6449184170862 0x23bc4a586af1416 0x14241ac893d032a 0xec43248ac10fa6) (w 0x1f343e38a27076e 0x26fc0ac87870f86 0x6404e89748c93 0x105c20984b9007a)) (q (w 0x24bc36f838d071e 0xd6421886b91316 0x192647c86489583 0x131256bc8bf0fa5) (w 0x8fc2b54ad9888a 0xc1211fc5a70b5a 0x101c4544adb85da 0x63456b4add87ce))) (q (q (w 0x1b2c3eb87d1026e 0xc9c3e187cd0d6e 0xc44387823f0902 0x1a6456e83210646) (w 0x24f4477894b1176 0x107c3e187cd0a06 0x1bda0c6c41d0842 0x1b2c35b83370572)) (q (w 0xd6425c843b026e 0x1f3426784e50fa6 0x1f6c20e841f0f86 0x1f543e887d70842) (w 0x19244df87c7031a 0x24f445d87d902b2 0x106c35081951416 0xae632484210fb6))))) (q (q (q (q (w 0x14243e9844514d5 0x1f5c3e88ac90572 0x26fc3e3818d0faa 0x10843ed87d902b2) (w 0x12f43e942b98c92 0x1cba188c4cf09ca 0xc442f881110596 0xe4c1cc8909007e)) (q (w 0x101c2058ad3071a 0x252c505869907ce 0x24f40ca88ef0c56 0xae428683270c86) (w 0x1f343e3818d0faa 0x107c20d87d90f0e 0x56432484210fb6 0x15520acc8f9137e))) (q (q (w 0xae6111818d8aee 0x1882188c27f13d9 0xe441c68041002a 0x2641df869f080f) (w 0x12421dfc3e707d6 0x192617f840b85ca 0x1a7e28f81ad0bbd 0x1242350c1e715b5)) (q (w 0x9fc01a46f785de 0x23e610783028e5f 0x146c290836d0e35 0x5660ac87c886db) (w 0xc40dd831309f9 0x1c6e2228ad9099a 0x11da564c55d0aa9 0x15d21a3c47f068e)))) (q (q (q (w 0x17c411c8577094e 0x1f5427289f91226 0x1f42253c3950736 0x1a0c37545758d22) (w 0xe3420684308d07 0x1a9c4a589250d7a 0x10362ff860107ce 0x44421d84450ae9)) (q (w 0x1e1c3e187cd0daa 0x186c52b45758f92 0x8b4248814f134e 0x11142ad8347044a) (w 0x2aec05c414f8112 0x1f4439c83270906 0x139427687d5029e 0xc4c2538575099e))) (q (q (w 0x69c37540b98112 0x53e27289f90a96 0x13b4055818d0019 0xc4c18a86d50786) (w 0x111445f88cb0942 0x103419083270fa2 0xebc0a787d50736 0x17fc3ec87cf0172)) (q (w 0x174c3e089bf0f8e 0x17143ed85cb0fae 0x5643e485cf0fa6 0x2b641b886d48173) (w 0x15342f6414f888a 0x1b5417180f7058a 0x1394341818d8626 0xccc23a41a78f92)))))) (q (q (q (q (q (w 0x120c30d84c30fa2 0x243c16382c50902 0x63426785e901ee 0x10c435c894d06ca) (w 0x106c0d387d50736 0x1f5c3ed87d30172 0x172c2e285cf0f82 0x1f1c4df87c90ba6)) (q (w 0x5642ff86010fb2 0x56614282648173 0x6362bb82250aa9 0x3ee0ce80fb058d) (w 0x16a20d3c0a704f1 0xc9c1f343338a32 0x12861d783e686cb 0x129e16281b50f55))) (q (q (w 0x1f422bac679026d 0x64c16345e9917e 0x1264483461b85aa 0x8a413b46838626) (w 0x1bae21d8ac88d23 0x102a05cc0b90f95 0x18a44774739837a 0x124e36e84928c53)) (q (w 0x11dc23a802b02ad 0x232e1f785ba8057 0x14ac0b88ac70759 0x128c18f4a578a5a) (w 0x108c1f884309577 0x11d41a28aae958f 0x100c200831e9593 0x2b7e151830295af)))) (q (q (q (w 0x22b61ec83771159 0x2b8618a84a31455 0x16f40de81710921 0x125c2f8852d0afa) (w 0x1242571c4e513f2 0x16dc2de857d054a 0xfcc3b3836d0902 0x10d421b83c907ee)) (q (w 0xf262ea87c30f9a 0x16f2572c2a305fd 0x8142484ae78546 0x124a574c23902e2) (w 0xa2c2dc449382c6 0x29c1194aeb8afa 0x2bbe1618aed858e 0x1242578c48108e9))) (q (q (w 0x15fc52b82a509d2 0x2ac45708a2b0b7a 0x140c3e887d5092e 0x28aa52bc7cf0a1a) (w 0x1f443ea8319092e 0x1f3c286850314ae 0xe6c20383ec9457 0x2ac40c187d50652)) (q (w 0x15042a4855d0136 0x172c3c3845f087e 0x1b2c34283b50b2a 0x1f0c3e683570d6e) (w 0x16dc240846c94af 0x17740c1855d0036 0x13141f684cf012a 0x295c3e88449064e))))) (q (q (q (q (w 0x28943838355082a 0x1c9434c83410d6a 0x18b4477893d120a 0xfc41fb87671456) (w 0x16541da8a2907e6 0x172c05c87870f9a 0x1f6c21084b10fae 0x16ea515c7cb0f92)) (q (w 0x28ac3e34af38516 0x2bd61eb84909457 0x2bde27682f10be1 0x10ec26483551511) (w 0xddc24886d5036a 0x244c2ae857d02e2 0x2ac4296841b0b7a 0x16542728ae3092e))) (q (q (w 0x10fc5334a89876a 0x1adc24086cb0b6e 0x10b456e832306da 0x107c20e8af70792) (w 0x172c3e187cd0836 0x165422f85d50962 0x1f541cd8503076a 0xfc452b436d9512)) (q (w 0x28a420a841307e6 0xd0435a870706da 0x24f435c86f50d32 0x1f54281862d11de) (w 0x2e42ca83b51512 0x12c43eb87c90b96 0x1bda1b6ca2b0f96 0x1f1a1e4c5ef14b6)))) (q (q (q (w 0x15741e4436d86da 0x1a1420380970a8a 0xf9c1f6842b07e6 0x1f0c3e683b5064e) (w 0x14342c985cb0f0e 0xf2620e841f0836 0x1f1a215c2a10b79 0x1f2c20d8af70792)) (q (w 0xd0434c8a2b0172 0x164c49e870711de 0x14343eb87c90b96 0x244a1e4c36d0fa2) (w 0xe6c23687d50902 0x60c203801b072a 0xfc404a83570d0a 0x105420983ed07e6))) (q (q (w 0x1f341da83271452 0xd0434c87870f86 0x24f451288ef0d6a 0x1f5c3e485cb0b26) (w 0x15f4248442d8a1a 0xf2421687c68def 0x1f2c515836d0fa2 0x1434281899c86db)) (q (w 0x10b605d87be8793 0xe6c268853b0d2d 0xd6428487d5124e 0x1f242e58421133e) (w 0x19ea493c7d30fae 0xcac192804309ae 0x10f423484bf0972 0x2a1c49384970fa2)))))))) (q (q (q (q (q (q (q (w 0xee435a8a251416 0x23bc49e81950766 0x1e1c3e187cd133e 0x14243eb85cb0172) (w 0x1f2421087d306b2 0x1b7c53e43258902 0x146c34b86f50a6e 0x125c3ea839b09a2)) (q (w 0x120419285930fa2 0x14243eb85cb0172 0x1f2421087d306b2 0x1f5c2e58a68864b) (w 0x1f2421084d78fa6 0x1a5e1b687cb0fb6 0x1a5c2cb871d0b79 0x1f6c19287d70172))) (q (q (w 0x1242192c36d0f96 0x17c4177c2ef05e2 0xce41e246978836 0x1a5c4cf820d076a) (w 0xe6c454851b099e 0x117c24b849f0faa 0xd6405c87870f86 0x1bd424083250f96)) (q (w 0x23bc35a86990c5a 0x172c1b687d30a12 0x1f1a19cc7d70f92 0x1f4421e8469064e) (w 0x172c49e8a250672 0xdb43e985090fae 0x1f1a19cc4810f92 0x1f5c19c83c58b2a)))) (q (q (q (w 0x1b7e2798af48673 0x147c28d833b0925 0x1b7c3ea839b1152 0x167c3e187cd099e) (w 0xe544f3449388be 0x11ea36fc52b08ea 0x22a4190869702d6 0x15f424986df0faa)) (q (w 0x107420f85b70b7a 0x1f0452c8a748927 0x10f425c84cf0222 0x1c1c50584930fa2) (w 0x65437a86990d6a 0x172c31688ef127a 0xd6428484410fae 0x1f2c3e4836d0fa6))) (q (q (w 0x44619c80b9064a 0x442192c4f70be1 0x135a088c7d7078a 0x44608887c906da) (w 0x16f408885970e39 0x44619c80b90fae 0x2b3219cc3b313bd 0x4441f787d70b96)) (q (w 0x1f5c1e287c90842 0xece17785ee86db 0x106c57b44938836 0xf161e287d689af) (w 0x106c26782ef0be9 0x1bd41cd820d0a36 0x125c24f862d0faa 0x172c24085af0792))))) (q (q (q (q (w 0x4441f787d70f92 0x13de05c836d0fb6 0xe541cd89130fa9 0x1a5e1ca85328beb) (w 0x11f413d802914a5 0x135c2488295029a 0x1f242e587c71452 0x2bac08883ef0fae)) (q (w 0x2e41b687db09ee 0x1b7e2208ac889af 0x135e27b811109ae 0x2d4493c0ed0225) (w 0xfa420c899d80b2 0x1a641a086b5071e 0x2f40c149df91de 0x2b741f483290646))) (q (q (w 0x23bc4ef86990682 0x107419887d50a06 0x17d43e383b51452 0x1f242e587870f9a) (w 0x1f6c08883ef0fae 0x135c3df84f706da 0x4441e284f70dbe 0xed41b243318f96)) (q (w 0xd043e3836d8b26 0x172c2c9850d11de 0x1f241f783310fa2 0xdb2088c1110fae) (w 0x16542e5850d0072 0xe6c35d84308073 0x125c34487d50d5e 0x1084198ca910062)))) (q (q (q (w 0x1f241a783ef0bfe 0x135e2228ac8878b 0x2a4227bc2910b71 0x2e408883c509ae) (w 0x148403e8434878b 0x249431386bb071e 0x1acc357837506de 0x1a241cd83550daa)) (q (w 0x12743ea871b0062 0x17fc3028445092e 0x1f624087db0842 0xc0a1bac57315e5) (w 0x1f454846898522 0xaa03ec1110172 0x1f4422283d787ae 0x16f414887bf0b36))) (q (q (w 0xf1408880b900fa 0x1f63e587c90fb6 0xd3c01885d70661 0x1c72198c3ef0bfe) (w 0x16e41e2c7d10b36 0xcc62b7833109ae 0x175e27682f10bd9 0xcc452d83750922)) (q (w 0x23a1bac56f0f96 0xc624e8031029e 0x1f442cd83750f7d 0x1f2c19885b70062) (w 0x44403e87c90ade 0x1344487407d8172 0x125c54843318736 0x2e424083310faa)))))) (q (q (q (q (q (w 0x10841f787d30c0a 0xdd627b80b88663 0x10841cd84d11581 0x10141a486828d67) (w 0x16cc2a682790192 0x16743df83750ae2 0xfbc35987d51592 0x14d430285ff0fa6)) (q (w 0x44419887c30f0e 0x1f1c2cc87d10172 0xcc63e5807d0fb6 0x24bc45483e50825) (w 0x17fc21886b91316 0x1f5424983758736 0x16643e88497093e 0x1f4c1ac83ef09ee))) (q (q (w 0x1efc05c81110ade 0x1f419887c70b3a 0xf8c52043318f96 0x1f541cd84d106ea) (w 0x10841ac8481092e 0x16f21bac5990fa2 0xdd405c83e38522 0x1f6c3e3859d0f7e)) (q (w 0x17b21bac7d30172 0x25c446244f7899e 0xdec28d831f0dea 0xbbc2f785ed099e) (w 0x1efc2cd87d1093a 0x18143e7839b0522 0x296c2dd83590bfe 0x4442b785b70902)))) (q (q (q (w 0x125c1e246838172 0x16dc3e986830faa 0x4441ba856f0b76 0x1f43e583310172) (w 0xcc611482c480fb 0x1ee203ec07d0f91 0x2a1c1c98399072e 0xc9c1ac843115a6)) (q (w 0x1ae434c83410d6a 0x18b447787d10fa6 0xd3c1e484970112 0x44405c87870f9a) (w 0x289c1d7820d0faa 0x17143e584210f8e 0x2b421bac07d07de 0x12c404484d7066e))) (q (q (w 0x14d43c387c30f9a 0x1f2c51383af0222 0x2b5219bc07d07de 0x1adc021803d0d96) (w 0x2a1c1cc83971212 0x1ad4505843115a6 0x65435c86990682 0x14241ac862d11de)) (q (w 0xec41ba83370fa6 0x171421087c7144e 0x14d43c387c30f9a 0xfbc03e87cb0222) (w 0xdd61cd8a928087 0x111c19384a10aa5 0x8942ab43c58fa2 0x10c3e444a18ae6))))) (q (q (q (q (w 0x236c23440438fb6 0xf9c2aa86a70876 0xf441e183270156 0xc404487d1075e) (w 0x15bc1f78481069e 0xd0456e40318f8e 0x1f2c47783370d32 0x135c3e8832707de)) (q (w 0x2e403e80430062 0x10b2341c7c70222 0x155c20187670452 0x102455b83af0112) (w 0xfbc2e9840d0f82 0x106c4fc87d48813 0xc9c20483370d06 0xc426b85f50fa2))) (q (q (w 0x2e42b7807d0f96 0xc63e381110086 0x14341e484d70fa1 0x10262768a38866f) (w 0x2e419b80310f91 0x124c10640318222 0x1f2c24b849f0faa 0x2e42b783ef00fa)) (q (w 0x1f4c2e781110086 0xa8424943378062 0x1f543308ab8881b 0x10c410683af072a) (w 0x15bc1f787cb133e 0x1ae408880430172 0x1f4c28485cf0c5a 0x103419b807d0062)))) (q (q (q (w 0x2e42b783370b72 0x1f1c1e281110086 0x1f42e788ef0682 0x10c05c856f07de) (w 0xc43e985090222 0x10e51c85b88063 0x1982018c0310f91 0x1c9421885dd072a)) (q (w 0xcde21085c50d72 0x146c3e984cf06c1 0x1bd435a839b06ea 0x125c31688ef0faa) (w 0x44405c84810792 0x1f2c21085c500fa 0xc160f3830486c3 0xdd6165839b0a42))) (q (q (w 0x2241d7854b0c81 0x10842e28ae90113 0xf1608880b90ae6 0xfcc1f883570d6d) (w 0x1b2c1d783e70826 0x14d4258811f0aa6 0x5c33d440d8876 0xedc1cc8397007a)) (q (w 0x1ab454383930762 0x1a642108359133e 0xc9c2e288ef0d6a 0x2262518088802f) (w 0x133c04483750fa9 0x15742d885dd0bc2 0x11b400b87d3081a 0x1ad4512832708d2))))))) (q (w 0x1f4437a87250682 0xd8431688ef127a 0x1f0c3e684810792 0x1f405c81110f0e) (w 0x5e3e584210b8a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,4726232279474748844677335572004910),(21,8560329705972183711912),(24,8006670624699154153518),(25,12550750362),(26,2072760),(28,316947410474810426097557692478),(33,9187577554571462279214),(41,2596450522304111551327669638905878),(61,309520677191744295699076333600),(62,6420043463829471346734),(66,2596450522304369846279847602159678),(71,1139547611231781084),(92,9150368757269146353710),(105,12617998514),(124,102814740168794),(125,129205234262155),(136,8929007828384631734318),(141,2170465435547780508135207559380998),(143,194621209395299),(144,91819019944070),(145,94018043199622),(146,98416089710726),(147,124804368777350),(148,14905419600110310195234),(155,194621209362531),(161,10847144907794660253702),(167,1094504467595583709),(171,819750800968704134),(172,767559398716689967782268444694),(173,1035927981128999046),(182,109962371203209),(187,124524082349806706056069180),(189,2596450522304369823761299306692634),(193,2028466290842674116885172300431366),(196,113647623803040771750133816),(198,1139544311555645621),(202,15348267597156779409470),(207,837765199746654346),(208,1053937981860438154),(209,1053944578930204810),(211,828762947153215635),(245,13577348635934796931113),(262,2596450522304480526744289859461182),(270,11289920815357093109778),(279,837769598330101906),(280,1089973376620331187),(281,1089971177462849682),(282,1089973376486105234),(284,132506990485680),(287,62481261175213735669985597362130321492),(304,1532080),(329,1532088),(348,1139544311555612853),(352,14056995511997110796350),(375,1139514621251878958),(386,12617973809),(392,499769),(402,1139531665762648237),(406,12027664488512367419398),(407,12027736546106405347334),(408,1094478076094898330),(409,7626502960197445134178155145658417),(411,8356949513925844235103862291914840),(412,2332724719933924086383570313297926),(416,3514711),(419,127008761258150),(431,262466865186225991416331452422),(434,103367511472571335861485647),(438,103367400792108542938767439),(447,783688464079659054),(467,1085497266327126161),(473,9335151500564068892718),(477,12470404365078758055954),(478,12470512451469814947858),(479,255945292865768860938888820969447704171494631822344226),(482,258930319987826805243692676674322650306053454015479854),(484,9187527983085495377966),(490,133605831123122),(491,75264192600716640590938286),(497,136904768684215),(515,67963555881682433734205539306254295058),(516,76473745636656319376506926),(517,851275998628741166),(519,1085482422853238961),(531,139103523545288),(533,136904768684201),(543,194620672491619),(544,16242262243),(545,851282044666724406),(547,15705358563),(548,16242229475),(549,1139513522478481561),(578,1532082),(584,810743601982406702),(586,13282196226605859799080),(592,1121529911972421813),(595,70729097265498520244568235),(597,1080992019110232232),(598,1117020816129196200),(599,1117024664621220008),(608,7159962968031138256593606494642231),(621,16174776465),(623,2596450522304369688636266511745050),(624,2596420805395754710868861936467982),(625,13429788193594314162220),(631,871562380652936392858109935662),(635,139104597016685),(636,1080994218401956012),(637,1135037413930401964),(638,1135039063399170220),(663,12987503193784427675728),(693,13724936101522781667380),(694,13724936103172250435636),(698,213862662848611),(705,1135043461982863540),(706,1117027414004367540),(707,1135041812513849524),(708,1135043461982617780),(747,139104597401773),(756,73450914556247342731542574),(773,15643415502336132235326),(780,14351864145614343323654),(781,129205167038618),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,127246046980276953306030118),(787,3481969),(788,2596450522304369846279847065141280),(789,3547451),(790,15237587132714522099774),(791,3350799),(792,3547409),(793,3186967),(795,3318039),(796,3547417),(798,14647165183078376472610),(799,14794739135668052885538),(801,15938563407515485061182),(802,1139547611231617208),(803,3186983),(804,828758000491888686),(805,3383599),(808,2596450522304369688629668636573710),(809,2744623),(810,3547439),(813,3350835),(814,21270102396305980408148146756421730326),(819,3547447),(821,3383611),(822,2580783),(825,930969599633477189229053665305),(827,80273610948675),(828,3187043),(830,3187015),(831,14647165200672710262850),(832,3285347),(834,15052993570294320398402),(835,3285357),(836,16711606448),(838,1441965),(839,3023201),(840,1094477526137757862),(843,132506721845329),(844,3514703),(845,3187027),(846,3318099),(847,517290344804090521748235789593562248249389),(848,16980049969),(850,129359785610246975551922238),(852,12323366354038542647366),(854,100949254004974105169363023),(855,3416411),(858,3514715),(859,14942313105852063088706),(864,100949475365906288218857546),(865,837765192430837806),(867,80273610948709),(868,1035908187906162790),(871,851278747542053002),(872,20273120544812656255040626006354706470),(873,1121528814205984976),(874,129758144512204),(877,132506722107537),(878,13318999627365622546498),(880,2973999),(881,3481963),(885,133602609111139),(886,1089951383434608754),(889,1080944184179867760),(891,76473745672651580418359342),(893,131957100232815),(894,2596450522304369688635716151885850),(897,3383667),(898,3039535),(899,3449203),(906,1116972981198831736),(908,819753000393760814),(912,1053922586415644778),(913,8929287106547042967691),(915,12359895057215832047678),(916,101167352135815),(917,115154907229776732419194936),(919,2072633),(920,1135043461982617785),(921,824256049930616982),(922,837771247731761298),(923,299615645461932312132019552281),(924,851277648030400558),(925,12359868019123581239370),(928,9187316319954550644782),(946,684627416971264024),(964,1053944579265749130),(966,13872496542762679066649),(968,6863022058668063973434),(969,134156727894228),(971,80273610948686),(973,98967590600790),(974,80273610948698),(976,80273610948704),(978,8412526043962317013138),(979,125903880405126),(981,1053937981860438171),(983,21270183535852147492034940453547130928),(984,2596448046424512595913036490268697),(986,1062978719844114637),(990,1135006073687965820),(1106,783705507583754289),(1107,13429788191944845393964),(1108,12322934001327489499206),(1109,15435964527),(1110,125359158403281),(1111,14020088512500382261301),(1112,131956831797359),(1113,3383655),(1114,750227330918927611300604690479),(1115,2941231),(1116,1117024659184681049),(1117,3449209),(1118,466993),(1119,1094503917638443206),(1120,12655042948649544515616),(1121,3088737),(1122,133605831188693),(1123,2596448046424512636445982758207520),(1124,129204361674891),(1125,136905573728345),(1126,12987016787981636935697),(1127,2596450522304369688634067220054038),(1128,2596450523211359444474287360557112),(1129,13023977843869375905854),(1130,2596450522304369846277648041885728),(1131,3088743),(1132,842274846687830140),(1133,3481959),(1134,128452722261108335703539750),(1135,100617260703910),(1136,3023183),(1137,13614273654228081557566),(1138,103670111943437755259486264),(1139,12987016787981636993041),(1140,1058448728514674830),(1141,747749032988717620942231429162),(1142,111527465422395325798498318),(1143,15790989454925808648254),(1144,8523422686684984516783),(1145,15704998011),(1146,16644882551),(1147,131956831281259),(1148,16174743697),(1149,136351656632407),(1150,16644489335),(1151,136354878374007),(1152,747749033136291575730931097614),(1153,1094477525801844870),(1154,309520677191744295698673778750),(1155,9298244509318241714380),(1156,2028466291749516060052333485178886),(1157,2596450523211064165938328320229401),(1158,1062978716085379211),(1160,139104596893867),(1161,1139543212648366288),(1162,1044962122311065775),(1163,1139547611231568050),(1164,1139543212648317130),(1165,13392912725343566938174),(1166,16174743727),(1167,115154907121676045832028192),(1168,80273610948694),(1169,3514721),(1170,3481935),(1171,10067492891),(1172,16174743721),(1173,3449143),(1174,16174776489),(1175,3383643),(1176,2892123),(1177,138550948356154),(1178,3416379),(1179,1134987379708313724),(1180,837749804301860922),(1181,20771479616325677961960456857401491490),(1182,15495841549746455822398),(1183,15906341037),(1184,16980345005),(1185,3481903),(1186,7822338331537795268742),(1187,2810167),(1188,16980418780),(1189,3449175),(1190,3383639),(1191,9335151511563212128460),(1192,138555109113975),(1193,819735405792378934),(1194,2810191),(1195,12617900205),(1196,16979976365),(1197,1135007169977966679),(1198,1040432131183337622),(1199,136351656386614),(1200,2892119),(1201,3416445),(1202,16643973216),(1203,16617114724944771795730637837180223498),(1204,124806851911818),(1205,1135006074023149614),(1206,114852675792886374056296508),(1207,14315123807345938333762),(1209,16980418748),(1210,282281160218219458583758716934),(1211,136351925067834),(1212,102816686686381),(1213,133606032556210),(1214,16309330098),(1215,139100771729562),(1216,103366643826827),(1217,78624410157102),(1218,132503769120943),(1219,1139547611231699122),(1220,1094504467595583658),(1221,3383631),(1222,2596420805395902284821451881316366),(1223,21270183535851543029125133688715575344),(1224,9298280537558256320614),(1225,1121524407836917846),(1226,16644055165),(1227,16644055153),(1228,1085494517078286505),(1229,136351656714294),(1230,1812127759),(1231,2596450522304259143296857049522238),(1232,16174776493),(1233,16644874359),(1234,1089997560506671187),(1235,783706608773414958),(1236,15435948118),(1237,136354877939814),(1238,16309330130),(1239,74962293209726508034556072),(1240,131957099716711),(1241,16241320039),(1242,1441853),(1243,16644964481),(1244,16711983288),(1245,132505715417264),(1246,134156727500883),(1247,1116988371609788462),(1248,128654538301536),(1249,129206173802669),(1250,21270102396308701303088187693498564656),(1251,1116994424628682904),(1252,76171219020309195453202601),(1253,1035927975893524519),(1254,124524082331790107717861432),(1255,102816753819802),(1256,3121529),(1257,12349513907),(1258,2028404384168011861222355525255174),(1259,1507377),(1260,133603012305043),(1261,3416435),(1262,114854926309179113775988844),(1264,132506722107567),(1265,114856992344515369245704252),(1266,916113412504594915006008148018),(1268,139100771664026),(1269,9150422825756194070571),(1270,1507389),(1271,886400735498758529246915125295),(1272,129207784136843),(1273,129207784038539),(1274,106692426492474327390945336),(1275,1139543212648317098),(1276,1139544862318485724),(1277,91279175645139630714904618),(1278,916112505662629218849355423799),(1279,139100838338653),(1280,139104060407989),(1281,103915594293390),(1282,96218677321870),(1283,777463221151747451945881100314),(1284,896305464738883709021490470959),(1285,3416427),(1286,2974007),(1287,139102986403949),(1288,130870721258093759498174506),(1289,1085497268072218825),(1290,1044962122311188519),(1291,1139545411738575036),(1292,113648066524898540779143224),(1293,1134973634403524686),(1294,139104597278907),(1295,940873120095352196768440483900),(1296,124524082349806706055938108),(1297,911162559152462536124947628080),(1298,3449191),(1302,15637807273),(1303,930969599633477189228986564633),(1304,102815746965555),(1305,136903694680169),(1306,1540153),(1307,1121515066820534441),(1308,1121498023719174190),(1309,128452869835063674763034666),(1310,12416622768),(1311,1482928),(1313,12617998506),(1314,130870573684138420438614038),(1315,16616688732438838669006218255830958086),(1316,12617908281),(1317,1116996073896181912),(1318,103367511405016791359348761),(1319,1094477526070542490),(1320,102815948423322),(1321,14564253830),(1322,91819019985034),(1325,136905573990569),(1326,16617195862012337906097615151594356742),(1327,1094498968359362743),(1328,828762948898046099),(1329,2596457951153937287620436678918200),(1330,2596450522304369846279847602012192),(1333,1139543212648317132),(1334,1908905),(1335,127007620407462),(1336,1139544860908822701),(1337,8356669705928905255927807707119696),(1339,100063276326966),(1340,132506990739625),(1341,1080965077316993168),(1342,13356005721448725102666),(1343,1121528813870252208),(1344,2596440612436383308479007469862934),(1345,16174768301),(1346,134702725243050),(1347,12765709902292852490266),(1349,8855486620552901755047),(1350,134156727762995),(1351,2515308503280075497729613917339700),(1354,76473745650166570851934412),(1355,2596420805395754710868862205214752),(1356,103669742742809814099181590),(1357,616566683599825468032359530663),(1358,10335993871),(1359,1121528813870399688),(1360,911162558709727166457323462735),(1361,1121529913046130869),(1362,106390195037559124419411993),(1363,12349415569),(1364,75262458349997606109372462),(1365,9187311810302442151982),(1366,1044962122311205063),(1367,127558852821192),(1368,1121530463808970968),(1369,1085496718383251629),(1370,12655042948649544515664),(1371,2596440612436530886939045735743510),(1373,9187564044325960188108),(1374,623996742166823858302160109778),(1375,1139545411738632373),(1377,12617965721),(1378,1540145),(1379,106390195055573522593783888),(1380,127558852821209),(1381,62481180045574414258249718410378870825),(1383,2072752),(1385,6937411064062484277705970576605191),(1387,1121521666105114777),(1388,1094504467595583690),(1389,16980050096),(1391,16711549081),(1392,76171514204273961640591561),(1394,16711647385),(1395,136904768684185),(1397,1139547610493149365),(1398,73146948904729977818603690),(1399,8929070911221921120426),(1400,127008761233513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2073597,get4 s2073597 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2073597 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22601885b70171 0xf143ea8aa90419 0x133c01880b90b7a 0x5c044855d0bba) (w 0x1f2c210862d0e4a 0x171403e88ef0d6a 0x14ac1f086a886c3 0x17142ee84cf066e)) (q (w 0x13443ea84210e4a 0xd843e98359133e 0x1a64044855d0bba 0x1f431688ef0e4a) (w 0x5c3e584210b8a 0x16f414883d68113 0x14243e887d3088a 0x1f1c00b80890a1a))) (q (q (w 0x1f6c01880b90222 0xc8419385e8802f 0x5e00b87c88113 0x1bd428d82ef09ed) (w 0xd8617185ec866f 0x1f4c3e084090ade 0x16ec3e485cf0ba6 0xe6c19b862d0ade)) (q (w 0x120452d807d0f96 0xc42b785b70792 0x1f605c80170222 0xbbc19bc4f30bd9) (w 0x296c03e87d51472 0xc400b856f0b76 0xbf200bc0b90222 0x5d4255403185aa)))) (q (q (q (w 0x2e6273831e80fb 0xcba088c1150ecd 0x18841af868b061e 0x105400e8045012a) (w 0xc3e1f483e70826 0xc7a197c57f0b75 0x81c29843758af6 0xfdc526420789d2)) (q (w 0x16f414b83d6878b 0xf5e54a831e8793 0xbfa204c68f0a3d 0xa8c01a440d85b2) (w 0x172c1da830e885b 0x124e2af896c861f 0x11aa26bc8c30865 0xb0a09ec48b027a))) (q (q (w 0xa4417f44f785b2 0x152e240847c8a37 0x10122bdc27f04c5 0x91c117457f87a2) (w 0x17a60e283008bbb 0x29e22fac2050a62 0x24bc18746418936 0x165421986b9129a)) (q (w 0x19861b3835e861f 0x12fa33dc4970791 0xd04385418b8316 0x127c15285bc8d07) (w 0x1aa60b481568d17 0x15ea359c3b507d1 0xed41f346df8cce 0x157c1da87b08e37))))) (q (q (q (q (w 0x1ee605d82688e3b 0x1f12461c21304ed 0xbbc17f4017802e 0x12942d783b2921f) (w 0xbbc2be85ee8767 0x14cc279820b0922 0x17b21d9c3b30a56 0x16bc18f82ef06f6)) (q (w 0xf643e7834f094a 0x1794279804292e3 0x1f641d989710a56 0x1f6c30b87d50c2a) (w 0x13c41ba40438c22 0x129417785f10bde 0x16fa1bac7cf0946 0x82c51c84910afa))) (q (q (w 0xece295853309e6 0x14c42f682050ded 0x28e417e45e585de 0xbbc2f284f30a4a) (w 0x1f6402183b3094a 0x1f6c30b87d50c2a 0x29e417740438c22 0xf6c2dc43b38be2)) (q (w 0x13c4279831f1472 0xd2445683750766 0x1f5430a87d90f9e 0x10c30887db0c2e) (w 0x17b41ee831e8693 0x12941ba82ef06ee 0xdd63e7834b0a46 0x12441bbc57d0bd9)))) (q (q (q (w 0x14b453c820505de 0x16fc2f382fc8767 0xecc29384f31472 0x1f64021834906ea) (w 0x1f6c30b87d50c2a 0x16e2021c7cb0c22 0x82c51c84910afa 0x15dc2f74349840a)) (q (w 0xece2bb85ec86eb 0xaea2dfc6990dc9 0x10c00b45e58c56 0x10e0e085ec802f) (w 0x17a610285e90a59 0xc0c17f81750e71 0x29b425746f78b6a 0x161a37bc6f7069e))) (q (q (w 0x22b62dc873987b6 0x10261d2840911cd 0x8d2473c2530b71 0x8d613b827b0196) (w 0x1d9c04481151501 0x9ec05a80c90f8e 0x181c2fe82f30f7e 0x180c2fe898e92e3)) (q (w 0xb5c3e0498f8c12 0x1d0c1d287c512e2 0x6f424881690412 0xbfc47385870606) (w 0xf6c1f787d5002e 0x8243a149df8b72 0x6f44c78491074a 0xb2c473830303ce)))))) (q (q (q (q (q (w 0x277c3e984d105fe 0x1f5400b85b90aba 0x2a343eb498f8fb6 0x4e41d783b504ce) (w 0x199c4a6847d078a 0xc9c36286b90fa2 0xe6c55b84310642 0x1f1c3e284210176)) (q (w 0xa8c3df87670f92 0x263c13f85b30522 0x1f5400b86070bfa 0x1bdc1f787cb0fb6) (w 0x5a411a87be84cf 0xb943e0849105e6 0x263e00b81bd05ae 0x1d0c06481110811))) (q (q (w 0x5a410487bf04f6 0xb943e0849105e6 0x5c30485fd05ae 0x25c2088c1bd03ce) (w 0x1f4c3e287430736 0x124426881690412 0xb5c17281110f82 0x1f2c4c781bd002e)) (q (w 0x1f5417f830307de 0xa2412287188223 0x106c070810c8e33 0xe9446684310ece) (w 0x124410181bf0e86 0x5c41f785fd0e32 0x1efa070c0170602 0x1f0424882f3051a)))) (q (q (q (w 0x1c6612682d705d2 0x147a395c72b12d9 0x15a42b3893b06fe 0x16b42d5848f091a) (w 0x1afc35e86271176 0x17f43c387c30f9a 0x25c600b86090c0e 0x1f5413f83ef01c2)) (q (w 0x5a070c30103ce 0x1f6408880e10e32 0x1f2c3ed86f704ce 0x15a42b3893a81c3) (w 0xe8c24685208223 0x1482133c6090bfa 0x99c088848f06fe 0x178c2ae85bb0fb2))) (q (q (w 0x1aec31389630bc2 0x1e1c3e187cd0d7e 0x79c30486030bfa 0x5c17f82cb0606) (w 0x1d0c104840a84cf 0x17f41338431074a 0x5c17f8303037a 0xdfe21087c884cf)) (q (w 0x16ec1298a370921 0x26fc17f8303037a 0x1f6c3ea837f04ce 0x132a133c0e10f96) (w 0x105c1aa85b70a9a 0x3b407e87c90466 0x148430d84810586 0x134449786270fa6))))) (q (q (q (q (w 0x233420486b90d7e 0x1d9c3a18115074a 0xa8c0e08203036a 0x1d041488a390536) (w 0x5c30486030bfa 0x25c4277440b83ce 0xc040f3840b0fb2 0x1c6413f80170bfa)) (q (w 0x102e3ea837f002e 0x26fa265c3f70f8d 0x1f6c133840b1556 0x1fba070c0e10f96) (w 0x14243f042678b9e 0x664164440b8fde 0x1bde22284cc89df 0x24ea38cc1fd03c5))) (q (q (w 0x288a4b8c48d091e 0x674164498f89fe 0x277e2e387dc937f 0x254a4f3c5c3143d) (w 0x287e3f5800d0016 0x1aa2511c55f0a81 0x287a354c02303b6 0xf442a94a27800e)) (q (w 0x1c40f14a2987b6 0x290621087e49457 0x78a526c199058d 0x782294c4710a52) (w 0xf441e14a5783ea 0x299e12385ee94b3 0x29a62fd84210861 0x1e260f1878903c9)))) (q (q (q (w 0x78a536c1ff0a59 0x945294a758402 0x2a3645d85a69513 0x104a548c94d1399) (w 0xd8a498c4331262 0x2a4e26684c706e6 0xc0a513c7eb144d 0x2aa61048a95853e)) (q (w 0x287e17482e5143d 0xb94555c29905fd 0x2b06101868c9573 0xbfa566c22d0589) (w 0xb945134ad185ca 0x235c2364ad585d2 0x5bc0ad48d78b5a 0x8942b9855495bb))) (q (q (w 0x2ba60a481de95c7 0x2bce16a82d3144d 0x2bd616380a70585 0x1d12359c5950d65) (w 0x289a57bc7f1073e 0x15aa57cc299053e 0x1964388821d0b8e 0x26c08d46598476)) (q (w 0xe9448f89e68137 0x2bee10c8542923f 0x197257ec24b0465 0x11d423f84810272) (w 0x263c0c388ec8cbb 0x2bfe1b783ac91db 0x492580c2730591 0x92c1174b038146))))))) (q (q (q (q (q (q (w 0x1e22582c55b0aa6 0x6a44ea4789809a 0x2c1e0a9827a8353 0x2c26091812103c9) (w 0x11d423f816f02ad 0x20040c388689617 0x19b633682b6961b 0x10e2587c34f08f9)) (q (w 0x151221cc98f0d1e 0x5fc5184b118432 0x2c4e4dc88809463 0x2c562ae83ef0b6d) (w 0x73a58bc9db0a89 0x8641314b198caa 0x2c7610280309637 0x13f258fc06303a5))) (q (q (w 0x19b40ea4b21838a 0x8c012847e8cdb 0x2c96240851c9647 0x33e0018009019d) (w 0x230a4fdc17f13f5 0x18ac0e782b70272 0x33458148c38caa 0x11da593c27b04ee)) (q (w 0xffc3954b29892e 0xb3415b472b8abe 0x2e2595c2f3042a 0x15bc3c940b99376) (w 0xb842f649bb9452 0x91422c87a509da 0x16ec52d85b70e6a 0x15542a980ab1376)))) (q (q (q (w 0xdcc26649bb8ade 0xe7c2904373898e 0x2cbe5148792965b 0x20fa598c4e9098d) (w 0xd8a599c7e50b3a 0x71426682c7009e 0x1e940c98373098e 0x16ec39a8a5b048a)) (q (w 0x16dc22c85550156 0xe3a027c553165e 0x185c5504b2f8736 0x131c59082c69543) (w 0x28443214b2186e6 0x2cd60fe875c9423 0x21f400580070dd9 0x7dc0f88006966f))) (q (q (w 0x7dc0f887a49673 0x2c00389389677 0xbcc49c4b3d900a 0xbcc3f2493992a6) (w 0xbdc36149538ffe 0x48c09081de8d87 0x295259fc00b000e 0x11e0f081df008e)) (q (w 0xa3c180829f15a9 0x2d060068b3c94ab 0x295417988050d1a 0x295614f829904c2) (w 0xbd457c81f10f7d 0x2bd25a1c28f05e6 0x31407e811303b2 0x117418e8792968b))))) (q (q (q (q (w 0x1e941198457168f 0x3dc5a28b49858a 0xa7c14c828f03e2 0x29545a1879105f2) (w 0x290e0da8a42968b 0x290c57c4b4b8922 0x1e445a28b4b05ee 0xa3c52a82f91686)) (q (w 0x11a3c8c29f0532 0x3459f4a5595ea 0x295652a82c6967f 0x17c42f683dd0b09) (w 0x15541ea87309687 0x14cc1bc84fa968b 0x1d40914b4b8a5a 0x135e26b85aa969b))) (q (q (w 0x17f41ce83591319 0xd1c19a498d8c12 0x2d462228476969f 0x77a5a9c24d0585) (w 0x7925aac17102d6 0xb8457747898f12 0x2d661e983c296af 0x131a50bca170b09)) (q (w 0x2d760c88b5b89da 0x2d7e0c78a03058d 0x160a5a9c24516a5 0xe9441b4583942e) (w 0xffc3b94a17873a 0xe742704b6190be 0x1cda270c6090bfa 0x1f5439bc115074a)))) (q (q (q (w 0x1d9c3a187d10f96 0x1cc49c47d18fb2 0xbcc5134b6380ea 0x6dc1804b3d967a) (w 0x289c179880496cb 0x262c1c74b67801a 0x2dae272852c96d3 0x77c03a816b02b5)) (q (w 0x28f41534b6d83c2 0x2dbe3668136947b 0xd641c64b718c46 0x2dd6079810696e7) (w 0x1d40388073001d 0xa6c150800696ef 0x2dee21087f696f3 0xa4451382f71471))) (q (q (w 0xb125bec2a10536 0x1cec1c94b7f8466 0x2dfa39dc6090c06 0x286c41c4b7f939e) (w 0x181c2fe84d69437 0x181c2fe871c9703 0xbdc3e3471d87f2 0x3dc4e74b838fc6)) (q (w 0x5c40da8490970b 0x15bc2f64b878602 0x230646086b29713 0x1e44153817104c1) (w 0xc040da82c69717 0xa845be8af3171b 0x2bce07b89cf1716 0x1f5c1ca8089156d)))))) (q (q (q (q (q (w 0x1c74299837909f6 0x1f640bc817114f2 0x10845418a390922 0x181c2fe87db01c2) (w 0x1d9c3e583f70176 0x27a2044c79105ee 0x1f1404482d9170e 0x2bcc17b8b83139e)) (q (w 0x2bcc17b87c901ee 0x18c3a240898526 0x28e616982fe8e3b 0x2bce1ad83571211) (w 0x6645bec37b09f1 0x2d4c5c3c5ef0bda 0x28c5a44b8b849e 0xb145af89cf03ee))) (q (q (w 0x22408982ff0602 0x2e3e16b82fa9693 0x41c084837d00ad 0xc040ec82c680af) (w 0x22407b82d71692 0xdf60cc8a928113 0x2cfa4dec55d1379 0x2d2616a82d316aa)) (q (w 0x155a5c8c2a10605 0x17ba566cacd0152 0x93c5bec5ed16fa 0x77c0cc8b4a9727) (w 0xb4c5c582fe972b 0xffc08a84089717 0x2c8c0aa81e2972f 0xd2c29183aa9733)))) (q (q (q (w 0x9c0f1434b86f2 0x9dc1bccb030042 0x64459843ab84f6 0x16ec1a78a8a9607) (w 0xc5454d4a8b8b72 0x161e545858707b6 0x10d254dc5050a41 0x1240d14b9b8736)) (q (w 0x4ac5aa8b9d83c6 0x14725cfc17102d6 0x15342244ba18906 0x2e9616c82fc9747) (w 0x2afe2728abf13f1 0x14b25d3c4270be1 0xb742f64ba9892e 0x1eac4e74bab8afa))) (q (q (w 0x2ebe14a85bc975b 0x105a5d8c4e50bd9 0xd3c2574bb386b2 0x12ea5dac5b502f2) (w 0xd1445f4bb7830e 0x127c23b4bb9869e 0x2ef632981d29777 0x1ec25dfc5c70c15)) (q (w 0x185445147b187f2 0x182a4cac99510e2 0x23762e4843d11ba 0x1daa073c79101cd) (w 0x2b525e0c80f07f2 0xbfc1818bc383ee 0x2f1e56a82fe978b 0xbcc3f383f70fc5))))) (q (q (q (q (w 0x2b425e4c2f30ed2 0x4845934bcb8512 0x6f459c800b001a 0x16ec17f830304a6) (w 0x2c4a5e6c2911372 0x1dd25e7c86507ea 0x21ba5e8c3f507f2 0x2f4e5e8878307ee)) (q (w 0x2f5642083ff0ee1 0x2f345e9cbd3109e 0xc0a5ebcbc907de 0x2f6e0fb8bd9851a) (w 0x20a25e4cbc917ae 0x1df25ebc76f07ee 0x21b25eec86907ee 0xbf25efc78107ee))) (q (q (w 0x2cfa5f0c1f105d6 0x1240ef4be3838a 0x1d9c26587ca97cb 0x1242265c2f51792) (w 0xc0c0de825102e6 0x32407380e905fe 0x3a63c883ef0f7e 0x27c3cd8bcf1675)) (q (w 0x32407382790492 0xc0c0f881f707de 0x16ec4af409f8f22 0xfbc04f8a2704a6) (w 0xc0c0f881f705fe 0xbcc17a80e90f22 0x2f940f1409f8996 0x16e41ed80b881cf)))) (q (q (q (w 0x78a05cc5bd1696 0x2d2a074c17502de 0x343904249894a 0xa6c43b8b790016) (w 0x77416442518542 0x132e1938a8083bb 0x257e1f785bd17a5 0x115c2238149167d)) (q (w 0x2c2407e81129677 0x2f2407f81129793 0x116420285b69793 0x2f3e18b845d063a) (w 0x147a5f2c2a30525 0x83437a841b141e 0x289a507c39b0c5a 0x289a5f3c20b040a))) (q (q (w 0x24025f4c2030412 0xc6420249018a16 0xa3c57c4beb8626 0x2f465e88bd495f3) (w 0x2a824c7c60f131d 0x343d24aa18a06 0x14e629c86588f4b 0x124a32cc5c71655)) (q (w 0x183c4f344938c1a 0x2cae5b38b3c93cf 0xf12391c4570e45 0xc5c57043c58b3a) (w 0x4f62c8813c95c3 0x2cba38dc5950e35 0x185c5cd4b2f8a06 0x2cb62818b2c967b)))))))) (q (q (q (q (q (q (q (w 0x13025b3c5d1176d 0x4c45c544c18c12 0x2a2e4dc8a8a9717 0x9223d8c59d0f61) (w 0x183453142498256 0x83630b820c94c7 0x2b2a4cfc5cf133d 0x114c49d4acb8c26)) (q (w 0x102630b84089277 0x4424b8c45112e1 0x162c395411188a6 0x1cae30b891e88a7) (w 0x237221cc60f0871 0x18545cb48dd8a0e 0x23b628588ec923f 0x230a539c61314e5))) (q (q (w 0x164432e48c385ea 0x2b1e3088ac68cbb 0x2d9a566c22d1599 0x17045314b678a16) (w 0xd260ff834894c7 0x2372229c60d08a5 0x183c47648dd8b26 0x283e30b8a0e91db)) (q (w 0xc9c1ce80630721 0x2d064028b40972f 0x2e6e1ea85890aa9 0x239638d855f11c9) (w 0xc0c17f81f7143d 0x10dc08a87690f22 0x1d1403a809f0bfa 0xbcc17a87bf00e2)))) (q (q (q (w 0x2ede14d8ad0943f 0xc043f282ed16f5 0x2dee08a874503fa 0x2dec3b487911789) (w 0x1ae43f38431086e 0xbd43df809f0bfa 0x1e445e34b7b85e6 0xbcc17a87bf03ee)) (q (w 0xbd45e187be978b 0x17b43fb4bc385e6 0x123424785ab0222 0x9fc127829b0fea) (w 0x22ec2908bc305fe 0x1afc35e84cf0c4e 0x1da408a88cd0812 0x1d143f88b2b178a))) (q (q (w 0x7f40ff81f103ee 0x182430385fd03ce 0x1f7c17a87bf013e 0x2f0e17982a90f16) (w 0x78a5e3ca031655 0xc041268bc702d6 0xbd43df8bc30606 0x11f25e1c2f30552)) (q (w 0x1fb4190817902d6 0x18241c887e3064e 0x2b541798b7b1316 0x1f8402c83030602) (w 0x2f1e17987e71786 0x59c01d81b313a9 0x4540418081005a 0x1da428f8521046e))))) (q (q (q (q (w 0x7dc5e287f11656 0x2f1c0f381ff03e2 0x1b1435f86310c4e 0x287c1c780910e8a) (w 0x1643f08b6300e2 0x18242fe87e71786 0x1f7c17a87bf0552 0x262c17987e90f16)) (q (w 0x3cc02b402d96f6 0xee00482e5015e 0x2ab202bc3b10305 0x11aa040c8bf088a) (w 0x271c17e4083887a 0x7f40ff8af6815f 0xb41cd87e68367 0x28fc595463185e6))) (q (q (w 0x14cc0f081bb01d2 0x6cc31887f10a62 0xbcc15482f50f7e 0xbcc3f0802d072a) (w 0x14cc0bc8be28c63 0xc0c1808a3f0a62 0x6cc3a2839f0fe2 0xe5431887e100e2)) (q (w 0xbd43df87eb005a 0x2cfc248402d85e6 0x14cc2988459038a 0x20f41ce87608367) (w 0x2cfc14482fc85e7 0xa341448b3e8c63 0x13ee18984fa8fd3 0x298250fc32708d9)))) (q (q (q (w 0x1b3408f4a618196 0x2bde1b78362955b 0xc6c5bdc45b0da9 0xa442d687d89787) (w 0xa242484bc584fe 0xc041748bc7851a 0x2f8e0168bd58606 0x2fb622c845b0a59)) (q (w 0x8e40a986890959 0x6dc0e281df0a5a 0x2fb451f8b3f005a 0x20f4193888e97df) (w 0x2f645f7830097e3 0xb417a8bd5005a 0x12b627d84ac97ab 0x9f227dc6890059))) (q (q (w 0x11a344c0cb0456 0xd1c2574047809a 0x8ac5a64bef88ee 0x115c3f481910882) (w 0x9ec13e828d17de 0x77c01684fb17aa 0x48a115c1e301ce 0x39c11580210196)) (q (w 0x8601681e303be 0x77c0f186891699 0x77a115c02d01ce 0x1cdc432468996ca) (w 0x21cc44080710eaa 0x1a243f4877910f2 0x2f54016827f0f22 0x860f1802109f6)))))) (q (q (q (q (q (w 0x9dc11a824705f5 0xb4154822b0042 0x120c54883ea8043 0x8ae30385fd064e) (w 0xe6c30385fd0995 0x1a26530800c8997 0x2cfc39b8b771405 0x1b2438a87a70eca)) (q (w 0x13408947a78de6 0xc043d3807303c2 0x2cfc0398a028f4f 0x1e9c18088650f42) (w 0x1fa6174879a8f4f 0x20c4548c2e9167d 0x22cc23687e9064e 0x1824303848314e6))) (q (q (w 0x21cc5484a738602 0xb40108153028a 0x29cc4408a90969b 0x4e427d809f169a) (w 0x840a283030512 0x2a42539c301005a 0xa241808a7310f2 0x8401681450606)) (q (w 0xe6c4374a7397aa 0x235a548c89b1076 0x235e30486070bfa 0x1c404581c30601) (w 0x21ac1ce875b169b 0xe5443c8837001a 0x20b4193884096cb 0x1d2c5a6800c97e7)))) (q (q (q (w 0x2fcc1cd83a51062 0x1e9c5b2848311ae 0xe540a88139013e 0x514548828904fe) (w 0x84181827102a6 0x2f5427d8a73005a 0x20cc1cd886691af 0x1e443d388d716ca)) (q (w 0xc0c13f828904e2 0x51427d8bd514e6 0xb4010815302a2 0x67a010c2f517c6) (w 0x13ee26384c500a2 0x2b6402881b5033d 0x150c3eb87a79312 0x8f430e8679087e))) (q (q (w 0x13742f087d30556 0xaa43038603131e 0x117c17a87cd0f0e 0x79c304851f099e) (w 0x1f6a155c5fd0042 0x258c15582f50e5e 0x189c24785a30e06 0x10c435d86b90d7e)) (q (w 0x17b2155c09f0bfa 0xbb42f644dd85f2 0x157408887db0f9b 0x123c24682ab0b56) (w 0xbd43e187870c0e 0x147c26786bd1176 0x27c21886bf0c4e 0x17f401081e70c12))))) (q (q (q (q (w 0x8d40a6890e8557 0x16e40708aeb0ade 0xaa415587d90e82 0x144c240802d05ea) (w 0xbbc5e382fe8557 0x1d0c07082090406 0x1f6a177c513074a 0x80c5e3890f06fe)) (q (w 0x17ac070437f8412 0x133c190847b0a9a 0x1d9c08a84091502 0x9dc05a80c90f8e) (w 0x4b40b4823504f6 0x181c2fe8bc70422 0x144c0f3809f0c12 0xb401082a905de))) (q (q (w 0x17c223dc2f50e86 0x6f40e080e10836 0xaac20d837f08f6 0xbd4010802d05de) (w 0xbd43e585130902 0xb45e38ad08557 0xdfe102820b0922 0xbd401082ab0faa)) (q (w 0x17f417785208557 0x840f3802d0c12 0x2f12177c2ab05ea 0xb404f86070bfa) (w 0xd437c88bb05ea 0xaac3e580e105de 0x1922155c2f50faa 0x81410582ef978e)))) (q (q (q (w 0xbd4010802d0556 0xbd41bf80208557 0xdfc01a80e086ff 0x80c3e840e185ea) (w 0x9fc3c88291178e 0xaac010802d01c2 0x482070c2f506fe 0x1d2a155cb2702a2)) (q (w 0x841d2839b03fa 0xe7c416437f81c2 0x7f41bf847b8ea2 0x9d21bfc0e10042) (w 0x88c22042758512 0x88e11182768c93 0x13f237cca8d0df1 0x227a3a0c4c706e6))) (q (q (w 0x2c223a1c88b0906 0x2ce40058767801a 0x14823c3c1f103ee 0x182430385fd0df2) (w 0xdfc01081e7013e 0x2c00686c88df3 0x1f460fb81f11672 0x27123e9cad10015)) (q (w 0x27c30486070bfa 0x1f561bf802103ce 0x1f6643982890fa1 0x1c005800d0e29) (w 0xa2414888d79102 0x11fa487c17103e2 0x243c01649c5969e 0x69a487c0e10042))))))) (q (q (q (q (q (q (w 0x1a2415541a78196 0x1a22539c8810d13 0x243c0168a731372 0x8407081f703e2) (w 0x29ce12982fe8d13 0x1acc4204a8d8b72 0x23c417f4a9190a6 0x26e40058a8d0956)) (q (w 0x840fb868903e2 0xb40708513121e 0xbfc1a788e6951b 0x26e40058a8d179a) (w 0x7dc0f8890f005a 0x2a36344802101c2 0x2204005890f15a1 0x7dc34481f1151a))) (q (q (w 0xb2344c02101c2 0x17ac4b5490f9796 0x248c218841b0842 0x120c29088550dfe) (w 0x18242fe8b0710e6 0x79c016809f05ea 0x116c22e868906fe 0x7c4487800b10ca)) (q (w 0xbd6070802103ee 0x1f542418aaf10e5 0xc5c22c82f504fe 0x1a24487800b08ae) (w 0x8407081f703e2 0x11dc22b87a485eb 0x120c3ec815304fa 0xb413f87d50902)))) (q (q (q (w 0x3840fb81f10d12 0x69c089490f8042 0x243c13d82ab03b6 0x2f2c01080e1005a) (w 0x20e20d3c02d05ea 0x11ac21d853b0ab2 0x9cc09c8609064e 0xfa41d788b3005a)) (q (w 0x181c37a894d07d6 0x157404f81a7016a 0x1e1a139c6890df2 0x9cc17ac87315a2) (w 0x384010815303b6 0x9ce0d3802d04e2 0x9cc17ac48305e9 0x840a981db0d12))) (q (q (w 0xb40d3827101c2 0x14ee17382fe84e7 0x17f413982f50a41 0x1a241bf81e70c12) (w 0x384010815303b6 0x9ce0d3802d04e2 0x9c41398ad10f35 0x7dc0f8802d034e)) (q (w 0x2142138c02101c2 0x9da139c84d0abe 0x1a243ea827f13a6 0x20c217ac271005a) (w 0x1e6c43983eb064e 0x27c30382f50f4a 0x7dc0f881a7016a 0x148437a894d01c2))))) (q (q (q (q (w 0x18241bf802103ce 0x1f5413f82770bfa 0x27e138802d0d12 0x115c46486490015) (w 0x144c04f8bef0556 0x7c40d380cb0b3e 0x9dc01080e103ee 0xb434487d504fe)) (q (w 0x21cc3e9409f84e2 0x843ec81f703e2 0x69c06580cd0d92 0x27c241802d01c2) (w 0x88c220409f8d12 0x49c00588c90512 0x9c404f8bef08ae 0x32c06681f103ee))) (q (q (w 0x144c344859f034e 0x27e0708021005a 0x1bcc15582891671 0x12fa0d3c1ff10f2) (w 0x2f2c005422386b2 0x21e40fb81f1005a 0x27c01080e103fe 0xa2453081a684e3)) (q (w 0x7fc43c802d0f0e 0x9c404f802101c2 0x341108274834f 0x1d40ed86f30196) (w 0x7c40168271034e 0x3840ff887903ee 0x231a010c09f0042 0x6440ef402d8aba)))) (q (q (q (w 0xb541698b3e813f 0x28605082c481c3 0x14b20d3c7ab0589 0x8a45a241db8986) (w 0x13cc2c183368443 0x9d60dd82c284e3 0x220443e855f1109 0x24dc2af8b368557)) (q (w 0x1c005800d0e2a 0x3409342f58556 0x49e22b80070016 0x48219bc21f0f49) (w 0x7c4018437f801a 0x19260fb82fc8ab3 0x120c2d446898542 0x1f4e0cc8a548df3))) (q (q (w 0xb0a3eac20103c1 0xcdc13c47d98452 0x263a442c0270296 0x2e4a347c4350d1e) (w 0x17f4552490f8262 0x1d040e084c6926f 0x12b62568b4a92d7 0x9e413d814d066d)) (q (w 0x29860a689c493a7 0x18342e082c10925 0x124e4de85e08583 0x18b435a8725082a) (w 0xf8a4dec5c511de 0x162c16048ad915a 0x2a360fb8ae88583 0x28821dfc327077d)))))) (q (q (q (q (q (w 0x16f2510c5c50c5a 0xa8424f85b90e72 0x2a360cc8a8c8e73 0x992552c2a10b71) (w 0xa6c0934aeb8432 0x49a552c5b9154a 0x1daa145c28b052a 0x1dba584c0210112)) (q (w 0x343b24b398a06 0x1de400387790016 0x29c653885ee969b 0x3400580070e41) (w 0x1c0914b4f90ee 0x49c5cd4b65801a 0x2c00387969727 0x1f825e2c831001a))) (q (q (w 0x1f025e6c8330282 0xaa3e0c0170042 0x1c140e74bd5892e 0x15bc2dc47058a86) (w 0x20b41ac885297c7 0x2fd62e882ba97e7 0x2fde01082f70fb9 0x98a5fcc20b1721)) (q (w 0x28360a08b67141a 0x2cac5a081b30432 0x165c267827f05b2 0x148c2928291144e) (w 0x1bb424b86c9087a 0x261c005800d000e 0x2d3c093845b0f4a 0xa8414d84e509e6)))) (q (q (q (w 0x149418041b3806a 0xd240ef41b38366 0x1c09181210922 0x116c279800d0016) (w 0x6cc01a82a10536 0x165c21e8a0c8693 0x2d02291c21905ee 0xac364852309ee)) (q (w 0x48c0d983490392 0x1c5a789870dda 0x49c00587a5001a 0x133c27284f3144e) (w 0xa4414d827f08b6 0x1b720d9c0350542 0x58c24a8369078e 0x12fc2a485430676))) (q (q (w 0x148c0e7846b08de 0x143c2e4843d030e 0x198c37188db1286 0x864131865f13b6) (w 0xd2617b859b0282 0x12561a489f704a1 0x261c59b84f71682 0x48c36386770d92)) (q (w 0x9fc2cf8513024a 0xa840938291144e 0x2cda291c0350536 0x1cd40cf8987092a) (w 0x9fc2cf85130552 0xa840938291144e 0x12560e480350536 0x21cc24a83611009))))) (q (q (q (q (w 0x1c22e844d1036 0xd4150829b0a46 0x13745b544958366 0x261c59b834904a2) (w 0x21cc1b08b410e6a 0x117422684591036 0x167c28984950016 0xa4451381b304fe)) (q (w 0xd414d82a1024e 0x3422e87cc892b 0xa8414d81b3092a 0xa440e48bd5006a) (w 0xd414d82a1024e 0x12565f68b3e8367 0xa6c0d9849103fe 0x26820d9c0350542))) (q (q (w 0x6ce0d9849185d6 0x13762e685c91011 0x1e82291c59b1115 0x197e005800d000e) (w 0x2c6a363c61511a9 0x14245b946dd8042 0x3e005800e8ddb 0x1b2232fc8650cbd)) (q (w 0x21cc005800d000e 0x28360a086dc8f9b 0xe3a58dc00d166d 0x190a329c1d10ca6) (w 0x5044464b199632 0x183c5df4b378fea 0xfc0d44b738042 0x137a01fc1d3039e)))) (q (q (q (w 0x64c5ad41a98042 0x25410b826a89bf 0xa4413b4b5b8042 0x10ae24f842a977f) (w 0x2c425fdc24f14e5 0x118436e4b11876a 0x190c38b86670b52 0x1c4a230c0210c5a)) (q (w 0x1674426465b8cb6 0x15744654bfd8b2e 0x117422c85b69197 0x1444285883497ff) (w 0x300e2688b669803 0x77a602c1fd0601 0x1fea603c2c304da 0x1f52604c0210112))) (q (q (w 0x80c18047d580e2 0xc9c28683909817 0x183c1cf87ae981b 0x4ac09c8bee981f) (w 0x1440bf819f039e 0x181c2228ad91312 0x1d32028c1c90c0a 0x30461ca807f0116)) (q (w 0x2952609c4230d6d 0x108c3424c15838a 0x108441f4c17884a 0x304a60dc5e11833) (w 0x6ac4534425884a 0x141454d851d0742 0x11dc0748bee8357 0xa0c14086228743))))))))) (q (q (q (q (q (q (q (q (w 0x304e13985a8914f 0x307601080890ff9 0x2bea608c0591821 0x21442e3884d04e6) (w 0x2ff4222884695f7 0x176c21a4c1f8b36 0x191c0a145db8a3e 0x191e0cd81e08287)) (q (w 0x10d2610c6e30975 0x13fc3d74c238842 0x2c8c4e247af8b86 0x309e24b85b8984b) (w 0x2dca5ddc1491775 0x171c27f84d11842 0x17962f286429843 0x30a60fd81f50f35))) (q (q (w 0x31606280f30225 0x3ce2ad83d50785 0x18b448287250925 0xa7c3cd44938842) (w 0xc0418182e91857 0x5ac3cd4c2d9572 0x30c65ce8ae8985f 0x2e443f44c338292)) (q (w 0x1e6a61ac301147e 0x30de55c81f703e2 0x248c2ed4c39985a 0x2dcc47783a50c4e) (w 0x183c2e380211082 0x1fa617287e88bb7 0x1b1a61dc5031051 0x210442788fd17a6)))) (q (q (q (w 0x15fe1a7857e8d8f 0x30f62b9829b0b75 0x308a61dcc3b1095 0x30ea611c60f074a) (w 0x2edc3634c3b83fe 0x8455c8841074a 0x1e6c0fe874d0b8e 0x7fc42581f703e2)) (q (w 0x264a61dcc3b0ffa 0x212429682a70a0e 0x6dc0c881bb130a 0x2db261fc84b0f36) (w 0x30fc15381c51752 0xcd25b6c84b0f36 0x130c23c8c3f8686 0x2d540bc86410a66))) (q (q (w 0x21244258b6d02d6 0x20a44d485090a06 0x280c61749a980ea 0x28fc61689a903c6) (w 0x26a661d83010606 0x1b1a5b6cc3b1859 0x1d344148841073a 0x5ac15081e300e2)) (q (w 0xc0c2e380210fd2 0x1ff44d48b6d0602 0x7fc42546c79876 0x2db608a88409353) (w 0x1d343638c370ee2 0x2db43a64c2f83fa 0x1fa40b581e300e2 0x30b43b883010606))))) (q (q (q (q (w 0x1e6a363c6c7185e 0xbfc0fb81f1048a 0x9144c24b6d8602 0x15740c44c2f848e) (w 0x2b760118adc8313 0x8415782b3119d 0x30de0b185a88567 0x7821e3c3c70ad9)) (q (w 0x2d4089456d80b2 0x31065e988d09877 0x281a621c0f10df9 0x17ba503c0210b9a) (w 0xd644144c458ade 0x5e45b58b9e988f 0x312e30986f89893 0x174c5078aab17a5))) (q (q (w 0x2104414883f0a06 0x212c0f388fd0042 0x7c43cd82e703fe 0x1b1c4288acf03ee) (w 0xbac3cd4c4d8ffa 0x314614d82fe989f 0x1a240f88c538f36 0x1e6a62ac2ed0602)) (q (w 0x31546264c578536 0xada363c6c710a2 0x31360e7825f84be 0x313262ac43b16cd) (w 0x133c4f14c4d8042 0x6a24f1c989009e 0x190c333821716b6 0x19ac6264b5b8042)))) (q (q (q (w 0x11144f1464b8c96 0x10fc2b2854293c7 0x188430f86cd0252 0x2bac09f813b012a) (w 0x8642e380210dba 0x1e9c292802a989b 0x83c3a64c59888a 0xa0c09d826298b7)) (q (w 0x177a62ec61d0507 0x1bae2e38b670dd6 0x291a62fc11f08d5 0x6040c2813f0276) (w 0x318e288882898c3 0xcd401280290225 0x3b4222834708fe 0xb2c26c85e298cb))) (q (q (w 0x3bc30c83010c3a 0x205441f842101e2 0x18442e387991086 0x79c4208c651092) (w 0x319c4da82ba98cf 0x50409f813b108e 0x7440ea81e70272 0x196463185c70042)) (q (w 0x60c1fe8430936b 0x84c2b38493070a 0x23bc49182b70bc2 0x171c0ca8963126a) (w 0x319e21080210c22 0x319c16782af18b9 0x20fc03380ef0c32 0x210c40a803d1052)))))) (q (q (q (q (q (w 0x196432186670f32 0x171c6318195126a 0x317601088410c22 0x4ec5438041148d) (w 0x79c0e7883f027e 0xaec16582cf0602 0x20544da8c5d057a 0x23bc35a87991086)) (q (w 0x19540ca8963126a 0x18442e38c630c86 0x104a15ec0211082 0x18741aa869b077a) (w 0x133c2b385690992 0x108407785e30bc2 0xad41588283107e 0x1ad429a87991086))) (q (q (w 0x199c0ca896311de 0x18442e38c630c86 0x6040bf80211082 0x26f21dec1871092) (w 0x20fc34dc6110842 0x171c63181a90426 0x26d601088410c22 0x211c2228c5912d5)) (q (w 0x79c0b881d30282 0x26d4165830105fe 0x318c32186550fc6 0x214442086110b8e) (w 0x61c424817f0042 0x26d636387c70ffa 0x840d482130d35 0xbfa34dc6110b8e)))) (q (q (q (w 0xb2c156857b8af6 0x73441f869b137b 0x199c15e83bd136a 0x1f8c0108c630c86) (w 0x1ff42e386c70f8e 0x213c42888410c22 0x4fc06142bd91fa 0x9fc31981cf119e)) (q (w 0xc0417f861d03ce 0x196415b82cb059e 0x190c32a8195126a 0xb021dec0210b8e) (w 0x2741de82b11832 0x199c14187991086 0x210430885c70c86 0x10fa160c0210432))) (q (q (w 0x187413f867908c2 0x60416582cd05fe 0xb0437e8a07030e 0x2bec2a282830f1a) (w 0x24d44ed86670e2e 0x318c0ca86430c5a 0xaf442682730432 0x1e64421884f11fa)) (q (w 0x1b1c3e387e30042 0x210430887fd0b8e 0x6bc52342bd90a2 0x7540e781630032) (w 0x10ec0a0846b08de 0x133c56c804f108e 0x17842f183550aba 0x205421080f10926))))) (q (q (q (q (w 0x258c3f187991086 0x24f451286430caa 0x65449a82b70426 0x20fc01086110b8e) (w 0x1fa462941af98c6 0xb0661a820b040a 0x20fc21089e71096 0x258c0d78849059b)) (q (w 0x18442e38c63032a 0x2544ea41af8042 0x233c09f813b007a 0x79c13f81cf03a2) (w 0xb3c157830105fe 0x205432c81af0596 0x24d43f187991086 0x318c3218655032a))) (q (q (w 0xf601086110b8e 0x79c05a8a9d03a5 0x211c0a08c3504d6 0xac415a884913c6) (w 0x3b401e817f030e 0x19540ca89630fc6 0x171c63186430cce 0xf601088410c22)) (q (w 0x80c523805b0e99 0x7443cd813f0276 0x79c14d82a1039e 0xb2c1678c3505fe) (w 0x210c40a86fd0576 0x19540ca89350f32 0x6be01085c70c86 0x26f4631869b107d)))) (q (q (q (w 0xf40d789b5039a 0x1f8c01086430cce 0x210430887fd0b8e 0x1f1c63182bd10a2) (w 0x1aa4089403d8d8e 0xf0c05281af986a 0x319460f855b07aa 0x3b43f1859b108e)) (q (w 0x1c940f3864a859f 0x21242e382cd186a 0x6ba166c7e318c6 0x13c125822f0146) (w 0x211c6328c1f059e 0x6be07687e30b36 0xe9420d81150d1d 0x80c425810b0e9a))) (q (q (w 0x1dc43cd8205037e 0x79c14d82a30542 0xb34165830105fe 0x3b40d78849030e) (w 0x184436387c70ffa 0xf415e88511082 0x6be21085e08217 0x307c027855d1835)) (q (w 0xaa166c7e30c22 0x2ea41058205154a 0x1574267884b1326 0x211c2f085e313ce) (w 0x1c9416688491832 0x171c01082bb0cd6 0xb363f1859b0c22 0xd5441f892f150d))))))) (q (q (q (q (q (q (w 0x307c4f184cd0e4a 0xb340bf81871092 0x211c30885c70f8e 0x20fa166c7e30b36) (w 0x263c37f89231846 0x1d341d28849022a 0x704101884b1312 0x1dc43cd8205036a)) (q (w 0x79c14d82a30542 0xb34165830105fe 0xf42cd88470216 0x214436387e30ffa) (w 0x284201ec2bd1082 0x42e010850b030e 0x1904613820518ad 0x133c2ae884b108e))) (q (q (w 0x178c4b685050a1e 0x19ac49a8725032a 0x9ac02c8c3a859b 0x4ec4ea42cf83a6) (w 0x25b42b282cf027e 0x190c4a189630cce 0x212c2828b73032a 0xb3415b81810582)) (q (w 0x3c40778c3503ce 0x210c40a883f0842 0x18442e380210f32 0x2ff442680ed0432) (w 0x318c0d442cd9082 0x210430885c7059a 0xb36426821917fa 0x80c3a681150bb5)))) (q (q (q (w 0xa84282879b0ee2 0x212c0f3829b0546 0xb2c160830105fe 0xaf401e8bfd059a) (w 0x1f1c3f187fd1082 0x4f201ec8510d8e 0x85c5238621155a 0xaf633c843e827b)) (q (w 0x1bd42a185d90a3d 0x183c49e862d0e0e 0xb36109810a8583 0x10ec4dd89871092) (w 0x15bc2dc848108d6 0x143c49e8a250282 0xb3e01087e30b36 0x1f1a1decb6b1095))) (q (q (w 0x26ea230c6c718c6 0x1522249c7e3183e 0x1c4c21f8543078e 0x18743118679078f) (w 0x176e22289ba8acb 0x11142aa818908ed 0x187c0c28c428313 0x15242b080990776)) (q (w 0x840ca89db0a86 0x3c441f43bb8d3a 0x9a413f8ada8ac3 0x73c0ea81e7133a) (w 0x19ae01082bb0c97 0xef2347c1410a1e 0x11b40f384810906 0x143c00a801d03a6))))) (q (q (q (q (w 0x74c0f38b6a877b 0x120424180191096 0x1b3408f846b08de 0x4f41de8269114e) (w 0x212434781850302 0x843cc8843102a 0x2fd200cc1410a1e 0x4f601081870c96)) (q (w 0x60414083bd13a9 0xa0c131826b030a 0x1e644218815056e 0x621dec1410042) (w 0x4f442483bd0432 0x24d432a8667144a 0x654321893d16b6 0x66010850f0282))) (q (q (w 0x20fa1dec2e7189d 0xad437b83550832 0x156c1d7866b02fe 0x111447786b50426) (w 0x24d432a813d1092 0x843218667032a 0x4f630a8019108e 0x9fc4ce86a103a5)) (q (w 0x192e13182b584d6 0x195409e866b8352 0x8430a86430cce 0x109c5378a12827b) (w 0x133c26a85f11096 0x291c365813716ce 0x212417685610c3e 0x96463081890576)))) (q (q (q (w 0x210c40a8213042e 0x14d40108799108a 0x4ec09f8139108e 0x120428e884a8577) (w 0x262423b89f7099e 0x5fc0e584d5888a 0xaec08582b71092 0x64423813d0272)) (q (w 0x22ec0ca8a0b126a 0x8431686f5127a 0xad436e413d8c2a 0x150a15ac0210432) (w 0x1b2c094843f0ac6 0x25439788ce8577 0xad409f82bb0c3e 0xadc14181850302))) (q (q (w 0x213410c8a070216 0x276c32a8667027a 0x11840ca8643126a 0x1e6442188150032) (w 0x1f1c3f187fd0042 0x185447e803d0d8e 0x2daa00cc841109e 0x1204241884b0416)) (q (w 0x1e6c27283b2827b 0x120c09e884b077a 0x212c1028b6a827b 0x4f62408483027a) (w 0x1ff415ac5d3107d 0x13b422340198032 0x1e6c1098b89130e 0xa6c1508263077a)))))) (q (q (q (q (q (w 0x50422f82cf04fe 0x1f8c2cd86430cce 0x840d9884b0a0a 0x8643258a06859f) (w 0x195433382cf109a 0x5040ca8643126a 0x14143f180210b36 0xb3e0d9884b0c2e)) (q (w 0xef4325c49f1549 0x304421843bd85d6 0x248c1f781d50866 0x1b9c37285b70caa) (w 0x2d9c0e081c7093a 0xf4c26784f9063e 0x17bc5c4841b06f6 0x261c2ab843b077a))) (q (q (w 0x185c2828021108a 0x15bc42381b31096 0x2e220e3c849030e 0x10ec1de8b67099e) (w 0x23141eb468f8ade 0x1a3c3c983150632 0x84c15b86710dc6 0x15bc0d98021108a)) (q (w 0xf42ed8849030e 0xf5e36387c70ffa 0x282c315825f0329 0x261c0e3868f0dce) (w 0x176c424818707ae 0x185c28287e30042 0xb3c42381b31096 0x1b1c3e3803d1082)))) (q (q (q (w 0x19aa0e3c0190ffa 0x185c32186670caa 0x97e10c80210a0a 0x13b40d584811549) (w 0xef430f85ed0dde 0x150c2a4855d013a 0x17543cc88150876 0x21240d9884b0c2e)) (q (w 0x11dc2678b24813b 0x4fc0e5809d098e 0x5fc0c2825f0272 0x276c37a8849056e) (w 0x18b408581a9126a 0x21345fe8219032a 0x841678847038e 0x1f1c28287e30ffa))) (q (q (w 0x6cc42586170d8e 0xad4420803d0032 0x6040e740198ffa 0x2f4a04ec021035a) (w 0x213c30a85ad185a 0x16c0f741c79082 0x122c31e8a470cae 0x9a400a81c70906)) (q (w 0x843cc8843102a 0x85442781410b36 0x73c0f38a4903ce 0xb2c01082ad03aa) (w 0x143c0a0809d1176 0x12c409e8c5e838f 0x26740ea413d8a6a 0x21240c381ef8dfa))))) (q (q (q (q (w 0x9ac45386cd027a 0x289404e81c704c6 0x190c49e86550cce 0x1e64421884f0c2a) (w 0x143c2cd88410042 0xa843cd413d8282 0x11ac2408be30536 0x166c4dd84ed0876)) (q (w 0x2ac11741c78fc6 0x261c2a9813104bf 0x71c22382cf89f2 0xdec30b893d144a) (w 0x15bc5c48c451096 0x1ff4010813d0366 0x641658841007a 0x504287859b08be))) (q (q (w 0x4f636387c70fc6 0x84321865503dd 0x199c51a86dc838f 0x8442786150c86) (w 0x19f419641ef8596 0x6ac1cd83a30dd2 0x185c287846d1536 0x19a405b82868357)) (q (w 0x6ac243863f007e 0x143c2cd81d3002a 0x61c182823d0282 0x1b74135827f038e) (w 0x199c51286f5013a 0x190c49e862d0caa 0x167c0d9884b0c2e 0x4f4426821903de)))) (q (q (q (w 0x20542cd850f0282 0x1ff401087991086 0x175436387c70fc6 0x641658841007a) (w 0x20fc0208418807f 0xebc2d48163148e 0x11142aa855b0aba 0x1ad43cc8843102a)) (q (w 0x84c49e88bb11de 0x199c1348015039e 0x1b1c3e381d50fc6 0x1ff401086430caa) (w 0x291c2ae8c36816f 0x12fc26780410bda 0x1e34061413d96ce 0x1b2c2ae863702c7))) (q (q (w 0x4f421d81370aaa 0x9a400a80b71092 0x7540e781e71492 0x84c10b82af055a) (w 0xb2c3cc8843102a 0x22ec33381951416 0x190c32a809d127a 0x2134010884f0c2a)) (q (w 0xfc423846103de 0x1f1c420801911fa 0xf43fe87e30d8e 0x6416587e30af6) (w 0x23f423086430cce 0x84420884f0c2a 0x1044ba40b78ffa 0x6c448084bd16ce)))))))) (q (q (q (q (q (q (q (w 0xcca09ec021035a 0x17b427189010aba 0x12fc26783690082 0x19e4378813716ce) (w 0x4f4523861d0c46 0xab412c81891092 0x20541098215042e 0x175401087991086)) (q (w 0x4fc09c88470596 0x138a0c4c5350276 0x157437885a90a32 0xda402285ed0c42) (w 0x17545b384bf099e 0x240409e862116de 0x2054132899d012a 0xb2c2b080210f32))) (q (q (w 0x18fc33a82d0827b 0x2124188813c8357 0x282c42386fd18ca 0x190c3338655032a) (w 0x14d4010893d1176 0x72c26a8848827b 0x62409e817f030e 0x19540ca8a0b108e)) (q (w 0x1bd449e88bb0c86 0x4fc09c80210c5a 0x188c120878c827b 0xeec21f86cd0186) (w 0x7440d682bb0c6e 0x210c40a899d012a 0x19540ca89db0f32 0x1bf449e88bb0c86)))) (q (q (q (w 0x30e30a80210432 0x12c406183110565 0x185401082190dfa 0x187412081628187) (w 0x430c81ad0c6a 0x2bac4ce80951202 0x19543cc8843102a 0x24f445d86430cce)) (q (w 0x158418880210c2a 0x185437e80c31092 0x642682190042 0x151436685630c45) (w 0xaec1dd8099087e 0x30e010819513b6 0x187c0618a35119d 0x61c0c281810576))) (q (q (w 0x4f442682190002 0x276c05b813f0276 0x23f430a8461032a 0x1e644218815109e) (w 0x1f1c3f187fd0042 0xb2c420803d0d8e 0x2122000c03f0032 0x21342ed89870d1e)) (q (w 0x2de3f182130432 0x21241bd868f059d 0x176c2b78b89188a 0xb2c36387c70ffa) (w 0x401e81b30032 0xf1a061c03f108e 0x54034413d8d9a 0x74c54d839b074a))))) (q (q (q (q (w 0x18bc311816102ca 0x71c0c38185027a 0x274131826b047a 0x6544ed87991086) (w 0x1bd432186670caa 0x5630b80210c5a 0x844ce8ac503a1 0x1a439782b280d3)) (q (w 0x195416587e30dfa 0x65450580b70c86 0x1a6423802118c6 0x188411e809915d5) (w 0x150c2a2843f0d9a 0x6140c085650482 0x4fc09d8069030e 0x2dc061884d002a))) (q (q (w 0x190c50589db0cce 0x1e644218815032a 0x17543f187fd0042 0x318c2cf88470032) (w 0x185c36387c7007e 0xf400081b31096 0x24fc27c40159082 0xfe5c48c4506f6)) (q (w 0x6cc00a8bfd0926 0xb2c01e87e30002 0x63fe82b50032 0x271200ac4e50a61) (w 0x7042644019888a 0x13d455d4069836a 0xde204cc5310a66 0x54c583827701ce)))) (q (q (q (w 0x2a2c1258586813b 0x30e12685ec816f 0x30a09ec1fb1891 0x39c1d540c3849e) (w 0x5862c5884c81cf 0x19145f1834f00f9 0x58e031838e80fb 0x14ca0c0c4450571)) (q (w 0x26220c2c4990752 0xd645044189836e 0x14b20d6c5110ba6 0x302c3cd40b98172) (w 0x4144828d0fd2 0xc0c10487e8838f 0x221a0e3c1c705fe 0x20e20e5c8f71362))) (q (q (w 0x21620f7c8930a12 0x217212cc5c30b8a 0x165444f42878b82 0x108442f42ad8b1e) (w 0x63c5a542b39146 0x142c2e18a64856b 0xaee0dd82c68573 0xb3e19388dd1129)) (q (w 0xc16183830b07d9 0xcb621085c50bc1 0x1fca199c44506e5 0xa1a1b4c59d0b2a) (w 0xc9c4f742878b8a 0x153c2a8804e86f3 0x7140de8ba88747 0xfcc1cc8a808753)))))) (q (q (q (q (q (w 0x232c2a243ab8646 0x9fc1a0870707d2 0x167446788ef127a 0xef6288882c8777) (w 0x20da1e3c3f50ebd 0x1d6a1ebc50909fe 0x118650b874b0736 0x122e01881b514a1)) (q (w 0xa1c43085cb1141 0x14442878832850f 0x1356222855a8927 0x21aa27ac49f08f9) (w 0x16643f644f98c1e 0xe7441545198b3a 0x151621984370842 0x16e41ec834f0809))) (q (q (w 0x108451043d98b76 0x15460f981e08a9f 0x2cc22b0c51100f5 0x143c18745878326) (w 0x20e4210807b0572 0xae640987951056 0x1ec46a839d0e9d 0x235215cc2b90a22)) (q (w 0x1ccc0f146198a22 0x2c5b2462f828a 0x15f414e85ba8c6b 0x261c52d81268c6f) (w 0x173c449463d8ade 0x238c54d463f8b96 0x143c0a086508caf 0x19a60b4802a8ca3)))) (q (q (q (w 0x9d2328c59b0ca1 0x26b443e427585c2 0x19e62e788688cd7 0x19f62c585cb0c85) (w 0x1a3e09881bb15d9 0x1a6e0a0832711b9 0x2c6a0d3c1a70585 0xb8415d469d90fa)) (q (w 0x141427288368577 0x20d2350c5111802 0x20da354c82b0b9e 0x2992363c5110a0a) (w 0x1a5a374c8d113fe 0x48413b46978902 0x2d0a377c0070016 0xb143d282290576))) (q (q (w 0xb3c44642bb92e6 0x10843a742cf913e 0x18d416446f18ec2 0x170442642c98f4a) (w 0x1c4e393838e8dff 0x3032399c41b0869 0x2182465c141177a 0x11442d348e38b8e)) (q (w 0x309c223445588aa 0x18f63d2863c91ef 0x18d249fc4970b79 0x1e9213ac2c304ea) (w 0x9d64b982750d1e 0x21724b6c225034d 0x25d631f88590b92 0x3e003800d001d))))) (q (q (q (q (w 0xb2616e82e10591 0x14c216ec24b0f49 0x20e24cec23915fe 0x12942de49ad8b9a) (w 0xbc421483249363 0x19140b78234864b 0x1e9437744298b7a 0x238e2e988e28ddf)) (q (w 0x2e224dac9eb1129 0x160a178c4ed05e2 0x111453049bb97f6 0x5e40b58476937b) (w 0x53e0a785f0938b 0x10c233dcac90cf5 0xedc1c2805707e6 0x27562108415150e))) (q (q (w 0x278e10980b5119d 0x143c350814f1065 0x10ec237414f8a22 0xb1c4fd811293df) (w 0xab40b0884e93f7 0x105c19c841482c3 0xce615289b0855b 0x26c614e85730b75)) (q (w 0x287a1d3c4e7074d 0x1a5c35649ff8282 0x1a3c161469793fe 0x1a3e2968b4b0376) (w 0x96443085cf112d 0xd641da890484b3 0x99e13387e4940f 0x216a1bcc59d06f1)))) (q (q (q (w 0x20da508c89d0b8a 0x2a4a50bc83509a2 0xb6c3cd4a1f824e 0x18d40058a1e9443) (w 0x292605980ea943f 0x1f8a4adc95b10a1 0x298628c88470b36 0x1bd41f78a330a41)) (q (w 0x29be1cd862d041a 0x222a552c49f0b71 0x26ce4d988470b2a 0x267a556c0b30219) (w 0x1bca1f0c6ed07c2 0x2aee0058007001a 0x2b6e10c83b50a91 0x2d2a390c0f50e41))) (q (q (w 0x2162576c52d038a 0x221a57dc8970842 0x13ea57fc7ef13fe 0x9a2583c4c7036e) (w 0x1cd2592c139016a 0x1cd62a985550156 0x2d6e2a9825f0aa9 0x187a5b2c573184d)) (q (w 0x125c33d4b6f81e2 0x26ee4dd85ec8cf7 0x1654193843d0da1 0x1b462e783b50432) (w 0x242406389270831 0xc8c02c80651616 0x2cbc26983210652 0x31e1ac85cf1152))))))) (q (q (w 0xa0c2b181b10355 0x86458889050216 0x1c1c3218667076a 0x2dba0d5c5cf127a) (w 0x2bc4550428381de 0xd6445480c70642 0x158e1cb8908818f 0x174c01c8b151621)) (q (w 0xe4c032861e924f 0x47c24480570d96 0xde44ff83b7017e 0xd0446d83e707d6) (w 0xe4477860b0d32 0xaf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,8412526040113757683728),(10,1139543212648169648),(11,11677450286),(12,1094503917570801798),(16,516155),(21,8560329705972183711912),(22,4969507302119076223058926465646624),(24,102816686669997),(25,12550750362),(26,2072760),(28,316947410474810426097557692478),(29,99517346242704),(30,138550948839510),(31,9335174031211019190460),(33,1139544858761240749),(35,792729752087707787),(39,9187577560622870315190),(40,411102310237582812497323806759119619489839),(41,2596450522304111551327669638905878),(43,431409340640366433570009458334846769344048209984049738492422927015970),(52,129206173704365),(61,309520677191744295699076333600),(62,76473745663680668939780273),(64,1094503917638443208),(65,886400735683257500131486654502),(66,2596450522304369846279847602159678),(68,12550848575),(71,1139547611231781084),(76,75264524628591471362441389),(77,17780452848007418070235588965379039238),(78,1040432681274704047),(79,1058442681200779430),(80,846779546229465235),(87,9150431837357253959832),(91,5111783787408652626005323712716967),(92,623997044324478273213512941740),(97,139104060121269),(98,10268860558),(99,151403796338741424174829609551114260667119267326814449939224322082),(103,100065759912075),(105,12617998514),(112,8412566580757278351528),(115,828762948562706598),(116,128104850071694),(121,133605830836370),(124,102814740168794),(125,129205234262155),(133,316949526648469116108895830063),(136,2535600817311215543840439949131810),(141,2170465435547780508135207559380998),(143,194621209395299),(144,91819019944070),(145,94018043199622),(146,98416089710726),(147,124806650757288),(148,14905419600110310195234),(155,194621209362531),(158,9335137971074227364009),(161,14352026281799475060742),(167,9335147005211717787695),(171,819750800968704134),(172,767559398716689967782268444694),(173,1035927981128999046),(176,16644980855),(177,100949364581849158054699025),(182,109962371203209),(187,124524082349806706056069180),(189,2596450522304369823761299306692634),(192,9335147005214604058805),(193,2028466290842674116885172300431366),(194,1085494517279621265),(196,8966180598543021482157),(197,896305464738879200474060775435),(198,1139544311555645621),(202,15348267597156779409470),(207,837765199746654346),(208,1053937981860438154),(209,1053944578930204810),(211,8633923006042299809964),(212,316949526648482626907777941530),(213,52662222792182406210083284515708352298018274727465998303025815586),(214,109411771653779054783848495),(215,940873120095352198417036828732),(217,16980582641),(227,12483436630),(229,131957100691567),(237,8892389116999019921579),(238,6899884020519520125071),(245,13577348635934796931113),(247,133056611369071),(259,1085496716772614289),(262,302093037066712479041694851134),(270,11289920815357093109778),(272,76171477315281164759933111),(273,896305464738879200475201789994),(277,2454451367623817491130021256298518),(279,837769598330101906),(280,1089973376620331187),(281,1089971177462849682),(282,8929061902373466046630),(284,132506990485680),(287,62481261175213735669985597362130321492),(292,9298280541963685331113),(296,1121524962492252266),(300,16913350779),(303,950361788171845811),(304,1532080),(307,128655075270710),(312,76473708765689468830515373),(313,1135040155125456982),(314,626470808635092574648852185256),(321,122407096840672632358789126),(323,16913416315),(325,1121521114201645228),(329,1532088),(341,1135043461781430389),(342,470971068878239273636822928933991622066182),(345,1135043453593067613),(346,623994626214584604382704558251),(348,2698586192935735396532923716404372347428397088),(349,626472620216036571570293244058),(350,213862125977699),(352,1393962652311667059055779540736362305766703152),(356,9335079425928473149594),(358,443221224191930844116536483887),(359,41210976791881932107353386592825229350),(366,1103507265045233832),(375,824254400864518190),(376,1139547611231772845),(377,1134986279256858705),(378,76171477310752275358351477),(386,1540295949585768470),(391,11693295535792812055505823179131254668426733699104),(392,499769),(402,16980222125),(406,114852675792886372848328764),(407,1121515068766748853),(408,1094478076094898330),(409,1094503917571121322),(411,8412557571359201657000),(412,1121528812863299737),(416,3514711),(419,127008761258150),(420,163354646046384696539016463816118745096239),(421,15906709713),(431,262466865186225991416331452422),(432,139104597409979),(434,103367511472571335861485647),(436,133053121749079),(438,103367400792108542938767439),(441,129207784546474),(442,1139544311153000629),(443,1139547610761625781),(444,886398317388842358911785164847),(446,1058470169796796554),(447,68915413320611904489603206),(464,74962256293718159898493070),(465,9187573052623585460403),(467,1085496716571312273),(468,1121528813870096557),(469,316948316947796188837672386582),(473,1139544312226742453),(477,338942507575925999366697141300182842228758),(478,7449870383),(479,255945292865768860939152497246357675181910094105821218),(482,12618009843415447429145),(483,9150233632238566301712),(484,75264192600716640590872729),(490,133605831123122),(491,16107036779),(492,1121530462466408600),(496,454638512247895626048990677272497998127166),(497,136904768684215),(515,67963555881682433734205539306254295058),(516,279807698323468961896357691409),(517,128655075172406),(518,16980074680),(519,1085482422853238961),(530,122408351372412926619615298),(531,139103523545288),(532,626472923480504640305651679401),(533,136904701575337),(534,16980582553),(540,2535581007247682056356713288040480),(543,194620672491619),(544,16242262243),(545,851282044666724406),(547,15705358563),(548,16242229475),(549,1139513522478481561),(553,309521584070576447955929595929),(554,13872528070710259392600),(560,131951059804241),(573,79172421288017),(578,1532082),(581,102816686645402),(584,16980517037),(585,15435948079),(586,8892141388229699272872),(592,1121529911972421813),(595,70729097265498520244568235),(597,1080992019110232232),(598,5111781311226231937892171847663784),(599,1117024664621220008),(608,874016801191291753827765051447),(613,2292167330180429690711001501270038),(618,1094503917571162290),(619,2596448046424512636448182318333984),(621,16174776465),(622,128655343706227),(623,1139539913509134509),(624,240186966904296145429062623246),(625,13429788193594314162220),(631,1058448728716075162),(634,1121523314097201318),(635,139100771729578),(636,131950053400672),(637,8707921672960638042284),(638,1135039063399170220),(652,126456051982423),(653,16711647415),(657,1089997561647743031),(660,72846377854976078946623630),(663,12987503193784427675728),(668,14905523218638552064018),(669,16980050101),(674,106390195055573522660458513),(677,127006881923177),(679,2596457949944826978039925647589436),(680,788225053955334286),(684,102816686661805),(688,2535593383625538982174657308123168),(689,136129065503738978077645951747797083570182),(690,276878198174164375577057872769416134793868303904604194),(693,13724936101522781667380),(694,96768768688143),(698,213862662848611),(701,93698687527364320412712998),(703,128107668988056),(705,9150688575525389566132),(706,1117027414004367540),(707,1085496717980688557),(708,1135043461982617780),(735,2974031),(747,139104597401773),(749,9335174031210683621558),(750,851282596369686674),(754,2596450522304369688636266511679514),(756,16175136941),(762,16174940333),(773,15643415502336132235326),(780,21270122678713468439715322540763504672),(781,129205167038618),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,127246046980276953306030118),(787,3481969),(788,2596450522304369846279847065141280),(789,3547451),(790,15237587132714522099774),(791,824254950418858126),(792,68915708518061078327165096),(793,3186967),(794,1026919682631098536),(795,1139547609419391129),(796,3547417),(798,626472924476817989062301679784),(799,133056611442779),(800,132506990731433),(801,15938563407515485061182),(802,1139547611231617208),(803,1058442681200525451),(804,103366442475689),(805,9187577554025263235241),(808,316949526094864129164860317710),(809,2231263150686984742239585045921806),(810,3547439),(811,21270122678718304954758607241495314479),(812,11585118260682304167978),(813,3055923),(814,38386042693122816755359914631568482326),(815,98967590600800),(816,262467771954377678683050688518),(819,3547447),(820,70126220951324129169359015),(821,15369650290),(822,20272958154299069681152071912466464782),(825,930969599633477189229053665305),(827,80273610948675),(828,128651115626587),(829,9187564043226314031257),(830,130568711429861604726628414),(831,14647165200672710262850),(832,3285347),(833,3039575),(834,15052993570294320398402),(835,3285357),(836,136901815558313),(837,1121523315305160857),(838,1441965),(839,5111766455945649823834142540218544),(840,1094477526137757862),(843,32704823687788554530160743906981377692891911479343),(844,3514703),(845,2596433187819015547555592005935151),(846,1089970077414260850),(847,517290344804090521748235789593562248249389),(848,139104126623791),(850,129359785610246975551922238),(852,15704481870),(854,100949254004974105169363023),(855,3416411),(857,12618090910408166268950),(858,3514715),(859,14942313105852063088706),(864,100949475365906288218857546),(865,102266258841655),(867,16107036719),(868,1035908187906162790),(871,851278747542053002),(872,19109883769414868961364594236221480998),(873,1121528814205984976),(874,129758144512204),(877,132506722107537),(878,93696104969681552993083430),(879,130873045800049725277618214),(880,2973999),(881,3481963),(884,2821300181224171059276249166908692798214963232),(885,517289350215702010939158209096960151347247),(886,12322906976431257542726),(887,68915560944110687472648338),(888,1134986277444886544),(889,1080944184179867760),(891,1094503917571096746),(892,930969599633477189230731780152),(893,131957100232815),(894,2596450522304369688635716151885850),(895,133049296576598),(897,3383667),(898,1360506089663693382950563239635904559797583910),(899,3449203),(905,2596450522304369769711506171609102),(906,1116972981198831736),(908,96218408689806),(909,12618090910408166268998),(910,6715263404610951700495),(912,1053927534754840682),(913,1090000867430719627),(915,12359895057215832047678),(916,101167352135815),(917,2535581007247682056356711945732113),(919,2072633),(920,1135043461982617785),(921,12987503193784427610144),(922,9003105606937009922230),(923,36574175471427282584936465),(924,9298280542513239851177),(925,227808473316528056540720521230),(928,9298240006267967209642),(929,9150675058121249792105),(946,684627416971264024),(947,564555066033151200969620537478),(963,1026919682966675598),(964,8633913992245169840270),(966,13872496542762679066649),(968,12416393279),(969,134156727894228),(971,80273610948686),(973,98967590600790),(974,80273610948698),(976,80273610948704),(978,1026919683100868776),(979,73450951463264431780536494),(981,1053937981860438171),(983,316950433342860874518473719856),(984,38690090862199362336251929),(986,1062978719844114637),(988,767558490878627124790486679577),(990,1135006073687965820),(992,12483674158),(998,1035926881885814886),(1000,8486529193589360418918),(1001,1058449279075877039),(1002,132502896590993),(1004,1094478076094898346),(1012,12684951638),(1090,68915671629080378624761991),(1106,783705507583754289),(1107,123617129618052973334986786),(1108,12322934001327489499206),(1109,15435964527),(1110,76171514204269010885206196),(1111,14020088512500382261301),(1112,131956831797359),(1113,3383655),(1114,750227330918927611300604690479),(1115,2941231),(1116,1117024659184681049),(1117,3449209),(1118,466993),(1119,1094503917638443206),(1120,2596433184796295188168745448374294),(1121,71948197688348574202777934867376496682),(1122,133605831188693),(1123,2596448046424512636445982758207520),(1124,129204361674891),(1125,18278974245657517641394291124476436494),(1126,12987016787981636935697),(1127,2596450522304369688634067220054038),(1128,2596450523211359444474287360557112),(1129,13023977843869375905854),(1130,2596450522304369846277648041885728),(1131,1116991675178483832),(1132,842274846687830140),(1133,3481959),(1134,38689869460746876463071270),(1135,100617260703910),(1136,3023183),(1137,16912441403),(1138,21270183533376267487165577360776413240),(1139,1121523863249158325),(1140,1058448728514674830),(1141,747749032988717620942231429162),(1142,2535581007247054731934273276076046),(1143,15790989454925808648254),(1144,8523422686684984516783),(1145,15704998011),(1146,16644882551),(1147,9187577559523291586744),(1148,16174743697),(1149,136351656632407),(1150,16644489335),(1151,136354878374007),(1152,91277847263391892245962766),(1153,1094477525801844870),(1154,309520677191744295698673778750),(1155,9298244509318241714380),(1156,2028466291749516060052333485178886),(1157,2596450523211064165938328320229401),(1158,1062978716085379211),(1159,9335133493863080468661),(1160,139104596893867),(1161,1139543212648366288),(1162,1044962122311065775),(1163,1139547611231568050),(1164,1139543212648317130),(1165,13392912725343566938174),(1166,16174743727),(1167,299615645720236278105166258193),(1168,80273610948694),(1169,3514721),(1170,3481935),(1171,33800002121857653590213876274597388003917609525303),(1172,16174743721),(1173,3449143),(1174,16174776489),(1175,3383643),(1176,2596450515956845183492593700913184),(1177,138550948356154),(1178,3416379),(1179,106389936675052950703570969),(1180,6863008530825745580095),(1181,2535581007851665260734022372622370),(1182,15495841549746455822398),(1183,1121528813870317752),(1184,16980345005),(1185,3481903),(1186,7822338331537795268742),(1187,2810167),(1188,16980418780),(1189,3449175),(1190,3383639),(1191,9335151511563212128460),(1192,138555109113975),(1193,102266795933759),(1194,2810191),(1195,12617900205),(1196,16979976365),(1197,138550679928951),(1198,1040432131183337622),(1199,127555698098265),(1200,2892119),(1201,3416445),(1202,16643973216),(1203,16617114724944771795730637837180223498),(1204,124806851911818),(1205,9298240006267967250602),(1206,73450877464594764864536748),(1207,14315123807345938333762),(1208,2535600816102142132265419658395682),(1209,16980418748),(1210,16242262139),(1211,136351925067834),(1212,102816686686381),(1213,133606032556210),(1214,16309330098),(1215,139100771729562),(1216,103366643826827),(1217,78624410157102),(1218,132503769120943),(1219,1139547611231699122),(1220,1094504467595583658),(1221,3383631),(1222,2170458015767001613512579800506382),(1223,13577366650333239574576),(1224,9298280537558256320614),(1225,1121524407836917846),(1226,16913465473),(1227,16644055153),(1228,1085494517078286505),(1229,136351656714294),(1230,1085497266192908432),(1231,316948317316753594907674402878),(1232,16174776493),(1233,16644874359),(1234,1089997560506671187),(1235,783706608773414958),(1236,97318524026966),(1237,136354877939814),(1238,133049161990203),(1239,74962293209726508034556072),(1240,1121529912375025817),(1241,16242229367),(1242,9150639005139001606187),(1243,16644964481),(1244,16711983288),(1245,1139547061408858300),(1246,8966176092741149466758),(1247,1058448728715903115),(1248,128654538301536),(1249,129206173802669),(1250,127008761127081),(1251,1116994424628682904),(1252,76171219020309195453202601),(1253,1035927975893524519),(1254,124524082331790107717861432),(1255,102816753819802),(1256,3121529),(1257,69823878640316744065187990),(1258,263429277486649782468122817134190659982712294680420358),(1259,1507377),(1260,133603012305043),(1261,3416435),(1262,114854926309179113775988844),(1263,837769594638655542),(1264,132506722107567),(1265,3630925215635640955436929567359031),(1266,916113412504594915006008148018),(1267,14020088508102268911676),(1268,139100771664026),(1269,9150422825756194070571),(1270,1507389),(1271,108207236208804011354669094),(1272,129207784136843),(1273,129207784038539),(1274,106692426492474327390945336),(1275,1139543212648317098),(1276,1139544862318485724),(1277,6125753222280540110774469824741423),(1278,916112505662629218849355423799),(1279,7261394825205866787606221721886767),(1280,139104060407989),(1281,103915594293390),(1282,96218677321870),(1283,20771581043231999854949007592952291390),(1284,896305464738883709021490470959),(1285,3416427),(1286,767558491911829442152278450223),(1287,344396994656636830198936608360344823775280),(1288,138554572234864),(1289,1085497268072218825),(1290,1044962122311188519),(1291,1080992561818869838),(1292,113648066524898540779143224),(1293,1135040155125456974),(1294,139104597278907),(1295,1058471268838637736),(1296,851283145454321750),(1297,916113412504594915006008279122),(1298,3449191),(1299,819754099772031030),(1300,133605831155925),(1301,96768768655505),(1302,15637807273),(1303,930969599633477189228986564633),(1304,102814672379947),(1305,136903694680169),(1306,1540153),(1307,1121515066820534441),(1308,12550865077),(1309,128452869835063674763034666),(1310,9150418326558371807384),(1311,1482928),(1312,819723858168487990),(1313,103366643818669),(1314,130870573684138420438614038),(1315,16616688732438838669006218255830958086),(1316,972894629849669768),(1317,1116996073896181912),(1318,1058449279075868826),(1319,1094477526070542490),(1320,102815948423322),(1321,14564253830),(1322,846779546095444138),(1323,1085463729074946190),(1324,14564352146),(1325,136905573990569),(1326,16617195862012337906097615151594356742),(1327,1094498968359362743),(1328,15436529783),(1329,37783396492997435614281784),(1330,2596450522304369846279847602012192),(1331,1139544860908757171),(1332,106390084312058685821747280),(1333,1139543212648317132),(1334,132506990739631),(1335,2776693246309239070548610923382879431212646448),(1336,139104597278893),(1337,16443179189),(1338,1085463728604979342),(1339,100063276326966),(1340,132506990739625),(1341,1080965077316993168),(1342,13356005721448725102666),(1343,1121528813870252208),(1344,2596440612436383308479007469862934),(1345,16174768301),(1346,134702725243050),(1347,12765709902292852490266),(1348,14564253839),(1349,9187577558973266985127),(1350,1058472918575866025),(1351,2515308503280075497729613917339700),(1352,1540294300922478614),(1353,129207784259722),(1354,11812544665),(1355,2596420805395754710868862205214752),(1356,103669742742809814099181590),(1357,111225898279992691584794671),(1358,10335993871),(1359,1121528813870399688),(1360,13577312604388730871887),(1361,1121529913046130869),(1362,1121530463137497257),(1363,12349415569),(1364,11342651537),(1365,12617949337),(1366,990909028627587212),(1367,127558852821192),(1368,1121530463808970968),(1369,1085496718383251629),(1370,12655042948649544515664),(1371,2596440612436530886939045735743510),(1372,1482905),(1373,8855464075063215849584),(1374,623996742166823858302160109778),(1375,1139543212648267957),(1376,1417361),(1377,12617965721),(1378,1540145),(1379,12987070831177098764368),(1380,127558852821209),(1381,7627097171416302116710106792591401),(1382,1099011912359174291),(1383,2072752),(1384,1507509),(1385,6937411064062484277705970576605191),(1386,103916064014390),(1387,1121521666105114777),(1388,1094504467595583690),(1389,7504793646388258560818869313167415),(1390,1049465169229701263),(1391,16711549081),(1392,9298280542513911234761),(1393,1121529913046163637),(1394,16711647385),(1395,136904768684185),(1396,1040428282691272873),(1397,767558491911644794567556259862),(1398,9298244509318241558704),(1399,8929070911221921120426),(1401,2028466291749516073564784185065478),(1402,103366643761299),(1403,14027415690),(1404,101716369547318),(1405,1135035756072149085),(1406,1103514961828012178),(1407,487323234015065443150389389893254056108079),(1408,6899906535768877908119),(1409,1085496717980590253),(1410,8966135548799832473746),(1411,8707921672960839467182),(1412,100065759191064),(1413,8523413684433464967302),(1414,1053944573828915243),(1415,1040450824424702118),(1416,7504793646388295530868210397569079),(1417,15369437304),(1419,126035018231867612016033842),(1420,2596450522304369688629668636606502),(1421,8929251051358054056050),(1422,132503702012077),(1423,747749032103273901555815071761),(1424,76171182131347188388020378),(1425,127008760782983),(1426,93697912912762799110160439),(1427,101167352037514),(1428,1121528813870399654),(1429,6863008549519725232191),(1430,111225898279992691517685777),(1431,12322934001327489499150),(1432,1085496717980573866),(1433,12214788186),(1434,1089968428347703312),(1435,9150620988537844391975),(1436,83570467921944),(1437,70730536080009972552138919),(1438,12987016787981905813536),(1439,8412526042313250930856),(1440,837768498281513018),(1441,9335169527061367193780),(1442,9298276039463032791218),(1443,16309330146),(1444,68915745429568572125208746),(1445,9298244509318241452204),(1446,810742502202212376),(1447,1053941280395296874),(1448,1094503917638443174),(1449,102816753819818),(1450,101716571013289),(1451,76473487157030168680571050),(1452,14832787602),(1453,9003105606937009897652),(1454,1139539913509036205),(1455,842269349196808334),(1456,1116976276981891161),(1457,6863008546769201127487),(1458,9187573055923462537397),(1459,13355929156955920621615),(1460,15237506044828867706894),(1461,1139543212648366256),(1462,103366106931286),(1464,282281160255261575416230772770),(1465,15643401989337891323963),(1466,103364026327180),(1467,96217066496016),(1468,1121521663957368967),(1469,129207986045132),(1470,9335151511563211866284),(1471,73146948904731627220058258),(1472,299616551934913580619765579808),(1473,100067235774527),(1474,12550873269),(1475,626471413208682846405227020459),(1476,1139547611231781052),(1477,1139542659670909103),(1478,103366643785882),(1479,12550865072),(1480,16711549097),(1481,76171477315255875388407976),(1482,623994626140594960057253593254),(1483,826977195503139602116999766033),(1484,1040455770549117063),(1485,9298276039463032750258),(1486,70729023428980979902275750),(1487,1053944579802652841),(1488,911162559004888583535338512432),(1489,134705611301043),(1490,139100771778736),(1491,1139540463399272636),(1492,1121528814205984944),(1493,1139547610761617589),(1494,70729060363004822636822699),(1495,1121523865061089449),(1496,1139544862318485692),(1497,104576584884155152513753114),(1498,131957033476281),(1499,2039989),(1500,1094503917571219657),(1501,1121523315976298665),(1503,136901480038566),(1504,9150422813659485626426),(1505,15772459234),(1506,98967590600782),(1507,833266548055834670),(1508,842269347653206150),(1509,1499317),(1510,1035927975088218151),(1511,16711983256),(1512,10201538649),(1513,16644243545),(1514,75264524642109965081100456),(1515,83569393999950),(1516,12282364073),(1517,12282355881),(1518,1053925882802675799),(1519,1089954680358510679),(1520,139100570378413),(1521,1139547611231748280),(1522,16711639193),(1523,1085467577835462710),(1524,819754100107386934),(1525,14564303000),(1526,16175112368),(1527,9150666051479267508390),(1528,1135033558256771143),(1529,7181434955),(1531,102266795712559),(1532,16712081577),(1534,16241319991),(1535,16711983320),(1536,15704383535),(1537,109412398870107956040917039),(1538,12617900177),(1539,56826413437437686773571754),(1540,12214452287),(1541,12617883793),(1542,12322888959833724805134),(1543,20771662180298961502433189843016482833),(1545,7626810005897562909231083434983480),(1546,8744598960837414461610),(1547,123315045737123898500644930),(1548,68725987057750),(1550,12214517823),(1551,1058470714988478519),(1552,37783285803524145505853482),(1553,106390084321065885076029457),(1554,127008760971407),(1555,1121530463808970936),(1556,1085466478122491990),(1557,833264898654019670),(1558,11812413526),(1559,132503299317935),(1560,579425760714622238660811366566),(1561,70730683680984159992774825),(1564,11745304662),(1565,10335928343),(1566,136905506881717),(1567,14027382918),(1568,41209151112541673873121609787688599608),(1570,1139547611231649980),(1571,58829979697227),(1573,113643491687329515422146616),(1574,152224739530851396889219471817413424212441342498516488676624785418),(1576,16711647413),(1578,13356465085861937504303),(1581,132503030120464),(1584,2028404386284037923464322595741730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2073597 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf22244c5730b71 0x18cc4b743c99592 0x2b4c19180950182 0x107c359871b0832) (w 0x252c3578925083a 0x24f40ca860b133e 0x2561da83590b92 0x3063c98315155d)) (q (w 0x5d4319c1b50c69 0x165c2c987ec95e3 0x2c5429187f2962b 0x2cdc167883a8a47) (w 0xb2c10c810a859f 0xbfc3ff885d10b2 0x5040414b158fca 0x2d042e88b4e8107))) (q (q (w 0x20342e8889296df 0x172442444dd89ba 0x2f944004bbd909a 0x20d41b6888697eb) (w 0x1ea40d58a0897f7 0xdb404a8359100e 0x1c5c22a81951416 0xfd438d83070c5a)) (q (w 0x20ca04ac93d1296 0x2543fd87e1141a 0x24f44a5892b17f6 0x1a5a04ac3f51802) (w 0x50444c8b1903ce 0x20e44498743030e 0x25440687f31116 0x416783f50b5a)))) (q (q (q (w 0x24f4512862d0e2e 0x300426e860b124a 0x1a6c42b40958a46 0x1f94000885d10b2) (w 0x2d0a04ac0951056 0x28320d5c2d904ea 0x21b443388011256 0x300404a893d0fce)) (q (w 0x203a04ac4dd0a46 0x21fc44a889f0692 0xbac1384275904a 0x9d430a865f059f) (w 0x266c4cb89b71356 0xa7c14c81ab012a 0x34401a827f0546 0x120449341ab802e))) (q (q (w 0x3004404883515fe 0x1a6c0c387fa84eb 0xc0c0f38b1904ea 0x24f43838a25007a) (w 0x148c26e81411802 0x9d629184dd162a 0x10f425f83590fc9 0x1f743f087ef030e)) (q (w 0x65450582750d2f 0x9d62918c0109ba 0x61c0a089d71631 0x1d0e40687f31126) (w 0x148c60084dd04ea 0x8644f6810a84eb 0x201c3f688871116 0x153a3d4c4dd0a46))))) (q (q (q (q (w 0x225c2af8b1513da 0x1522493c4dd112a 0x86437e84bf0822 0x282c49e8707030e) (w 0x26c2a14411832a 0x168c21082ad097e 0x204419583590502 0x10443fd878f101e)) (q (w 0x65450586af0e0e 0x114446e833b060e 0x289421e846b02ca 0x249c58a8141127a) (w 0x282c34b84dd1802 0x1d0c60084dd032a 0x13743d48275012a 0x26e2918c0101a2))) (q (q (w 0x5962e085c9112d 0x6ac00b82930135 0xc042538aee8137 0x9d6131821305ae) (w 0x300449e892b0282 0xa6406880950a46 0x5c04d827f0546 0x120c34787f0855b)) (q (w 0x2bbc2d481b50902 0x2be43fb84430abe 0xa640d582ad0fea 0x9fc15180950552) (w 0x18b438b80d10136 0xab629180171802 0x223c53183f5108d 0x6ac60082ad111a)))) (q (q (q (w 0x5c04d827f0546 0x9d20b2c1ab02ca 0x5042e1893d1256 0x1fcc44588931142) (w 0xa8c14c809502ca 0x3004068809b04fe 0x2560d58523002e 0x21b4433869b1081)) (q (w 0x25441688690fce 0x1b4401e4095802e 0x21843fb88110282 0x228441e889717ca) (w 0x26546008611111e 0x50436888408137 0x21b44338bf510a6 0x26c41688690fce))) (q (q (w 0x30040d58095132a 0x7045a74095802e 0xbb414f85ed0602 0x2c442ae8ab9006a) (w 0x1fbc2cb88090002 0x1fbc2cb893d0e0e 0x26e600885909ba 0x17bc08480b30b09)) (q (w 0x2ae401a82ed0546 0x106420d80ed0167 0x41da8109933e 0x13740ca86af06b2) (w 0xd1c09c86dc82cb 0x2cc01a842704fe 0x61c10c86fd01da 0x11040b287fb1062)))))) (q (q (q (q (q (w 0x24f4495809b012a 0x2ce26e80171802 0x1f841ac8a770211 0x30040ca86af0166) (w 0x2ce00b809b09ba 0x2cc084c3690001 0x3b461281128167 0x2bac37e8139016a)) (q (w 0x9fc0c382190dba 0x24ac2208b150ffe 0x59626e8c01127a 0x5c059809b012a) (w 0x26e08480b30fca 0x1b2c1dd80bf0c3d 0x10fc1ad80ef112a 0x2b6c48284150abe))) (q (q (w 0x24f438383b51622 0x1eb440f81950d5e 0x225c57d803d0432 0x300440487ef106a) (w 0x138c34386748167 0xadc0d8824105a2 0x61c10c81ad1622 0x1eec4418811018e)) (q (w 0xd644cf8905083e 0x1c1c31686f5002e 0x282c3578935127a 0xed43058925032a) (w 0xb2c572883a8213 0x86458882b70abe 0x4243fd883d030e 0x24f43838017007a)))) (q (q (q (w 0x2412084c195126a 0x1f843fb835914ee 0x5c60080b30212 0x137404a845f0882) (w 0xda401e40b38136 0x2ce04d80b3007b 0x6f4084c2091681 0x6ae55c82ff0606)) (q (w 0x254059816510b1 0xf405987e5002e 0x1164319403d8136 0xa7c14c802b15de) (w 0x26e16b830105fe 0xf62208095007a 0x8fc14183b10831 0xac1fa848115a6))) (q (q (w 0x22640d98641113e 0x208c43d8001018e 0x17541ac880d0f66 0x18b438b86f50882) (w 0x2494357893d1296 0x1b2c0d684cf0c16 0x12fc09b86810e1e 0x5c406818706b2)) (q (w 0x13740ca8a0b1126 0x19c0ea40b388be 0x136431182830276 0x2cc4508659150e) (w 0x12fc09b86cb0d9a 0x1fcc22f8359035a 0x61c3d9882310f6 0x24d400b8893101a))))) (q (q (q (q (w 0x19540ca8a0b0d5e 0x300442e84dd0c86 0x5c01e8839012a 0x26c01e87f317fa) (w 0x21c201ec0950882 0xa8c58889bb0bb2 0x6b426782ff1082 0xb2c43685970b92)) (q (w 0x200410c810b02ca 0x24f4383882d012a 0x21a42e481951416 0x1f9c2cb80171802) (w 0x110404d803d10da 0x6cc44a403d812a 0x235a04dc8971122 0xa8c14f89b704e2))) (q (q (w 0x185455c82ed006a 0x26544c883c88167 0x2cc308861708be 0x2ce01e80950882) (w 0x9c4063c29f0cbd 0x26dc55c82ed006a 0x19ec4354165885a 0x59443889950c1e)) (q (w 0xf404a84410166 0x2d6c09684aa807b 0x19142b78be30806 0x15a04ac2a30366) (w 0x225442c832707ea 0x221c40f88750f5a 0x23fc60087ef106a 0x1e9400680f280af)))) (q (q (q (w 0xa7c22e82050167 0xbb401a8b5b0602 0xfd446841659572 0x2cdc4f58b18847f) (w 0x9fc2ae81e7047e 0xbb401a8b5b0602 0x25447f80171572 0x300400088f300ae)) (q (w 0xf42238095002e 0x201c5cb874680af 0x1fec2e888348483 0x224437c889484eb) (w 0x81446b42ad910e 0x15c0b289b685a3 0x15e01e8447012a 0xc0414f8205024d))) (q (q (w 0x2ae4176803502ca 0xbfc1738b5a812b 0xbac173812682cb 0xcee2ae823e8657) (w 0x1e4a04ac0950079 0xbfc200849f0656 0xa8c322856f17c6 0x203c0c38894868f)) (q (w 0x157409c823f1632 0x217a1adcb5b17de 0xfd444a883b07c2 0x80c20d84610862) (w 0x79c1ad81271282 0xd4180827f053e 0x18b435c8ab905da 0xd1c47e860b124a))))))) (q (q (q (q (q (q (w 0x5c00080951802 0xcaa04ac057007a 0xd1e17f83030416 0xa6419589a1024d) (w 0xcaa1a3c347053e 0xa8c5f182ff093e 0x5d40b4847686b7 0x2521ddc29f0606)) (q (w 0xb9c46b409591e6 0xa6416843c985d6 0x6cc1e482ff0602 0xa8c2b7816485a3) (w 0x5961dd82d1136e 0x5941a3835b136d 0x4c41738b7c82cb 0x25430a816485a3))) (q (q (w 0x215a02bc03d00ae 0x98c5e681411766 0x1f845d987e4812b 0x24ac35782ad012a) (w 0x18b449e81950e2e 0x217a04ac8ff1802 0x232a0b2c8950b9e 0x1d6442482ad80c6)) (q (w 0xab441f4347910e 0xd1c2e788570e9e 0x300404a86a904ce 0x9c072409588c2) (w 0x2ed4257815706a6 0x153404a802b17de 0x3b408182130aba 0x294420d84f706c2)))) (q (q (q (w 0x250410181b50382 0xa7c46c81e71506 0xbfc180827f0546 0x25616c85d5002e) (w 0x82c10287a5034d 0xf2072c20512da 0xc0204ac057012a 0x40e16c897301ca)) (q (w 0x2540818be5136d 0x155202bc03d00ae 0x82c0598573048e 0x2d940934095840a) (w 0x82c1028095088e 0xa8c4dc8adf05fe 0x2e6c1668b40812b 0x91c12985548207))) (q (q (w 0x55c0818b4e82af 0x2ae409341038596 0x82c47e88f30206 0x5c17f8303037a) (w 0x99e01e809500ae 0x2d1439a845d0f49 0x81434642ad824e 0xa7c14c82ad059b)) (q (w 0x15c01e809504ce 0x15cc47b8156812b 0xbfc10582050f7a 0x18444ca82a315be) (w 0x25602b803d012a 0x312133c22f01e5 0x1de002800900ee 0x26e4059820904ce))))) (q (q (q (q (w 0xa8c17f8adf037a 0x40408942679572 0xcd4012802901c6 0x5cc0b4840308fa) (w 0x111c093868b093e 0xbfc56f81bd04ce 0xa601e8ab90546 0x38e30b86111139)) (q (w 0xc0c54a82e90559 0x40a080cab90602 0x2ab2081c2e9024e 0x8bc2ab83c307a6) (w 0xf7c1ee810c84cf 0x6fc03b82670e62 0x40c17f82ad0406 0x40455c88f311fa))) (q (q (w 0xf0c52c8a48855b 0xf7c1ed80ea868f 0x8bc1a385570b12 0xa7c104817300ee) (w 0x5c55c8101055a 0x2540718029007a 0x2dbc081402980ae 0x240441a409585d2)) (q (w 0x61c44841038ff6 0x11f444342ad9016 0x2a6c25a848108ce 0xe4419082ad0a3e) (w 0x40c0e88139071e 0x1bd432a892503a6 0x300431686430c16 0x11641d689068207)))) (q (q (q (w 0x2ca1a9c3170636 0x28fc54a80b3824e 0xb4c072435b97da 0x49c5a340e5826a) (w 0x82c07283618166 0x2e4a072ca8306b6 0xc0c14f835b8f4a 0xd4c3d243ad97da)) (q (w 0x82c10781271736 0x39401e43ad875a 0xb4c55540e58052 0x2a5416a83608777) (w 0x2be21b0c3bb0602 0x3dc4fd827f13c6 0x195416b8293090a 0x38c1b081e70c86))) (q (q (w 0x290a1edc2591802 0x2f9447e83db05aa 0xa401e801706c2 0x263a014c05701ca) (w 0xbac06340578e02 0x31e1808303147e 0x197c072c2e71555 0xd86063820b040a)) (q (w 0x197a080cadf0201 0x82c10283db9572 0x40a1efc3610202 0x18c43789b70b22) (w 0x1d4423d8be307c3 0x20b414f820902ea 0x31c0f3886b0ba2 0xf82200c8691002)))))) (q (q (q (q (q (w 0x7043a8847b1712 0x100432f82eb0406 0x20b406381e701ca 0x21ac43488010ba2) (w 0x30842ce884087c3 0xa6417f81570876 0x11ec03188ec8803 0x197a208c82d0ea2)) (q (w 0x10042088aa90406 0xf84438810103ce 0x20040c383df10d6 0x1f9c434803d002e) (w 0x173c38941018052 0x11ec031885317e6 0x26dc10185910ea2 0xbfc15188d910de))) (q (q (w 0x31c1b082d910d6 0x2b7a063c82d0baa 0x2a0c1d6865f0416 0xa7c14943618776) (w 0x1d442c88c0e875b 0xa8c0f3820310de 0x197c16a82ff0602 0x170c1b0886b075a)) (q (w 0x30041dd80c710e2 0x21a4416803d002e 0xa608080290fce 0xd201ec0c904f5) (w 0x3437740c7851e 0xd8639985f08203 0xc0a1efc0c70051 0x100601483e1851e)))) (q (q (q (w 0x82c1a98ab90201 0xa3c47c8401040a 0x15a200c3df0052 0x61c43c88c30736) (w 0x2f145a78b6f0f7a 0x300455c81ab0202 0xbfc0de82cb1552 0x5c147830303ce)) (q (w 0x15e20083df0052 0xc0c53d81690079 0x61c336403d851e 0x100402b803c8357) (w 0xa414782930052 0x6f410583da80af 0xf6e14782ff0606 0x177c321853710d9))) (q (q (w 0x1b9c3968b670dd6 0x21c446184d10c1e 0x197c06382cb048e 0xa3c554820305fe) (w 0xf840f381870ba2 0xf460088691002 0x5c01483db10d6 0xa4147829300ae)) (q (w 0x15e5fb87c08053 0x5a408040c78112 0x9e413d81bd048e 0x201406482ff0606) (w 0x31c14987910042 0x2c1a014c0290f22 0xf6e50f812708b6 0xbfc0de80291572))))) (q (q (q (q (w 0xf1a1efc3030416 0x1bc42ce820d14de 0xf1e07187450eb6 0x11f4267851f1111) (w 0xd54190817f0992 0x2e5c1c7839103a2 0x182c34c86550c4e 0xf8603188ef0c86)) (q (w 0xda61b484d514c1 0xf1e07183e1078d 0x20ea1f0c8e31265 0x10c42ae83f50b72) (w 0x20f441584210a9e 0xf8447783c71246 0x1dc1a3822f06d2 0x5cc0ba816908c2))) (q (q (w 0x455c83db1552 0xbfc0de82cb0052 0x5c363830303ce 0xd41ef80e3018e) (w 0x1d0422d863482e7 0x22221a3c127160e 0x133c28f87f10ca2 0xc840bf847d0992)) (q (w 0xe3c1c881d106aa 0x182c34c86550c4e 0x11ec03188ef0c86 0x2aa40ba81690ea2) (w 0x42ce8ab907b6 0x1b1c0f381bd0052 0x1f9c41680c7002e 0x21c430788010b8e)))) (q (q (q (w 0xf7c01a817310d6 0x270a0b9c2ff0606 0x44a1b4c4e9133a 0x1ac391808701be) (w 0x2cc44d78363088a 0x13a40db81c31386 0xc045f683a707b6 0xa6414f82a3041e)) (q (w 0xc041b48a1e80d7 0x116c27d40df97da 0x8140e1c127143e 0xa6414f806b01be) (w 0x2d042e387bc80d7 0x5cc035802881bf 0xc0417483da80d7 0x5cc14c829f0052))) (q (q (w 0x226c360888c86d3 0x160c11f84451076 0x8fe30589250aba 0x1d3c3ae8c4d13a9) (w 0x1d143b087530e7e 0x18c0338065060e 0x20e21e3c38f071a 0xf1c3f0882b15b6)) (q (w 0x1fec0b18746878f 0x99c224845f078e 0x1c1c357823f0bda 0x65433389250d72) (w 0x190c305862d127a 0x10ec47e86c70962 0x374089416388c2 0x12e07a804b020e)))))))) (q (q (q (q (q (q (q (w 0x8642af83b50a8d 0x2004437887110a6 0x58c43687070fce 0x16241f08267127a) (w 0x12c1b18319064a 0x5c363827f00ee 0xbe403589b7018e 0x69415188fd0002)) (q (w 0x1a41aa8203037e 0x7040da84c70876 0x5cc14f82990386 0x1d3a025c02906d2) (w 0x49c5e1406b8b8a 0x3761dd8077943e 0x49c5498bc30c69 0x58e07b861a81eb))) (q (q (w 0x171442b40dd81ba 0x12c06e802882e7 0x6fe031874c81bb 0x372035c06b0ec1) (w 0xf6a025c04b075a 0xbfc13c81bd048e 0x32614780c90606 0xa206ec58f1075)) (q (w 0xa3c149804b0192 0x82c01e40298096 0x12c0148aa9152a 0x2df419d88d68053) (w 0x12e1748346807b 0xd6c064c5c510a9 0x302a11fc2870f7a 0xf642f7426785aa)))) (q (q (q (w 0x172c2e9880c864b 0x1ffc2e6885c8677 0x174c3b5433b8676 0x174c3ee43478ee6) (w 0xa5455243638fca 0x82414488d686d3 0xeb618082ff0406 0x3400580070f39)) (q (w 0x127c5f18234878f 0x139432043df829a 0x106643c8aba8803 0x10b63b783ff1075) (w 0x2f14175814f04e1 0x20cc32081b31802 0x1b1c350850f0a22 0x9c62e78bb2829f))) (q (q (w 0xd821e3c855078d 0xbb424881c108c2 0x1d7c1ff873c86c3 0x10cc21a842d073a) (w 0x2a6c2a588f4887f 0x1a447982ad0206 0xe3c3ec832106aa 0x11842f685830722)) (q (w 0x262c60584910382 0xbb435f86270d72 0x7440bf81d30272 0x40e362865503ce) (w 0x2d3c5a080fb1525 0x163c31685cf0ba6 0x49c1e3879b11ae 0x1ae40e8817f0206))))) (q (q (q (q (w 0x79c17686c50caa 0x17b42c7802c8207 0x7043af874d08c2 0xb61768c0b0922) (w 0x2d3c5a080fb01e9 0x163c31685cf0ba6 0xb41e3879b11ae 0xa445e9810300c6)) (q (w 0xbb401a830104fe 0xb635c81c90052 0xbac60583610601 0x18fc0b086e881eb) (w 0x2cc17688d704fe 0x25240d98101143e 0x10cc1cd841b0832 0xf1c3cd83f7086e))) (q (q (w 0xa401680f5169a 0x163c50c402d8392 0xa440e0883b0bda 0x20a401a830104fe) (w 0x3d435e88bb05d6 0xa40168bc517ae 0xa2429d402d8392 0x203a016c02d01eb)) (q (w 0x15742c188c70fb2 0x11840e081b50bda 0x181c01084910602 0xa445e982eb1816) (w 0xd40e4802904fe 0x110e31a84f686c3 0x2d0416c8973066e 0xd8607a802106c2)))) (q (q (q (w 0x60420d830f1071 0x20ac5eb8829157e 0x53c41987951026 0x14442858c010d8e) (w 0xa3417f430f8a1e 0x12be146803488cf 0x724014830f005a 0xb42578360805b)) (q (w 0x174c2c7862c805b 0x1d343a787470ebe 0xa4435c810300c6 0x1d32081c289029e) (w 0x2502187c771022a 0xd8610884610a5e 0x454007c755001d 0x40c1b08491169a))) (q (q (w 0xa41488bd30512 0x40e17683010392 0x70c2c785d30079 0xeb40e383c71682) (w 0x7240818203041e 0xa240a7829104fe 0xf601682ed0602 0x1d2a081c0f70575)) (q (w 0x1dbc5e281151816 0xa41768103007a 0xa44144802d0392 0x53e1758c0a807b) (w 0x1d1a01ec03d0069 0x2d043b58c0b022a 0xa2425782ed0206 0xf401080350522)))))) (q (q (q (q (q (w 0x724014802d095e 0x1bdc0dd8ad8805b 0x108460587bc807b 0x10dc219839d0de2) (w 0x228a081c51111a6 0x1d3a15dc78507fe 0xeb61e383619816 0x10dc219842105e5)) (q (w 0x12be230843685e7 0xaee21f84210575 0x12d63c283f710a1 0x1356101820f0831) (w 0x2e4215dc2bb05e5 0x1a4445642f38412 0xa34096816902ea 0x10b41cd88b889b3))) (q (q (w 0x402216c433086a 0x26e417f8ad105d2 0xd4c08044dd8522 0xb5c17484d507b6) (w 0x144c17f8ad10606 0xba41ce83ac89c7 0x18621d6c3c71056 0x20ac41f83ad0b1e)) (q (w 0x7240148bd310be 0x25441748102875b 0xa45e9883d0f7a 0x163c08145238392) (w 0x8143cd88d7178a 0x7240148bd30602 0xbd42c780948207 0x1fa42f083db11ae)))) (q (q (q (w 0x258c08182cb05d2 0x148c21084330d76 0xa45e983e1075a 0x58415c40958392) (w 0x1e6c11f87bd09aa 0x121454183010452 0x138c144809505ae 0x72401484dd17a6)) (q (w 0xa3449440958a26 0x10e204ac0950207 0x2f141cd8b4f0842 0x12c0f387bd078e) (w 0xc0c16b82e90832 0x20a2025c2ff15a2 0x1cac44a40dd81ba 0x212a11fc75f1136))) (q (q (w 0x163c2d0874d165a 0x225211fc5e1047e 0x212215cc89b0872 0xae42c7884b0872) (w 0x11840f381c100a2 0xba460586550602 0x23d421680b30d8a 0x1ec21089a302c2)) (q (w 0x1b1c1f083ad0a46 0x1460e4802917a6 0x5841438c4111ad 0xb1c11481b505ea) (w 0xb5c07b84850602 0x12c13f828900a2 0x72401484dd17a6 0x215a028c0950d8e))))) (q (q (q (q (w 0x223a15cc83f0b32 0xae40d788510b32 0x16e4529855d08fa 0x61c57d41af87c6) (w 0x37415b89bd047e 0x6bc4bb88f512a2 0x1aec315862712c6 0x12bc46a86c50d7e)) (q (w 0x8d44af80cd0426 0x5d41f0827b04ee 0xb5c23081e702d2 0x119c55383030596) (w 0x1b1c028812d051a 0x1460e48029012a 0x1d3a04ac3f70ef5 0x40206ec82b00c6))) (q (q (w 0x2e4211fc2d305aa 0x108410643ad89b2 0x2f1420c89a307c7 0x138c08083c70f7a) (w 0xbfc18181bd15a2 0xa426e8bd307c2 0xd6c58d442d8392 0x235c600835314c6)) (q (w 0x83c10281c30f7a 0x70e0e4802917a6 0x1064210858f0419 0x1e6c3de8bc511ae) (w 0x10843c24353878e 0x10e637881150ee6 0x163c3c181150ebd 0x10e421886b90c5a)))) (q (q (q (w 0x12be5e9830f08c2 0x70c36383531816 0xa45e983e10602 0x298c34e41c38392) (w 0x235c1ad8c010a47 0xba40e483db0f7a 0x7240148bd317da 0xba41a9435b8386)) (q (w 0xa240e182f906b6 0x13745e9842d04fe 0x1440e4802907c2 0x26e411f82fe8387) (w 0x1444291423f8522 0x49c5e288d70442 0xa24521827f0f7a 0x2f4c16b82ff0602))) (q (q (w 0x72401481c3047e 0x18b44b181ae8387 0x33425786b90d76 0x9ec4af83e10862) (w 0x5d416b86c708c2 0xb2c21c820b02d2 0xa342338aa70606 0x72401480510386)) (q (w 0x2f4c271804a80a3 0x12e26e81c90052 0x3044c684451011 0x18243a3824100c6) (w 0x843ff87fd0ff6 0x14b44b8880a8183 0x80c16581c50bc6 0x120440680c11816))))))) (q (q (q (q (q (q (w 0x15742af85670ad2 0xa2451785ad1682 0x258c45d804b04fe 0x1ae435d86bd1316) (w 0x1ffc4078421126e 0x1dac3c787f90ffa 0x181c30180211022 0x72401484dd17a6)) (q (w 0x88417a404b80a2 0x235c09384211702 0x30613f83c70f7a 0x3040d7c0f71719) (w 0x13745e982ff0512 0x12c02881c90052 0x2d02025c04b05ae 0x30617f8c0b0512))) (q (q (w 0x30417482e51681 0x3063b581150e8e 0x1d54024806f1289 0x44c18b831b063a) (w 0xb1c13782270f4a 0x2d3408a80f7090a 0xb5c17f81af0512 0x724014804b0182)) (q (w 0x201a024c0510042 0x5d4190832708fa 0x18c18184e102d2 0x1ff43a383f7022a) (w 0xb5c010876b0ff6 0x1241468467154e 0xb40e4802900a2 0x80c1028460805b)))) (q (q (q (w 0x12e58987a48093 0xf1a028c20305f5 0x261a037c2e905ca 0x12a420240c18f4a) (w 0x70e5f186451452 0x13ea110c131059d 0xe6c46a423f89ca 0x21845b085448483)) (q (w 0xaee21f82bb0de2 0x225a028c2e900a1 0x2da2167c811030e 0xdfa18ec6b9073a) (w 0x27321a9c00b000e 0x10c5be435b8c5a 0x1fec2e9882a8087 0xf6e2b78a8a86ff))) (q (q (w 0x175a216c48306b5 0x12a617584ed0b06 0x82c257c49b1695 0xba45a744dd8256) (w 0x70410844e19572 0xe940f68a9a8423 0x120c32b44e38906 0x5d423b45238b1a)) (q (w 0x1ef229bc14d0a5f 0x212a29dc69d0b82 0x21222a2c77f07ee 0xfdc3fe454797ba) (w 0xd3401b45498ed6 0x20ea01bc0870116 0x307a045c75f00c6 0x82426a434d8b3a))))) (q (q (q (q (w 0xade01082b689ab 0x1f422a5c0211201 0x165c36e458590e6 0x1686126890e8b13) (w 0x8820d7c2e9035d 0x4c425442218366 0x28605180a08953 0xea2d1c511172d)) (q (w 0x163c517403b8262 0x172609687388b53 0x2e822ecc59715d5 0x14341bc45e18c26) (w 0x138e30984e286f3 0x23b230ccbed135d 0x172c588461b8042 0x42e2e8810a8c7f))) (q (q (w 0x10a2336c11d18c1 0xbdc3284429852a 0x19d628689fe8ca3 0x2b6a1efc29507bd) (w 0x8437e467b8b96 0x1a1e30a88c68d03 0x194a347c58f11c9 0x47452346538a22)) (q (w 0x2660998098823b 0x17922a7c6110a9d 0x142c0d545e58042 0x1a5e14888ac8357) (w 0x2da34dc509181d 0x143446540b79372 0x104601084108d53 0x283a05ccbed0171)))) (q (q (q (w 0x170416046c18a06 0xefe28683be8583 0x1762368c4450aa5 0x14042f045d98042) (w 0xcb6308832c8bc3 0x10a231fc59d0c7d 0x166433a4429825a 0xf7e09683de8ceb)) (q (w 0x1a3a33dc59d0cf5 0x183c3d7468f8c1a 0x6ae2e881aa8dbb 0x1aa234dc5c30d35) (w 0x6ec31a46a985ee 0x110e3d284428dd3 0x1bae3a381150ed5 0x2f62377c1b50341))) (q (q (w 0x84418046f78412 0x1be626888688423 0x1bf63ae85cd0e8d 0x1c063be85d10ed5) (w 0x1c3e3a385d30e9d 0x1a72389cbc10ff9 0xb9432f472395a2 0x340908bbe8e57)) (q (w 0x136402580070016 0xa444dc859f05a6 0x5d434b44d9837a 0x13442f04697825a) (w 0x22bc2278b708bc3 0x7ae2688c0303d6 0x1d02182c3051029 0x89c092472d838a)))))) (q (q (q (q (q (w 0x1cc60a98bee824b 0x1cce3fe83f51001 0x22ac444850d106d 0x16162f085848e73) (w 0x20b2256c4ad0c31 0x20f22f0c8670a1a 0x28fc24a46198a1a 0xbbe08182ef03fe)) (q (w 0x2d3a216c5010859 0x7dc0f882e50b0a 0x125618182ff03ce 0x1bc22c2c2e912ad) (w 0x108442b4743874a 0xba40f882fc8f3b 0x200420888688f53 0x1ebe28488328823))) (q (q (w 0x215a30cc619111d 0x15523ddc8070ba6 0x17b4093845b0f4a 0x2e740ef47d18bae) (w 0x235c1fa865e8fb3 0xa3459f47e98f36 0x1cce399880e8ffb 0x21a2441c1f70605)) (q (w 0x197a455c8010ba2 0x75c16148af9582 0xcde19b81d784ee 0xda036c06d0c8d) (w 0x1b2201bc1e10372 0x1bb20dcc6f30a02 0x26b43fd46478736 0x202c2e9885a8d93)))) (q (q (q (w 0x27dc0db823e9173 0x201c28687fa847f 0x92e1258a669187 0x21423d7c7af110d) (w 0x143441a46ff8dfe 0xc7a3d7c7af0a0e 0x116c29548c787a2 0x5ac18148cb88b2)) (q (w 0x23662408be291a7 0x125c23b81690491 0x84c0ac48dd97aa 0x28fc5c88b3e82b3) (w 0x23965ff888091c7 0x23b6309860d1139 0x23d61eb85031121 0x23de306860f1135))) (q (q (w 0x12f413882b113cd 0x18b437186b50e4a 0x183c0108b7311de 0xa1432e42b189a2) (w 0x240622b8b7a91ff 0x18c18ec31d0869 0x14244154907873a 0x2edc32f490f90b2)) (q (w 0xac2493cbf9059a 0x23d441a42b186b2 0x166c3f043d787ae 0x28dc5c848f59066) (w 0x166c3a249298542 0x23b647688a29267 0x9c237cc6f910d5 0x7dc5c849358d5e))))) (q (q (q (q (w 0x6b626881ac926f 0x2546415839b10b5 0x49c4abc29f1105 0x29f24bbcab90b0a) (w 0x1164015498786b2 0x21a24c6c457025e 0x6124c8c82d0a12 0x139411c41858402)) (q (w 0x20b430a883a8473 0x197c30a88d6932f 0x268e1058205133b 0x61c4da861510d1) (w 0x214a4d6c2a90f82 0x25ca4d7c85f0c2a 0x273621389bd85da 0x1d12476c8f711d9))) (q (q (w 0x1e9247bc7570282 0x12ba4eac225031e 0x275416244af8256 0x184441e49d5858e) (w 0x7fc18049e3905a 0x20d450b84ba93cf 0x13d24f5c3d7107a 0x1be443844f58292)) (q (w 0xa2c0a682768df3 0x7dc5a0428b8452 0x38c27c887093db 0x13e60b8807c81c7) (w 0x20ea060c1270181 0x142444a49fb9436 0x142444b49ff9076 0x6cc4504a09907a)))) (q (q (q (w 0x283630b86111132 0x5a507cbb70d39 0x285e02c806303c2 0x1b62197c29b065d) (w 0xb541174a19948a 0x8be17e82470096 0x26250dc1ff002d 0x8c0ad4099840a)) (q (w 0x287e02c8c0c8047 0x28a6150829b167d 0x28be0ef8add03c1 0x28de20c860f0f79) (w 0x2e42521c2a10536 0x23c428d4a4583ce 0xb400b887d013a 0xa44303886d0bf2))) (q (q (w 0x5844d98bfd0fe6 0x1b4c0e08a7e813b 0x26ce2748ba891e3 0x10c2523c24f0bdd) (w 0xfd40424a499246 0xa6434e40858c2a 0x5fc2644a51853e 0x294e1c781d106aa)) (q (w 0x299e01080891019 0x11a4dfc0ff137d 0x61c34040478012 0x15ac32d821c94df) (w 0xfd431b889e843b 0x196e43683ef17be 0x283630a8a0d113d 0x9e40a882270241))))))))) (q (q (q (q (q (q (q (q (w 0x2814005415184f6 0xc72545c19716be 0x25541b6431d873a 0xed40bd4955981a) (w 0x11f44334aa58b96 0x17ba555c321064e 0x15f42dd8aad849a 0x2c00387669577)) (q (w 0x1d9c0c88a568ecf 0x2b6e5a98aee95b3 0x17dc0a082190e09 0x1c162fe85fb0bf2) (w 0xfb256ec2e31889 0x13945d34aeb876a 0x13141b786d495ff 0x5ce0b9888e9623))) (q (q (w 0x2c56557834308e9 0x2fbc61280e908ed 0x15460c885509637 0xfb259bc78703c5) (w 0x2c5c0ca4b478682 0x94c1238556962f 0x1926146864896c3 0x1564324833705f9)) (q (w 0x301219bc13505a6 0x2d241814b6585ae 0x2d260cc81ff14aa 0x2ba42388ab30f35) (w 0x11c60cc8c2903be 0xbfa5b3ca9501c1 0x2da60e382d3170a 0x2da43cd820904c1)))) (q (q (q (w 0x182a0e3c1c704ce 0x30e401442619476 0x71e0e38841061e 0x2882187c4210865) (w 0x126c29942df85be 0x21242ce87ee9443 0x239e12688e69477 0x134442882e11711)) (q (w 0x2b7442842e1899e 0x1e6a56ec41b0842 0x134417088511756 0x7c452a42e1899e) (w 0x12225b4c18f05aa 0x9419a44898536 0x10ac5448b36804b 0x2da43cd814909ea))) (q (q (w 0xbcc3cd4335908a 0x2b74483874d04ce 0x2ccc420882906b2 0x5c30285f9038e) (w 0x23f43f18bfd066a 0x13d6303800114c2 0x1f8c5fe88fd0912 0xe3c1ac883e920f)) (q (w 0x2962544c60500c6 0x27542508c3d0152 0x128616f8845066a 0x99c3a6839f1511) (w 0x31443cd8607002e 0x262c41482df0942 0x264c170851d0dea 0x17e44838481093e))))) (q (q (q (q (w 0x166c47e8a610c0a 0xb8600087e317fa 0x12740c98333063d 0xcd4422802b0f36) (w 0x13c2b8800115c6 0xb844248a61088a 0xcce47e87e317fa 0x10aa28ec0290809)) (q (w 0xccc302c49f1592 0x29841708849088a 0xb863f18bfd11fa 0x2982199c8fd148a) (w 0x1f8c5fe88fd0942 0x1d32483c3330002 0xb8400081ed04ce 0x264e3038907002e))) (q (q (w 0x2f541a684f51475 0x29843cd89931096 0x241c19987e311fa 0xb7c14d82fc869b) (w 0xb840f38333069a 0x682170c00111fa 0xb14161804d0942 0x2b8c22282250262)) (q (w 0x41698001025a 0xccc19a80008667 0x1e6c0e28188869b 0x5da0c4c4450c0a) (w 0x170c268860f0c5a 0xb642dc88510aba 0x1e6c24f82cb0542 0x14140c4884905aa)))) (q (q (q (w 0xb841a68b830f8e 0x18120bbc3330002 0x1a6c4144189888a 0x79c10488490e9a) (w 0xbf45c1818910a2 0x127c150833517c6 0x5dc199800105c2 0xe94605874c8313)) (q (w 0x2b141a6c6dd1082 0x2142250cb8305c2 0x144c42484a1007e 0xccc0c4879b02ee) (w 0x25ac2d8822e807f 0x13c01582c315ea 0xfc22285db0326 0x5dc2cf85130002))) (q (q (w 0xcd419981890f36 0x20a201fc0010666 0x212442086dd0736 0x62616b800082ef) (w 0x5dc0f3822f8602 0x4428808905c2 0x65449a882882ef 0x106c076883f0b9e)) (q (w 0x1e6c3198941058e 0xbfc0218171049e 0xb8442282d90602 0xfc42786130002) (w 0x5dc60e884909fe 0x231450e41778a26 0x1a1c428855d0f26 0xa45e9839b00f6)))))) (q (q (q (q (q (w 0x71c414883f1082 0xcce3e38505109e 0x156c1ea80a90785 0xcd61128157058a) (w 0x111401f82e10665 0xfe5c1800102ee 0xfc199c27f0525 0x7043e9403f8002)) (q (w 0x14bc57444a1838a 0x12843cd84f58292 0xcd401f81991312 0xfe0008177088a) (w 0x40bbc2d90601 0x78401181de8a5f 0x89416982c28047 0x241e16f82fe8c0b))) (q (q (w 0x71c611803510a1 0x214446c884e926b 0x17142718a9b109a 0x1afc31686270b96) (w 0x7b41d289350d72 0x241a271c6170a0a 0x138c3a683030412 0x2e0c1708001107e)) (q (w 0x2b5c32244e38f8e 0x138e27188408d7f 0x2cf2206c40d0001 0x71c414883f0842) (w 0x214437f862d0d72 0xfc4208617081a 0x1f1c2828b8305c2 0x1552206c4e3108e)))) (q (q (q (w 0x2d4c12782d10986 0x144c52582450186 0x1982271c00105b2 0x74428f8041070a) (w 0x195431383b90a0a 0x1ad4305817b082e 0x4435285cb0cfa 0x106c2588921107e)) (q (w 0xb4407680ff01fa 0x93c4e784cf143a 0x5dc0b886330186 0x138c4268adb02fe) (w 0x21143cc884f0c26 0x14145c1851305c2 0xb645628029081a 0x2b6a008c7c70002))) (q (q (w 0xc040da81c11712 0x44150829b0f36 0x46206800105b2 0x190c1c2c5c5107d) (w 0x84c0a082630cce 0x1f8c01f82c3108e 0x1f1c2828b8305c2 0x2144307840d04fe)) (q (w 0x2c62271c0010022 0x14145c182e1158a 0x44428860f0f8e 0x198614c8c2a8c1f) (w 0x74c32786250585 0x189403188288c4b 0xc0413381e70e9a 0xb843f187c70a0a))))) (q (q (q (q (w 0x1984000827f1706 0x170c4244267881a 0x99c0bf81930c1e 0x198400888510002) (w 0x18cc1804267881a 0x504423803f15b6 0x1f8c14c829f04ce 0x420687c7108a)) (q (w 0x9fc5e88a6284cf 0xfc4268267081a 0x1f1c2828b83108e 0x2122133c01110a2) (w 0xa6c31a8193069a 0x2b6c133884f0542 0x504423803f158a 0x2e0c17088450fc6))) (q (q (w 0x44428840d0f8e 0xe14307403f8002 0x4601f801110a2 0x420684e315b5) (w 0x416b801102fe 0xfe1cd84368023 0xb12133c0f70001 0x44000826716da)) (q (w 0x2df2008c00105ae 0x5da133c1310afa 0x4008884b03fe 0x11e41a18024869b) (w 0x126c0a48a2103c6 0x444f0884a804b 0x103616f8a548687 0x4442580010a4a)))) (q (q (q (w 0xd0e58a834288f3 0xd0a271c0111351 0x131c2718ae908f2 0x2d2a1a1c0010332) (w 0xb7a23cc52d182a 0x42718a5515d2 0x12bc51f879a8c1f 0xd0c307818f09c6)) (q (w 0xd34008884b0002 0x12b45168b4a8687 0x7fc2cf8199031e 0x8c5aa8302895b) (w 0x4256860f83fe 0xd0c1a680111096 0x28a416f82fc895b 0x21140cc818f0492))) (q (q (w 0x12b4427860f03fe 0xd34008884b0002 0x138c20642498686 0x212c2248471025a) (w 0x92422081990022 0x19043cd42498002 0x6cc16c89ba8687 0x212c220800109ca)) (q (w 0xa1426b434d8022 0x2104014877117a6 0x210460c884f038e 0x1b4c42782730c1a) (w 0x212c12482e10fc6 0xd3442884490022 0x130c56d82fe881b 0x1a1a238c0010882))))))) (q (q (q (q (q (q (w 0x2ae43b88bd3050a 0x9cc2cf81c71082 0x314442744ad872a 0x1f8c238840d095a) (w 0xd0a1a6c34d05c2 0xd3457781930986 0x110422480111096 0xd0e00082d70002)) (q (w 0x6cc110844b17a5 0x3064314434d974a 0x21441ca81c71082 0x1e6a206c8290a22) (w 0x82c293841b1402 0x884420834d0c52 0xe5442581c7081a 0x211a1a6c8290a22))) (q (q (w 0xd3446a440d942a 0x441485111082 0x2e0c00882e1038e 0xd361ca82490f8e) (w 0xd34238c5cb107d 0x11c4426434d909a 0x7440318c5a88e3 0x540bf84ad83ce)) (q (w 0x2e0c008884b13ee 0x9243e385110686 0x12b628884ac802b 0x9fc14d8c13109d) (w 0x149e3cd82df05fa 0x213c17e827313b9 0x120429384a502f2 0x133c299827390a2)))) (q (q (q (w 0x1c9438b84ad0a62 0x144432186550c5a 0x212c000817f0326 0x190c32a80150022) (w 0x1f1c2888b8308e2 0xd3441482e10492 0x133c29282728a4f 0x74c328840c84e7)) (q (w 0x103628883930642 0x79c20686db037d 0x131c1aa82730a66 0x542938b31099a) (w 0x1c5c39286550d32 0x11c4316864311de 0x212c17087e30002 0xd341a18b830022))) (q (q (w 0x9243e388290a22 0x27941dc883e802b 0x46c5ea821b109e 0x194409d813f108e) (w 0x1e6c031823703a6 0x83c10584ad0e9a 0x205442181e7040a 0x2134008884b0fc6)) (q (w 0x1c1c32186550686 0x1f1c2888b83127a 0x2bba08dc2e10492 0x9cc09881c50376) (w 0x214408d85330a62 0x21241a680111096 0x2ef431687250e2e 0x14445c182e1002a))))) (q (q (q (q (w 0x412487c71052 0x5e45d682a68237 0x14cc5d2844b15b6 0x6fe16c82210366) (w 0x3b420d8271107d 0x5fc54289e9143a 0x6fc10584ad0f36 0x212c000811b0442)) (q (w 0x1954424834d0022 0x2ef447786b50c86 0x14445c182e1002a 0x5612487c71052) (w 0x2fe43cd82df18a1 0x46e306884f1506 0x2d4c4e784e50f55 0x88412482ff0186))) (q (q (w 0x408d885105b2 0x6fe00a80111096 0xbf4004804d16fd 0x2bbc272820b0342) (w 0xb640df8b430f36 0x46c42881b30442 0x212c0008249002a 0x82c29740158022)) (q (w 0x1363cd80111096 0x444258a830001 0x155c5668b588343 0x1341128577143a) (w 0x400a82d90342 0x173c1ac8260809b 0x11142c341a18a12 0x143c28588471092)))) (q (q (q (w 0x5041c28b18837f 0x111419a421b8a1e 0x69c0bf821b108e 0x8143cd82250586) (w 0x5417087e30392 0x212c02688510236 0x30740c480010022 0x286c117817503ce)) (q (w 0x444258c1d045e 0xb7c4b6879a8313 0x44425820b040a 0x8be2718001002a) (w 0x86c42384450055 0x1e6c11282c302fe 0x1f8c105820505be 0x214408d801505c2))) (q (q (w 0x4008884b009a 0x1f1c5c181e70312 0x23aa10dc22f09c6 0x1084314422f8a1e) (w 0xc436f86428493 0x46c4248b4b0b86 0x9fc5c7403190a2 0xbdc0a0866704c6)) (q (w 0x2f4c5bc890284c3 0xb5c61680fb05fa 0x13a413086c5086e 0x14cc1ca852d0062) (w 0x21140e382131082 0x214408d801505c2 0x4008884b009a 0x143c17b821b0312)))))) (q (q (q (q (q (w 0x424287e30282 0x12e4623883e8063 0x10ec2e1860b0dc6 0x6fc274802b1092) (w 0x214408d82e10256 0xbdc0e48001009a 0x14b426780150fc6 0x444258031108e)) (q (w 0x2c5207dc21b0312 0x14cc07d8b4b088a 0x62410d8031108e 0x444258015009a) (w 0xc615a8478802b 0x62401888451691 0x44425821b009a 0x600080150f8e))) (q (q (w 0x4601080890fb9 0x561f883f30d09 0x1362e787270d59 0xc0417f81710c65) (w 0x46e502815a81f7 0x62601085cd0c59 0xf9a0dfc5030481 0x1114549421b9212)) (q (w 0x9865b280288483 0x39e0738b690ff9 0x1a02138c91b097d 0x1d7a139c5970432) (w 0xc0a15ac73d050a 0xb7e148851b09b2 0x18c2170c1fb15d1 0x51407340e181c2)))) (q (q (q (w 0x1d545b480e1025a 0xcde144833681cf 0x7c40c782d5180d 0x7dc07343438ab2) (w 0x39e19b8343001e 0xd361f589470bb1 0x207a1c2c3f90176 0xee6184830d0972)) (q (w 0xb1c01a89cf01f5 0x194a206c0f705c6 0x5a4474444b82fe 0xcea238c19903c2) (w 0x21f4143c287081a 0x11e608a8b348677 0x12b617f824501f5 0xf12069c2e301a5))) (q (q (w 0x215414342e3929a 0x1cf2143c33b0b96 0xc9c575433b87ee 0x496066812489b3) (w 0x138e02989a507d1 0x1e92293c54510d5 0x3fc137821f0916 0xb642334125824a)) (q (w 0x9bc4dc8125075a 0x9be30b802c824b 0xeb6230847b10d5 0x11860ce89f11641) (w 0x122e14a84a51159 0x122c13d89d3016d 0x87c11487a5052a 0xa5c5e740b7824a))))) (q (q (q (q (w 0xb5417f42979372 0x25cc23387a48917 0x119e0d7821f05b2 0x21dc297c199098d) (w 0x1c0c2a1843d0ab3 0x21cc5e385ab0e2e 0x11dc016858b07fe 0xbd45a6845908b6)) (q (w 0x49c29d865f11ae 0xa3c14687a50d3a 0x2654149827f04da 0x6bc10f82290426) (w 0x2c4c05b421f88ce 0x87c05bc59f0522 0x4020d7c1af08ce 0x269a0a2c337028a))) (q (q (w 0x28437987a104de 0xb7c16c81b31302 0x25e413c8729028a 0x167c1488bbf1626) (w 0x1854016421f835e 0x1e844d3871504db 0x9e410f89810142 0x51416b81af0e52)) (q (w 0x2860d7827712f2 0x1f3c16b81d705f9 0x22044328615005a 0x28610f81af0142) (w 0x39a0a2c1ff17d9 0x51443c873716ca 0xb45e3891510e6 0x220443287790c2a)))) (q (q (q (w 0x87c22b813308b2 0x39e050828f04fe 0x38431a82f90585 0x38614682890686) (w 0x197c46b826d178d 0xb0a0a2c28d0512 0x5140ebc2d501f6 0x28414480e701c2)) (q (w 0x2ca050c1af043e 0x17b407a858312b2 0x1e4a070c9730c92 0xbe408040e7918a) (w 0xbb407041af967e 0xb9c5ed81ae81c3 0x247a10fc45b05d6 0x10640078b4d0372))) (q (q (w 0x7f4147812117de 0x2c09381e703fe 0x1c0068b3f0202 0x1924267845b01ea) (w 0x3864ac80e1043e 0x235a090cbdb0791 0x2564090864901ea 0x161446b40e181c2)) (q (w 0x2f1207acbcb17b6 0x2402090c3ff041a 0xa3c0d784950636 0x10840908b4d1586) (w 0x2f2c2c287cd0b1a 0x2dcc010862717b6 0x163428087bd1682 0x49c20c87310f9a)))))))) (q (q (q (q (q (q (w 0x2f6c5e5858505de 0x38407a83e10f82 0x2f5a070c0a10f82 0x1caa07ac5270736) (w 0xa2417f858517b6 0x4862c28bdb0cbe 0x161414882970201 0x3841e341af9796)) (q (w 0x2f2c5ed81c9035e 0x21a2070c1210b0a 0x13f42cc8b070216 0x210429b831310ce) (w 0x84c2a684051002 0x237c2dc8571005a 0x5d434b82cb01c6 0x2e4428d810302d2))) (q (q (w 0xa405087c11252 0x167c589810101c2 0x13e411a410b8522 0x6cc18183df02d2) (w 0x2c4c05081010216 0x29ea080c2910b3e 0x384095829100a2 0x814181410b8202)) (q (w 0x404148810b0243 0xb4081865e8203 0x2843e08035132a 0x40407082cd028a) (w 0x120409c8aaa8207 0x2cb41c881d30217 0x22943a8847b00c6 0x1bdc4574145905a)))) (q (q (q (w 0x195434c8627028a 0x174c32188ef0c16 0x2594429886b0042 0x26dc01688011082) (w 0x3843e081030d8e 0x214a050c1010142 0x2f2c05040e18ba6 0x26b430a88008143)) (q (w 0x6cc4f14101936a 0x273c31a4103932e 0x2ec1f5414582d6 0x2220dcc3f7035f) (w 0x954604421f84aa 0x17f4016882c846b 0xb611a87c50022 0x8d601080f70ff5))) (q (q (w 0x2d7c0a889cf1789 0x302401682350c5e 0xb20a8c0210ff6 0x9f401087fb03ba) (w 0x1d43cb80fd044e 0xb401087fb02a2 0x260c5e441519812 0xb40e481510006)) (q (w 0x7920a8c0210ff6 0x260c01087fb032e 0x54406680cb0f2e 0x2c0401681c91812) (w 0x32c3cb80ff032e 0x30243fd8151019a 0x10a016c021005a 0x18343de40cb8ade))))) (q (q (q (q (w 0x18543af40cd91ae 0x49413d41518ea2 0x49c4bd4125977e 0x8a452781b7028a) (w 0x9f4198824d02d6 0x2d5a0a2c22904f2 0x287c07441978262 0x7761fa843281d3)) (q (w 0x492113c4a50a65 0x1ba20a5c14b052a 0x17443ac423588b6 0xa7c17d426d8e8e) (w 0x19e4429426f8412 0x9f62b7855284f7 0xc3a117c2f7045d 0x16740dc42898c22))) (q (q (w 0xfe30b803e8373 0x6aa146c73b0059 0x162c4f241ab8042 0x88e2e78222851f) (w 0x2e9a148c4a10a5d 0x8ac016429792e6 0xb0e2c6842c8457 0x18f216fc4cb0059)) (q (w 0x185426b42ef97fe 0xbe62ca8aa485eb 0x20a042c58f0109 0x16541a640838a0e) (w 0x14e2cc8052861f 0x148a198c2850709 0x142415843378c26 0x3fe07f8a8a8563)))) (q (q (q (w 0x132012c1fb0049 0x4ac01b404d8a12 0xd0e2cc83be806f 0x644274890d14ad) (w 0x127c0a68476869b 0xe4652188ec870b 0x88a147c5c1051d 0x184c16142238a12)) (q (w 0xa2e14583848587 0xcc2041c59b0105 0x185c0df43318b16 0xcde2828336837f) (w 0x3fa158c5c50561 0x166402640ff80e6 0xde0f98036809b 0x7ce14f8299000d))) (q (q (w 0x19ca1dfc4970171 0x8721e4c5ff0bee 0x99411d83cf0126 0x2ec14283c901b2) (w 0x18e41fc85ff0c06 0x253438b86ab0cce 0x34e06982588127 0x87640f85d10ff1)) (q (w 0xbd2069c0d311e5 0x7643c343cf87ea 0x12f437081d487bf 0xdd6173837483ab) (w 0x10b60f88a030601 0x110e16c89730885 0x2c7a233c0630eb5 0xefa24ac751114a)))))) (q (q (q (q (q (w 0xfdc03d43bf8752 0x12d421087728943 0x132e21b843507ee 0x11c61be89f308e1) (w 0x135e581802500ed 0x7d42988af70991 0xd362748191069a 0x78227cc9f50511)) (q (w 0x14aa27ec9f312d6 0x139c588853115e2 0x17143fb451b86e6 0x164414288d08a47) (w 0x14de0c882408a5f 0x1dc29dc1910045 0x160e49987568aa7 0x68227ec4fd1525))) (q (q (w 0x214c41688690df2 0x146c535460d81c6 0x183e0df889a8a37 0x23a309c39511e1) (w 0x11ea0e2cc45038a 0xe3a312c38f165e 0x108441e45bf8b7e 0x111c59d8c308c4f)) (q (w 0x272a317c1f70256 0x148e0b981410a46 0x2232313c6271055 0x21da318c83b0a1a) (w 0x23ca319c8550b9e 0x18ce12c8633081a 0xd9c022838106bd 0x10541478097003a)))) (q (q (q (w 0x24bc38183e90826 0xed42c585c1129a 0x133200ec3f50842 0xfb2022c4c5046a) (w 0x29ba04bc26b128e 0x2843f9435f8a16 0x10564ef87f686cf 0x22c5cad715cd)) (q (w 0x6042ed463d8142 0x60609688e70956 0xfa43f680bb0ef5 0xa94060464986ca) (w 0x100e18b84030c6e 0x100a31bc39f0d51 0x100e18986bf05e2 0xf6415084890165))) (q (q (w 0x109c1788403069e 0x15bc073845711e6 0xcac07342f1850e 0xa1c178856f14b6) (w 0x13b414d82ee8807 0x191452d84031712 0xa1c2b788f305e2 0x7ec11342ef87c2)) (q (w 0x15cc551804e844f 0xd3c272818085e3 0x2aec12588e701a6 0x11aa0c0cc45011e) (w 0xd8c05d81411432 0x180430183470f76 0x5c05082130bfe 0x10ec261891703be))))) (q (q (q (q (w 0x5bc20281c307a2 0xd3c2da8175093e 0x2b5c31e86030902 0x30452d808f09d6) (w 0xbbc4a481c50302 0x23e14383e10ade 0x30404782a117c5 0xbbc4a481c50302)) (q (w 0x23e479828707c2 0x15dc12588c70aad 0x341ea89448183 0x2c3d28007024e) (w 0x25841b2400b8182 0x174c42f40c1807e 0x17c20c0c08f101e 0x92e213831f09e2))) (q (q (w 0x1d2a177c3b50f61 0xd963a287570d52 0xf4603181ed0d51 0x1792201c56f14b5) (w 0x52458d4405830e 0x13ae09c847c884f 0x16d605082ed1495 0x2f1403b8509169d)) (q (w 0x193e05080888c07 0x21ba328c24f1559 0x2b82307c83b0c1e 0x89407d46618a6a) (w 0x28e2162c2c5058e 0xfd446a46738536 0x67e0ec819e8cf3 0x29aa0ecc90309dd)))) (q (q (w 0x1da2277c4e50f6a 0x179233ec0a115ca 0x2120d4c1a90cda 0x23522f2c5c50842) (w 0x195a340c39d022a 0xd041f446578a0a 0x38607088008d0b 0x3cc05480a50289)) (w 0x52c22914be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(3,1026919682631073927),(5,5132051337499854574891833459310760),(6,1026919682631073939),(7,810742502202146832),(8,12214329398),(10,123314123386405015691821122),(11,11677450286),(12,1094503917570801798),(14,562167241795280801243010030236815235538978),(16,516155),(17,8486322025807343861928),(18,1085494518957334697),(20,1425561),(21,8560329705972183711912),(22,639039),(24,76171219020335034714685615),(25,12550750362),(26,2072760),(27,6457139632106493821062),(28,316947410474810426097557692478),(29,12147908752),(30,1094503917571096749),(31,12987016787981637378080),(33,9335151511563211866289),(34,1058470170803470504),(35,96768768565387),(36,97318389686353),(37,6789212565475876470904),(38,316944992623171196288982704190),(39,9187577560622870315190),(40,12349448337),(41,316949526094981240349438492694),(43,102266796621887),(52,129206173704365),(53,138548129783824),(54,1058442681200550027),(55,12684951642),(59,129204697268392),(61,309520677191744295699076333600),(62,76473745663680668939780273),(64,1094503917638443208),(65,108203104088588605979025455),(66,302093943650396725571251470398),(68,12550848575),(69,1116971880478531599),(71,16711630971),(73,56993165642638944734379681189286117401),(74,8486186877131357364311),(75,2393539759583294891717242340556822),(76,1121528812595183789),(77,1053910490579599466),(78,16241320050),(79,1058442681200779430),(80,183),(82,133605830910135),(87,9150431837357253959832),(89,1094500065857601704),(91,9298280512273448853676),(92,76171514199765411257778348),(96,2393604138813194525759505223508000),(97,139104060121269),(98,10268860558),(99,12215238719),(100,15368953979),(101,76473745663680669208248497),(102,9298276004824792498305),(103,100065759912075),(105,15704932475),(110,79170877382671),(111,9297996781647895527547),(112,12483256416),(113,16913399937),(114,16980025497),(115,134156727894237),(116,827014372628748166548098252879),(121,133605830836370),(122,1080947479962918993),(124,102814740168794),(125,125356943507627),(127,1026923531458699403),(128,9150639005139001679915),(129,16174293070),(132,6862999540671202861114),(133,3874248648877291397159),(136,2535600817311215543840439949131810),(141,69519950030907412308934790),(142,2028404386284037923462673126735878),(143,194621209395299),(144,16174743725),(145,94018043199622),(146,1121499123901980838),(147,124806650757288),(148,14905419600110310195234),(155,194621209362531),(158,9335137971074227364009),(161,14352026281799475060742),(165,1121499123834757255),(167,16979959953),(168,136349106577424),(171,133605830926517),(172,767576928252007049775317983254),(173,1035927981128999046),(176,16644980855),(177,15772115117),(178,136355146326136),(182,109962371203209),(185,138553901146214),(187,16980074672),(189,2596450522304369823761299306692634),(192,12483256440),(193,2028466290842674116885172300431366),(194,1085494517279613073),(196,15237587130515297517627),(197,896305464738879200474060775435),(198,1139544311555645621),(202,15348267597156779409470),(203,9335142475223409205418),(207,6862986027123474555018),(208,316948317353714637049302597674),(209,1053944578930204810),(211,8633923006042299809964),(212,1427413770109361549520324252310438000139231258),(213,32340979549720044529565710),(214,896306371543924372040243961903),(215,103367511405016790554042393),(217,16980582641),(220,12618009843414642122777),(223,302093037066712476842067476512),(225,76473745663672969271255192),(226,1139547611231649965),(227,704545),(229,131957100691567),(234,20272958268203758727243894502803685390),(235,1026923531458724013),(236,73450914353572713774268550),(237,8892389116999019921579),(238,106390195037559124419862560),(245,34714767716475112885402438281566097306805923577890),(247,133056611369071),(249,1026922431410020487),(259,1085496716772614289),(262,302093037066712479041694851134),(264,8855504611858042912912),(269,3813588058843119104646487105776688494496792582),(270,128655343706179),(271,12549873719),(272,139104463233197),(273,13355924648408021327914),(275,1121528812326477993),(277,299615645461891783584133873686),(279,11142297321521979711530),(280,1089973376620331187),(281,1089971177462849682),(282,130304208887976),(284,1139543212648112304),(287,76473450479738993235148974),(288,1094503917570834570),(292,21270183535852147381295920420040982560),(293,9335137994165783691452),(296,1121524962492252266),(300,16913350779),(303,950361788171845811),(304,12550611089),(307,9335174029561348718773),(310,1053944577050763280),(311,103365435662481),(312,2596450522304369891319141471076394),(313,316949526537802161915496316954),(314,128655343706190),(317,15704481888),(318,1139547611231699154),(321,122407096840672632358789126),(323,1982587),(324,12987070831177367224352),(325,75264598429064819509657769),(326,27808651527893742229381134),(327,13651153631026661179442),(328,1058470169796796589),(329,1532088),(331,139104060244156),(341,1135043461781430389),(342,8855491099955487432747),(344,309520677302469796687564628027),(345,1135043453593067613),(346,9150269686871960772624),(347,11585104750433446281258),(348,15436013658),(349,871585959133813122043715788832),(350,213862125977699),(352,170160791906163971358709191128892861464624),(353,36876702119275416187813944),(354,1094500066394595482),(356,9335079425928473149594),(358,1974445),(359,9298212957725321977899),(360,1139544862251368629),(366,1103507265045233832),(367,279805582297415733728296304662),(368,1085494515534741673),(369,15237447501882203758617),(375,316949224343263281998092230681),(376,1121529913650462901),(377,16711491729),(378,299617157098822182934153723936),(380,316947410733069348378386087962),(386,188024407744534),(391,284752808613717738307371589654),(392,499769),(398,2596420805395902280315100656181262),(402,9335174031757284933784),(405,139103456174248),(406,14020088509750865256508),(407,136903694917813),(408,36574249186331140179812377),(409,1531961),(410,133605830910133),(411,302093943761104205012525252655),(412,1121528812863299737),(413,5608458770086332391440),(416,3514711),(417,3813882065134531181969828853543102339344777250),(419,102264782938136),(420,163354646046384696539016463816118745096239),(421,15906709713),(422,132506923163821),(425,1026919682631073959),(429,2596450523211359417449391061450808),(431,316949526648469115558536011802),(432,103365703581712),(433,102266796204086),(434,4665404862538723675837768451358734),(435,16241279030),(436,1121530463137489065),(438,103367400792108542938767439),(441,129207784546474),(442,139104530170037),(443,1139547610761625781),(444,108202661326189092844003375),(446,1058470169796796554),(447,12483256398),(450,1121523315976364201),(456,1135039059909247105),(464,74962256293718159898493070),(465,9187573052623585460403),(467,1085496716571312273),(468,1121528813870096557),(469,316948316947796188837672386582),(470,16107307089),(473,1139544312226742453),(476,13356496618756112220227),(477,12550840473),(478,7449870383),(479,76171514199764861837574320),(482,12618009843415447429145),(483,98967590600794),(484,113643565487816607464349721),(487,299617157098822182934086615072),(488,279805581928444819058503049233),(490,133605831123122),(491,16108044399),(492,1121530462466408600),(493,76473745663680668939780263),(495,1026919682966675627),(496,16912957563),(497,2535603293493525515471898349789246),(512,1139543212648358057),(513,1139547611231617193),(514,2596450522304369891298249743392794),(515,67963555881682433734205539306254295058),(516,279807698323468961896357691409),(517,128655075172406),(518,16980410555),(519,1085482422853238961),(520,579412158749395354220035964975),(522,1135009372893569078),(524,1080962878159519856),(530,122408351372412926619615298),(531,9150666051479267565737),(532,9335174016363987919017),(533,136904701575337),(534,11745468558),(540,9297843639464321851425),(543,871584746666182607667114770464),(544,16242262243),(545,1139513522142937256),(547,15705358563),(548,16242229475),(549,423399674866911210705611251726),(553,309521584070576447955929595929),(554,13872528070710259392600),(560,9298240006267967332491),(563,8855085735304879267855),(568,1058470169796796585),(572,73146543022279771713445913),(573,79172421288017),(578,1532082),(580,136905507012789),(581,12550865069),(584,16980517037),(585,15435948079),(586,50181886336712497120082201007639355430),(592,2535593387554769270366283569037337),(595,70729097265498520244568235),(596,1139547061408850093),(597,1080992019110232232),(598,125356943499435),(599,9298244509318174343337),(602,1134990677303369817),(608,874016801191291753827765051447),(613,871585955591930147659150131232),(618,98967925956720),(619,8892389116449197031599),(620,846786654426093797340089016342),(621,16174776465),(622,1135039612953878697),(623,1139539913509134509),(624,1053946227929063530),(625,465546491759987470089584384200660914520086),(629,127558852591655),(631,1139543212648317149),(634,1040455770481967273),(635,139100771729578),(636,21270183533376267081364230986264936480),(637,8707921672960638042284),(638,9298240006267967234218),(652,126456051982423),(653,9335137998015148343476),(654,119311240331438),(657,9298194941127722131495),(659,131951596798041),(660,72846377854976078946623630),(663,2596450523211285630464298385334297),(667,8966176092740612628618),(668,14905523218638552064018),(669,71032878224385271357874344),(674,1080947480969617497),(675,128653061865561),(676,837753100084912186),(677,11142315338119512449038),(679,309520677413163774677482979388),(680,1058442131310518414),(681,71032878224387470448255144),(684,8707894651362940936298),(688,2535593383625538982174657308123168),(689,136129065503738978077645951747797083570182),(690,276878198174164375577057872769416134793868303904604194),(693,13724936101522781667380),(694,96768768688143),(698,213862662848611),(701,93698687527364320412712998),(703,128107668988056),(705,1035927979517992976),(706,1433773),(707,1085496717980688557),(708,11437499272096421175334),(709,1121523865866567833),(720,1139542662825058485),(721,100949106403997718168330257),(724,113643749955257344492765209),(730,139104865386648),(735,13392831637457912545294),(740,1135044011537260713),(747,139104597401773),(748,11437499272096421175318),(749,9335174031210683621558),(750,851282596369686674),(752,15435948128),(754,309521583886109006670890401854),(756,16175136941),(762,16174940333),(769,98967590600815),(770,133603213615274),(773,15643415502336132235326),(774,76171182126784209024958506),(775,614090799536271544917955166240),(777,1121528813869965393),(780,138553901154415),(781,309519165923712734181814820878),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,100950619109082000773431310),(787,138544975421518),(788,2596450522304369846279847065141280),(789,3547451),(790,15237587132714522099774),(791,8634098645878145671337),(792,136354877866095),(793,1917051),(794,1026919682631098536),(795,2292167327157782956148870212624398),(796,3547417),(798,86),(799,111829918476942290041921591),(800,132506990731433),(801,15938563407515485061182),(802,1139547611231617208),(803,100949475383920686996774982),(804,6937153591878675694053589070266447),(805,9187577554025263235241),(807,1531967),(808,139102986379445),(809,198094285300995605387404460046),(810,3547439),(811,2596450522304480558262888436203567),(812,11585118260682304167978),(813,9335142471920310231127),(814,38386042693122816755359914631568482326),(815,98967590600800),(816,9298280541962477576307),(819,3547447),(820,70126220951324129169359015),(821,15369650290),(822,247607957310063223079140941863),(825,16711639221),(826,108202698242195238399959087),(827,80273610948675),(828,21270122686147456347713885829465620512),(829,111829881506892948957519927),(830,136901814566936),(831,14647165200672710262850),(832,21270122678717397780706492209372012561),(833,3039575),(834,15827837888383175770134),(836,136901815558313),(837,1121523315305160857),(838,1441965),(839,309521584070549424160954171448),(840,1094477526137757862),(844,3514703),(845,309520677302469789538792636433),(846,1089970077414260850),(847,517290344804090521748235789593562248249389),(848,139104126623791),(855,3416411),(857,12618090910408166268950),(858,3514715),(859,14942313105852063088706),(864,42040648761796488061335077206675144752),(865,102266258841655),(867,16107036719),(868,133053390217294),(871,851278747542053002),(872,1099011915513651410),(874,129758144512204),(877,132506722107537),(878,37783285803524144297918512),(881,3481963),(885,6862873421734660751393),(886,12322906976431257542726),(887,1053939631262097546),(888,1134986277444886544),(889,1080944184179867760),(893,131957100232815),(894,1089973374069727248),(896,1053944577587634200),(897,3383667),(898,21436154476303134535663187721095340074),(899,3449203),(903,102264246067216),(905,1116994972370542650),(908,96218408689806),(909,12618090910408166268998),(910,6715263404610951700495),(912,1053927534754840682),(913,1089972276437516402),(918,76171182140359338062487722),(919,2072633),(921,136351924822074),(922,9003105606937009922230),(924,16108011631),(928,9298240006267967209642),(929,9297807593624872656977),(946,684627416971264024),(947,8412526041763293757582),(963,1026919682966675598),(964,8633913992245169840270),(966,13872496542762679066649),(968,12416393279),(969,134156727894228),(971,80273610948686),(974,1035896640617848925),(976,80273610948704),(978,1026919683100868776),(979,73450951463264431780536494),(980,12349464749),(983,15705358447),(984,38690090862199362336251929),(988,767558490878627124790486679577),(989,126456320450662),(990,1135006073687965820),(992,12483674158),(998,1035926881885814886),(1000,76473561196237180246589608),(1001,1058449279075877039),(1002,132502896590993),(1004,8633913992795529773222),(1012,1116991675178483801),(1089,12349464745),(1090,68915671629080378624761991),(1106,783705507583754289),(1107,123617129618052973334986786),(1108,12322934001327489499206),(1109,128655343706208),(1112,131956831797359),(1113,3383655),(1114,750227330918927611300604690479),(1115,2941231),(1116,131953878589552),(1117,3449209),(1118,466993),(1119,1094503917638443206),(1120,2596433184796295188168745448374294),(1121,126456320352314),(1124,129204361674891),(1125,16175112400),(1126,12987016787981636935697),(1127,2596450522304369688634067220054038),(1128,2596450523211359444474287360557112),(1129,11812544679),(1130,2596450522304369846277648041885728),(1133,3481959),(1134,623997044324487282064853745838),(1136,3023183),(1137,1121521663353413804),(1138,15369699448),(1139,136904768463029),(1140,1058448728514674830),(1143,15790989454925808648254),(1144,1121528813870252205),(1145,15704998011),(1146,126456051982414),(1147,8486322008206566809616),(1148,16174743697),(1149,136351656632407),(1150,16644489335),(1151,38386042693122816755359914631501127702),(1153,1094477525801844870),(1154,309520677191744295698673778750),(1156,2028466291749516060052333485178886),(1157,2596450523211064165938328320229401),(1159,15704383578),(1160,139104596893867),(1161,1139543212648366288),(1162,1044962122311065775),(1163,1139547611231568050),(1164,1139543212648317130),(1166,16174743727),(1167,299615645720236278105166258193),(1169,3514721),(1170,3481935),(1171,16712081504),(1172,16711876777),(1173,3449143),(1174,16174776489),(1175,3383643),(1176,2596450515956845183492593700913184),(1179,16711540905),(1180,6863008530825745580095),(1181,2535581007851665260734022372622370),(1182,15495841549746455822398),(1183,1121528813870317752),(1184,16980345005),(1185,3481903),(1187,2810167),(1188,16980418780),(1189,3449175),(1190,3383639),(1191,9335151511563212128460),(1192,131947905630289),(1193,102266795933759),(1194,284757342233196325944519417870),(1195,11745435801),(1196,16979976365),(1197,138550679928951),(1198,1040432131183337622),(1199,127555698098265),(1200,2892119),(1201,3416445),(1203,16617114724944771795730637837180223498),(1204,124806851911818),(1205,9298240006267967250602),(1207,14315123807345938333762),(1208,2535600816102142132265419658395682),(1209,16980418748),(1210,16242262139),(1211,15235145881),(1214,16309330098),(1215,139100771729562),(1218,132503769120943),(1219,109412398870107956041179215),(1220,1094504467595583658),(1221,3383631),(1222,127008962429102),(1223,13577366650333239574576),(1224,15704383584),(1226,16913465473),(1228,1085494517078286505),(1229,136351656714294),(1230,1116991675178483841),(1231,316948317316753594907674402878),(1232,16174776493),(1233,1117025210820075649),(1237,136354877939814),(1239,16644055130),(1240,1121529912375025817),(1241,9187564045425672847533),(1243,16644964481),(1244,16711983288),(1246,2072805),(1247,129205167079563),(1248,128654538301536),(1249,129206173802669),(1250,127008761127081),(1251,1116994424628682904),(1252,76171219020309195453202601),(1253,1035927975893524519),(1254,16980353224),(1255,102816753819802),(1256,3121529),(1259,1507377),(1260,133603012305043),(1261,3416435),(1267,16174776495),(1269,896344759624742105435148501034),(1270,6862999540671404408890),(1271,108207236208804011354669094),(1273,129207784038539),(1275,1139543212648317098),(1276,1139544862318485724),(1277,1135043461780512846),(1278,916112505662629218849355423799),(1279,136355146301551),(1283,20771581043231999854949007592952291390),(1284,138554169589871),(1285,3416427),(1286,133049564938337),(1287,1121529359666315378),(1288,138554572234864),(1289,1085497268072218825),(1291,6494019569317285339151),(1293,132503029923886),(1296,1085494517749383337),(1297,916113412504594915006008279122),(1298,3449191),(1299,819754099772031030),(1300,9187505471139035340972),(1301,96768768655505),(1302,15637807273),(1303,8597218666330316988586),(1304,102814672379947),(1305,136903694680169),(1306,1540153),(1307,9298239976027773534337),(1309,128655075237994),(1310,9150418326558371807384),(1311,1482928),(1312,819723858168487990),(1315,1139531664621772981),(1316,15827882929327587393616),(1317,1116996073896181912),(1318,1058449279075868826),(1320,1089972826193207410),(1321,454667425350445199289940817298676282417166),(1324,14564352146),(1325,136905573990569),(1326,16617195862012337906097615151594356742),(1328,15436529783),(1329,37783396492997435614281784),(1330,2596450522304369846279847602012192),(1331,133053121708095),(1332,106390084312058685821747280),(1334,132506990739631),(1336,139104597278893),(1337,16443179189),(1338,1085463728604979342),(1339,100063276326966),(1340,132506990739625),(1342,13356005721448725102666),(1343,1121528813870252208),(1344,2596440612436383308479007469862934),(1345,16174768301),(1347,12765709902292852490266),(1350,1058472918575866025),(1351,2515308503280075497729613917339700),(1352,1540294300922478614),(1353,129207784259722),(1354,11812544665),(1355,2596420805395754710868862205214752),(1356,103669742742809814099181590),(1358,10335993871),(1359,1121528813870399688),(1360,13577312604388730871887),(1363,12349415569),(1364,11342651537),(1367,127558852821192),(1368,1121530463808970968),(1369,1085496718383251629),(1370,12655042948649544515664),(1371,2596440612436530886939045735743510),(1372,1482905),(1373,1139547609688113333),(1374,623996742166823858302160109778),(1375,1139543212648267957),(1376,1417361),(1379,12987070831177098764368),(1381,7627097171416302116710106792591401),(1383,2072752),(1384,1507509),(1385,6937411064062484277705970576605191),(1386,103916064014390),(1387,1121521666105114777),(1388,72846451628415734097707150),(1391,16711549081),(1392,9298280542513911234761),(1398,9298244509318241558704),(1399,8929070911221921120426),(1401,2028466291749516073564784185065478),(1404,101716369547318),(1405,1135035756072149085),(1406,1103514961828012178),(1407,9335137998015148130492),(1408,6899906535768877908119),(1410,8966135548799832473746),(1412,100065759191064),(1413,8523413684433464967302),(1414,1053944573828915243),(1415,1040450824424702118),(1418,127558852821201),(1419,2596450522304591288283420611297330),(1420,2596450522304369688629668636606502),(1421,9150666051479267565734),(1422,132503702012077),(1425,127008760782983),(1426,93697912912762799110160439),(1427,101167352037514),(1428,1121528813870399654),(1429,6863008549519725232191),(1430,111225898279992691517685777),(1433,12214788186),(1434,1089968428347703312),(1435,1026919682832384142),(1436,83570467921944),(1438,12987016787981905813536),(1439,8412526042313250930856),(1440,837768498281513018),(1442,9298276039463032791218),(1443,15827837887833084313622),(1444,1085496718114906287),(1445,9298244509318241452204),(1446,810742502202212376),(1447,1053941280395296874),(1448,1094503917638443174),(1449,102816753819818),(1450,101716571013289),(1453,9003105606937009897652),(1454,1139539913509036205),(1456,133604757184693),(1457,6863008546769201127487),(1458,12550791313),(1459,8412566580757278351513),(1460,12550791341),(1461,1139543212648366256),(1466,103364026327180),(1467,96217066496016),(1468,1121521663957368967),(1475,626471413208682846405227020459),(1476,1139547611231781052),(1477,1139542659670909103),(1480,16711549097),(1482,623994626140594960057253593254),(1484,1040455770549117063),(1485,9298276039463032750258),(1487,1053944579802652841),(1489,134705611301043),(1490,139100771778736),(1491,1139540463399272636),(1492,1121528814205984944),(1495,1121523865061089449),(1496,1139544862318485692),(1499,2039989),(1500,1094503917571219657),(1501,1121523315976298665),(1506,98967590600782),(1510,1035927975088218151),(1511,16711983256),(1513,16644243545),(1515,83569393999950),(1519,1089954680358510679),(1520,139100570378413),(1521,1139547611231748280),(1522,16711639193),(1523,1085467577835462710),(1524,819754100107386934),(1525,14564303000),(1526,16175112368),(1527,9150666051479267508390),(1528,1135033558256771143),(1529,7181434955),(1532,16712081577),(1536,15704383535),(1538,12617900177),(1541,12617883793),(1542,12322888959833724805134),(1547,123315045737123898500644930),(1555,1121530463808970936),(1559,132503299317935),(1561,70730683680984159992774825),(1565,10335928343),(1566,136905506881717),(1567,14027382918),(1570,1139547611231649980),(1573,113643491687329515422146616),(1576,16711647413),(1578,13356465085861937504303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2073597 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a63b985c50f09 0x51630a86110135 0x8a621183fb0419 0xe8659181550741) (w 0x305c4b8869f114d 0xa041cd820d0452 0x169c24687250dea 0x131a1fdc62d0e2e)) (q (w 0x167400044238e5a 0x2ca2343c2550b4f 0x27aa34bc353024e 0x219a34fc1870446) (w 0x46c0f24095812a 0x7964b0836c8237 0xa3a352c0a1018d 0x97412b86b30d06))) (q (q (w 0x745244257876a 0x16ac34787170e3e 0x203c399855f04ae 0x421086070bfa) (w 0x8405087dd0f1e 0x95e2c28b40803b 0x203400e8bb70b92 0x9762ea86a50042)) (q (w 0x95e5db8bbb04ad 0xa3e5a084d7084d 0xa3c568824f0e69 0x111412b80a10b0a) (w 0x84327880704ba 0xfb212bc6a50962 0xfcc4a58183017e 0x30344aa869507e2)))) (q (q (q (w 0xa343a3839d04bb 0x1e3c303805900e2 0xb419380211006 0x974146428f876a) (w 0xed401683270c0e 0x104c563818284bb 0x1a4c4c586af0d72 0x2b1a146c4210b8a)) (q (w 0xd5c0c1801503ca 0xc9c304828d071a 0xdb200ac3b5005a 0x188400a83f3156a) (w 0xe7412e806100ba 0x56210802d0bfa 0x543a381fd11c5 0x74147811b0322))) (q (q (w 0x117c21086a50962 0x1fe4401878f04ae 0x401087dd100a 0x7604880050142) (w 0x1c40f188d302b5 0x17600280a103fa 0x1dac2a480bb156d 0x18630385fd0042)) (q (w 0x47c4c584070d99 0x10c42608ab70d72 0xc9c30486070bfa 0xf7c549411f805a) (w 0x1ccc61e8adf12ee 0xe74030811f07de 0x74406805d0e8e 0x1a9425880090122))))) (q (q (q (q (w 0x1fe43c7845f0842 0xc9c01087dd100a 0xb412b80a10002 0x2b7c5db8786803b) (w 0x47a02ec8050e66 0x17455b80bd002a 0x181c2fe839d00c2 0x200c3c784210962)) (q (w 0xc9c01087dd0ff2 0x2d8c01682570002 0x5635280a1003a 0x24e40a38a3f1681) (w 0x7f42a8806d03c6 0x745b180150e8e 0x22435280a10042 0x193c40040158142))) (q (q (w 0x28ba00ac0150042 0x2caa00ec1b70752 0x284150829b0b0a 0x1ea4352405d8d4a) (w 0x220c595406180ba 0x1a940308bb70142 0x2b445a0405d80ba 0x8435281f703e2)) (q (w 0x28fc59f40618606 0x1b640281ff173e 0x1a9400a8b9f1479 0x18402e80a10f22) (w 0x1d1c48f88008123 0x134404881e703fa 0x271c3b5806d1016 0x17440780610f22)))) (q (q (q (w 0x28430480211012 0x22400ac0150d4a 0x2ec000405d8142 0x1b65b3830080c3) (w 0x2cfa048c3ff09f1 0xc0c51f8a8302f2 0x175408fc03117da 0x28bc00e80fa828f)) (q (w 0x28424b8a290536 0x1f4a00ec30317da 0x56e0cc842312d6 0xca0f2c0a114cd) (w 0x2f7c340403381fa 0x284019823284af 0xcc1228ad08067 0xcc15f84ac8067))) (q (q (w 0x3ea019c48510fa 0x283443640fb98a2 0x6a418888ce84bb 0x19540e881d30cda) (w 0x6a413441d38c86 0xc0418182cb04fe 0x190c33381d303ce 0x9a419084ea8353)) (q (w 0x74e05d82850372 0x6a41c780f10ac5 0x2bcc28888ef0d32 0x242420f84308353) (w 0xca40d480650712 0x2ec0dc83c50646 0x1ecc014878117be 0x2843f9887b1046)))))) (q (q (q (q (q (w 0x144447789230682 0x20e442681e5013a 0xa1c42e825d10da 0xce3eb8033101a) (w 0x12f20d4ca510605 0xfd41f541b18362 0x7fc0a3425d864e 0xa361428268828f)) (q (w 0x1a720d7c3f9035d 0xa3e18082e511a6 0x228211cc23915fd 0x5bc3ec42bf959e) (w 0x126c0ed43118256 0x24fa170c02505c2 0x2f7c1fa889f053a 0x1614019429d87de))) (q (q (w 0x23c424b8b1486af 0x2284286824886db 0x1a7414e865b1116 0x2f7c1fa889f0672) (w 0xa1c0f2809d07de 0xe74506884d10ba 0x9261ab886d1072 0x283c14ec1fb05c1)) (q (w 0x23540f7850d1116 0xa1c50681e50492 0x21b441c839d013a 0x2572170c3570066) (w 0x23245938969048a 0x74c3f98153122a 0x213401981e5013a 0xa141b3415390da)))) (q (q (q (w 0x2740a984810b5a 0x6a20a9c86d141a 0x1e0401981d383fe 0x1a74170889f02a6) (w 0x199c4a688bb053a 0x1b1435c86bd1116 0x235421b81ef0a1a 0xcc0f2809d0492)) (q (w 0x20e41ce8a0d050e 0x1e020a9c35710da 0xcc0a9811503a6 0x1c8a0a9c35710da) (w 0xd5c0198a5112ae 0x74c12b878083a7 0x2740a988990a06 0x2134143883903ca))) (q (q (w 0xafa0a9c86d141a 0x8340df842108f2 0x20e401981e5013a 0x1e04436885d050e) (w 0xa3a0e9c84d17be 0x1c453a8201085a 0x7be01981530eba 0x15440d481d31132)) (q (w 0x54c3ae803300e2 0x6a60a98033166a 0x1adc1f8841d0419 0x5fc11181370d96) (w 0x148426981e703c2 0xc8c23a84811542 0x134376888b0642 0x1b8c0d484411126))))) (q (q (q (q (w 0x18b430586f5124a 0x7bc44c85030736 0x28340a9875d00e2 0xa1c42e884d10da) (w 0x27443d88231072 0x2932019c03303ca 0x9204ec2db01ee 0x163c33c41538986)) (q (w 0x74e26884088353 0x7fc57680af1695 0x14a436a40af8142 0x76c55741e58696) (w 0xe9c0b6808d03ca 0x6143ea820114ea 0x5c3bd877f00e2 0x144428685030efa))) (q (q (w 0x236304876f0a12 0x5b620e841f12dd 0x61620f83970861 0x185c3c181b30efd) (w 0x76e30887850c2a 0x110c3028577170d 0x5dc0ff81f703e2 0x2e2c221417785b2)) (q (w 0xb6418081ff03ee 0x7940c7819683cb 0x1f9a0bbc0a102ee 0x1dd20c7c7f10c2e) (w 0xd040dc419783b6 0xb644b9840c83b7 0x216c30b885283cb 0x21ac1e8882c83df)))) (q (q (q (w 0x1f2c43387e70ea2 0x2ec3f84201875a 0xe7454042238efe 0x185c5864249864e) (w 0x1f0408081b3055a 0x21a430b81448203 0x200430882ce828b 0x5140c381c90202)) (q (w 0x197c30887bc8203 0x6cc5fc867304af 0x5c4221428f9506 0xb6417f830116a6) (w 0xab6541828f132a 0x99c18080cb15dd 0xab407189b705b2 0x4060bf80a10202))) (q (q (w 0xab64338611111d 0xafe16a82d304ad 0x20a167c06104d5 0x1fda041c22f116e) (w 0xb4e05087e70c22 0xb6e04184810b71 0x1e9216ec45d05b9 0x81417f824512e6)) (q (w 0x22d411742e18416 0x49c06688dd0f9a 0x17e413f824517ce 0x4040e480a10bfa) (w 0x81410581e70426 0x38c066c2e105fe 0xce600486ee85c3 0x10c1338aef15fa))))))) (q (q (q (q (q (q (w 0x8c21a5c0cb0142 0x26dc065834b04ce 0xb8406681c90142 0xc4c2788296819b) (w 0x3360668300852f 0xb864008615101d 0xc4e40086111021 0x9f4223864b024d)) (q (w 0x177411880ab0ade 0x26dc07182d905d6 0x2d6a055c2470142 0x190426785e718aa) (w 0xb3a13ec2d90142 0x24ac13e89ab0282 0x65c338866f0dc6 0xb841058a95056e))) (q (q (w 0x6cc118899d1336 0x17e42fb82d905d6 0xb2c10980a10bfa 0x2a740d54231848e) (w 0x13741d482568357 0x29c0d5427d932a 0x2842ee83130146 0x50414782cb0426)) (q (w 0x2654169827d055a 0x91c0a280ab0462 0x2652051c101019a 0x22f42c440a797f2) (w 0x19bc4a1892b045e 0x17dc10c82b70ce2 0x18413440ab8282 0x2d6c2d88aec819b)))) (q (q (q (w 0x265451f83030142 0x2ac019845f088e 0xb2c05382bf0626 0x95a055c10105a6) (w 0x29c05581bd05ca 0x125c473827c8157 0x2ae4ca80ab055a 0x125c46e84890881)) (q (w 0x2edc4ca41ab8142 0x29c4d082568463 0x2c2a053c2310156 0x16042f740ab8006) (w 0x13c44ce831f05ce 0x8c64a481b309e6 0x91e17582e71339 0x9f605382ed1259))) (q (q (w 0x17ec2fb85bf0979 0xafe12782fc851f 0xa3c167c359135d 0x5140818101072a) (w 0x752147c0a70366 0x17dc4d58141059e 0x40c08085fd0bf6 0x6cc050899b028a)) (q (w 0x10ec01542cf814e 0x7443268a0b0976 0x17dc24c853303ce 0x4040e485fd0bf6) (w 0xa3c13e80a1028a 0xc8423f434b859e 0x1b9409c86990726 0x17dc1ac84bd03aa))))) (q (q (q (q (w 0x11044d785fd0bf6 0x51408181010a6a 0x75616780a70366 0x6cc12383d50495) (w 0xf741e985568497 0x14c414b8231063e 0x1b9c32a81d103ce 0xcc125843b0976)) (q (w 0xa3c1a588cb03aa 0x4042fe85fb0bee 0x9f412381450146 0x5420eac0a70366) (w 0x5460318301041e 0x26745098135174d 0x8c60d98247040a 0x15740d3870505c1))) (q (q (w 0x8c44d5843d0bda 0x266c0a280a30392 0xcc08081e70142 0x133c102899d0766) (w 0x91c081815103aa 0x8c605381b304fa 0x150c10c81a705c1 0x194c25985ed0aba)) (q (w 0xecc0198231072a 0x7444ce864d13b6 0x17e42fb81e7040a 0x4040e485fd0bf6) (w 0x2844cd81450146 0x91c0a881d5099e 0x29c0d9810304fa 0x17b415f899c834f)))) (q (q (q (w 0x14d40d982470442 0xecc248899c8463 0x133c0d382310066 0x9f4123815103aa) (w 0x29e08180a70366 0x20020d3c4a709ed 0xca0eac80b0c2e 0x47415b42318196)) (q (w 0x9f62ad80328497 0xa3e1d7843b0a7e 0xa5e20c86170cbd 0x1c1413f855d05b5) (w 0x12ec18485150692 0x19342288a0b097e 0x17dc117843d0106 0x2222041c59f0bf6))) (q (q (w 0x11da15bc8670c2e 0x29c02142bf8cd2 0xb3c2d88034859f 0xadc0508441057e) (w 0x28c0d381d50106 0x79c06580330392 0x51418080a70202 0xbb405380a1031e)) (q (w 0x20c05389b68107 0x28e2bb82d08107 0x4061c88ad1146d 0x20e04180a701c5) (w 0x112a053c3af0d09 0x51626284c706aa 0xc7a0d3c20b1529 0x6cc61e832f15c2)))))) (q (q (q (q (q (w 0xafe14d8296856f 0x29ca167c9170065 0x48412b42d18536 0x6cc2d884a5056e) (w 0x81455942b788ba 0x94c5fc825685b7 0xa6c12b42538366 0xb6c17f832f8542)) (q (w 0x94c0d98083056e 0x94e04182b705b6 0x2e410582d104ad 0x94c2d985af05b6) (w 0x29ca05cc1b30106 0x6cc12b81b3065e 0xdbc4e182fc84a7 0x81416d80990b62))) (q (q (w 0x129453c40998632 0x2e4273809904a6 0xcbc2dc40998106 0x95a05cc1b30132) (w 0x6cc05c84a5176e 0x332090c1210173 0x10ec23586d90cce 0x2842fe85fb0bf2)) (q (w 0x236c33a8102819b 0x13c01985890cc6 0x161c18980990142 0x5041518197019a) (w 0x2ea416d8481055a 0x20c16984e9040a 0x48413f81b30172 0xafa04cc0a10002)))) (q (q (q (w 0x6d426440b98542 0x1ad420983550602 0x7bc1da863f0e16 0x15bc2f880330836) (w 0xbac2eb84ed0aba 0x4041818f0bee 0x38c0f281d50142 0x176c03e40cd8132)) (q (w 0x33405c803480fb 0x2bfa04cc09901c6 0x26dc200824712e6 0x2e604c89950106) (w 0x1c2432a892514a5 0x79c2fe85fb0e1a 0x40c0a88a13072a 0x13944b982390172))) (q (q (w 0x26540418401048e 0xb82066c099136e 0x17dc2a1821903ca 0x1574050899b0bf2) (w 0x26741d980331762 0x91c4b98239040a 0x20c4ca84e50802 0x3360668099136e)) (q (w 0x544066843b0289 0x2e450983950206 0x91c4b9823903ce 0x265427285fd0802) (w 0x2e604c89b70106 0x1abc0768417135d 0xb7427d864d12fe 0x79c102820b045e))))) (q (q (q (q (w 0x17c411c8bb10836 0x266c0e485f712e6 0x2e44d584e50142 0x24641aa89f702fe) (w 0x20c04c8995136e 0x33416c823e819b 0x26544db80830392 0xbb44ca40cd8132)) (q (w 0xecc4d140e38132 0x115c22480e30472 0x265427280b9019a 0x20e0418099136e) (w 0x20c00b89e7136d 0x6cc13340998bfa 0xc040f882968173 0x20c00b8689176e))) (q (q (w 0x26604c81b30bfa 0x262066c959002d 0x38e4ca809985da 0x7fc0fb81f10201) (w 0x2642fe8083002e 0xc0c2c283908203 0x2642fe8083002e 0xea401141038202)) (q (w 0xc0c1808bf91452 0x4045f680e30142 0x17f404180170206 0xc040db8a288207) (w 0x2fb408180e30606 0x17f4041801703fe 0xc0c0db83908107 0x40c04c80830602)))) (q (q (q (w 0x2fa438e40838202 0x18da04cc0a10fc2 0xf42071c82b01ba 0x240c4ba4101873e) (w 0x26004800501a6 0xe8418c85250da9 0x2c145a883a30786 0x145cc815501e6)) (q (w 0x64427e4005888a 0x161c24d80b281a7 0x2882079c445066a 0x170c3c2410382d2) (w 0x79412c41218efa 0xa8c0254145811e 0xb12025c59f03ee 0xa45e780f705ae))) (q (q (w 0x10b45c8835282a3 0x1d920c7cb370f0e 0x3fc5bb8075022a 0x12a07fcbcf031e) (w 0x54407f8adf16d2 0x12e242822d044a 0x258c599832d12b5 0x157435c86bb0c5a)) (q (w 0xeb416585b90862 0xfbc17f81750872 0x24a41508b9105e6 0x3fe04180a117f2) (w 0x256c3f880990c35 0x79c050859d1476 0x1514158877282a3 0xfdc5eb8547096a)))))))) (q (q (q (q (q (q (q (w 0x54431686b90862 0x1bac21c83ad0602 0x2cc56082cd05d2 0x71c0a28bb701fe) (w 0x300405080c7179e 0x20c02587c10052 0x161407f80b282a3 0x5140a88bcf176e)) (q (w 0x5600a881081ff 0x2d2a0c7c02112a6 0xf5c24b81ff0bd2 0x2840c780ff0f5e) (w 0x2ca07fc1510096 0x255c0f889b9176e 0x3fc0a88adf0546 0x2ea4274844081ff))) (q (q (w 0x6dc07d4151953e 0x2af42bc86d0832f 0x27e0fa809e836f 0x8640768c3b119d) (w 0x20c01082730b2e 0x32c01485b483ab 0x168404c81d50066 0xbb4180827f0392)) (q (w 0x223a065c059006a 0x5045e689cb035a 0x1a1c3058b190dc6 0x20c0c385d109fe) (w 0x101402081b0835b 0x1b34141861f0c46 0xc3422781370d96 0x13fc28984b10d3e)))) (q (q (q (w 0x10604181870ba2 0x3761e3820301b9 0xd7c10a82170081 0xc3409b86cb0506) (w 0x46409d813f0d3e 0x12c43058b190dc6 0x61c2e784ff0a26 0x6b422f86870106)) (q (w 0x1060e480a1018e 0x2d0403182090e8d 0x46616c82eb0ff6 0x4de57783390465) (w 0x18c3a38c0b0211 0x4260f281190ff6 0xb1c01480cf0ddd 0x2840e480f70226))) (q (q (w 0x46616b80cf80b2 0x61c0d085970081 0x79c06e81191682 0x13445e2809905ee) (w 0x8243de84d5169e 0x3c03b80830406 0xaa40848bc500c6 0x33e16a80ce8083)) (q (w 0x18c5e640418082 0x119c41b410991ee 0x263c06587608233 0x18b40c386f5075a) (w 0x1d64067826d0e8e 0x46436381e700c6 0x26417b8203040a 0x20f2067c0830262))))) (q (q (q (q (w 0x1bd41d6898f0196 0x1fec13a81870c5a 0x20d417b81190d8e 0x79c06780410106) (w 0x26410182050256 0x4c404c86870262 0x32e4c480328083 0x102067c5970b06)) (q (w 0x4742bd413f82c6 0x24ac243813f0e8e 0x1754035893d0cae 0x1b1c0de81a503ce) (w 0x19417b82050232 0x33c3a4875300ce 0x28408481310132 0x1040da89890eae))) (q (q (w 0x20c10180630382 0x22c3878336823b 0x4743b081e51712 0x81408c81bd03ce) (w 0x1d5c098809905ee 0x70402081b51312 0x8141d6820300c6 0xaf4160408b8406)) (q (w 0x73432c824b0c3a 0x18ac10c813b0282 0x47604182f70c86 0x9ac03080290e79) (w 0x1d4c39f81c9023a 0x24f449582190e92 0x1762030c08305ee 0x18a439e80d701aa)))) (q (q (q (w 0x1b0420d83710b16 0x1d842f884a90992 0x1d4432b848100c2 0x1bf449e892b075a) (w 0x22c0198aef0e8e 0x18c0328067019e 0x69409981e70142 0x1b1c0de81b50382)) (q (w 0x26417b82050232 0x10425882030262 0x167c2b240618106 0x92c41e823d0952) (w 0xeb40a081cd023a 0x9ac0af87070c56 0x8642ec893d0c86 0xcc57787fb0d92))) (q (q (w 0x1b1c0d281310142 0x204c25882f70232 0x16c02f8795105e 0x9a202dc0830e96) (w 0x16c4c48109146a 0x20f202dc2f70142 0x4c40f280dd0b8a 0x190c1bf80610256)) (q (w 0xbdc10286c70cce 0x20c03081310132 0x20a405d876e80bf 0x72402f805b0052) (w 0x6f40da81c103ce 0x10410281310132 0x23d202dc20300c2 0x18402d85970196)))))) (q (q (q (q (q (w 0x7040da80990082 0xbc2020c0a10262 0x189c17a405b888a 0x15cc019405f93f6) (w 0x1962bb803280c3 0xca033c5550065 0x1114019408b8aae 0x33e29a84408133)) (q (w 0x10da06ac54d0065 0x20c21940d78106 0x4262b7803281bb 0x16b208cc0830b55) (w 0xf04019411d8106 0x4fe041851e8277 0x177a0afc0830bc5 0x20c21a41638106))) (q (q (w 0x6b604184308343 0x14820d8c5710065 0x14d422441b58106 0x7360418a80837b) (w 0x2a5a0eac08314c9 0x20c46741ef8106 0x896041890a842b 0x18b2116c8bf0065)) (q (w 0x20c46842338106 0x8fe0418642847b 0x652123c0831279 0x20c47741958106) (w 0x94e041860a8497 0xca12bc083133d 0x20c3d8426793b2 0x9ce3c9803284db)))) (q (q (q (w 0xca01cc0830071 0x20c46a404f809e 0xa0e041865c84eb 0xca14bc0831659) (w 0x2d1401942ad9772 0xade5cd80328563 0x18a2040c0810065 0x14d415542bd8106)) (q (w 0xafe34880328557 0x16a2160cb890065 0x14d42e442c58106 0xb4e5f1803285a3) (w 0xca16acb050065 0x3114019418d831a 0xb76322803285b7 0xca170c7a70065))) (q (q (w 0x20c22a42f58bb6 0xc6604188c08627 0x10fa196c0830755 0x14d40b0432f8106) (w 0xcde39a803282c3 0xca0abc1570065 0x2cc019403d807a 0xce629a84a88167)) (q (w 0x8821a4c6d10065 0x20c15d42218a6a 0x70e0e180328577 0xd6a1a5c3db0065) (w 0x20c49843578106 0xd7e3e8803286b7 0x5ea1b3c08311fd 0x14d44fd417b8106))))) (q (q (q (q (w 0xa2e145803286df 0xca17cc08305f1 0xcd40194371987a 0x9061208032866b) (w 0x14a1c4cb510065 0x122401940538106 0x9c60418270871f 0x6221c8cb610065)) (q (w 0x20c02641898106 0x77604181dc809b 0xe86041853509c5 0xca1d1c0830995) (w 0x14d414340e781ce 0xe9e0418b16850f 0xca1d5c97d0065 0x14dc01941c5838a))) (q (q (w 0xdd61ba80328767 0x14ba178c2f10065 0x100c01943c18106 0xbbe04182ee8787) (w 0xca005c00b0065 0x20c18e43d18c0a 0x2460418090863b 0xca1e9c0830cad)) (q (w 0x20c1fd41d983b2 0xf6e041868087ab 0x6a2052c0a50065 0x6401941a98106) (w 0x61604181848033 0xca041c0830491 0x1f401940a38146 0x9264d8803280fb)))) (q (q (q (w 0xca002c0050065 0x12c01940f381e6 0x3fe07f80328097 0xca0a8c53502a1) (w 0x14d409b41b7836e 0xce02d8032826f 0x261202dc53500bd 0x17e0d981ff077e)) (q (w 0x272208fc1ff023d 0x1743fb43bf8256 0x125c3d743dd8fca 0x66c08d43df87ae) (w 0x5a001c00300e6 0x1f2208dc6090a16 0x1763ed801700ba 0x5601080150ffd))) (q (q (w 0x7ba1fcc9610e35 0x165c0df41ef8736 0x202c40087dd0ff6 0x1fc432387e087f7) (w 0x256451344038fde 0x101e0df87f0880b 0x1654359894b048d 0xbcc56a83008813)) (q (w 0x5240fc8a2a85e7 0x106610687e083f3 0x2edc3fa83ff11fa 0x136c1b18be90fe2) (w 0x1d14176840d0602 0x106c00887eb022a 0xa2211c7690fce 0xd455c829f080a))))))) (q (q (q (q (q (q (w 0x291c5f444058846 0x101417680350602 0x1da44a08af88847 0x10c408a87e68863) (w 0xd42118745080a 0x28fc2168766880b 0xa455481fd00e2 0x16144ab8a268847)) (q (w 0x22a218c0291572 0x7a44c744338426 0x1fbc0af81eb085e 0x1b8c1c4848d0222) (w 0xd5c11e86f50e4a 0x1414119825314c6 0xb0c3f681f90f7e 0x1fdc00887df0f16))) (q (q (w 0xb2c3fa88fd17a6 0xc0c0bc816b04fe 0x10543ee8ad502ba 0x2fa41798a4b05ae) (w 0x1da43f381150e8a 0xd0a088c4050862 0x14cc3f683950bca 0xd042b383bf0712)) (q (w 0x1e2c125823d0d32 0x43fb80110fbe 0x9fc3fa88fd17a6 0x101416b841502d6) (w 0x5e408887f10fc2 0xbcc5258ad50606 0x1f9c08a874517d2 0x1fb20aec4310ed2)))) (q (q (q (w 0x57428683bf0712 0x1fc43f0816b080a 0x2b5418181790222 0x1d145f482f31496) (w 0x10c43b487e7022a 0x44452084528223 0xc0c3fa82cb04fe 0x1d145f482f31496)) (q (w 0x10143fb87e7022a 0x28fc088c4310ed2 0x1714210841882bb 0x1fc45e988fd0fca) (w 0x5743a2820f176e 0x1fdc00887e7022a 0x4442188769080a 0x57604c815a8223))) (q (q (w 0x7a621085c50579 0x201a0f5c1ff0471 0x3aa161c02103ca 0x2c3a017c1f3005e) (w 0x19ec3b540eb868a 0x27cc0cf41f38ee6 0x10ec02184cd0bae 0x104c0f9811306aa)) (q (w 0x1c1c07680b50aba 0xbe410a83a70d6a 0x1654143824b048e 0x2c241808773076a) (w 0x67e3b582190142 0x7ce13f877f1672 0x21432a807f0a95 0x2ec43be811b047e))))) (q (q (q (q (w 0x1e0c39e8017049e 0x6cc10781ff169a 0x79c0b881f30922 0xc043b584051612) (w 0x103405082ed006a 0x165414387790eea 0x102410c87fe80ff 0xbce2ca8287042a)) (q (w 0x46c4e081150eb1 0x93c3618bb105e6 0x292c26d827f03fe 0x6cc01a830117a6) (w 0x101405d81e505da 0x106c0e3807f0142 0x1acc13f8a988687 0x216c29380350432))) (q (q (w 0xd160f285951016 0x2a4435988cd0e9d 0x2002206c3411246 0xa6c32f44158dd6) (w 0x199420683f717a6 0x5c413f84150bb2 0x1614602830105fe 0x18241a28505002e)) (q (w 0x101405d81e505da 0x105220cc1c70142 0x28401080c7180a 0x17641fb8800882b) (w 0x8fc333872f05e6 0x2ec1a18419082a 0x28417681e5080a 0x71c03f8595050e)))) (q (q (q (w 0x4543aa407f8836 0x197a1a1c8650ef2 0x1574219440585ce 0xbb43c884148833) (w 0x63e044818f006a 0x10c63f3859d0c19 0x5420cbc1970c69 0xb4434b8661040a)) (q (w 0xf7617b83dc82a3 0x52219c55f04d9 0x281c5a744358112 0x197c30183c70f7a) (w 0x16144ab8bc500ee 0x10d42ca80291572 0x2edc44a44378142 0x1fbc3be8b4f0866))) (q (q (w 0x2841da842104ae 0xf6c3a7443d8b2a 0x243c3b98c0507ee 0x1654143843d00de) (w 0x102221ec0a10002 0x2ec5db843313fe 0x1dbc3f08bc5076a 0xa1c21e882b17ae)) (q (w 0x1022219c0a10002 0x264405d8bb717a6 0x214c3f387750cbe 0x10f60508001050e) (w 0x282425a80bb0811 0x10cc3fb88610f0a 0x2840008287087a 0xb4426e84268867)))))) (q (q (q (q (q (w 0x10dc21a80cf0866 0x109e2c280a10002 0x1e1445183311021 0x1bac1fd43318fee) (w 0x2ec18743fb9002 0x1f8420387e68867 0xf8c3b944078222 0x10cc11187750ede)) (q (w 0xcc41fd8407061e 0x9fc0bc847d0642 0x5240fb8bd30606 0xb4454681f9053a) (w 0x10dc21a8595050e 0x7e621380a10002 0x1e0c3bf85030bc9 0x1dd43b787730f0a))) (q (q (w 0x1034359885a8447 0x2ec2ec86650682 0xeb41fd84070446 0x7f40ff8bd304fe) (w 0x28fc5db8ad1013a 0x161421381f900ee 0x10dc21a8595050e 0x298a04ec0a10002)) (q (w 0x1024430885f050a 0xe9a0fcc2870176 0x10242af8a6304b6 0x1e143c18511076a) (w 0xa1c3b787690ee6 0xdbc17742238b2a 0x7e4288882b1076 0x1f9c2b087f683f3)))) (q (q (q (w 0x7e408887e50fc2 0x42ca8bd30446 0x1fdc28884a083f3 0x4443f287e10fce) (w 0xf1c1ed83608447 0x1024415885300de 0x2840008595050e 0x1b1c166860280df)) (q (w 0xfb4085849484b7 0x2b0423d88a507a6 0x20b432f886b076a 0xfbc1fb815110a6) (w 0x263411180bb00de 0x8fc32a82471296 0x7e41688bb704b6 0x165404e805d086e))) (q (q (w 0x28421a82870002 0xc04034877c80df 0x2414174825706aa 0x1e145a683b50842) (w 0x1bc3ba876f0ee6 0x7e41688bb704b6 0x10d421b809d00ba 0x1a605080010b2a)) (q (w 0x19f44a0841b033d 0x9fc15182a1169a 0x41768035176e 0x1a40d981e50142) (w 0x7fc1a98b1a80df 0x16d4014858512ee 0x37204ec2ed12e6 0x1dd45e9841b00fe))))) (q (q (q (q (w 0x5c404e8ab90ca2 0x1bc17680350602 0x165414382330d72 0x1be03480a10002) (w 0x106c3508a1b03e5 0x2ae432880c30ed2 0xd40f280a10002 0x180a04ec2ed0602)) (q (w 0x27412d80cd819a 0xbb401a830102e2 0x1992037c06900de 0x2ec1a285d9081a) (w 0x7f40ff83fb080e 0x30c5e986a1002e 0xb9c17f827f0536 0x42ca8287147e))) (q (q (w 0x27606881e50142 0x6cc15086c70199 0x34404e80350b6a 0xbca04ec06900de) (w 0x165414384070176 0x200405d85d88187 0x100406740cd8fce 0x30c0d982a7138a)) (q (w 0xd413f80cd07ee 0x1bc068806903ca 0xa1c04e82471256 0x30e05080010b2a) (w 0x2f4c20d807f03a9 0x9fc14d8651019a 0x24ac06182e705fe 0x1bc068809d048e)))) (q (q (q (w 0x2840008595050e 0xcba037c06903ca 0x19440fe84150836 0x2840638a3f05ce) (w 0x3442da80211002 0x441e2894d0d72 0x2840008953076a 0x79403780211002)) (q (w 0xa845a0401180d2 0x840f280110536 0x28403780c712b2 0xb9c4f6401180d2) (w 0x2764ac82ff0606 0x2743c880110ed5 0x7940378021018e 0x6b2008c0a100d2))) (q (q (w 0x252c35c871b070e 0x29a2034c6b1125e 0x104c1c1838b07f2 0x60a034c3b500d2) (w 0x197a037c0bd017e 0x2644435834d053a 0xa7403b409d8a06 0x140c487885b069a)) (q (w 0x30e5eb882c817b 0x1a5a066c33b0ea1 0x7d449f8ab1049e 0xed41d340cf83f6) (w 0x54635280168217 0x19aa0b8c2870811 0x67e09a83ab04be 0x5c015850f0f99))))))))) (q (q (q (q (q (q (q (q (w 0x4cc0978457026a 0x12a0f9c0a108b2 0xc045258077026e 0x4d416b848516ca) (w 0x12e0508133025e 0x7541f783ff11c9 0x108413087790096 0x4cc09789bd0f7a)) (q (w 0x2cf4418404b826a 0x6b209bc2330d72 0xd0c1d28be50fd2 0x108409b804b0eaa) (w 0x4cc09789bd0f7a 0x12e11986b9026a 0x215209bc2a31371 0x3243de404b8096))) (q (q (w 0x4d4099812f137a 0x7cc27f85588193 0x12a0f9c45b08ae 0x12e43c81f30192) (w 0x2843f5859d1089 0x324327804a8193 0x4de09b8bce8097 0x1e8c22683d514c5)) (q (w 0x3243de87eb1036 0x4d409980df1656 0x4dc1558881025e 0x284025819f137a) (w 0x7ce43c88310a06 0xa042d2893b1541 0x8a43f5881b0f46 0x4cc59587bd01be)))) (q (q (q (w 0x1c5c565812f026a 0x201428181890dea 0x12c0cf89bd0556 0x324418839b0142) (w 0x22040f983fd10f2 0x4e423b41f3826e 0x7cc625858910e6 0x62411f87170cce)) (q (w 0x220415588310a06 0x2cac06f819f026e 0x21e4064804b100a 0x4cc0978457026a) (w 0x26f405087eb08b2 0x14ac2078bec8097 0x116c22c831b062e 0x92a025c8650096))) (q (q (w 0x84c03340c9968e 0x4e41908473012e 0xd1c0f280a880cf 0x12c2c28b3e812f) (w 0x4be025831e81bf 0x1a006c04b0019 0x12c56b40078096 0x4d60258b788267)) (q (w 0x1e1a09bc04b167d 0x12c44241898096 0x7ce02582c8833f 0x2b62059c04b0165) (w 0x12c51441f58096 0x88e0258b4883f3 0x75a114c04b06a5 0x12c00541d78096))))) (q (q (q (q (w 0x96e025851a8017 0x1a5a036c04b00d9 0x12c256425f8096 0x3ee02580fa84c3) (w 0x6da079c04b01e5 0x12c11c41b78096 0xa0602584228473 0xba0f5c04b03d5)) (q (w 0x12c0cb402f8096 0x12e02580ce832f 0x19540e880631059 0x27043a88187047e) (w 0x79c0ff820f002e 0x1a1c01088ab10d2 0x18e40080a10fce 0x197a067c0bb0519))) (q (q (w 0x28fc18182ed077e 0x4da0e8c301059a 0xb3451f8303173e 0x18e03181d0851b) (w 0x1c40e8cbf30c49 0x22ac125869900b2 0x2004010886909fe 0x2c9408942ab905a)) (q (w 0x24ac3f382ab03c6 0x21a427f88ab048e 0x68a164c8010042 0x11e02381e1085a) (w 0x28c438869b1059 0x197c3c481390b12 0x7f40f8892b0ea2 0x11c12381e703ee)))) (q (q (q (w 0x18c010886b09fe 0x1f9c43488ab1002 0xaac43540478142 0x3dc03180470347) (w 0x68e03181a2808f 0x92c435869903a1 0x2240bb811f0012 0x1d403887a10346)) (q (w 0x284434805900e6 0x10c2004c82d1322 0x5dc08f82151462 0x44c887e70112) (w 0x21c20d1c27b0142 0x62405187510d36 0xb2410c81e703fa 0x18c010886b042a))) (q (q (w 0x2d413d81a31002 0x264441680090226 0x2843f38869008e 0x2842d387e68013) (w 0x1012004c009008f 0x2f8418182ff03ee 0x18a05ac00904fe 0x2002031c0b5023e)) (q (w 0x1b720d1c0210112 0xc0c0f381fd075a 0x21c4031886b0346 0x11c004827f016a) (w 0x47a004c0a110d2 0x11e0ff830105b2 0x84c1f483af059d 0x2ec12582150682)))))) (q (q (q (q (q (w 0x2843f340638b3a 0x4cc420877500c6 0xb4c2db827f07de 0xdec010827b0212) (w 0x273205ac2db0582 0xb6c40080b5093a 0xa8c3ba40b59322 0x16dc1f7899100c6)) (q (w 0x8413f87e70212 0x197a031c8690ba2 0x934031849f05d6 0xcda031c2a9016a) (w 0x4241548063088e 0xe0405f83ea80c7 0xe640bd841715e6 0x92c35a8341085e))) (q (q (w 0xc3451140b58b3a 0xa9c58e40bf8616 0x2fc1e880290166 0x1c1c0bf81870ff2) (w 0x170c26e824704e2 0x95418683090baa 0x12c42c8859f05ee 0x1f0a05fc1c90236)) (q (w 0x79441380bf008e 0x7fc01840bf8962 0x6ac54181268063 0x125c26e80310056) (w 0x95405f88250366 0x61c13840318962 0xc3418487c10236 0x1fe401084b1043a)))) (q (q (q (w 0x1641c98812817f 0x9c434c817f03c2 0xc3418483070496 0x46c28488128237) (w 0x7fc01084b1043a 0xc43fc8687017e 0x5fc2b683928063 0x1a1c12582710d32)) (q (w 0xc341848307043a 0x205205fc5090962 0x2ae406f411b8b3a 0x7e206fc1ff12ae) (w 0x17e0ff805f1366 0xc2c18685cd13f9 0x2c540818388823f 0x161c19a80f300ee))) (q (q (w 0x3ce018881f0132 0x106c2108375104d 0xf9c35186af0826 0xc1c178882507ea) (w 0x40e2e9830b0612 0x1f0c41385111209 0x205c08184d704b6 0x1a1c40a88131032)) (q (w 0x26407987f90042 0xc440f830b0612 0x171c41340318022 0x120447489130ff2) (w 0x11a409c8059072a 0x9a41c9838d01e7 0x1a9c333892511b6 0xc1c18280c90d56))))) (q (q (q (q (w 0x166c185830d0612 0xc440e850d102a 0xe34079846e8207 0x249446d824b0726) (w 0xc2418386a70682 0x7d2079c50d061a 0xfd44128249044e 0x205a093c3ef1032)) (q (w 0x120448988270b8a 0x2494512825308d2 0x49c02c83930d2a 0xf9c286830d0612) (w 0x3ce183830b01e6 0x209c5ca85c70ff1 0x120404f81ff16d6 0x94c23784690272))) (q (q (w 0xe3434a8925144a 0x2ec3b680f3072a 0x2054409850d0206 0x166c1868309060e) (w 0x204a079c031103a 0x47c4ed81950a1a 0xdf2081c59b0b9a 0x95408187f90006)) (q (w 0xc407981bd103a 0x40e2e9881681e7 0x13dc413411f8ff2 0x94c08f88170b8a) (w 0x199c131821311b6 0xc34287846f0db2 0x3cc3e18141060e 0x49e018881d0b36)))) (q (q (q (w 0x73c0f382d90471 0x1714413812702fe 0x1954129811f102e 0x50423786d911b6) (w 0xc1c07987c30a1e 0xc440e859b061a 0x49e4eb822e81e7 0x205418280bb0ed9)) (q (w 0xccc07941338052 0x3cc13f891c82f7 0x236c081825281e7 0x1f0c287814108de) (w 0xc1c0bd87f901e6 0xc440e859b061a 0x1fe411187c281e7 0x3ce079802105ee))) (q (q (w 0x8405f4047808e 0x207c0ff80470ff2 0x133c53640bf81e6 0x1b8c23484b90902) (w 0x8741238253144a 0xc1c05f802d008e 0x141c2cd830d0612 0xc440e80f3103e)) (q (w 0x2fe2e78816808f 0x50423788db04a6 0x141c02387c305ee 0x20742cd80f3103e) (w 0xc618683070062 0x209c40b89051031 0xc2440a81e50b3a 0x1f0c28282f70616))))))) (q (q (q (q (q (q (w 0x4ca023c0311042 0x141417b82471296 0x167401888210f86 0x11c3fc8103102a) (w 0x3ce4548818808f 0xc241838253124a 0x207428080211026 0x1fe408180311042)) (q (w 0x145c47483b88207 0xe4c1c6813900b2 0x2494371846908de 0xc1c1238253144a) (w 0x1404023830d0612 0x204c0188821103a 0x1a6407940598206 0xc44108309060e))) (q (q (w 0x3f40ec40f39026 0x23a400180750cee 0x4e4081804704aa 0x140407986d708de) (w 0xc1c18680311042 0x29f42e0881f103a 0xc4410830d0612 0x87c02c80f30dca)) (q (w 0x5dc41340598206 0x166023810300b2 0x17044138177008d 0x2fba07ec5cd0ff2) (w 0x63426f84f50452 0x2640ae819905ea 0x11c0188255023e 0x11c05f881e808f)))) (q (q (q (w 0x1fe2023c05901fa 0x204a02cc021043e 0xc4410824b0a06 0x46c079804700b2) (w 0x11e0fd81e28063 0x27e41ca841b0359 0x2843ef40599226 0x79443840318062)) (q (w 0x4d400c87cc817f 0x3ce14d82a104a2 0x1a023c149008d 0x67c09140078296) (w 0x14ea07ec19d0326 0x4ec09741038256 0xe442dd84a314b2 0x46e030824d11ce))) (q (q (w 0x6fc01081e50ffd 0xf0c42983ef1056 0x99c07e8b00823f 0xafc13c80f9088e) (w 0xa2c00380a5052a 0x10d4095812d016e 0x3a442b4007802a 0xa4152868b0b7a)) (q (w 0xfbc1fb89250ee6 0x254400381bf04a6 0x20fc415850310a6 0x9da003c11f0a26) (w 0xe140a6836901aa 0x29659982b9052a 0xebc45989ef04f9 0x214c01f80c10d72))))) (q (q (q (q (w 0x180441f882b064e 0xfbc09c80a5000e 0xfe0b5816f0b7a 0x1d040ad86cf05f9) (w 0x215c01f8ba308c2 0x51404785130256 0xb4c0b480a5000e 0xfe0b5816f0b72)) (q (w 0xfc0ae82ad0a39 0xb4c2de85b90362 0x23c289816f02d6 0xfe0528007028a) (w 0x1d3a05bc49f0711 0x5f40f3820901c6 0x20fc02e851d06a2 0x77a060c7e510ae))) (q (q (w 0x6c4060819903ee 0x23c05082d30b72 0x1c0a2803f016e 0x1e15085bd014a) (w 0xa8400381750605 0x1c5fc885a800f 0x1d3c08a8852800f 0x1dcc15083030412)) (q (w 0x1e00389370052 0x20f444e808f0419 0x80421c854f05ae 0xfbc28e80eb0d8e) (w 0x71c088859d0596 0x6c405080c7002e 0x5d416985b90aba 0x82417f893702d2)))) (q (q (q (w 0xa845fc89290606 0x24dc014403f800e 0x43c0ec403f807e 0x2a540fb8028814b) (w 0x7543a1889c8183 0x8cc35c80d700f6 0x284408087f681ab 0x20f42e2817300d6)) (q (w 0xf7410080d500f6 0x257c53081c91162 0x5a40ba8209016e 0xa8401f80071722) (w 0x3045fc80a10002 0x4241768324816f 0x2de06082a1016e 0x1f042f584c303bd))) (q (q (w 0xd2c03e8ba507b2 0x28408481c305ea 0x17203ecbf90542 0x30405b807d126e) (w 0x2de150829280fb 0x257c0e58a6101a9 0x7dc31783111776 0xa84050812d0012)) (q (w 0x332004c01517f2 0x3541d18527074a 0x104206ac2330d72 0x38e438886b114a) (w 0x1fc41f781ed03a5 0x256c51d842b0e8a 0x38c06a8a610b3a 0x4004805d0df6)))))) (q (q (q (q (q (w 0x2a9c00a8bf90142 0x30401f8007016e 0x1e03e81450542 0x4245f583d9129d) (w 0x2fe403e80070786 0x1fda003c0c10542 0x171405485230f72 0x256c14487e68013)) (q (w 0x2a3a01fc0010b3a 0x1f6018841f083a 0x2fc400489470371 0x9542ff886101a2) (w 0x228c0ac82b68013 0x64c1b9812e816f 0xac03b81b1093a 0xae04c8007009e))) (q (q (w 0xd9c332832103b5 0xcd401588a3016e 0x9641f082870132 0x12d40e480bb04aa) (w 0x13e06888510bfe 0x84c21d89bf1525 0x49c135837902fe 0x1a9c32a866711b6)) (q (w 0x240dc827f0d56 0x13c4478bf10a46 0xf842ff8259107a 0x2642880bb04aa) (w 0x292027c7db10e2 0x11bc09c88e900ea 0x2fc40dc86a711b6 0x2144004805d0006)))) (q (q (q (w 0xf8414385ff0c02 0x21c4447825504b2 0xa1c12c843b0132 0xa4423880b28007) (w 0xc0278009866a 0xe12c83e1050e 0x2caa027c5cb0215 0x124451f8303027a)) (q (w 0x22400a80a103fe 0x17605080c70142 0xb9c052c1f71655 0x2f8405082ff0606) (w 0x7f414b8746816f 0x84405802d03ce 0x238409f40c180ba 0x131c1aa84cf071a))) (q (q (w 0x31e0168609099a 0x1daa06ac2e701f5 0x35440781af01ca 0x1f7430386f5129a) (w 0x7f43a3839f018e 0x4161832703ce 0x202c00881bd005a 0x79402b805d0042)) (q (w 0xddc40740c78142 0x30409f8483099e 0x7f43a3839f018e 0x202c016860903ce) (w 0xb0c173805d0042 0x2840f280570022 0x8aa016c2e70602 0x1dac38982850176))))) (q (q (q (q (w 0x2cac16181f7152a 0x440783390022 0x1f7402e880b00ae 0xb4050802103ca) (w 0x40c5c88b2a8183 0x31e05081e500ae 0x6f40638b5d0149 0x15c01680c10022)) (q (w 0x292016c0a103ca 0x296050805703e2 0x15c5c889591655 0x3060f280a50142) (w 0x4ac5f08791054d 0x30cc16140c78142 0x1c4c14280bb0456 0x31c5958a950ed6))) (q (q (w 0x405280c1101e 0x1f7402e880b00ae 0xb4050802103ca 0x29401685a0814b) (w 0x28402b80b700ba 0x1e4405b402d83ca 0x52052c0a100ae 0xb60508089005a)) (q (w 0x1da00ac64f0029 0x2644e2833700ca 0x2ec0c782de8113 0x202c3b587dd0002) (w 0x84400854900ba 0x193c0508015014a 0x28c5cf8b2a8043 0x17401082c30112)))) (q (q (q (w 0x5405b8959005a 0x56050864f00ae 0xd22010c4ef157d 0x2ca016c1b700ca) (w 0x26401984d701a6 0x211a02bc00705ea 0x14345eb405d812a 0x2261fb80d680cb)) (q (w 0xa545d7816f0249 0x86010825a812b 0x211c03480df00b9 0x10842888017050e) (w 0x1ebc39c80210c32 0x5e00a8857037a 0x992051c03112cd 0x5413440a5802a))) (q (q (w 0x30600a826a816f 0x2412063c01503a9 0x5403d40d3802a 0x35600a821480f7) (w 0x8ca06bc0150449 0x5411e40e5802a 0x3ae00a820c81d3 0x91a07cc015047d)) (q (w 0x540ca40fb802a 0x40600a824a81fb 0x95a085c01504a5 0xc433f410f802a) (w 0x49601886b6823f 0xe2093c03112dd 0x5413a4039802a 0x4be00a8282825b)))))))) (q (q (q (q (q (q (w 0x1092099c0150579 0x541ab41358062 0x4f600a81be8277 0xbe209fc01506cd) (w 0x5450b4141802a 0x21600a80848297 0x132029c01500a5 0x541d0404d802a)) (q (w 0x56600a860e829b 0x17920adc0150781 0x541ed415d802a 0xc6018816c82d3) (w 0x19a0b6c0150351 0x540644067802a 0x5d600a81e88193 0x33a0bbc015080d))) (q (q (w 0x5405a40cf802a 0x5c600a8170816b 0x13a001c0150005 0x84c0524015802a) (w 0x3a420c80d4809f 0x5f60508be682f7 0x6ba05cc2e70171 0x163c067417f8b1e)) (q (w 0x61e2c783ce819f 0x6aa0c6c58d04b9 0x140c0f7418f8366 0x6562c984d88327) (w 0x192202bc01100ad 0x166404141998a32 0x2f605e882a8107 0x1a120cec8db0215)))) (q (q (q (w 0x56c06a81010a7a 0x62a0adc2850176 0x984163418b86ba 0x3de07b848505ae) (w 0x67e3ab81150ef5 0x68e41d82850edd 0x171447c80eb1135 0xad4159885f1146)) (q (w 0x6a613f8115050a 0xb34181820b1699 0x1084075877f15a2 0x6a405487730f0a) (w 0x23f4088827f0346 0x9451f81368347 0x1df43bd81ff0132 0x1424286806902a2))) (q (q (w 0xe7416680850a22 0x47a012c4210e7a 0x18ec1cb83990ace 0x23408b815d01d2) (w 0x1dcc05480790eee 0x4443c185910f0a 0x1dfc00081a3004a 0x1dcc21080a901d6)) (q (w 0x4443c185910f0a 0x14cc0bc82a6804b 0x1e60ff8303147e 0x3a046c0990561) (w 0x5240ff82cd147e 0x1434281819f0eb6 0x3e08a80d10e96 0x21c089810509b5))))) (q (q (q (q (w 0x55400f80270e72 0xa9a00fc1fd00e2 0xc0c51f816b03f2 0x2840fe801f006e) (w 0x3e068800f00e2 0x1d2a00fc0710e31 0x9e007801f022a 0x4dc03a8c3f1331)) (q (w 0x7fc03c8a3f03c6 0x67c3ad809f00be 0x142428685030eb2 0x3c00f80a1004e) (w 0x1e32007c11501a2 0x20ec1b7816313a2 0x19041c484cf107a 0x344153817902d6))) (q (q (w 0xa8412f401f8142 0xa9c00f84ae804f 0x28fc16582ed004e 0x83c16684db11f2) (w 0x180441b80a101a2 0x20cc0a885050a22 0x4440a8850f0a22 0x14443a5800f0142)) (q (w 0x3e08a800f02a2 0x7fc1668a3f1699 0x5443bd877f008e 0x1dbc288850d0a06) (w 0x5540cd8122803f 0x622013c1e303c2 0x1ce406280271572 0xa406f83d701be)))) (q (q (q (w 0x140c379401f803e 0x255c30140278f2e 0x9c01d80110766 0x1cc03a83d70e72) (w 0x69c5e2402781be 0x144436382cd1572 0x1902013c02702a2 0x28fc1538b5502a6)) (q (w 0x1dec0ff805f0606 0x142428681510efa 0x2ce43b7877f0a22 0x284007801f004e) (w 0x9e04c82d4803f 0xde300842100d1 0xee415850310b5 0x189c30c850d0f39))) (q (q (w 0x7dc0f88602808f 0x1a604a842880bf 0x1c601a86510b69 0x1ce12782450115) (w 0x4a203ac1390181 0x3c1de4079826a 0xbfc4ab84e0810f 0xb945548b4e812b)) (q (w 0x2ae45a7409f85d2 0x27c13780550183 0x144017872080ab 0xfbc0758834805f) (w 0x41c086841b005e 0x2d3c10780b11122 0x28ec319805105f6 0x15404f826f0142)))))) (q (q (q (q (w 0xa646058b4e805f 0xbe04f826f005e 0x15401780ad16e9 0x2bec075402f813e) (w 0x18cc01a88f91122 0x20d42a380a11476 0x3cc44a4051805e 0x221c0088ac102f6)) (q (w 0x1fbc13f80b70272 0x28451d80f90cce 0x151c41a805300a2 0xd041e283af0176) (w 0x28ec319800f0202 0x1df405087ef038e 0x254014402f805e 0xbc3ac81150efa))) (q (q (w 0x1562b4807880a3 0x225c4ac82110be5 0x123c0d6841b00aa 0x157444883a5091a) (w 0x4ec0d282e9059a 0x22545a783f50232 0x9fc151829f0532 0x1df4491871700a2)) (q (w 0x7c08a810101ca 0x21d43d6802f0eb2 0x28451d8633038e 0xbc09e8834805f) (w 0x14615488f31122 0x14602880df0051 0x1560d384e10601 0x69c02a82050181)))) (q (w 0x79c51981b480ab 0x5b444a82a315be 0xe9402883ef005e 0xa043ac80551122) (w 0xaa447980e50dea 0x14602a83d71092 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491030),(1,1134975284073127961),(2,71032915135891115821031538),(3,16711491698),(4,1058470169796796530),(5,626464158805286995980201558130),(6,98967590600851),(7,61029405171737),(8,1892467),(10,35667591841231097664561202),(11,8486020248893282590799),(12,1058472917166243954),(14,1121528814004207791),(15,79172287078433),(16,139104396075234),(17,8486322025807343861928),(18,5111781293391439535012640110944280),(19,71032915243979706371031154),(20,1425561),(21,616565172479259771615548129394),(22,9150643533480057020530),(23,128649974784033),(24,14315123814493904920648),(25,1121525515335147634),(26,2072760),(27,309519770534273072874614612047),(28,4243215057748501389391),(29,16107036762),(30,1058472919582482546),(31,106394770104821076219068448),(32,97318389276687),(33,9335151511563211866289),(34,1058470170803470504),(35,1135033557384437853),(36,97318389686353),(37,9187564043225642967215),(38,3948067152569081397327),(39,11437787534908165906454),(40,8633765342117358215227),(41,4501469473131100495894),(43,1121525515335155887),(44,871586261218094943512927412312),(45,41875712204423712672663753904190062624),(46,126454038577241),(47,98967926202479),(48,136905640812658),(49,5132066194592423299116444381012027),(50,684608173168664665),(51,40546139600808990301929366918726606870),(52,1139547609419407529),(53,138548129783824),(54,102816149790873),(55,16617195862012337906097615702759587863),(56,139104865714328),(57,115461137539186),(58,11437733491712570310678),(59,129204697268392),(61,37783285790007848596078624),(62,2515308503280075556285756197109812),(63,1139532211961094177),(64,1058473471284674674),(65,255044967790932804960025493521),(66,36876702105761319039459408),(67,61026049728537),(68,12986944724889504055321),(69,134154512908402),(70,76171477279255116385763442),(71,16711630971),(72,2535600817613114903318019631743001),(73,56993165642638944734379681189286117401),(75,10201554968),(76,129208120270962),(77,1053910490579599466),(78,8523206506201456836687),(80,183),(81,2028456387322359838346022978994186),(82,11437512781245968695318),(83,15828256739641262792726),(84,138548666654744),(85,8523413684433464967307),(87,76171477306278366571520152),(89,98967590600818),(90,11145176661763119439317336480616995798389522440218),(92,139104932937909),(94,1040430481714045018),(95,12550373472),(97,10201276494),(99,36876591425296876782157856),(100,36876591425291378552782870),(101,1062978720179241074),(102,684626314170916880),(103,11437526309087280939033),(105,37783285790007848596029514),(106,36876591425274334310449174),(107,36876702105755818997989401),(110,1585320401323098144),(111,16174669977),(112,12483256416),(113,623994323982922527993578127407),(114,227057339383918),(115,134155587002482),(116,36876702141800562626854968),(117,36876591438807675664269391),(122,1080947479962918993),(123,187),(124,237502699847790),(125,230905630081134),(126,228706606825582),(127,9298280538107340922913),(128,235303676592238),(129,8671005642625155195053),(132,139104933027954),(133,233104653336686),(135,4353913537139225280591),(136,12214255649),(141,9187564028380424085618),(142,13872496543862660726840),(144,1135035759159369752),(146,1824012830304206920),(147,1747451636638908488),(150,36876591425296876513656864),(151,571996609764109550677930729494),(153,36876591425296876782092320),(155,810744701695393960),(157,36876702141797263689318456),(158,36876591438807675395760160),(159,571996609764109550677863374870),(160,4243246583495850123290),(161,14352026281799475060742),(162,16712024187),(163,1085496165607530621),(165,792726998207307791),(166,6937153573743534007726340318027798),(167,16979959953),(168,1425454),(171,124257498996850),(172,74962255802767522572992544),(173,2474753588802565778960947456958489),(175,14020088513050138345532),(176,16643973235),(178,136355146326136),(180,302093036956032012399809863697),(184,4243246582945892982806),(185,138553901146214),(186,37783285790007848596013088),(187,8855256877590895067190),(189,34894709642942844192610408130316525590),(190,132503232192566),(191,12618117929805699014681),(192,12483256440),(193,2028466290842674116885172300431366),(194,12986944727089064566861),(195,36574286124867380379582496),(197,896305464738879200474396319755),(198,103367622153040725921095702),(199,9187564044875917074606),(201,34155733468823776722993184),(202,103367400792108542871592982),(203,136901278654632),(204,846820506821127387566534443087),(206,197370525433966),(208,1585320401323032608),(214,1585320401323098192),(217,16980582641),(220,12618009843414642122777),(222,15436898419),(226,1139547609687761010),(229,131957100691567),(230,292183168969494213759305252886),(235,102816418250925),(238,12987052816778924843040),(242,2072763),(245,1139543212648005807),(249,1139514622124294298),(256,72544035498902456233623639),(259,1085496716772614289),(269,3813588058843119104646487105776688494496792582),(272,139104395567219),(278,1058473471284658290),(280,76473745650166568704155762),(282,130304208887976),(288,1058472917434712178),(310,4464634531228745654297),(313,134155586928754),(317,15704481888),(320,1253521),(323,1007731),(324,12987070831177367224352),(326,1085496165540429999),(327,97863179329587),(334,1085496718316134569),(344,9298276030114432434290),(349,106394770402076797124223008),(354,13872496542762007986201),(358,1974445),(361,1139547610493157490),(366,1139547609419415666),(368,71335294367411545180586098),(369,15237447501882203758617),(378,9335174026812368273522),(393,1693419988264460376),(396,284755528881373903497283764246),(398,272376128488466049852491571214),(402,9335174031757284933784),(405,139103456174248),(406,35666890738838463496585238),(416,3514711),(419,102264782938136),(422,132506923163821),(429,302086689431369227345536303136),(431,76473561160182544167403634),(433,102266796204086),(434,4665404862538723675837768451358734),(438,1121528813870399661),(440,136903694655602),(442,139102986346610),(444,108202661326189092844003375),(447,12483256398),(455,136904768397426),(456,115461405974642),(468,1121528813870096557),(470,16107307089),(477,12550840473),(482,12618009843415447429145),(483,98967590600794),(484,113643565487816607464349721),(491,16108044399),(492,1121530462466408600),(495,136904903041135),(496,16912957563),(513,827016490425706836343770366006),(517,128655075172406),(581,12550865069),(585,15435948079),(597,1080992019110232232),(602,1134990677303369817),(618,98967925956720),(619,8892389116449197031599),(659,131951596798041),(668,14905523218638552064018),(675,128653061865561),(676,837753100084912186),(681,71032878224387470448255144),(693,13724936101522781667380),(698,213862662848611),(703,128107668988056),(706,1433773),(721,100949106403997718168330257),(730,139104865386648),(747,139104597401773),(752,15435948128),(756,16175136941),(762,16174940333),(769,98967590600815),(777,1121528813869965393),(780,138553901154415),(786,100950619109082000773431310),(787,138544975421518),(792,136354877866095),(793,1917051),(796,3547417),(798,86),(808,139102986379445),(815,98967590600800),(819,3547447),(838,1441965),(844,3514703),(858,3514715),(867,16107036719),(877,132506722107537),(886,12322906976431257542726),(888,1134986277444886544),(896,1053944577587634200),(897,3383667),(924,16108011631),(983,15705358447),(989,126456320450662),(998,1035926881885814886),(1112,131956831797359),(1116,131953878589552),(1121,126456320352314),(1145,15704998011),(1149,136351656632407),(1156,2028466291749516060052333485178886),(1159,15704383578),(1160,139104596893867),(1169,3514721),(1170,3481935),(1171,16712081504),(1175,3383643),(1183,1121528813870317752),(1184,16980345005),(1189,3449175),(1190,3383639),(1192,131947905630289),(1195,11745435801),(1197,138550679928951),(1201,3416445),(1218,132503769120943),(1219,109412398870107956041179215),(1221,3383631),(1224,15704383584),(1241,9187564045425672847533),(1255,102816753819802),(1279,136355146301551),(1284,138554169589871),(1285,3416427),(1298,3449191),(1299,819754099772031030),(1302,15637807273),(1309,128655075237994),(1311,1482928),(1325,136905573990569),(1326,16617195862012337906097615151594356742),(1328,15436529783),(1336,139104597278893),(1339,100063276326966),(1343,1121528813870252208),(1347,12765709902292852490266),(1368,1121530463808970968),(1372,1482905),(1373,1139547609688113333),(1376,1417361),(1385,6937411064062484277705970576605191),(1433,12214788186),(1446,810742502202212376),(1447,1053941280395296874),(1460,12550791341),(1461,1139543212648366256),(1499,2039989),(1506,98967590600782),(1513,16644243545),(1525,14564303000),(1532,16712081577),(1536,15704383535),(1541,12617883793),(1555,1121530463808970936),(1559,132503299317935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2073597 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2da403681f7169d 0x14440480290776 0x22a028c0a11476 0x1b142ae8667009e) (w 0xa32027c0dd030e 0x24202ac1ff03ca 0x15444b80af0902 0x224442c859f050a)) (q (w 0x1443be8633027a 0x1b601780a10fde 0x1b404d81470519 0xbc09e889103fe) (w 0x11940a1406d8c66 0xcfc00981670062 0x36c06781dd023a 0x18e433386b90e2e))) (q (q (w 0x5fc0e686ab129a 0x20d2009c2850176 0x28ec028854700da 0x135453f40318142) (w 0x1d644488395031e 0x5a409e812d110e 0x28ec2a380bb00a6 0x2843f7802f1092)) (q (w 0x300441a80510efa 0xc6319803102a2 0x1b628980f50ee9 0x12dc21d80450a8d) (w 0x104c099854106aa 0x16543b98287076a 0x1ae4381892f0ee2 0x106c03f87750342)))) (q (q (q (w 0x424036812b0afa 0x12d44a0855d17a6 0x88429340458eea 0x12d45e98109008a) (w 0x7942a440458eea 0x440d9873880db 0x1b42ca8219002a 0x1da43b887750ee6)) (q (w 0x2d341f78bd300d2 0x1574084857d008a 0x563ba84b517a6 0xc9c236801b0329) (w 0x443b7805d0306 0xfc43b1877701de 0x5042ca877507e6 0x8d4163401b8ee2))) (q (q (w 0x15240f989cf0bda 0x1ad451284130036 0x40407d80ed0682 0x16ec3ba84b50282) (w 0x542db848114b6 0xa1c2ca83ef17a6 0x6e3b88773076a 0x443b7850d00b9)) (q (w 0x2d3200dc01b008b 0x1a652d8abb14e2 0x54034841b0035 0xfbc5e98775096a) (w 0xc041af82308037 0x296c1b881b30656 0x5400d806901ce 0xfbc5e98775096a))))) (q (q (q (q (w 0x1740378194802b 0x1d8c3bb80110ede 0x1dc43ba83f307e2 0x4041a080a10ed2) (w 0x1dd42ea80a901a6 0x1dc41da8595002a 0x1a3200dc0450ee6 0xdc40ba80b30092)) (q (w 0xfbc05087690b3a 0x1dcc00a87750ee2 0x1165e9801b000e 0x151c02e82051365) (w 0x142428680b30a4e 0xfbc3b783710a06 0x1145e9801b000e 0x704065805c808b))) (q (q (w 0x33418081510b46 0x1dc456082e90b0a 0x2cc00a85d501fe 0x1c1f78371032e) (w 0x2f4c3ba876f0036 0x2a40808699008a 0x1da42ce80150baa 0x149a00ac7710142)) (q (w 0x140c605805d0752 0x1dbc00a801f00ca 0x1c02283710166 0x1dd45e983ef0036) (w 0x541fb863c802b 0xc9c008805c8037 0xed40648841105a 0x2ec2ca8853050e)))) (q (q (q (w 0x210400a80a10fce 0x175c031401f8036 0xb82022c2dd0212 0x54407182010382) (w 0x2b0417485850602 0xdc432f8045124e 0x21041f788010142 0x2f4c00f80070036)) (q (w 0x1261f78370808b 0x9fc06a821303ad 0x1714024865f0916 0x167405d81e510e2) (w 0x1c02280a10fce 0x7c00a8bd310a6 0x178200ac01b1082 0x93c09b401b8022))) (q (q (w 0xa7449f804b1366 0x54402e85471562 0x144428685090a4e 0x2f4c1f780c30a06) (w 0x84c1474015802a 0x28453b8198803f 0x54008814d0176 0x58414381010682)) (q (w 0x56c3f040458c7a 0x5402280a11076 0x11631e828702c2 0x1f843f280390fd9) (w 0x11400886308093 0x16c28680168097 0x1ce40248021050a 0x12c00881bd0f5e)))))) (q (q (q (q (q (w 0x40228161002a 0x5e022801b0142 0x5c025c00f0035 0xc541394017808a) (w 0x16d2022c0990102 0x31c451841b06ea 0x5442f818100f6 0x28400088fb002e)) (q (w 0x1ec01a87f680b7 0x23ec13f82850fca 0x5f429940358002 0x8dc11d80d702ee) (w 0xaec36d895080bb 0x1742b585d500f6 0xcf41e581250e22 0xd409d80e90902))) (q (q (w 0xe5449187170626 0x4b408080e506d6 0x23ec00b8015018e 0xd602d80a10002) (w 0x4ba02ec4831171 0xc843dd80638132 0xa1405d81b9031a 0x14e41cb812480cb)) (q (w 0xc4c1e483cd042e 0x364052808901ba 0x18e433386b90e2e 0x194355894d0126) (w 0x2ec142837f065a 0xd41f083630baa 0x23ec00b801500b6 0xd202dc0a10002)))) (q (q (q (w 0x4a01ac05b11e6 0x264288813f0642 0x200c46187fb0176 0xb8a009c0010fba) (w 0x37402786b9075e 0x55c04682fc809f 0x7fc26b805b985e 0x144404c81510042)) (q (w 0x23ec41d81590c62 0x289a034c6010002 0xa744c2809902ae 0x14340a887ed069a) (w 0xa140bb87e10a22 0x23ec00b801504fe 0x1b630080a10002 0x264513802100b5))) (q (q (w 0x1fb41a681ff053a 0x1f84288850d02a2 0x180400088fb02ee 0x90c19f807c80df) (w 0x3741448313058a 0x1ae438b80d901b6 0x734355894d0c72 0xcaa03cc0bb0372)) (q (w 0x840f58b6b145a 0xabc543407d83fe 0x133c1c580a502be 0x20cc333892f12c6) (w 0x1b1435c86bb0a5a 0x244144848108c6 0x7fc03e8619008e 0x18c249873902a2))))) (q (q (q (q (w 0x180400980790642 0x16a009c0010176 0x2f40ff807d0132 0x1444286815110ae) (w 0x1bc009882b0076 0x5c00a806900da 0xd4050800111f6 0x1542108a088027)) (q (w 0x54405d8285009e 0x27fc1eb8c010816 0x5401a8013121e 0x28400088fb002e) (w 0x26400481508027 0x3dc00940098a22 0x404053817a8027 0x219c193882c806b))) (q (q (w 0x24c0bf832100c6 0x214c13d85d30b8a 0x6201dc0bb050a 0x54406780050272) (w 0x20b435585110cce 0x1784031832102fe 0x405d803b006a 0xd44c887e7050a)) (q (w 0x1f9c14280bb0076 0x24416404f8002 0x1f9c01a80098bc2 0x5400088fb10de) (w 0xec01a804f1322 0x21bc3f382850176 0x23ec00b80150026 0x32009c0a10002)))) (q (q (q (w 0x8b4013802d02de 0x26419083af08fe 0xd0444681b9078a 0x20ec0c0810100a6) (w 0x543af80f71582 0x44405d88fb002e 0x45400780a10002 0x1743dd400d8026)) (q (w 0x1574240804500b2 0x1ae438b83c9023a 0xf841bf8065129a 0xa1401a80f7050a) (w 0x23ec00b8015001a 0x28400081110176 0x62a006c013001e 0xec448481270aea))) (q (q (w 0xf140c28ad30646 0x203c1ac80530372 0x1a641a089231416 0x40407e80f71076) (w 0x217c43f87b702ca 0x2ec47d8017002a 0x3c05080010222 0x9e009800d005e)) (q (w 0x9c14286330069 0x5c00a800f001a 0x4c08880bb11f6 0x2fa006c0a10002) (w 0x3e42980e10b8a 0xebc033855d04d9 0x274002802d0032 0x20b42f0815100c6))))))) (q (q (q (q (q (q (w 0x3c01a80870012 0x2ec47d8017002a 0x3443782850002 0x1605080130222) (w 0x144c8827b0069 0x2ec006886f050a 0x447d80130222 0x1600a80170142)) (q (w 0x5401c80110ef5 0x263b9876f0ee2 0x1dec288819d06f1 0x1f421d809902a2) (w 0x1c2006c77f0042 0x3ac006400f8836 0x541a38009001e 0x1da43b887830b1e))) (q (q (w 0x143ba81e50142 0xbf2006c0050ede 0x4dc0ab8c2f0562 0x7fc1a6829d0132) (w 0x14343bf81510ef6 0x9403d813d0a22 0x1dcc05480090eea 0x1dc43c1858f002a)) (q (w 0x1400687850142 0x1c02006c0050ede 0x1e12009c12103ca 0x1dcc03d80c7001e) (w 0x1e0c2c780150eea 0x1400680130ee2 0x5c284876e802f 0x5e002800d0efa)))) (q (q (q (w 0x3c456980a30435 0xedc05a83970732 0x1dac34c83410762 0x794080810f010a) (w 0x942848359001e 0x5c3ba876f0ee6 0x1df405087690026 0x1dc43c1858f001a)) (q (w 0x5400287770ec6 0x143401b8856800b 0xebc20d835a801b 0x2a007c0730ca2) (w 0xb741ec849d17d6 0x4c400a800f05a6 0x14019814500c2 0x1cc61384028017))) (q (q (w 0xd6c4c583af07ca 0x256c01f84210d72 0x1f9c3f083590016 0x18400a859d1476) (w 0x2e0028033028a 0x542007c3e506b5 0x4e1eb86c700ae 0x20f405d800300a5)) (q (w 0xe000888f0fee 0x5e43380531059 0x10c1ac814b0639 0xbac01887450836) (w 0xbd40a781c51222 0x1f8400881b30212 0x3c0c940198142 0xf41b683550fe2))))) (q (q (q (q (w 0x17fc00280150132 0x3e000859d0fc2 0xf9420186130dd9 0x3c018835906b6) (w 0xfc21086b91316 0x1f84513801912b6 0x2ccc2ce800b0fce 0x28400080150bfe)) (q (w 0x2e0028011000e 0x4b4059814f0759 0x79417a808f0172 0x1c05080150366) (w 0x3e00580050022 0x5a40598ac10de1 0x540638627176e 0x2c0028011000e))) (q (q (w 0x15c015400f801e 0x440a2808f0066 0x189402081508033 0x2b0443585850602) (w 0x2cc416892705d2 0xec41db8a5d176e 0x2ec1f583e90652 0x1f9c3cf8863105a)) (q (w 0x3c4a5892510a6 0x2c00c80fb0216 0x1400a8011000e 0x20aa005c0a10002) (w 0x2ec4a58171029a 0x3e143804901f6 0x1c0e283750165 0x216c16683c68043)))) (q (q (q (w 0x189c03d8bb7027a 0x31c20d80210006 0x2c530800f000e 0x1400a80a10002) (w 0x20b405d8052804b 0x5401287e710ce 0x9600580a10002 0x81c1078a3f0165)) (q (w 0x20c1ca895100d6 0x1f9419380bb039a 0x5cc2e288531056 0x51404781e50006) (w 0x29840078007004a 0x400280150016 0x1d423f40038142 0xc92005c43b003e))) (q (q (w 0x1414d857d05ce 0xe3c01983de803f 0x4c24b85e8804b 0x4400380250c06) (w 0x9600180a1000a 0x11c05d83191055 0x6c0248619001a 0x2840008015003e)) (q (w 0x40a006c0250006 0x17c2a9401b83e2 0x1ce42498bf902a2 0x284002800d0f5e) (w 0x542006c0250006 0x46c4c2801f8926 0xa6c5f5834f0956 0x140038371071e)))))) (q (q (q (q (w 0x6ec00e852c804f 0x7610280a10046 0x22c40c881f10045 0x7a011c0a10396) (w 0x9c0598023003a 0x940018005000e 0x12c0074003801a 0x4442ce80150022)) (q (w 0x3605080010006 0x125c1c785e90165 0xe4417f400f800e 0x2ac120401d8536) (w 0xc0200fc09900ae 0x21a2011c2eb0462 0x20b4438886b130e 0x7c01180ff10a6))) (q (q (w 0x2c00e80b3032e 0xfac1f48321075e 0x3ec50586671296 0x167400a80fd01f2) (w 0x1c00081110176 0x3400780a10032 0x3c00980050006 0x2e00680a1000a)) (q (w 0xdc41c7857f0039 0x2ca009c00d000a 0x340038013059a 0x28400d401f800a) (w 0x80408a83648037 0x79c0208203075a 0x6c34681510142 0x2c05080010006)))) (q (q (q (w 0x1400380130166 0x5a00dc01f001a 0x6c0a2802301fe 0x44405d8015003e) (w 0x2c05080010006 0x1400380130166 0x260048003801a 0x106c21080210f09)) (q (w 0xc3b980090eea 0x3ac3bf400b800a 0x1dd400a800f0032 0x1dc405087690b3a) (w 0xc002876f0012 0x745a6400d8016 0x6641ca83af0bea 0x1dfc35c8341035a))) (q (q (w 0x143407580e50202 0x2c006877b012e 0x1400a80070ede 0x2843b4859d0eea) (w 0xe00480030ee2 0x13402840059572 0x1f3432f83c700ee 0xa044ab83ad178a)) (q (w 0x14008858501be 0xc01480a10002 0x2ae42c280b28003 0xa44ab80010006) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h78 h79 h96 h97 h111 h125 h128
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2073597 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4056 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1218,Z2265,(R u63 Z3238 63)⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,Z1398,Z2647,Z3637⟩,⟨(R u78 Z703 78),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z2811 63),Z3832⟩,⟨Z1025,Z1959,Z3010,Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1264,Z2332,Z3327⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1438 96),Z2683,Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2884,Z3866⟩,⟨Z1072,Z2025,Z3073,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4115 u107 107) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),Z2512,Z3493⟩,⟨(R Z533 u15 15),Z1479,Z2732,Z3762⟩,⟨Z935,Z1824,Z2933,Z3899⟩,⟨(R u82 Z1115 82),Z2100,(R u63 Z3125 63),Z4018⟩⟩,⟨⟨⟨Z307,(R Z4132 u109 109),Z307,Z307⟩,Z1358,Z2598,Z3575⟩,⟨Z607,Z1535,Z2778,Z3803⟩,⟨(R u18 Z981 18),Z1888,Z2968,Z3917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2172,Z3200,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1225 96),Z2282,(R u63 Z3245 63)⟩,⟨⟨(R Z401 u80 80),Z4154,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1421 96),Z2655,Z3644⟩,⟨(R (R u78 Z720 78) u80 80),(R u34 (R u1 Z1666 1) 34),(R u63 Z2820 63),Z3839⟩,⟨Z1039,Z1965,Z3017,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4103 u103 103) u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,(R u78 Z2375 78),Z3337⟩,⟨(R u65 Z450 65),Z1447,Z2693,Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,Z2904,Z3875⟩,⟨(R u18 Z1081 18),Z2056,Z3093,Z4005⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4119 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),(R Z2538 u97 97),Z3524⟩,⟨(R u79 Z544 79),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3771⟩,⟨Z950,(R u98 Z1836 98),Z2938,Z3904⟩,⟨Z1129,(R u34 Z2128 34),(R u63 Z3135 63),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4136 u112 112),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1366,Z2615,Z3585⟩,⟨(R Z616 u80 80),(R u96 (R u78 Z1540 78) 96),Z2783,Z3810⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z2978,Z3923⟩,⟨Z1186,(R Z2193 u47 47),Z3223,Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z1231,Z2294,(R u63 Z3267 63)⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R u96 Z1427 96),Z2670,Z3680⟩,⟨(R u111 (R u79 Z768 79) 111),(R u34 (R Z1729 u2 2) 34),(R u63 Z2826 63),Z3848⟩,⟨Z1053,(R Z1983 u47 47),(R u63 Z3025 63),Z3986⟩⟩,⟨⟨⟨Z184,(R Z4107 u103 103),Z184,Z184⟩,Z1283,(R Z2456 u47 47),Z3399⟩,⟨(R u78 Z497 78),Z1455,Z2700,Z3737⟩,⟨(R u82 Z910 82),Z1770,(R (R Z2909 u119 119) u128 128),Z3881⟩,⟨(R u18 Z1094 18),Z2065,Z3112,Z4010⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4123 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3540⟩,⟨Z565,(R (R Z1526 u14 14) u32 32),Z2755,Z3786⟩,⟨Z960,(R u98 Z1840 98),Z2958,(R Z3909 u112 112)⟩,⟨Z1153,(R u98 Z2145 98),(R u63 Z3139 63),Z4028⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4140 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1375,Z2624,Z3594⟩,⟨Z638,(R u78 Z1546 78),Z2793,Z3817⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2994,(R Z3929 u107 107)⟩,⟨(R u96 Z1210 96),Z2224,(R (R Z3227 u125 125) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4085 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1248,(R Z2302 u47 47),Z3317⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1432 96),Z2679,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2872,Z3859⟩,⟨Z1064,Z2016,(R u63 Z3035 63),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4111 u103 103),Z194,Z194⟩,(R u18 Z1293 18),Z2461,Z3439⟩,⟨Z521,Z1470,Z2721,Z3758⟩,⟨Z917,(R u34 Z1801 34),Z2919,Z3885⟩,⟨(R u82 Z1108 82),Z2083,(R (R Z3119 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z300,(R Z4128 u109 109),Z300,Z300⟩,Z1343,(R u98 (R u82 Z2583 82) 98),Z3560⟩,⟨Z588,(R u96 Z1530 96),Z2762,Z3792⟩,⟨Z966,Z1866,(R Z2962 u123 123),Z3913⟩,⟨Z1158,(R u98 Z2154 98),Z3195,Z4032⟩⟩,⟨⟨⟨Z353,Z4146,Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),(R Z2643 u119 119),Z3620⟩,⟨(R u78 Z650 78),(R u96 Z1643 96),Z2802,Z3828⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3001,Z3933⟩,⟨Z1214,Z2233,(R u63 Z3233 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1222 96),Z2269,(R u63 Z3240 63)⟩,⟨⟨Z378,Z4151,Z378,Z378⟩,Z1403,Z2652,Z3639⟩,⟨(R u78 Z704 78),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z2814 63),Z3833⟩,⟨Z1027,Z1961,Z3013,Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1265,Z2341,Z3328⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1439 96),Z2690,Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,Z2897,Z3868⟩,⟨Z1074,Z2028,Z3086,Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4116 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1308 18),Z2513,Z3495⟩,⟨(R Z534 u15 15),(R (R Z1495 u95 95) u125 125),Z2733,Z3763⟩,⟨Z940,(R u98 Z1826 98),Z2934,Z3900⟩,⟨(R u82 Z1119 82),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 Z3126 63),Z4020⟩⟩,⟨⟨⟨Z310,(R Z4133 u112 112),Z310,Z310⟩,Z1363,Z2600,Z3577⟩,⟨(R Z612 u80 80),(R u78 Z1536 78),Z2779,Z3806⟩,⟨(R u18 Z983 18),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2969,Z3920⟩,⟨(R (R Z1180 u95 95) u119 119),Z2178,Z3201,(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1226 96),Z2283,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R Z403 u80 80),Z4155,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1424,Z2656,Z3651⟩,⟨(R (R u78 Z721 78) u80 80),(R u34 (R u1 Z1668 1) 34),(R u63 Z2821 63),Z3840⟩,⟨Z1043,Z1970,(R u63 Z3019 63),Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4104 u103 103) u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1277,Z2446,Z3339⟩,⟨(R u65 Z452 65),Z1448,Z2696,Z3724⟩,⟨(R u82 Z906 82),Z1765,(R (R Z2906 u119 119) u128 128),Z3876⟩,⟨(R u18 Z1083 18),(R (R Z2058 u103 103) u112 112),Z3094,Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4120 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),(R Z2539 u97 97),Z3536⟩,⟨(R u79 Z550 79),Z1500,(R Z2751 u125 125),Z3773⟩,⟨Z951,(R u98 Z1837 98),Z2946,(R Z3906 u103 103)⟩,⟨Z1130,(R u34 Z2134 34),(R u63 Z3136 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4137 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1367,Z2616,Z3589⟩,⟨(R Z617 u80 80),(R u96 Z1541 96),Z2787,Z3813⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2990,Z3924⟩,⟨Z1189,(R Z2195 u47 47),(R (R Z3224 u125 125) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4079 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R Z2297 u47 47),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),Z4159,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1428,Z2671,Z3682⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1735 98),Z2859,Z3849⟩,⟨Z1058,(R Z1984 u47 47),(R u63 Z3029 63),Z3991⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4108 u103 103),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1285,(R Z2458 u47 47),Z3422⟩,⟨(R u78 Z498 78),Z1457,Z2706,Z3738⟩,⟨(R u82 Z912 82),Z1782,(R (R Z2910 u119 119) u128 128),Z3882⟩,⟨(R u18 Z1095 18),Z2070,Z3113,Z4011⟩⟩,⟨⟨⟨(R u78 Z275 78),(R (R Z4124 u109 109) u112 112),(R u78 Z275 78),(R u78 Z275 78)⟩,(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3542⟩,⟨Z571,(R u96 Z1527 96),Z2756,Z3787⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3910⟩,⟨Z1154,(R u98 Z2148 98),(R u63 Z3140 63),Z4029⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1381,Z2636,Z3596⟩,⟨(R u79 (R u78 Z645 78) 79),(R u63 Z1566 63),Z2794,Z3823⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2995,(R Z3930 u109 109)⟩,⟨Z1211,Z2228,(R Z3228 u125 125),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1251,Z2329,Z3318⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1433 96),Z2680,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2880,Z3860⟩,⟨Z1065,Z2019,(R u63 Z3036 63),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4112 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1297 18),Z2488,Z3471⟩,⟨Z522,Z1471,Z2722,Z3759⟩,⟨Z922,(R u34 Z1802 34),Z2920,Z3886⟩,⟨(R u82 Z1109 82),Z2086,(R (R Z3120 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨Z303,(R Z4129 u109 109),Z303,Z303⟩,Z1344,(R u98 (R u82 Z2586 82) 98),Z3561⟩,⟨Z590,(R u78 Z1532 78),Z2767,Z3794⟩,⟨Z967,Z1867,(R (R Z2964 u123 123) u125 125),Z3914⟩,⟨Z1161,(R u98 Z2157 98),Z3197,Z4033⟩⟩,⟨⟨⟨Z358,Z4147,Z358,Z358⟩,(R (R Z1392 u95 95) u123 123),(R Z2644 u123 123),Z3632⟩,⟨(R u78 Z652 78),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2804,Z3829⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z3003,Z3934⟩,⟨Z1215,Z2235,(R u63 Z3234 63),(R Z4053 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1223 96),(R (R Z2271 u107 107) u112 112),(R u63 Z3241 63)⟩,⟨⟨Z398,Z4152,Z398,Z398⟩,Z1404,Z2653,Z3641⟩,⟨(R u78 Z705 78),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u63 Z2815 63),Z3835⟩,⟨Z1037,Z1962,Z3015,Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1268,Z2343,Z3333⟩,⟨(R u65 Z447 65),Z1440,Z2691,Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,Z2898,Z3873⟩,⟨Z1076,Z2031,Z3091,Z4003⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4117 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),Z2525,Z3496⟩,⟨(R u79 Z539 79),(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3764⟩,⟨Z948,(R u98 Z1827 98),Z2935,Z3901⟩,⟨(R u82 Z1120 82),Z2117,(R u63 Z3127 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z316,(R Z4134 u112 112),Z316,Z316⟩,Z1364,Z2601,Z3578⟩,⟨(R Z613 u80 80),(R u96 (R u78 Z1538 78) 96),Z2781,Z3808⟩,⟨(R u18 Z985 18),Z1905,Z2972,Z3921⟩,⟨(R (R Z1181 u95 95) u119 119),Z2184,Z3220,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,Z2284,(R u63 Z3265 63)⟩,⟨⟨(R Z404 u80 80),Z4156,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1425 96),Z2664,Z3652⟩,⟨(R (R u78 Z723 78) u80 80),(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),Z3841⟩,⟨Z1044,(R Z1979 u47 47),(R u63 Z3023 63),Z3984⟩⟩,⟨⟨⟨Z146,(R (R Z4105 u103 103) u112 112),Z146,Z146⟩,Z1280,Z2448,Z3341⟩,⟨(R u78 Z486 78),Z1452,Z2697,Z3733⟩,⟨(R u82 Z907 82),Z1768,(R (R Z2907 u119 119) u128 128),Z3879⟩,⟨(R u18 Z1087 18),(R (R Z2059 u103 103) u112 112),Z3096,Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4121 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),Z2541,Z3538⟩,⟨(R u79 Z555 79),Z1507,(R (R Z2752 u119 119) u125 125),Z3774⟩,⟨Z952,(R u98 Z1838 98),Z2947,(R Z3907 u107 107)⟩,⟨Z1141,(R u34 Z2135 34),(R u63 Z3137 63),Z4026⟩⟩,⟨⟨⟨Z329,(R Z4138 u112 112),Z329,Z329⟩,Z1369,Z2619,Z3591⟩,⟨Z618,(R u96 (R u78 Z1542 78) 96),Z2788,Z3814⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2991,Z3926⟩,⟨Z1192,(R Z2196 u47 47),(R (R Z3225 u125 125) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4081 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,(R Z2299 u47 47),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1429,Z2673,Z3683⟩,⟨Z795,(R u98 Z1736 98),Z2870,Z3854⟩,⟨Z1059,Z2011,(R u63 Z3030 63),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4109 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1286,(R Z2459 u47 47),Z3427⟩,⟨Z512,Z1464,Z2710,Z3739⟩,⟨(R u82 Z914 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2912,Z3883⟩,⟨(R u82 Z1103 82),Z2076,Z3117,Z4012⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4126 u109 109),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1341,(R u34 (R u18 Z2561 18) 34),Z3543⟩,⟨Z572,(R u96 Z1528 96),Z2757,Z3789⟩,⟨Z962,Z1852,(R (R Z2960 u123 123) u125 125),Z3911⟩,⟨Z1155,(R u98 Z2151 98),Z3177,Z4030⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1388 u95 95),(R (R Z2641 u119 119) u123 123),Z3602⟩,⟨(R u79 (R u78 Z646 78) 79),(R u63 Z1568 63),Z2795,Z3826⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),Z2997,(R Z3931 u112 112)⟩,⟨Z1212,Z2229,(R Z3229 u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,Z2330,Z3323⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1436,Z2681,Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2881,Z3861⟩,⟨Z1069,Z2020,(R u63 Z3037 63),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4113 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1299 18),Z2499,Z3488⟩,⟨Z528,Z1473,Z2724,Z3760⟩,⟨Z926,(R u34 Z1811 34),Z2922,Z3895⟩,⟨(R u82 Z1113 82),Z2088,(R (R Z3122 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨Z304,(R Z4130 u109 109),Z304,Z304⟩,Z1347,(R u98 (R u82 Z2587 82) 98),Z3572⟩,⟨Z594,Z1533,Z2768,Z3799⟩,⟨Z970,Z1868,Z2965,Z3915⟩,⟨Z1167,(R u98 Z2160 98),Z3198,Z4034⟩⟩,⟨⟨⟨Z361,Z4148,Z361,Z361⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3633⟩,⟨(R u79 Z656 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2805,Z3830⟩,⟨Z1021,(R u98 Z1949 98),Z3004,Z3935⟩,⟨(R u96 Z1216 96),Z2240,(R u63 Z3236 63),(R Z4054 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,Z2281,(R u63 Z3243 63)⟩,⟨⟨(R Z400 u80 80),Z4153,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1420 u32 32),Z2654,Z3642⟩,⟨(R (R u78 Z718 78) u80 80),(R u34 (R u1 Z1663 1) 34),(R u63 Z2817 63),Z3837⟩,⟨Z1038,Z1964,Z3016,Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1273,(R u78 Z2374 78),Z3335⟩,⟨(R u65 Z449 65),Z1444,Z2692,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2901,Z3874⟩,⟨(R u18 Z1077 18),Z2053,Z3092,Z4004⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4118 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),(R Z2537 u97 97),Z3498⟩,⟨(R u79 Z543 79),(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3765⟩,⟨Z949,(R u98 Z1828 98),Z2937,Z3902⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),(R u63 Z3128 63),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z319,(R Z4135 u112 112),Z319,Z319⟩,Z1365,Z2604,Z3579⟩,⟨(R Z614 u80 80),(R u96 Z1539 96),Z2782,Z3809⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),Z2977,Z3922⟩,⟨Z1182,(R Z2191 u47 47),Z3221,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4063,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 Z1228 96),Z2285,(R u63 Z3266 63)⟩,⟨⟨(R Z405 u80 80),Z4157,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1426 96),Z2665,Z3670⟩,⟨(R u111 (R u79 Z765 79) 111),(R u34 Z1719 34),(R u63 Z2824 63),Z3847⟩,⟨Z1051,(R Z1982 u47 47),(R u63 Z3024 63),Z3985⟩⟩,⟨⟨⟨Z172,(R Z4106 u103 103),Z172,Z172⟩,Z1282,Z2450,Z3390⟩,⟨(R u78 Z491 78),Z1453,Z2699,Z3735⟩,⟨(R u82 Z909 82),Z1769,(R Z2908 u119 119),Z3880⟩,⟨(R u18 Z1089 18),Z2064,Z3111,Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4122 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3539⟩,⟨(R Z562 u107 107),Z1509,Z2753,Z3784⟩,⟨Z953,(R u98 Z1839 98),Z2948,(R Z3908 u109 109)⟩,⟨Z1151,(R u34 Z2137 34),(R u63 Z3138 63),Z4027⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4139 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1370,Z2620,Z3593⟩,⟨Z637,(R u78 Z1545 78),Z2789,Z3816⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2992,(R Z3928 u103 103)⟩,⟨(R Z1208 u32 32),Z2223,(R (R Z3226 u125 125) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4083 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1247,(R Z2300 u47 47),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1430,Z2678,Z3684⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u98 Z1737 98),Z2871,Z3858⟩,⟨Z1063,Z2013,(R u63 Z3031 63),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4110 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1288,(R Z2460 u47 47),Z3428⟩,⟨Z515,Z1469,Z2712,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2914,Z3884⟩,⟨(R u82 Z1107 82),Z2077,(R (R Z3118 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4127 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1342,(R u98 (R u82 Z2577 82) 98),Z3547⟩,⟨Z584,(R u96 (R u78 Z1529 78) 96),Z2761,Z3791⟩,⟨Z964,Z1854,(R (R Z2961 u123 123) u125 125),Z3912⟩,⟨Z1156,(R u98 Z2152 98),Z3194,Z4031⟩⟩,⟨⟨⟨(R Z349 u103 103),Z4144,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3613⟩,⟨(R u79 (R u78 Z647 78) 79),(R u63 Z1571 63),Z2799,Z3827⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),Z2998,Z3932⟩,⟨(R u96 Z1213 96),Z2230,(R u63 Z3232 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1262,Z2331,Z3325⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1437 96),Z2682,Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2883,Z3863⟩,⟨Z1070,Z2021,Z3071,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4114 u107 107) u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),Z2511,Z3491⟩,⟨Z532,Z1478,Z2726,Z3761⟩,⟨Z934,(R u34 Z1812 34),Z2932,Z3898⟩,⟨(R u82 Z1114 82),Z2089,(R Z3123 u128 128),Z4017⟩⟩,⟨⟨⟨Z306,(R Z4131 u109 109),Z306,Z306⟩,Z1356,Z2594,Z3574⟩,⟨Z599,(R u78 Z1534 78),Z2776,Z3801⟩,⟨(R u18 Z972 18),Z1875,Z2966,Z3916⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3199,Z4036⟩⟩,⟨⟨⟨Z362,Z4149,Z362,Z362⟩,Z1394,(R (R Z2646 u119 119) u123 123),Z3635⟩,⟨(R u79 Z658 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z2808 63),Z3831⟩,⟨Z1023,(R u98 Z1950 98),Z3007,Z3936⟩,⟨(R u96 Z1217 96),Z2242,(R u63 Z3237 63),(R Z4055 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
