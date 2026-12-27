import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 155655) (lf 166029410254886) (lf 53332555817045) (lf 3457383)) (node (lf 10403111059) (lf 16443220149) (lf 130307900334251) (lf 133051108442136)) (node (lf 121508719730843) (lf 35738222026781) (lf 66527500640313) (lf 100067235512366)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 3490079) (lf 1876035))) (node (node (lf 2617434119) (lf 106114751783085) (lf 138553297830044) (lf 3424633)) (node (lf 47830836387863) (lf 35737953558581) (lf 132507057627309) (lf 15369207836)) (node (lf 18144022470673) (lf 139100906021021) (lf 1024059) (lf 102266795671606)) (node (lf 3825606697) (lf 62128917192777) (lf 3162419) (lf 15435874390))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 1876195) (lf 102264245534736)) (node (lf 119307817394327) (lf 136901614297257) (lf 16175169712) (lf 786462)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 139104664527069) (lf 12482797626)) (node (lf 102816082665643) (lf 7852499029) (lf 3473729) (lf 15435874400))) (node (node (lf 1187857) (lf 8929061900174174208146) (lf 66528037642313) (lf 10200793112)) (node (lf 32437673615371) (lf 4094124059) (lf 112434676543674628493180980) (lf 704547)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 3482023) (lf 12885639232)) (node (lf 7315267629) (lf 53332287348809) (lf 3490135) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 68725718605853) (lf 3309933)) (node (lf 14161240211) (lf 1396146674501828646) (lf 15772434602) (lf 10469269532)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 13872496542763149099064) (lf 13087653934)) (node (lf 127005875314855) (lf 15638012041) (lf 3227941) (lf 15705071722))) (node (node (lf 1368199) (lf 97318524493969) (lf 1585320401054597152) (lf 3187075)) (node (lf 30238650327047) (lf 66524279136281) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 35736342749209) (lf 139101174472877) (lf 876635) (lf 12214517814)) (node (lf 12416524455) (lf 50033618231379) (lf 3424567) (lf 16643981398))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 1892455) (lf 9664380944)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 7852679219) (lf 16107044894)) (node (lf 106113677861009) (lf 106115288670369) (lf 139104597409980) (lf 12483035194)) (node (lf 129204227498123) (lf 16443416787) (lf 3178821) (lf 16643981408))) (node (node (lf 10035389090458612408328) (lf 7852171315) (lf 132506789404841) (lf 102264782405656)) (node (lf 102814874558603) (lf 103916399648939) (lf 139104664576213) (lf 1335392)) (node (lf 1417385) (lf 1679561) (lf 3211529) (lf 126456722931776)) (node (lf 12684992683) (lf 66526426882073) (lf 3375457) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 35737416622121) (lf 53332555702301) (lf 3482023)) (node (lf 99516339658901) (lf 101717107957927) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 136904835801273) (lf 11677769774)) (node (lf 127005338427527) (lf 5436448781) (lf 3309863) (lf 16643981379))) (node (node (lf 84122371432583) (lf 106114751766673) (lf 8634112179769926238370) (lf 3383707)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 62129454063665) (lf 11677319198)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 8389566557) (lf 15369420854)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3211577) (lf 1876058))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 128108608643239) (lf 15369109520)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 134156727894226) (lf 11677319203)) (node (lf 352291) (lf 106115489988768) (lf 3187075) (lf 128655343566906)) (node (lf 129205167022219) (lf 16443482325) (lf 3342661) (lf 16108003440))) (node (node (lf 792721505079361672) (lf 7852236853) (lf 136905372803241) (lf 10201251864)) (node (lf 33537051025421) (lf 103366643826858) (lf 139104933028021) (lf 15704809578)) (node (lf 1876141) (lf 1876173) (lf 3424537) (lf 136352327729216)) (node (lf 15906250925) (lf 136903762026649) (lf 3514795) (lf 133057014022256)))) (node (node (node (lf 873787397950750854) (lf 35737416605713) (lf 139103053652125) (lf 3309941)) (node (lf 1237015) (lf 101167352135830) (lf 139104127639757) (lf 10469687324)) (node (lf 157232310509590) (lf 103916399665309) (lf 136904768684216) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 3440943) (lf 737366))) (node (node (lf 1138699) (lf 132504104607913) (lf 827491) (lf 9663963152)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 1657386792259289136) (lf 548894)) (node (lf 53330676293661) (lf 1581121) (lf 8389369917) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 3309885) (lf 16241279066))) (node (node (lf 1433745) (lf 133602945163411) (lf 15503999142) (lf 133050571571216)) (node (lf 17044376608779) (lf 9150449853405299277976) (lf 133605831098546) (lf 12482723875)) (node (lf 1400995) (lf 811075) (lf 3293443) (lf 138550948364346)) (node (lf 1417261) (lf 1540279456911376406) (lf 3293511) (lf 16644874360))) (node (node (lf 5570256915) (lf 12148170901) (lf 9150634525732254580904) (lf 15369175064)) (node (lf 88521223397525) (lf 102816283967642) (lf 9298262528114529304756) (lf 16643981347)) (node (lf 30239724216359) (lf 56630687883271) (lf 3359007) (lf 737347)) (node (lf 1360113478899417126) (lf 51133398278171) (lf 3309923) (lf 138554706460786))))) (node (node (node (node (lf 286739) (lf 97318524510375) (lf 53332555817037) (lf 3506535)) (node (lf 12013723795) (lf 1499191) (lf 15839617250) (lf 136349643374616)) (node (lf 121508719763613) (lf 68723839311931) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 100617059377319) (lf 5973286921) (lf 3522847) (lf 1597541))) (node (node (lf 4765048839) (lf 97318524526737) (lf 1585320401323098192) (lf 3449251)) (node (lf 47832447000599) (lf 35737953558569) (lf 139104127393965) (lf 126454307012636)) (node (lf 35736342749213) (lf 106115557138589) (lf 942187) (lf 105565330604086)) (node (lf 3825541129) (lf 53331750363153) (lf 3277107) (lf 15704342614))) (node (node (lf 1269899) (lf 8855301943827363070096) (lf 1908965) (lf 105562780467216)) (node (lf 101715631349909) (lf 136901614297241) (lf 16175136944) (lf 1875998)) (node (lf 88521223381137) (lf 1441187618644951072) (lf 139104664527037) (lf 13087752250)) (node (lf 129204361732267) (lf 7852433429) (lf 3506497) (lf 15704342624))) (node (node (lf 44533509398537) (lf 3825639475) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 50029859659787) (lf 3959840795) (lf 139104933028083) (lf 1335382)) (node (lf 1384611) (lf 1646787) (lf 3514795) (lf 12885688384)) (node (lf 4094009357) (lf 66526963769431) (lf 3539287) (lf 133056342933606)))) (node (node (node (lf 1335431) (lf 96768768688294) (lf 68725987057749) (lf 3285391)) (node (lf 14161436819) (lf 1396146674501828630) (lf 1941613) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 1693419987324829752) (lf 11677646894)) (node (lf 127004935774343) (lf 1679437) (lf 3260709) (lf 16107724912))) (node (node (lf 11208417415) (lf 132503030849705) (lf 1859683) (lf 3219847)) (node (lf 47830836371463) (lf 66524816023605) (lf 9298240007367613317292) (lf 136349911810076)) (node (lf 53328528793625) (lf 139101174472861) (lf 876603) (lf 12214550582)) (node (lf 11342766217) (lf 63227757764691) (lf 3473719) (lf 16912449622))) (node (node (lf 112710479093899) (lf 100617462112403) (lf 57731273252903) (lf 9664413712)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 7718330419) (lf 16241279006)) (node (lf 88521156264080) (lf 869298094524989600) (lf 139104597278908) (lf 12483076154)) (node (lf 102816082649227) (lf 14832836821) (lf 3195205) (lf 16912449632))) (node (node (lf 10805715081) (lf 4094107701) (lf 136904835915977) (lf 105563317338136)) (node (lf 85772310036618) (lf 103916399648923) (lf 139104664576181) (lf 1335397)) (node (lf 1482921) (lf 1745097) (lf 3457297) (lf 128655746220096)) (node (lf 11611234445) (lf 66526963769429) (lf 3440993) (lf 133056611369066)))) (node (node (node (lf 1597579) (lf 35737416622097) (lf 68725987057693) (lf 3506545)) (node (lf 117108525703317) (lf 101717107957911) (lf 139104396091627) (lf 105563585773596)) (node (lf 1288047087694594070) (lf 106115557187757) (lf 136905574121688) (lf 15369355310)) (node (lf 127005875298439) (lf 7315628109) (lf 3244331) (lf 16644595832))) (node (node (lf 92919001325703) (lf 132504104607917) (lf 8929260084949279064226) (lf 83572547584016)) (node (lf 83573018345606) (lf 106115288719541) (lf 1657386792527921232) (lf 12214255646)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 8389566525) (lf 126456051843126)) (node (lf 15637815465) (lf 133604958691475) (lf 3309881) (lf 15435874394))) (node (node (lf 11745239179) (lf 133602810945683) (lf 15571149026) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 7084382990303170461848) (lf 134156727894194) (lf 11678277678)) (node (lf 417827) (lf 106115221553312) (lf 3195139) (lf 131953878499386)) (node (lf 6862972516324592599178) (lf 14832803989) (lf 3162439) (lf 16241279077))) (node (node (lf 3422724115) (lf 7852171285) (lf 132506789159081) (lf 10201284632)) (node (lf 51131384569883) (lf 103366643826842) (lf 136905641074869) (lf 16107462768)) (node (lf 1876149) (lf 1876181) (lf 3490073) (lf 138551351017536)) (node (lf 15906349229) (lf 136903761928345) (lf 3539297) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 62126769446957) (lf 138553297895628) (lf 3342709)) (node (lf 17044108140563) (lf 101167352037526) (lf 139104127639725) (lf 10469720092)) (node (lf 157232243359766) (lf 139100906021045) (lf 1024115) (lf 133052584837166)) (node (lf 1384489) (lf 129757137707148) (lf 3457327) (lf 786518))) (node (node (lf 1812045835) (lf 132503030800529) (lf 860261) (lf 10939924496)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 132507057856689) (lf 1597470)) (node (lf 35736342700049) (lf 35738222010417) (lf 68727329366077) (lf 136351656640566)) (node (lf 1400875) (lf 5704933397) (lf 3350935) (lf 16643981402))) (node (node (lf 1433739) (lf 133603213598867) (lf 1908841) (lf 136349106503696)) (node (lf 32437673631771) (lf 1531963) (lf 2007157) (lf 12483584058)) (node (lf 1466531) (lf 1728707) (lf 3326211) (lf 12885450816)) (node (lf 4094009387) (lf 1540278906820018198) (lf 3162451) (lf 16912449637))) (node (node (lf 5570453523) (lf 16443154611) (lf 9150666052578913616040) (lf 126454038577176)) (node (lf 103914654638235) (lf 1548349) (lf 9298276040562678857908) (lf 16644333688)) (node (lf 56628003282983) (lf 12027736542807803314182) (lf 3408159) (lf 1597530)) (node (lf 1360113478899417126) (lf 6241869851) (lf 3342691) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702699) (lf 68725987057755) (lf 3539303)) (node (lf 14161207443) (lf 31339772796967) (lf 129758144512170) (lf 138548666662936)) (node (lf 121508719730829) (lf 35738221977629) (lf 1693419988130267192) (lf 105564793733166)) (node (lf 127005338443943) (lf 15638143177) (lf 3178789) (lf 1876163))) (node (node (lf 1122439) (lf 132503030849709) (lf 1585320401323098144) (lf 3506553)) (node (lf 30238650327059) (lf 35737953558553) (lf 9298240007368016167116) (lf 128653330300956)) (node (lf 53328528793629) (lf 139101174472885) (lf 942171) (lf 12214362166)) (node (lf 7046897705) (lf 62128917192721) (lf 3326259) (lf 16107044950))) (node (node (lf 1400971) (lf 1466419) (lf 1941733) (lf 9664225296)) (node (lf 119307817394325) (lf 106115288703129) (lf 1990771) (lf 15435874334)) (node (lf 106113677893785) (lf 106115557171377) (lf 139104127525053) (lf 12482953274)) (node (lf 102815948431499) (lf 14564368595) (lf 3522881) (lf 16107044960))) (node (node (lf 10035244966473436856328) (lf 4094074931) (lf 136905372803303) (lf 95667712540696)) (node (lf 50031738740763) (lf 3959775259) (lf 136905641320661) (lf 737315)) (node (lf 1417379) (lf 1679555) (lf 3547567) (lf 12885729344)) (node (lf 7315365933) (lf 53332287348761) (lf 3244381) (lf 136354877866086)))) (node (node (node (lf 1597575) (lf 1450033) (lf 53332555767837) (lf 3375473)) (node (lf 10182981059645553156114) (lf 1396146674501730326) (lf 68727060930667) (lf 95667980976156)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 136905641238745) (lf 11677679662)) (node (lf 100617059360903) (lf 6241787981) (lf 3309861) (lf 16241279043))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 47832447049751) (lf 66524816023593) (lf 1974385) (lf 138548935098396)) (node (lf 35736342749201) (lf 139100905971869) (lf 745531) (lf 12214599734)) (node (lf 15637749927) (lf 63228026216531) (lf 3506487) (lf 786522))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 1612345848116297766) (lf 9664462864)) (node (lf 7969822190145161576596) (lf 136902151184553) (lf 134706483716275) (lf 16643981342)) (node (lf 105563922071696) (lf 106115490054320) (lf 139104060407996) (lf 15369453626)) (node (lf 129205167055019) (lf 16443449557) (lf 3227973) (lf 15704342629))) (node (node (lf 11879456905) (lf 3825639445) (lf 136904835915945) (lf 10201096216)) (node (lf 102264984453258) (lf 103916399583387) (lf 134706483601589) (lf 1876131)) (node (lf 1876137) (lf 1876169) (lf 3490065) (lf 131954281152576)) (node (lf 15906218155) (lf 66526963769417) (lf 3473761) (lf 136355146301546)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 105181121517887267174711324) (lf 3539313)) (node (lf 954862087250813074) (lf 100617327796375) (lf 132507057873101) (lf 10469531676)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 136905574121656) (lf 126455514972206)) (node (lf 6715398561535624495238) (lf 6241755149) (lf 3309867) (lf 16912449603))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 8929278099347788546210) (lf 85771570872336)) (node (lf 100065692762246) (lf 101717107974297) (lf 1657386792527921200) (lf 12482723870)) (node (lf 53328528777241) (lf 9298010295745849426076) (lf 8389501021) (lf 128655075131446)) (node (lf 15637881001) (lf 116562394103954) (lf 3391803) (lf 15704342618))) (node (node (lf 1187979) (lf 102816619585683) (lf 127558852821158) (lf 128652524994576)) (node (lf 1269787) (lf 9150449853405433594024) (lf 134156727763122) (lf 12214255651)) (node (lf 811043) (lf 581699) (lf 3227907) (lf 133053390143546)) (node (lf 8633859947400709554314) (lf 1540279456911474758) (lf 3211591) (lf 16242221170))) (node (node (lf 1812127763) (lf 12416622771) (lf 136904835670185) (lf 10201333784)) (node (lf 85837127663781805736280084) (lf 103366643761306) (lf 9298276040563618513076) (lf 16241279011)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 3522841) (lf 704579)) (node (lf 1433647) (lf 119311240331416) (lf 3162467) (lf 138554572243056)))) (node (node (node (lf 1543577607) (lf 35737416572945) (lf 121510263619740) (lf 3252619)) (node (lf 17044108140551) (lf 100617260679318) (lf 139104396091597) (lf 10469769244)) (node (lf 1318945) (lf 103916399599773) (lf 1024107) (lf 136351119769646)) (node (lf 3288670247) (lf 62128917192781) (lf 3506479) (lf 827478))) (node (node (lf 2885902347) (lf 132504104607889) (lf 893029) (lf 95667175669776)) (node (lf 119307280507029) (lf 136902151184567) (lf 16175169768) (lf 704542)) (node (lf 53328528744465) (lf 1441187618913452080) (lf 68727329235005) (lf 138550679928886)) (node (lf 58827831894059) (lf 7852466261) (lf 3375425) (lf 16912449626))) (node (node (lf 1433735) (lf 6863008549520194945170) (lf 66528037642343) (lf 138548129792016)) (node (lf 50029859676187) (lf 4094124083) (lf 68727597867123) (lf 12886237248)) (node (lf 1859747) (lf 1859779) (lf 3350935) (lf 13087801408)) (node (lf 7315234859) (lf 1777753) (lf 3359063) (lf 16913309820))) (node (node (lf 10403094675) (lf 12685090997) (lf 1925227) (lf 128653061865496)) (node (lf 121506840682651) (lf 35738222026805) (lf 2039929) (lf 16912449571)) (node (lf 30239724199943) (lf 5436416071) (lf 3440927) (lf 786499)) (node (lf 166029477404714) (lf 6107586587) (lf 3359079) (lf 166029477404714))))) (node (node (node (node (lf 1138823) (lf 11879702695) (lf 53332555816989) (lf 3342697)) (node (lf 12013756563) (lf 31339772698647) (lf 15839617194) (lf 10469228572)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 1693419988130136120) (lf 11677491246)) (node (lf 100616656707719) (lf 14564270217) (lf 3195173) (lf 15436636262))) (node (node (lf 1237127) (lf 106114751783081) (lf 1585320401323032608) (lf 3539321)) (node (lf 47830836371475) (lf 66524816023607) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 18144022437905) (lf 106115557073053) (lf 942139) (lf 13087719478)) (node (lf 11879653543) (lf 1728595) (lf 3359031) (lf 16241279062))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 2007269) (lf 13087408144)) (node (lf 119309428072601) (lf 136902151184565) (lf 7852679251) (lf 15704342558)) (node (lf 106113677893777) (lf 106115557105825) (lf 139104597410012) (lf 12482986042)) (node (lf 129205167038635) (lf 14832804051) (lf 3547567) (lf 16241279072))) (node (node (lf 10035389090458612408332) (lf 3557187605) (lf 132506789404873) (lf 100065759117336)) (node (lf 102814874558611) (lf 11584825526706189451290) (lf 136905641320629) (lf 1335386)) (node (lf 1482915) (lf 1745091) (lf 3383707) (lf 15369502784)) (node (lf 11879686315) (lf 66526426882121) (lf 3318163) (lf 138553901154406)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 68725987057741) (lf 3457393)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 110016382146554406048989228) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 136905641238713) (lf 11677728814)) (node (lf 127005875364007) (lf 7315529805) (lf 3326245) (lf 16241942642))) (node (node (lf 9740205152083657170950) (lf 132504104607919) (lf 133606435250403) (lf 3416479)) (node (lf 100615582834835) (lf 66524816023577) (lf 62129722499121) (lf 1335326)) (node (lf 53328528793617) (lf 139100905906333) (lf 2072701) (lf 12214640694)) (node (lf 12416589993) (lf 50033618214931) (lf 3522871) (lf 827482))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 1612345298024710182) (lf 9664503824)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 133605898215603) (lf 16912449566)) (node (lf 319523) (lf 106115490054304) (lf 3162371) (lf 126456320278586)) (node (lf 129204361715851) (lf 14564368533) (lf 3293509) (lf 15705350250))) (node (node (lf 11879587985) (lf 7852204085) (lf 136905372803273) (lf 13087473688)) (node (lf 1286173) (lf 102816351084699) (lf 139104933028053) (lf 15704342563)) (node (lf 1482925) (lf 1745101) (lf 3178773) (lf 133053792796736)) (node (lf 12685025453) (lf 66526963769369) (lf 3490145) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 139103053717661) (lf 3277173)) (node (lf 954862087519248530) (lf 101167352135846) (lf 132507057873069) (lf 13087506460)) (node (lf 157232310509594) (lf 139101174472891) (lf 136905573990584) (lf 128654538260526)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 3359023) (lf 16913031292))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 1876069) (lf 9663922192)) (node (lf 1253401) (lf 136901614297269) (lf 1657386792527724592) (lf 12885426206)) (node (lf 53328528777233) (lf 9298023808193998979228) (lf 8389500989) (lf 131953610063926)) (node (lf 15637749897) (lf 1744981) (lf 3277117) (lf 16107044954))) (node (node (lf 1187975) (lf 133603213631667) (lf 15571148966) (lf 131951059927056)) (node (lf 17044376608787) (lf 9150418326558640242840) (lf 1099011914909499570) (lf 12215148598)) (node (lf 1368227) (lf 680003) (lf 3285391) (lf 136351925076026)) (node (lf 8633913990596238000266) (lf 1540279456911474710) (lf 3227975) (lf 16643981413))) (node (node (lf 5570224147) (lf 12685058227) (lf 8855486620552901755048) (lf 10201374744)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 9150688575524852891828) (lf 16241680498)) (node (lf 1368103) (lf 56630687899719) (lf 3391773) (lf 1597526)) (node (lf 26941189349415) (lf 6241869907) (lf 3260771) (lf 136355683172466)))) (node (node (node (lf 4764803079) (lf 62126769446929) (lf 138553297895580) (lf 3375481)) (node (lf 30238650343447) (lf 1515577) (lf 139104396091565) (lf 10469810204)) (node (lf 18144022470681) (lf 139100906021037) (lf 1024091) (lf 138550143057966)) (node (lf 3825541159) (lf 53331750395921) (lf 3522863) (lf 1876054))) (node (node (lf 10403029131) (lf 7084346957107568115856) (lf 958565) (lf 100065222246416)) (node (lf 101715631349911) (lf 101717107875993) (lf 132506990739632) (lf 737310)) (node (lf 53330676293657) (lf 1441187618913452064) (lf 14020088509751603462204) (lf 105565599039546)) (node (lf 90068884532266470469812234) (lf 5973385237) (lf 3440961) (lf 1876064))) (node (node (lf 95667176423558) (lf 8929043885775664726162) (lf 62129454243913) (lf 85772107743256)) (node (lf 50029859659795) (lf 4094124075) (lf 112434528969722038816768052) (lf 1597603)) (node (lf 368681) (lf 827465) (lf 3449251) (lf 12885606464)) (node (lf 4094042157) (lf 53332287348821) (lf 3424599) (lf 128658296356966))) (node (node (lf 12013707411) (lf 16443187381) (lf 7181459499) (lf 131951596797976)) (node (lf 103914386186389) (lf 35738222026797) (lf 66528306077753) (lf 16912769148)) (node (lf 56628540203047) (lf 7047028807) (lf 3473695) (lf 1597536)) (node (lf 166029477404710) (lf 1810525) (lf 3424615) (lf 166029477404710))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff632682170e1d 0x1c12248c43d0921 0x190a3ffc217043e 0x1ffe3ff863d042a) (w 0x15e22fec6310bf9 0x200e2de88018c62 0x11743e44805822a 0x18c42de48078f82)) (q (w 0x202e07281149013 0x1712406c04500bd 0x158c2e145c58aca 0xbca407c5810686) (w 0x188c310481181aa 0x141440ac5bf1027 0x10bc22948178686 0x206e31885969033))) (q (q (w 0x188440ec6230bd5 0x141c410c429103f 0x209609884289047 0x17a2413c45d0a05) (w 0x20ae08c88299002 0x17a2416c6310c3d 0x1584300482f8c62 0x20c60d482988c03)) (q (w 0x20242cb4833853a 0x20b641685a69013 0x141a41ac1ad08f5 0x15942c14837903e) (w 0x15b62f8856c9073 0x7f406a81bb05e9 0x159c2bc8597022e 0x20ee12b82988af3)))) (q (q (q (w 0x20f6058818d0535 0xbd241fc81b0c19 0x8541a1484181aa 0x1edc20386a69087) (w 0x166c308857e908b 0x21260578298908f 0x10a2425c35d0905 0x1d1a426c3a5027a)) (q (w 0x45a427c5290a56 0x4b4326485181ca 0x140425c48538262 0x17a430683430852) (w 0x96c00c45018b7a 0x18a42d0485582b6 0x215e15382888b43 0x45a42cc27f09f5))) (q (q (w 0xbec408485b908e 0x16f42bf833f022e 0x165c2cd85670ac2 0x217e13a825c90bb) (w 0x21860f481ed0a91 0x12f2431c57d0231 0x138c26a48658926 0x21a6249848290cf)) (q (w 0xd04401c8030231 0x1dcc18a875890d7 0x21be162817490db 0x21b419583210e7d) (w 0x21c619082f290db 0x21ce3bb86e30031 0x170c43ac5f10bdd 0x21e611c835290ef))))) (q (q (q (q (w 0x109a2afc55f0b51 0x147c3ac487b9052 0x1dea43fc74710fb 0x16d2440c7970a3e) (w 0xc843e545b58c5e 0x1b9c00c48838e92 0x39c07486e78ef6 0x1e5c00c48858e8e)) (q (w 0x1b7400c48878dfe 0x1dfc00c46dd8eba 0x1b6c00c46e98dd2 0x15742e846db8e86) (w 0xd42444c58f06c2 0xca42a6888b83e2 0x21be165886e911b 0x7fc2cdc5610b35))) (q (q (w 0x165c0ff488f8b82 0x1bb400c45978ace 0x169a448c3750ddb 0x205428348938c62) (w 0x225e44985bc912b 0x158c2d64899851a 0x22762c0828d1137 0x227e22284470a8d)) (q (w 0x15f4450c6230bbd 0x1772452c3d91147 0x157c2be48a78c62 0x160444d828e9153) (w 0x22ae04080b49137 0x1b5e39386d70031 0xd422b2c5650b3d 0xa9c3d4459f8442)))) (q (q (q (w 0xa72456c75f0e52 0xf8c39d48af831e 0x18b2458c72d0e52 0x158c2c0462d8c5e) (w 0x16060d681748ac7 0x1cb43b182a70f91 0x16c431585869167 0x1bfc437458782c2)) (q (w 0x16c618983170fba 0x168a45ac22102e9 0x155e2c582470aae 0x168e3cf86e302e9) (w 0xbc2371c5c906c1 0x152245bc15902b6 0x21bc45cc445088e 0x1bfc0ba48b7916e))) (q (q (w 0xb2c45b86ff8fba 0x15742c748bb858a 0x9b42e8855d82c2 0x10c00c458f86c2) (w 0x70417a82f1010e 0x22fe2718516917b 0xbc245ac2271169 0x2306189834d03ce)) (q (w 0x146422384e70b01 0x134a2c0c1570a2e 0x231622088c3888e 0xbc2463c31705e5) (w 0x17a2464c2f3008e 0x21dc1a048cb9036 0x1c3c0e586e8919b 0x23460e6820a919f)))))) (q (q (q (q (q (w 0xd32469c1cd090d 0x138c26948d5845e 0x2366217848491af 0x1fd246dc88f0681) (w 0x144a46ec7e708ca 0x11a422b48df89c6 0x188c43148e1830a 0x56c14b45a98b52)) (q (w 0x9dc14b486382ae 0x2396452811891c7 0x213c3a8852d0f69 0x1ac4472870a91cf) (w 0x63c47188b491d3 0x63c22b486390c6 0x1b2c12b86b4916b 0x238e367851b0a42))) (q (q (w 0x23ae35d805b0031 0x462476c35d08b1 0x161c15848ef901e 0x23c602182f48b0f) (w 0x1c2400c48f38396 0x9e404b48f58da6 0x1a7406e87ac91ef 0x110422384d091f3)) (q (w 0x7fc423811891f7 0x65e0ab819691fb 0xbc247fc1ad0985 0x1452480c3110492) (w 0xa62481c443088e 0x130a482c0af04aa 0x15843074907870a 0x1c2c1f1871c9213)))) (q (q (q (w 0x1f2c20487ac9217 0x7cc24344098d3a 0x6bc1a8490d83d2 0x5a40b782d6921f) (w 0x244e10983429223 0x130a48ac83f0969 0x6bc11f4917836a 0x1cac0bf87b29233)) (q (w 0x247612282f09237 0x1114254491f8376 0x9d413e82f28953 0x248e314854e9243) (w 0x24960b080050b0a 0x141a493c45b0a09 0x20241a0492987de 0x153c002492b83fa))) (q (q (w 0x169c145454f8aa2 0x20b428545518ace 0xbec19f4567851a 0x1a0a496c2f30b7a) (w 0xd32497c2a5054e 0x5a40b58239066a 0x24ce15485069263 0x10ca494c2a91251)) (q (w 0x1222219c15d0882 0xa9c1a14935808a 0x24e62498484926f 0x158630785610b81) (w 0xbec2a5460f8686 0xe9425c493b89b6 0x24fe2498546927b 0x25063ae82a70f25))))) (q (q (q (q (w 0xa2a48ac91503f9 0x152a4a1c33f112e 0xd324a2c3ff09b6 0x122c2a649478572) (w 0x12f24a5c2fb1293 0x20fc0fe494d88ce 0x253e1e8854c907f 0x141a2edc6290bb5)) (q (w 0x116c285495189b6 0x255618b854a92a7 0x255e38c82130cad 0x255a4acc1f5042a) (w 0xaa43b849578ffe 0x17fe31185fe92b7 0x11e24aec3cb06e9 0x257e25e84c10366))) (q (q (w 0xbe24b0c3e90a0d 0x9d41694963848a 0x145c0da847692cb 0x136c28249678a26) (w 0x20fe41f84b692d3 0x65a4b5c59b03f9 0x25be14c896d8352 0x198c00c4971853a)) (q (w 0x157c14546638cde 0xd4c13e835092e7 0x1449185c892eb 0x58c00c45c986c2) (w 0xd3c0d782d682c7 0x10ac269492386a2 0x25e612b829c92ef 0x5824bdc25705f1)))) (q (q (q (w 0xf342a348899112 0x25fe0bf867a92fb 0x1092218c4410861 0xdbc21048cd919a) (w 0xe94214441f883e 0x26062f886128843 0x10924c1c3d109a1 0x6d428b498587ca)) (q (w 0x152c38f49878a26 0x13242ab81609313 0x228c1eb455784d2 0x20a4212498b822a) (w 0x4524c7c115131b 0x95c26c49918142 0x16a62d4828a9327 0x151c13e81f302e9))) (q (q (w 0xcfa4cac517130e 0x225419f4997861a 0x266611c84be912b 0xd3a4cdc4650985) (w 0xea42e4499d828a 0x116c261499f875e 0x9ec14082f09343 0x269641484289347)) (q (w 0x142a4d3c0db0229 0x208622e83ef1042 0x264405083e51149 0x26ae12b87029353) (w 0x134a2f7c9810bdd 0xe84259498184ae 0x125c23d445f88be 0x26b627684e502ea))))))) (q (q (q (q (q (q (w 0x9724d7c42f0911 0x134426c81d109da 0x3c369842f135e 0x21bc486888a9363) (w 0x22a6454828a9117 0x124c38f49b3822a 0x9d424b8174936b 0x26de28b898712ce)) (q (w 0x10924dac9b50e31 0xf5a2efc5df103a 0x160c2ee811507fa 0x17cc2f485c70c62) (w 0x26d240ec0ad0b07 0x20742128421080a 0x199409580550c7a 0x13544db83dd07e2))) (q (q (w 0x1c3438986d309ca 0x26d638586b10e1e 0x26e61eb88a30231 0x10a24cfc39f133e) (w 0x15431e899f103a 0x1c1c474837706f2 0x1c5401c87110da2 0x1ac4056870f0e1a)) (q (w 0x15431e43798e16 0x26d44858379025e 0x26c4380870f0d62 0x1b464d2811486f3) (w 0x229605688a50229 0x25ea474c51f0e3d 0x11a422a499f83a2 0x26c6296870c934b)))) (q (q (q (w 0x26ee4cf89b58e06 0xde24dec1250d19 0xbe21bcc0431376 0x26d442a84d90902) (w 0x147c38649b58e12 0x13a44dfc71f1377 0x26d404384d51383 0x1b4c38483790032)) (q (w 0x26d6296870286f3 0x101c38f83210d19 0x10144c489c3880a 0x1c0440e84251313) (w 0x1ac409589b504ae 0xf2c38786650e1a 0x1c2c4db83dd07e2 0x1c4c36984e509aa))) (q (q (w 0x271614f8894936f 0x61c38282970262 0x24340758175062a 0xbe426d84ed05f6) (w 0x95c24084d505e2 0x1c38986d31326 0xa6a4e3c6b10012 0x26d24e4c187057e)) (q (w 0x23a24e3c70d138e 0xffc4c449cb89d2 0x207640e84249313 0x222c4e6c3151339) (w 0x49433287050d1a 0x207408e812b0262 0x26c438189cb1312 0x1c3c48589c70e02))))) (q (q (q (q (w 0x1b4c385870d0d62 0xd82445c71d0e26 0x26f421245d18ba2 0x26f6195899c9363) (w 0x222e1bc89b71115 0x5d4255818b1349 0x5a44d68452934b 0x134427684e9134a)) (q (w 0xde4445836f085e 0x145a1bcc7130da6 0x20bc2d3488b90be 0xa2c417c4250b4f) (w 0x17862f885e0934b 0x452437c86f06a5 0x17144cb49ad9052 0x171c2d749b78be6))) (q (q (w 0x12cc2f784228b5f 0x272e2d7828e938f 0x74a4e7c829022d 0x126447449d1808a) (w 0x1c4c384837906ea 0xa64015819686f3 0x95c38049d3852e 0xde61bc870c93ab)) (q (w 0x4524ebc46d08a5 0x12644df49d9815a 0x4c41a8870493b7 0x179c30c49dd823a) (w 0x277e1b084e10b9e 0x140c285839d04de 0x183430f845f0966 0x20c40ba445f88ba)))) (q (q (q (w 0x1c0c18d897904ae 0x26405687010a5a 0x117c31885dd07ae 0x147c38f849b0a96) (w 0x259c38e890b0d62 0xf141e483c70e1a 0x1c2c4ed8375076e 0x1c4c38886d30e0e)) (q (w 0xe9c24584c50e12 0x1c3c38c871506f2 0x199411e886e88bf 0x4bc09587050c7a) (w 0x1c4c369811d0262 0x17ac45083d68967 0x18c624989be8bbb 0x21414c445f88be))) (q (q (w 0x11540d485188e0f 0x934269471188da 0x26542a5483189ce 0x138c1ba83c5078e) (w 0x17341b0486f8932 0xde443788e88b9b 0x1c3436987130e12 0x62e0c5845886f3)) (q (w 0x20d6229883508b1 0x117c217871306f2 0x117e232851286f3 0x151a1bcc63106f1) (w 0x6b423b463189c6 0x139c12684d490df 0x121c17489d091d3 0x138c2a484d5121a)))))) (q (q (q (q (q (w 0xde436989bb0e3e 0x173e2e78360932b 0x134426c827b09f5 0x135417485489377) (w 0xffc20c89b093a3 0xc844e189b093b7 0x188c2f589db0a9a 0x274426d85030c42)) (q (w 0x11743588487136a 0x1c54485851f0e3e 0x2654387871d0e32 0xde4389870906ea) (w 0x11c40ba46218e1a 0x152413b890d097a 0x222a384c4e309aa 0x944129881d07ba))) (q (q (w 0x139c47484d50e02 0x11c40f381750966 0x1ac424384bd0982 0x1c2438f84050e16) (w 0x1b4c38983790c42 0x1c26161883a8967 0xde44af84b30e1d 0x12ce38686210e26)) (q (w 0x9dc4c3890d02e9 0x1c7c31885490796 0xde438986d30a3e 0x188625984e509aa) (w 0x1c32369c0ad0515 0x26dc21246218c42 0x1c0429689aa8e2b 0x105c3468125103a)))) (q (q (q (w 0x147c38f854707fe 0x1c34358870f1216 0xde4259862109aa 0x12ce25989c10e16) (w 0x188617481e903a5 0x120a38cc4650979 0xde4259888b885e 0x12ce157889486f3)) (q (w 0x265614c802b052d 0x10ca4d5c2bd0a2d 0x1fc47b443386ba 0x10c60ae843091ef) (w 0x652130c15b04c1 0xd6c1da419582ae 0x13de22384f6876b 0x10d227cc44709f1))) (q (q (w 0x56c12f443582ba 0x74e0ac81d284bf 0x7520ebc15903ad 0x55c0cc41d582b2) (w 0x13d622384f48333 0x216212ec15b04b9 0x111c27d4859888e 0x129e22284a689f7)) (q (w 0x11ea23bc44308ed 0x1114255447b8886 0x129622284a48957 0x217a23cc44308f1) (w 0xce44ab485f82b6 0x18860ad862092af 0x6fa270c43f09c1 0x10ec23141bf82a2))))) (q (q (q (q (w 0x118e21f84de8877 0x123a123c153048d 0xd5c1d8443d887a 0x6060a781808763) (w 0x10b21bdc35506f5 0x2c44e4415582aa 0x123e2d888ba885b 0x155a26fc34510c5)) (q (w 0x1abc475443f887e 0x5960b288bc8aaf 0x122acc5590009 0x154c002455b8ab6) (w 0x162aa80048aa7 0x5822aac58502c1 0x162c0b045858b12 0x5862c681608b13))) (q (q (w 0x15da1b0c5cb06c1 0x188c2b845778c5e 0x15ae308856a8ae3 0x15d22b9c5f10ae5) (w 0x18a42fa45758b8e 0x163631485d28b17 0xd822a9c62b0aa5 0x18742eb43618c56)) (q (w 0x1630e80048b63 0x17322c2c61d0b09 0x182c2fb45c78c3a 0x162630585888b97) (w 0x15622e6c5e70bb1 0x179c2e745598bce 0x16962dd85a48b9f 0x622adc5bb0ab5)))) (q (q (q (w 0x59c00c415782ae 0x5760ae801882cf 0x620acc1590031 0x1bac00c415b82b6) (w 0x174e35780188b77 0x622ebc6f70031 0x1a2c00c45d98de6 0x17c637d80188bcf)) (q (w 0x622fac6f10031 0x2c0ba40198c76 0x4600881748017 0x5d200ac01502e9) (w 0xd640aa41758dbe 0x1e1437641558872 0x10c61ae843086b3 0x57221ac4410869))) (q (q (w 0x1e0c2dd415d86ba 0x5d63c281748873 0x175a2ddc6bb0ba5 0x1e2c2ec45d38f1e) (w 0x176634b85e68baf 0x17d22f3c7930be1 0x191c00c45f18f12 0x17d618b88b68033)) (q (w 0x26a221fc153087d 0x2c0ad45f78256 0x11c0ea460b8022 0x2404289708c23) (w 0xbcc0f481d48c3b 0x158425b462385f2 0x18ae06e89d88c53 0x1362317c3c71305)))))))) (q (q (q (q (q (q (q (w 0x12a21e4c4d30792 0x12a625e84c303e2 0x46405580a70ab5 0x156e1938350814f) (w 0x246231dc0850769 0x22c1da464783e2 0x1a5e02281d48d17 0x142a314c6290681)) (q (w 0x1b7e1a186af902a 0x130425e820d08b6 0x5400588f48dd7 0x3744c846ed8022) (w 0x1bce12289768de3 0x23ba37bc3170a99 0x2844c546fb815a 0x1e2e190854a8f0b))) (q (q (w 0x205624481ed0955 0x55a431c0a307ad 0x49c4dc48b78052 0x141a45dc3e90142) (w 0x22f630f833f1276 0x23ae2f188a70b8a 0x10f621e85cf0c11 0x13fc1a9820d0971)) (q (w 0x7bc12044ff853e 0x142a48cc353069e 0x140c306861f09fe 0xc4c1a844ff8c3e) (w 0x191c25e460d8466 0x25de06a81148c8f 0xd0c4c1c5610971 0x260e4c183409353)))) (q (q (q (w 0x153230ec08b0c39 0x1c4c37649b18502 0x1c4e09c88cc8ddb 0x26d622d817708a9) (w 0x105e20b841906e9 0xf2c4be49b78a9a 0x2706195870492fb 0x5824e1c2c50dd9)) (q (w 0x8f426149c98616 0x276e21789ba93a3 0x140c285826f09c1 0x278627584d284df) (w 0xf541ec80770761 0x171c2f2841480ef 0xcfc43b842487ab 0x171e15f8298882b))) (q (q (w 0x7522f2c8a707ad 0xbd243bc2f9063e 0x177421249e3862e 0x1c4e18087128bbb) (w 0x4524f2c27704bd 0xe1443249e790f6 0x27ae122828a93d3 0x25e414c81a90dd9)) (q (w 0x27be07482f493db 0x71c25549f183a2 0xbd2255c4890906 0x27d618989f3838e) (w 0x20ea4fbc257052d 0xc7c376483b853e 0x24ee49d833e93f3 0x151a4fdc2bd0699))))) (q (q (q (q (w 0x125424149fd893a 0x2806237837493ff 0xdd2501c46b08a5 0xd4a502c3f307e2) (w 0x12641ba4a07859e 0x282e16785189413 0x1452506c303067d 0x1532507c4f1056e)) (q (w 0x152a508c49b063e 0x97a509c4f10636 0xbc450ac2f5010e 0x286612a829c942f) (w 0xbca50dc2b70a2d 0x153250ec3190492 0x146250fc49b065e 0x288e2368a218582))) (q (q (w 0x11c425f81af0a31 0xcbc3764a258926 0x114414d4a27865a 0x101c50f868c9453) (w 0x14445144a2b87fe 0x286e2738a1a9453 0x95c516c1c705e1 0x152c513868c945f)) (q (w 0x152a513c3ff080e 0x27c08a4a3183e6 0x28d643a84289467 0x135251bc25705e5) (w 0x152251cc4e704a2 0x9f44fc4a3b893e 0x134434584d293f3 0x28f6189834c8d17)))) (q (q (q (w 0x11da51fc25713a5 0x7b40e94a418366 0x15c02a88f49487 0x291e2778374948b) (w 0x1302524c49b0a91 0x218a525c497046a 0x364053486387ca 0xa041794a4d822e)) (q (w 0x12da528c27b149f 0x29562138a538bde 0x175240fc81f0849 0xdac20e436186c2) (w 0x295e06a81168bab 0x1a3252cc0ad0231 0xaf41a74a5b9382 0x297e22d845694bb))) (q (q (w 0x124c4f4897d06e9 0x29860d784c293d3 0x114a531c4db09a9 0x96c17c4a6588ce) (w 0x29a6232845294cf 0x1992535c8390231 0x29a2384c7010e12 0x8c44e14a6d885e)) (q (w 0x4744ee834f046e 0x4bc31e812b0cca 0x186231ec1310e0a 0x149438d46198b9e) (w 0x27644ea49c38e1a 0x1c0c1d383fd09aa 0x28438449d58a5a 0x27541eb8099015a)))))) (q (q (q (q (q (w 0x20e4271852d0e06 0x10942f488a70be6 0x26441d85068e13 0x276408a84db0e02) (w 0x1ac438583fd13aa 0x20ee386852d0e06 0x27e415a8a2d0dd9 0x95c4bc82990352)) (q (w 0x2b405087010cca 0x1c0c41d83d70132 0x204c384871d0a5a 0x17a42f58839114e) (w 0x1ac438584250be6 0x121a384c9c30e1a 0xb24376849b10c2 0x138c3328517130e))) (q (q (w 0x1c241ee890b07ca 0x1c3c4df89c30e16 0x1c2629487168ccb 0x18f2332c70d0cca) (w 0x1994098812514b6 0x199638786b1137e 0x20d238bc19308ad 0x146238ec453070a)) (q (w 0x27b241ac46d05a2 0x262438084eb04ae 0x262c3818099015a 0x1ac41fb83fb0a5a) (w 0x270c3868a2b0e16 0x1c063878665137e 0x1c22381c1db0ab9 0x289a380c70d0e02)))) (q (q (q (w 0x26fc48584e3130e 0x1c3c332870d1386 0x129a380c70107ba 0x12c41a1470986de) (w 0x141241dc4290a16 0x17bc25c427184e2 0xf5a2f7c3a50842 0x270431e490b875a)) (q (w 0x101c34686b10262 0x1c3c33287010e1a 0x137444a463d937e 0x1a3642a82f28ccb) (w 0x145a380c0a10231 0x27c2d4498989e2 0x2706275854a937f 0x12f24e1c5af0519))) (q (q (w 0x15224eac375072e 0xf3427c49dd83e2 0x10824fcc51513db 0x1452513c3a514a6) (w 0x10bc2694a2b8502 0xac0428156945b 0x296e0e882f494a7 0x101c39e83210d1d)) (q (w 0x14a439a4a6f880a 0x29ce0e7848694e3 0x1c521dfc3bf0b1d 0x104c466458f8826) (w 0xabc39d4715861a 0x29de0e682f894eb 0x56253cc21f0e6d 0x21d42104a7b808e))))) (q (q (q (q (w 0xfbc157841494fb 0xaac183833e94ff 0x83c10885549503 0x37c07185589507) (w 0x83c1088160950b 0x5400886d6950f 0x1342544c00b0e62 0xbd2545c3cd078a)) (q (w 0x73417a4a8d8642 0x2a462198488951f 0xed2549c42f1515 0x9dc2a54a95878a) (w 0x239605088e4952f 0x9ba54cc25105e1 0x1cc4544426f8c32 0x8dc16583528c33))) (q (q (w 0x2a26162834e8e63 0xbca2adc2310ab5 0x117436f4a9b84b6 0x1f408846df842a) (w 0x6b40cc4a9d821a 0x2a8602a86d6953f 0x2a82551c51f0e55 0x10bc40a4aa180ae)) (q (w 0x139c26948159116 0x6141054aa584a2 0xbd404382f0954f 0x2aae0f784c09553) (w 0x1f1a556c0dd022d 0x148428d874904ae 0x4de09b8686955f 0x1594558c17703fd)))) (q (q (q (w 0x2ad613d825e9567 0x116422d81770acd 0x9c0ad4ab788a6 0x130255dc0831573) (w 0x15940fe4abd844a 0x226644c8342957f 0x972560c08302b5 0x2b0e26c84d104f6)) (q (w 0xa6a562c1db1249 0xa9444c4ac7831e 0x11640d681949133 0x4fc339419588a6) (w 0x122452184829593 0x2b2e1c284569487 0x1524566c3970839 0x240c3ec4acf8a96))) (q (q (w 0x2b4e10a889895a3 0xa22404c80903f5 0xbca56ac5bd1126 0x5fc3e0487790ee) (w 0x2b66185888895af 0x1a2a323c6470985 0x2b765458adb89c6 0x182c24d831f0a91)) (q (w 0x144c42f82750886 0x22c56e8517130e 0x138c26984d106b6 0x245610a891495bb) (w 0x1cb256fca8b0d15 0x2b41eb4ad795ae 0x1adc097864295c3 0x104c2124ae38ec6))))))) (q (q (q (q (q (q (w 0x2b9e24b848495cb 0x1222574c0ad0b51 0x9d4305885f038e 0x144c22189870a2e) (w 0x13441ad808b15be 0x8b43b74adf89a6 0x2c2e94aeb8cb2 0x884576c7d50022)) (q (w 0x8843054aef844e 0x2c36d4af1844e 0x82a579c74d0022 0x44005815902ae) (w 0x1b0c0084af582ea 0x2be6361800a95ef 0x2bde57c8af70b75 0xa40218aa90b75))) (q (q (w 0x22da57cc2f50416 0x2bca45bc20b0086 0x5d40ac4af3802a 0x2bf655488b695f7) (w 0xbd257ac01515e9 0x2bfe0e08afd95fa 0x2c0635d86c315ea 0x2bde361801515ed)) (q (w 0x2c0e2a483d109ed 0x1740b24b058a9a 0x4400a86dc960f 0xa72584c7670016) (w 0x2162585c18d0162 0x141a586c4d30792 0x7a4179481f903e 0xa4416a4b0f85f2)))) (q (q (q (w 0x1162588c1a904ea 0x10bc22a4b13885e 0x2c5e13e82f0962b 0x2c660d781a90415) (w 0xc7c24d8b031421 0x17f62fe844c9607 0xed258dc31f142d 0x253c27b4b1d878e)) (q (w 0x2c7e24f8abc929f 0x2c5a590c49b0909 0x253c27a4b1784ea 0x101420386ac89eb) (w 0x4f41d28820929f 0x1d2420386909043 0x2c9624984be9647 0x2c9e16382cd0015))) (q (q (w 0x253c34d84130f79 0x197426e86589653 0x2cb627185489657 0x129a597c5df1215) (w 0x15240e68b31872e 0x9fc58b8b338a96 0x2cde18d82f0966b 0x1dba59cc1cd0911)) (q (w 0x2ca42044b3b89aa 0x2cf60e68b188813 0x135259fc2cd06a5 0x152a5a0ca9b0112) (w 0xd3a598c5491662 0x289a59ac311166a 0xcf25a1c3ef027a 0x2aec14b4b4595aa))))) (q (q (q (q (w 0x71c35a4abb8536 0x2d1e28e85210d8e 0x21ba573c1c315cd 0x21be28a8517070a) (w 0xa044d1804705e5 0x1140eb4b4984f6 0x2d3622e84b49697 0x8ec57b4b4f842a)) (q (w 0x13342194b51846a 0x2d5601b80ca96a7 0x12da5abc3170699 0x171448483411296) (w 0x252e21485f30bda 0x1b2c5acc5250d7d 0x124c4d8893e96b7 0x2d7623284be9363))) (q (q (w 0x2d7e278831b0a91 0x1afc5b0c5290d8d 0x2d965af849316c7 0x2d5a5b3c47114c1) (w 0x298428a4b69859a 0x148c3634b6b88e2 0x138c25e86cb0926 0x14625b6c47116d6)) (q (w 0x2db457b4a6194c2 0x14b435f4b6596ca 0x2dbe249854896db 0x2d945b8cb6d0d69) (w 0x2dce10684c096cb 0x2dd621284050d7d 0x11525bbc3851031 0x119c1ba4b7988da)))) (q (q (q (w 0xda440a4467892a 0x119e275846708f6 0x93426983c909ce 0x724445819515ee) (w 0x1b0c35d8007039e 0x20642178459035a 0x22c0c885ba8393 0x2a9426884d303a6)) (q (w 0x6440e9481589ce 0x134c04582510b76 0x13b42334b7b89a2 0x7b457b881516f6) (w 0x11640d686c30d76 0x222c0e48819085e 0x119e1ff854c8393 0x72621781c90911))) (q (q (w 0xf741f185190d99 0x2dee15e8a3c902b 0x179a5bec31305e9 0x14625bfc66307d2) (w 0xf8c5684b81857a 0xfa433a4b838f7e 0xf943e44b8587c6 0x19c25c3cb850d06)) (q (w 0xd4a5c4c79b07de 0x1ea25c5c2270572 0xd325c3cb871712 0x82a5c6c2210652) (w 0x20c1304b8f808a 0x2bda5c8c29b052e 0x1425c9c3270646 0x4442a6803f0732)))))) (q (q (q (q (q (w 0x8cc57b403f8216 0xb1c57b4b958472 0x11c42614b97859a 0x28ce08f8a329733) (w 0x2c9c00880150be1 0x2c9e16682c70f9e 0xdcc22183f50a25 0x2e761b684471737)) (q (w 0x2e7e1678315069d 0x214c31b81410d81 0x23dc18a825c90a7 0x252425b4ba180fe) (w 0x13ce27983749293 0x2814164809101a5 0xe141c480d29747 0xdbc1fa447988f2))) (q (q (w 0xd7421a4ba586d2 0x294e1ad8a52886b 0x2b8a522c0591489 0x2e145c44ae390a6) (w 0x2e260a28b9e970b 0x2e82305c0150c15 0x47c3784b9f84f2 0x2c0e0b78b028de3)) (q (w 0x2cd247dc8fb1375 0x240c43749bb82de 0x1c5609c871490df 0x182a59ac1731745) (w 0x96c5a0460b82ea 0x29fe09f8a7e9683 0x2bca253c1ed094d 0x13ec2694af38e9a)))) (q (q (q (w 0x24441a64ba18792 0x2e9e159834c9747 0x9dc14c4ba995ea 0xae415986ec9757) (w 0x254e4098952975b 0x2ebe2218445097d 0xa6a55ec1f31579 0x63c4374bb1804e)) (q (w 0x18bc3454bb38536 0x2ed61a285488c5f 0xa5a2abc05d0aad 0x11743fb424b8496) (w 0x542f34bb78fc6 0x1f645dcc00b0022 0x1eb4485879a9777 0xe642544bbd8f8e))) (q (q (w 0x73457c4399897a 0x2efe24f84c095f3 0x52a5e0c08101d5 0x1640a54bc381fa) (w 0x2f1e07382f2978b 0x2f26189831115e9 0xbca5bdc23316f5 0x18441794bcb8102)) (q (w 0xc440b78901179b 0xa5c01580b2979f 0x2f4e24986f697a3 0x13024a3c239128d) (w 0x95c5864bd58926 0x2f5e24f854c961b 0x27dc5d081890861 0x7b41784bd984ae))))) (q (q (q (q (w 0x28fc0d389f697b7 0x1f5426e87dc97bb 0x13745764bdf8fb2 0x4400a85e7110e) (w 0x5725efcbdf0016 0x11040058011002a 0x2f8e124860a97c3 0x16da5f2c2211479)) (q (w 0x89c1a645898b12 0x2f9e0e68afc8b6f 0x12aa52ac3a514a9 0x13621b2c35d06ca) (w 0xe9421344ab8112 0x2fae02182f897d3 0x2fb6482883d0b75 0xbe45f1831d05e9))) (q (q (w 0x2f8a5f8c18317df 0xbc25f9c231046e 0x20417c4bf584ae 0xa625fcc29917ef) (w 0x2fee12b89f70056 0xac0c38be30531 0x22d60da88b4830f 0xc4c0e38bf51605)) (q (w 0x17961d385e497fb 0x2cc4582870909ed 0x10c07544f784fe 0x2ffe0148bb08e13) (w 0x300612b824909f1 0xa625fcc25517f1 0x85c31b4c038102 0x301e0c78296980b)))) (q (q (q (w 0xa6414d818917c5 0x302e28f86be9813 0x130a4fcc9f91701 0x303611c846988d2) (w 0x1b3a607c227154d 0x304e18b8c119816 0x159a607c1cd181d 0x159e15483e90146)) (q (w 0x305658b8b1917c1 0x305e15b82c117c1 0x260260cc31b05e5 0x543314a4f949e) (w 0x19e400586790022 0xe0c1ef88888cc7 0x109c1ca81e30346 0x1a41a08343104a))) (q (q (w 0x15ac2de85e900ce 0x17c21c1c57f1002 0x1f3c00a80110016 0xafc0c1829a872b) (w 0x1f3e0e08aa88ad7 0x306e00a800b02b1 0xae460ecbe11741 0x8e41a64c1f857a)) (q (w 0x152425d85149843 0x308e06d869a8977 0xd32612c11710a2 0x148c1ca44bb8976) (w 0x2c57681591272 0x2f840ba80150022 0x12ec22384e309e2 0x12ee1a682331842))))))))) (q (q (q (q (q (q (q (q (w 0xc5c610c52715e5 0x2f8430588d715da 0xca427e8ad1002a 0x2662613c4bb064a) (w 0x12ec23885150a86 0x138c28a44bb984e 0x11c411c84c29333 0x3960728c22984f)) (q (w 0x2bcc611c31705e1 0x2c1ca81590a56 0x5d4008860b002a 0xb1c2228493093e) (w 0x2c9a614c4bb059a 0x235c57685231272 0x2f840ad81591857 0x12ec16382cd02ea))) (q (q (w 0x217c0e98c2a985b 0xb345f082bd05b6 0x30ae0fa84bb058e 0x1d34617c3170a91) (w 0x30b400584471856 0x30a425d82cd058e 0x2c9c5da8b249857 0x217c46b8aed0a46)) (q (w 0x442238443185e 0x2f8415e8c291856 0x217e25d82c7059a 0x111c167836d1735) (w 0xb1c166885f002a 0x2ebc57a485f8976 0x217c376822f164f 0x1bb625d82cd058e)))) (q (q (q (w 0x30a437682330981 0x149c29187508ddb 0x2b404f867090bf 0x1ba420386e69737) (w 0x2c3744bb58bb2 0x662614c011002a 0x28439441998052 0x19325cdcb9b0cce)) (q (w 0x2142615c1270256 0x62616c1fd108e 0x1efc6144c318022 0x232e46581fc9853) (w 0x23f2619c01515d9 0x5fc3f24c3582fe 0x5c0764c378e76 0x2b41464c398026))) (q (q (w 0x8543078b4e9877 0x113426d86f28c1f 0x157c2ff850510ae 0x9444f046f39026) (w 0x2c860e38b20987b 0x16f461fc2150681 0x310e40087c51883 0x31161528129067d)) (q (w 0xa5a623c1870535 0x13ac3e34c49857a 0x2f2c0ab4c4b8f96 0xa6401582811692) (w 0x313613d827f052e 0x312e292851f1895 0x42c083804f0835 0x312e62587ac8837))))) (q (q (q (q (w 0x186a627c21311dd 0x110c28945a58b4a 0x1ffc3b64c51888e 0x8b41a847ff92b2) (w 0xbc4148820a92b3 0xd6c1b388fa98a7 0x165c27f48fb86ba 0x135227fc45d02fe)) (q (w 0x8c41a8459784ae 0x315e296879898ab 0x16f462cc801022d 0x31760d4845698b7) (w 0x30b24e7c9cf0849 0x102c2e741bd837a 0x88c11485a2985b 0x103c20585d098bf))) (q (q (w 0x30b62078c2c98c3 0x12420c8c19108b1 0x72c5f5449183ba 0x318e073887297d7) (w 0x14ee282853b0969 0x452632c17f0899 0x12440fe4c678132 0xfac1c985cf0c12)) (q (w 0x12dc214842708c2 0x170c48488750972 0x147c3cc43938b82 0x182623285148923) (w 0x2de6217818516f1 0x31a611582250b45 0xed2635c495090d 0x2672636c4d90792)))) (q (q (q (w 0x82a637c323058a 0xb1c28b4c7182ee 0x9d446a4c7389ce 0x122c2334c7584ee) (w 0x242443a84b7084e 0x130a63bc5c10b86 0xe943cd4c7988e6 0x31f62a284c098f7)) (q (w 0x316a516ca2d0f41 0x130262dc34101b6 0xa454f4c7f8a86 0x20041718114953f) (w 0x15f416e89729903 0x16f24b9c2e1022a 0x36c08b4c839902 0x321e271854a990b))) (q (q (w 0x10ea644c2d10b45 0xdfe226844f06fe 0x1304483839706e9 0x113e40989268877) (w 0xdfa483c2870231 0x15742fd860702aa 0x17ee163834e86ff 0x1c62303c4931115)) (q (w 0x10bc56e49278926 0x172c30b84e09917 0x1414285815507d6 0x22c12e45cb889a) (w 0x31ac02281d28c2f 0x9c42e54c8d883a 0x16ac44986010c3e 0x315c3a242718512)))))) (q (q (q (q (q (w 0x18065cd86bc8b97 0x7f221dc3cb0875 0x146c3d34c57908e 0xadc16085a2991f) (w 0x79c0f884869923 0x130c2508a009927 0x2ac414d44a18982 0x21ac2de80991036)) (q (w 0x8d42d14a018682 0x2644354ab18476 0x325e28e87a2992b 0x152264cc1310d79) (w 0x18ea64dc27f04fa 0x13ac26a8299078e 0x2e3c55d463b849a 0x290264ec1831577))) (q (q (w 0x290645f8999070a 0x26646438385082d 0x6cc4324c9f917e 0x328e12689e09943) (w 0xef42704ca5885e 0x24aa1dec5050a16 0x8345ea4ca785f6 0x32ae0f488d89953)) (q (w 0x26da656c4eb0b45 0xfcc28c494d929a 0xa5a4dbc2c308d6 0x12fa657c27704fa) (w 0x60c5c84cb1836a 0x119411789d29967 0x147c3da4cb5857a 0x84c4664cb78a3a)))) (q (q (q (w 0x32ee28f87609973 0x146c3dc4cbd8ee6 0x1adc52c8722997f 0x330e2f988391983) (w 0x141a662c4050f75 0x331e30f833f0a7a 0x1b2457c8399021d 0x87c17d845b011e)) (q (w 0xd0c19f850b0aae 0x171455182a714b2 0x17ac40985f31072 0x17cc41c8cc1084a) (w 0x9144964399884a 0xa9c52c8ae91002 0x1d8439586bf125b 0x1b221ccc399080a))) (q (q (w 0x87c57cc45b0986 0x330615383430a16 0x1dcc39e892d0d9d 0x331421243998732) (w 0x1b3452c88010bd2 0x2632496c7fb0e76 0x332652c8cc5880a 0x155c44388850dae)) (q (w 0xe6407480e700ba 0x1eea1ccc2db125a 0x8640b045578a3e 0xcfc1a082a10546) (w 0x157410e83829997 0x30b4665830b060e 0x17a42de842718c2 0x1fea666ca591002))))) (q (q (q (q (w 0x33461f18ccf8aae 0xe660a6811d0732 0x200443a8a5916e9 0x24da5bac5bd0b86) (w 0x33243b049378426 0x33265ba89370d6e 0xa9c37d4cd39546 0x1b3c66ac2130df7)) (q (w 0x24b466987730e7a 0xa841518ad899a7 0x3334477886b073e 0x1b341098ad9815a) (w 0x1f5c37c87710ff6 0xf841ef88b10f22 0xe6431e8cd307c6 0x2dd41a14399823a))) (q (q (w 0x20e452c4b75854e 0x1014661842499af 0x8345518b750ec2 0x1cf437d86ce96eb) (w 0x2ac49246fb8ee6 0x46415680e301be 0x171441c8343022e 0x32e42f9830b060e)) (q (w 0x1bea183c405084a 0xc2e496820d16ea 0x1dc43fd8ad90d99 0x22c43c887d70df2) (w 0xc2c1f183e107be 0xc2e08e8399041a 0xd645f781c117c5 0xa6414d856b031a)))) (q (q (q (w 0x45c08c80d50132 0x2ffc3734359920a 0x17a421284050733 0x241402d83591002) (w 0x6ec0bb81f8924b 0x35404c82f50536 0xd0408b811905f6 0x7e62e285651072)) (q (w 0x130c22d85310a05 0x109421084050f6e 0x84c0fc85f30c4e 0x2fb2496c9250c7a) (w 0x24b46054ad980b6 0x84c0fc492d9976 0x17cc492863d16eb 0x1b343dd8405084a))) (q (q (w 0x2aea492c92d0ee2 0x2e3a496c00d031a 0x221c0e580e917e2 0x9ba5f8c7dd125a) (w 0x116c3de84010a4a 0x1fd41d1838d0986 0x189c21284210852 0x18f410981f90be6)) (q (w 0x1dcc3fd86cf17e2 0x241449287950fb6 0x22141018bee924b 0x8ac5f18b0b052e) (w 0x10143db87b1044a 0x2c2e16d84250842 0x2fb24f7c1cb13dd 0x4621acc9ef06b2))))))) (q (q (q (q (q (q (w 0x1adc2b58bed8132 0xc640f783411612 0x171441c835905f6 0xd661068b0b0be6) (w 0x2fbc17d8c950ad5 0x1b3c0e580e913de 0xd6444387730fba 0xd661068905107a)) (q (w 0x27222b5cbfb197d 0xd0454089c9855a 0x29c40085bd0686 0x30b42b586e70072) (w 0x1de437287bb18c2 0x101410689050f5e 0x8fc0f38bee814f 0x10a41d180a68ad7))) (q (q (w 0x8340fc85f3084a 0x24941ac8c0b0c7a 0x2c2e29287f8814f 0x2644854bf197f6) (w 0x69c4fb829b0ff2 0x2fc444380e90ad6 0x1b3c0fc85e30f7a 0x83448280a70fba)) (q (w 0x32f449283590c7a 0xd661f18556814f 0xc2c2abccd1014d 0x1092492c11d029a) (w 0x17a4283833f0a7a 0x15f440088130b7a 0x14f452c86368a7b 0x197408e863f054e)))) (q (q (q (w 0x192a64ac3e30c86 0x330e32e8cb98a3e 0x325432d4925924a 0x2bea185c30b192b) (w 0x286410581c100ba 0x82417c4cd180b6 0x295c104ccd10522 0x1fc2668c29f0a7a)) (q (w 0x28644bc8aed044a 0x80c44282f899b3 0x101466c8291031a 0x141c212842109ba) (w 0x16fc2e1881310ea 0xa7c16d820d0686 0x334407d8b00831b 0x63608e818d0412))) (q (q (w 0x116c20286470f6d 0x21d428584250842 0xd0c2df85c31026 0x4740c6863d0426) (w 0x314a0c6c14d053e 0x82657a81c1063a 0x2c00881570539 0xa465f18175002a)) (q (w 0xd0c3fa8a7d0b85 0xa7c104820d044a 0x15ac26142098fba 0x108406a845b0fea) (w 0x204c43a81170a16 0x16f42df85c31002 0x82431e82130686 0x6343ee86cf0522))))) (q (q (q (q (w 0x53414f811d07c6 0x82618e8b06831b 0x13765f781eb021d 0x16f4400811701aa) (w 0x82431e82130686 0x1e4c3668bbb063a 0xa7c08e818d0fb2 0xc7426e4647829a)) (q (w 0x45c662876089bb 0x2c241f184dd01aa 0x1d9c35b87730ee2 0x2fc08e814d0c8e) (w 0xc2c15a82bf0186 0xcfa185ccc3124a 0x16f44ec842501e6 0x16b4449856310ea))) (q (q (w 0xbe40f483368c8f 0x130c3fa492585e6 0xd0c22d84b1041a 0x200440985bd0a16) (w 0x29f608a86d10afa 0x2b453e80dd0f79 0x1cf435686cf054e 0x2fbe66b85f2960f)) (q (w 0x1641854cc5884a 0xe461c8888899a3 0x33662de880114b1 0xf8c66dc4131989) (w 0x1dcc3b886930e46 0x14f408c4cdd8d6e 0xf8c55182a7015a 0x1a1c153858e99bf)))) (q (q (q (w 0x2c1c1f18cdf0d66 0x146c2314b0787c6 0x173c30d838f0a7e 0xa8c1508a870aba) (w 0x109c4cb8463841e 0x18b42de85e90682 0xf7c52c857b1002 0x104c1868cdb07c2)) (q (w 0x1fec355873b0d9a 0x2c1c3c887d70df2 0x47466e8cd10c7a 0x1762668c30b0286) (w 0x2e3c2e94cdd80a6 0x14c2e94cdf93ee 0x174a670c92504ae 0x72c14084311302))) (q (q (w 0x92417c82f3039a 0x295c56c4ce199c2 0x146c66f818f19c2 0x109410685f31072) (w 0x241466e84130e2a 0x14c4434ad9907a 0x20f448283e315b2 0x25de04c897695b3)) (q (w 0x20f456c80530bcd 0x11417a4053920a 0x5a421683370bb2 0x11442614ad982d6) (w 0x28fc4928a4f19bb 0x1aa4353825713ee 0x18f4466851b042a 0x95c28d86a8947f)))))) (q (q (q (q (q (w 0x28fc17d82f3149f 0x4644238200947f 0x26466fc1bb108f 0xa5c14c82f902ee) (w 0x2b642048a3e99c3 0x10244e74a3f920a 0x2b661f189cf81aa 0xf8c21281f90be5)) (q (w 0x2b6451f820d0812 0xf8c029863d0d0e 0x2b665f68298947f 0x10b419b8a5b0ba5) (w 0x71c2434a5b82d2 0x1fac52d8be3092e 0x95c12487d50fe2 0x7443634a5b920a))) (q (q (w 0xbe456c80b10b76 0x296e4828a5b0532 0x296c06a81171815 0x17cc41c851b0a3a) (w 0x104c38a8425042a 0xf8c029863d147e 0x1c561d3859680a7 0x249404c8c4d07ae)) (q (w 0x28fe12b88fb0532 0xcda52dc1ed05e9 0x2fb60e882f5121a 0x2f8c0c981c71521) (w 0x221c058842d0536 0x92429187ef17da 0x229c51f87f915b2 0x10942f985e91072)))) (q (q (q (w 0x102436787dd120a 0x1b3c4e7805307c6 0x1fda029c3e300a6 0x10c2f341938a36) (w 0x14c6674a3f8162 0x2cea56cc143023a 0xa041eb851b074e 0xa6449282f30132)) (q (w 0x146c3b74b3b8ee6 0x25dc59d4ccf84ae 0x17cc41c8ccf0532 0xf8c21285e9114e) (w 0x1dc43b986930826 0x4746688ad90d6e 0x1a3a209c30b0286 0x1a1c29e897794b2))) (q (q (w 0x2b6614f83e30b1e 0x295c2c78a4f1249 0x14f43438ad9056a 0x32ec1f1829f0b1e) (w 0x91449089248a7b 0x191c53e828b01aa 0x1dcc1f1829f015a 0x148c3f74a4f8d5a)) (q (w 0xbec17a81c714fb 0x2b662f985c5067e 0x1fe456c84090849 0x273c3b9892504ae) (w 0x1cf415f82b50522 0x14f43ee86cf149e 0x1cea29ec29f07c6 0x295c49249cf94b2))))) (q (q (q (q (w 0x273c15a819304ae 0x1b344cb85bd1002 0x14f43b887fb0d56 0x50c209829f017e) (w 0x18f2185c11d0616 0x84c47e441380ba 0xa5c467809902ee 0xafc21689050532)) (q (w 0xbcc18c831d1852 0x147c3d6453d85f2 0xc2e18588cf8f96 0x273e30c84710e6d) (w 0x293e1aa835707b5 0x2b660a9814f051d 0x2a8a59dc1cd0c79 0x84c4954cbb94b2))) (q (q (w 0x18fc39a81cd0c7a 0x84c31e4ccf8376 0x33463e6864f039a 0x2a1c59dcb3b0ca9) (w 0x176c1d880031996 0x102c1be8c2d0dc6 0x2b841ec8429081e 0xa840568a4f084a)) (q (w 0xe1a08cd1067e 0x784257838f0879 0x2cea0f0c53f084e 0x15721c7c20f0432) (w 0x784630838f15b2 0xf841ef851709b6 0xa84668800307ba 0x293c1a0833f0342)))) (q (q (q (w 0x157c45085bd0bd2 0x15ec2be88010c5a 0x146c66780ad1976 0xbcc17d851d0a3e) (w 0x2e644ab438f85f2 0x147c28e80030416 0xe1a0820d0a36 0x19543f483a51999)) (q (w 0x255c10581cd19a2 0xf741f0851908e2 0x5dc0a7820d0006 0x17a41478a4f0682) (w 0x20042af88a10b7a 0x2964056851d0afa 0xe12289030c16 0x195421ec21310d5))) (q (q (w 0xbd40e081c70c7a 0x14740568003063a 0x12be28f838f0e56 0x1eda56cc2510f71) (w 0x116c2388b3b896a 0x109419d83dd0a32 0x157c48485e90516 0x30b62be857f1002)) (q (w 0x32ee39580ad14b2 0x33361098c5714b1 0x71c31e86550e6a 0x6ec65d860b0382) (w 0xbec29c853705ea 0x147c28d8ad9095e 0xe3c12289030a3a 0xe3e1858143023a)))))))) (q (q (q (q (q (q (q (w 0x18f40bf821303fd 0xbc421781cd0f66 0x2b6632587b518da 0xc29c85371859) (w 0x147c05689030016 0x22dc31e4003848a 0x1742616c20d0426 0x333e1f083df073e)) (q (w 0xd0429c8425084e 0xa840ec855d185a 0xa3c1458003033e 0x1ee456c824505de) (w 0x221432587af0dca 0x220428e851f0a36 0x166c2af80e705b6 0x20042f485bd0afe))) (q (q (w 0x27642be88a1149e 0x3182001c0ad01aa 0x30b621284290746 0x876151821d0685) (w 0x146c3dc825115b1 0x166c001851d0a3e 0x50c08e89d90afe 0x2a8c07d80e701aa)) (q (w 0xe605830b071e 0xe3e05688a913b1 0x7042de89130c79 0x1ec44ec800b1002) (w 0xe3c48e872b0dce 0x3ec28f872b0c96 0x47406a80e901ce 0x16f4056855095b3)))) (q (q (q (w 0xbec18e833f0c32 0x182c1b8805098c3 0xbd408781eb0082 0x18620f5c24518c2) (w 0xbec18e833f19b2 0x47456c81eb05e6 0xb2416880c31816 0x50c1858003053e)) (q (w 0x16262c4830e8007 0x12221b0c36106f5 0x262a56cc517099a 0xf742128c6187ee) (w 0x14943f787f915b2 0x17a405682ef0a52 0x1cf406a89d91002 0x18f410981fc95b3))) (q (q (w 0x6ec29487ef039a 0x15fc2cd8ad905e2 0x2b6639e80d513b2 0xcfc10c82650b11) (w 0x2b6414f838f0686 0x1ef440085bd043a 0xb6c06a80fb13b2 0x1bf43ed80ef023a)) (q (w 0x1cf436781430cba 0x1c7c638828e8433 0x15f410682130abe 0xbd417d8a5910d6) (w 0x18f210ec245015a 0x6ec38fc1cd199a 0x47429487ef043a 0x87636781430cba))))) (q (q (q (q (w 0xea41be839f0b9d 0x2b841ec8ccb0852 0x200445085bd0bd2 0x2b6652c80ad0afa) (w 0x1fd410f83a51305 0xf7428c845b08e2 0xc6418e86ff15b2 0x1ef410e82f305f6)) (q (w 0x1bf43ed8795023a 0x1cf436781430cba 0x87618580030432 0x7ac37f831d05e5) (w 0xa7c16482d10186 0xc3678219043a 0xe0a1830b023a 0x30e28f8257197d))) (q (q (w 0xa64058851f1109 0x30e16182db0186 0xa6c0d684dd17c5 0x145c28a80c1018a) (w 0x2a062c2c31206 0x43a0f5c42d09ba 0x21aa020c2f50082 0xa6c04c820b12ae)) (q (w 0x2f8c0d681b308e2 0x10417d831d05d2 0x14640f5815b0083 0x30044f683670126) (w 0x47412b8249018a 0xb0c48289030286 0x6b40088afa8433 0xc7406080b10a32)))) (q (q (q (w 0xbcc14c82970632 0x240c061821905f2 0xc18582c3120a 0x8660d685188187) (w 0x1ef2061c0c31815 0x2414074888717e2 0x104443421d8586 0x27b4049851903d6)) (q (w 0x95c12480c51802 0xb0c4828903023a 0x1bfa020c6cf0286 0xc6418e80c10432) (w 0x1041798299052e 0xc16180c3043a 0x21c07540038616 0x30e00180418086))) (q (q (w 0x147c062c4870f69 0x147c65f41eb8a3a 0xcdc0f981ea8433 0xf7406741eb85e2) (w 0x5466d8035043b 0x1a6c39587b5038e 0x20403e851d0a3e 0x1376023890301d6)) (q (w 0x7aa4c1c23b1731 0x22454a41eb89ba 0x145c10c8a3909bb 0x28e410c49ed9346) (w 0x27b402380eb0112 0x2b661ef846293db 0x47406189ed03d5 0x30e001814d0616)))))) (q (q (q (q (q (w 0x76413681a10721 0x3d41a0833f01ee 0x33a07bc2fb066e 0x1bfc040807d006a) (w 0xbc402381c701d6 0x139c29487ef01ee 0x1bf43ed879501aa 0x2c2c28b87bd0d5a)) (q (w 0xf741f083df0082 0x10243de89e7084a 0x16f42bd8577015a 0x1cf44ec88010bd2) (w 0x133422c41a181aa 0x18f410a87f483d7 0xd040f788b70942 0x9b617882fb066e))) (q (q (w 0xc2c08e80c30341 0x1a6a061c003029a 0x20042de89970a3e 0xe4606a8aa313b2) (w 0x5fc3fa8b5d0fcd 0x7040f6863d042a 0xcfc10682fb05e2 0x157c2de8c3b0686)) (q (w 0xe3c2be8801048a 0xe4439e86ff13b2 0x30c14f82c905a2 0xc06a830b023a) (w 0xe4602c863c8187 0xbc424381f3066d 0x30e0618c108943 0x1ebc18681e10681)))) (q (q (q (w 0x136c28e851f0d36 0xf741f083df0a2e 0x16f42f48a4f084a 0x15f4400862d1142) (w 0x102405689d90af6 0xe9c1ee85dc83c3 0x17762738a390a2e 0x139423a838b06e9)) (q (w 0xf7c28b85190dc6 0x182c66d83dd07c2 0x153c2ac816103b2 0x3400d82a30542) (w 0x36406b86e71286 0x1b943bc8bed061a 0x147c3da869b0f5e 0x2494122825b0a3a))) (q (q (w 0x102405689030bba 0x30c08e821903c2 0x6e551830b0006 0x2a8c0f0c24515d1) (w 0x6c14f82c9124a 0x30c001830b023a 0x5fc3f3401b9816 0x5dc0e681eb0c7a)) (q (w 0x145c07b828f05ea 0xf741f083df048a 0x17a42ee8425124a 0x1fe42bb855f0b7a) (w 0x15ec2be88010fde 0x18ac294852513ce 0x1bf43ed879501ba 0x10243de80ad0d5a))))) (q (q (q (q (w 0xb240f0892483d7 0x1cf408e81eb053e 0xc2c00180c30036 0x286a00dc01b0d9e) (w 0x95c49282990182 0x2642ee40c38586 0x11c12b82990942 0x102407587b50f72)) (q (w 0x14741618905023a 0x1ee21c5c51b0a3e 0x147c28d838b0186 0x2c402388868717) (w 0x1286482829905e2 0x10941db83e101ed 0x17a41368409084e 0x268c00985770b7a))) (q (q (w 0x145c443857b1002 0x30405882ed022a 0x47414c84a10132 0x1e5416189051206) (w 0x35435686fd0fb6 0x1ef207bc38b0d9e 0x95c136c7f90a4a 0x9b207bc38b01ee)) (q (w 0x6c1c580f70186 0x2ba2001c30b0006 0x32f200dc723053e 0x1ba2001c8cf0006) (w 0x14f414c80e90162 0x17437340c3920a 0xc2e12d805b01ef 0x237430484cd08a9)))) (q (q (q (w 0x33121c5c7f50fce 0x18aa1dbc7bb07c6 0x1a9c250c3e3131a 0x20a4556453d8fe6) (w 0x1a3c39586fd884a 0xf8c21247959162 0x1cf425087bc93db 0x1eda250c7fb0d5a)) (q (w 0x5fc1d287b314da 0x157c2f4828f084e 0x18f452c857d1002 0x192c3dc830b015a) (w 0x147c28d87b50e56 0x182a185c2450a3a 0x11c4266863d15ce 0xe2c505851702fe))) (q (q (w 0x10943fa817707ba 0x157c2f483a5051e 0x15f440089e704a2 0x18ac06e87ef0ff2) (w 0x1ef405685290a4a 0xc2c356873d0cba 0xb3c27e8ad10812 0x554632430b848a)) (q (w 0x29b42fc845b0f66 0xf7c3db85cf1416 0xe941cf83a307ba 0x17fc2f48427084a) (w 0x18f452c857d1002 0x1de43d7864b0f6a 0x130c3db438b8f72 0x82c4f381ad074a))))))) (q (q (q (q (q (q (w 0xbe41a380d515ea 0x17741c581cd05e2 0x1cac32587b9015a 0x147428f851b0f6a) (w 0x13f45688149023a 0x1fd21c5c2cf1182 0x17741d286ff184e 0x149406e87f913ce)) (q (w 0x1cf432e87bd015a 0x2304204838b0d5a 0x4740a281490616 0x1caa185cc11059e) (w 0x1024250851f076e 0x5141858c11023a 0x28f40f38b7c8617 0x17765a480108717))) (q (q (w 0x55c179831102e9 0x26ac0d685dd01d6 0x230406080b11416 0x24140a28299052e) (w 0x9b22fcc2bb1206 0x28f612b826d8432 0x174a536c0030616 0x6b42ee88870a36)) (q (w 0x2c450589ab0b02 0xa6414b88c10182 0xaec482890314da 0x2f822eec0030616) (w 0x31b40ab899f17b2 0x1092443c29711f6 0x3544d64a6d9056 0x1ed41f1899f084a)))) (q (q (q (w 0x147428f87bb0dce 0xa6404c840904da 0x3744c749ad947a 0x1ab43fd87bd07c6) (w 0x2640588409135a 0x4742ee8a3d0532 0xc2c15d8905028a 0x2c453d45dd8006)) (q (w 0x238c14c82f305e2 0x24142ee8c130d76 0xe001830b0576 0x30a2185c51d0f85) (w 0xc46745dd88da 0x158c52c87348007 0x84c0fe859d0a3a 0x6ec0e081c70c7a))) (q (q (w 0x12bc29b8cba931f 0x147c48182450c16 0x12bc128826c895f 0x195229bc3ff131e) (w 0x19624c7c1c70a3a 0x263c28d84af04a2 0x1fba257c3ff0a6e 0x19743de85290e3e)) (q (w 0x47465e84af0e7a 0x40c07e82f50376 0x2152257c003029a 0xe7c2e4453780ba) (w 0x169e2d3828a8e3f 0x2b41f182a71349 0x263e3b9873d0ff6 0x10944d2c3e30f75))))) (q (q (q (q (w 0x734669863c935b 0x20e452c88b10e6a 0x147428f89ad0be6 0x53408180fd05ea) (w 0xffc12284af131e 0x12bc64a811d0006 0x263e0a1841e895f 0x12be6088003095e)) (q (w 0x29ee08180fd05e5 0xc2578aa3883e 0x1cd428e873c895f 0xbd40f08619038e) (w 0x4740a6810301fa 0xb44164829f0006 0x2a8c001898f095e 0x29e41a141e18006))) (q (q (w 0x10942f985c50986 0x2ba4391863f1162 0xc1ff811d0286 0x6d40d78245053e) (w 0x12bc0f0827505aa 0x33020f0c003083e 0x17cc2f585c51026 0x6bc36683e3084a)) (q (w 0x18dc5a38af705a2 0x40c0a180fd05ea 0x1adc36783ff023a 0x9d40f086b3083e) (w 0x78600184af1546 0x1daa16ac3d11801 0x17cc65c851d16ea 0x29f43fc44af884a)))) (q (q (q (w 0x7040e3863d095e 0x30414d81ad17c6 0x2b4428b851507ba 0xffc08e84fd0586) (w 0x50c0f082d504ae 0xc07e810305ea 0x12be1f180a685ab 0x78408e80a71971)) (q (w 0x1fea1acc3590286 0x4741ac865d095e 0x64a1acc14303c2 0x2cac41b419384ae) (w 0x64c1f1818d084a 0x50c12483ff023a 0xafc05f829f0006 0x78416a825706b2))) (q (q (w 0x71c28e876a8327 0xbd412481931612 0xafc00180fd0206 0x64e0f082d506b2) (w 0x1dcc32e818d0ff5 0xd6405f82bf0326 0x784124814305aa 0xc5518003083e)) (q (w 0x63447181e0831b 0x107a0c6c0031546 0xc0c68193828a 0x786666870e831b) (w 0x6ec0f081cd0615 0x50c07e82f50c9a 0x1d8c3e5811d0206 0x786001818d0d82)))))) (q (q (q (q (q (w 0x7860f0841f0005 0x1f2c0f08aaf0e59 0x64c0018aa3031a 0x28c4a140038006) (w 0xe141fa418d854a 0x145c28a83cb0327 0x24bc53a866683c3 0x24bc4ad866a85ab)) (q (w 0x2e6c05186608617 0x107e050882a86b3 0x12be0ba80111835 0x3f45098c8704bd) (w 0x192a41bc32101ce 0x18f435f872b199a 0x71c27187ea925f 0x255c47e495b90c2))) (q (q (w 0x1f8c238873902fe 0xb4441a8519117e 0x1494294895b0c16 0xb2428b49578c7a) (w 0x154075498f89e2 0x21c41b814d14eb 0x71c5384a798006 0x2a8e292873894fb)) (q (w 0x29f430582d1117e 0x255e4c78957015a 0x754087849900a1 0x97c0f6800f011e) (w 0x2d82028cc870a9a 0x11d440a410f838e 0x43c305481585a2 0x255c35d8417102a)))) (q (q (q (w 0xbd40dd892f00a2 0x47419081431172 0x1ee2087c3dd131e 0x138c40ac7b50a46) (w 0x33a497c861038e 0x13bc12f88f70106 0xd41688987117e 0x14a44ad4aaf931e)) (q (w 0x2b9e497895b8a4a 0x2bee45c82f50c16 0x22fc585c5250edd 0x43c35b87610036) (w 0xf74122811d106e 0xc7c53c8afa8037 0x6c0a68aaf0c16 0xf746288003131e))) (q (q (w 0x1ce464587348037 0x10941dc83d4821f 0x17a41d1839f15c2 0x15f440083831142) (w 0x10f452c8ae904d6 0x1de432580ad0426 0x2bee39587af0dca 0xc8417a88b912ad)) (q (w 0x5c56d825e92af 0x2cae028841706ba 0x6540ea849308ed 0x14541ae800d0026) (w 0x284c5af84f1082e 0x31c595816b02de 0x2bec4ab83f307e2 0xc840a188b905ea))))) (q (q (q (q (w 0x14bc31e811d01de 0x2abc3054195848a 0x2b345964957931e 0xffc6624aaf990e) (w 0x28140ea84990a9a 0x1ec412f8017001e 0x2b345af4afb8e56 0x2abc57d8acd9426)) (q (w 0xbd4497895707e2 0x854435492f8f62 0x182c57dc9830f6e 0x24bc17d831f0636) (w 0x18f439587b1015a 0x22e44ad8956925f 0x1aa43158738968f 0x10942f988390a4a))) (q (q (w 0x75424c854d07fe 0x97c00b800f140a 0xfc4557895b159a 0x47445c82f5168e) (w 0x31444ab4acd8006 0x2d2624c848692af 0x11b41ae8431140a 0xfc427189990d16)) (q (w 0x8543f84b5d9206 0x2f66466852516eb 0x101c5f6c5250d51 0x182c4c18b5d17b2) (w 0xba44ab80c71206 0x2b3417d831f0636 0x4740ca814d125e 0x18f400d8a790006)))) (q (q (w 0x11d44ad860a832b 0x1714489829f0a32 0xffc20b84250be6 0xbd431e898f00a2) (w 0x284c59540518642 0x1441f983f1082e 0xc840a182f50c6e 0x1afc35d86c3023a)) (w 0xa3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1135009921240342615),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,338953142718414807753483667925652787109975),(31,626464157735231702525732356240),(32,12013764763),(40,189339822797894233959834713893613297070527687275585566),(41,188591442671487147958897042823464713310313705302925344),(59,846853145309220565352855535686),(83,188591442671487147958897045299344754879494768822583313),(97,254561786412886735313905832823610876878865),(98,129753781452890),(114,85765866643483),(123,96217066455130),(135,76473745609605579788861494),(155,702614870398582801),(170,194621209395299),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(176,14905419600110310195234),(177,873791246241448070),(178,7158183480145334345862),(179,873797843311214726),(186,107214464712872),(192,10847144912192706764806),(195,68915671629080378624761991),(197,127008760995975),(198,26296534923593984359268377),(200,127008761045127),(201,128107668996248),(202,2776704145149254105116538207646947631870517279),(203,1035923583082487942),(204,126456052383911),(208,12656163607786791153675571540803078935226196216884998743261215),(222,32342123247851515010088991),(223,10994736881380184383498),(228,133606435250206),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(240,1121530462466408600),(245,188591534015339481139781800533941522602257639119519775),(252,8782746403573205529156259024207903),(260,873801143792541853),(268,1982589),(270,6789090952341407989849),(291,11289920815357093109778),(293,828762948898177171),(302,837769598330101906),(303,1089971177462849682),(304,1089973376486105234),(310,2064626),(311,511805285337479959051515661745160391819330),(312,1382810917918137501867230662315658954022469670),(328,68915671624575129729958038),(362,1116992773347090489),(387,766338322517847296614438874161603742754959523008118775825),(389,1116998270905163831),(428,819738700904062999),(432,252569994259103259350857695238),(434,1135039063264878779),(444,8966176081197418266670),(445,1468229558448218118),(447,3991996745016874425082438024521077753788022818),(449,26216800788927012968970154280951686093392832618513),(453,869297544769151130),(455,26296202859679909463449626),(456,1187886),(457,29324744180276378778952282307932850916982648070176),(458,1053941280395296874),(460,828762946549137498),(472,12470512453668838203410),(474,14228807826),(475,614047579331280552468920139807),(478,931043344219167655751412285492),(479,16617155269954822481323131769041731605),(484,133605831123122),(490,2515266406971510306941989988876316),(516,16912711773),(521,1105966),(522,29319845722916825407619104),(523,9335079443521531822237),(525,623985859804967667872587481233),(527,1589818499365330969),(528,12987016787981636993041),(534,100616656593031),(536,15705358563),(537,16242229475),(538,16242262243),(540,80273610948709),(541,8892357585753643434160),(542,19647258389713345988182033),(543,4316799350066922192914),(551,1896143544348737592),(559,1121530463808970968),(561,19083155613149738475282599925326104287671187353715767102529570),(563,139104060145757),(564,132506654736553),(571,1080992019110232232),(572,614088687900872197106937569428),(573,1117024664621220008),(583,7121285487298574753916),(584,1024086),(592,41875712355463882592807881945441894431),(594,1135039063399416012),(595,1080994218401956011),(596,1135039612953886924),(597,1094498966211616915),(599,1026919682631098536),(601,36574286084320138514137113),(605,1139547611097211064),(622,14564352155),(623,69823878667341090608521391),(624,13724936101522781667380),(633,75264672202539662455619765),(634,9150688575525389566132),(635,5132063722038993922395282962063532),(636,1135041812513849524),(637,1135043461982617780),(639,32070870883463325162963956624775315503),(640,1020099166546597742856454406176),(667,8965991420966903079050),(669,7627097172625338603273428251639856),(670,337599987989777729290160972541189662441503),(679,14351864145614343323654),(680,1860017436120989718),(681,14499438098204019736582),(682,14315123789751604543522),(683,23021416341734270991076299475017670273375758712849),(684,14942159955973048975366),(685,869289846577012881),(686,15089887040847405711394),(687,3449143),(688,3023169),(689,3514655),(690,3547439),(691,4464580488031405129753),(693,37886892565558893078390611985109827728),(694,3514641),(696,3449113),(697,3514649),(698,3547417),(699,3416349),(700,124828527693181698831548447),(704,9187573042176412975271),(705,106691061284777037918363670),(706,14647165183078376472610),(707,2434136757675242939008448914014232),(708,2515266397298923014271456770277404),(709,3187043),(710,3187015),(711,37782510927659966457446429),(715,1099011913835569335),(717,3481903),(719,869298093920985248),(720,3186995),(721,98967590600790),(722,3055923),(723,1589801458478759958),(724,2066283061724913590294),(727,3547447),(728,3252551),(730,3416379),(731,869298094524981417),(733,80273610948638),(738,3547457),(739,824256599686324374),(740,2028448957264014187361744988487686),(741,1523798),(742,3318087),(743,14942313105852063088706),(744,15052993570294320398402),(745,1089951383434608754),(746,121509726724252),(747,1080944184179867760),(748,702641815480746012),(749,3187027),(750,9187528014426208043104),(751,1544788004676763680),(752,3514711),(754,1860102650487037974),(755,1116972981198831736),(759,34155991763778151360233489),(760,1053922586415644778),(762,9334921798841869369497),(763,3579060201952221806617),(764,75262753556496865591304345),(765,1121502422705283232),(766,1860043827621675046),(767,3449191),(768,100065759379479),(771,1139544312562671847),(772,1121530463808970936),(773,1026919683100868776),(774,1085473625619144864),(775,299615645646426766220542205984),(776,1053937981860438171),(779,950361788171845811),(780,819754099772031030),(782,1035943925054292115),(784,851278747542053002),(785,8633918497494601515146),(788,34156139261156903793066016),(789,86441553801710807428620317),(790,3416445),(791,134156727894237),(792,1139547611231781084),(797,9335146997514868547765),(798,1425454),(803,51675705947773902220299130318660821021),(817,810742502202212376),(818,309521584070535900715876286496),(837,134156727894228),(838,73449401725068866288173190),(843,128654538801323),(855,1445722007819452472),(872,29319698112917294823981078),(873,11437373169657520209951),(875,819735405792378934),(877,837749804301860922),(878,864771402066083904),(879,299615645461891771489036132384),(881,14315123807345938333762),(883,80273610948698),(884,80273610948704),(885,72846488039968136470396960),(886,139104932995265),(888,10551947485558790660121),(889,8539496118570289373311757392994342),(891,1139540462862344379),(893,623979814954346516459907579936),(894,29319845736440266794197021),(895,1135006073687965820),(896,1288077324331507737),(897,123616354679158742481960994),(899,950360688727310483),(900,10470252690),(904,1121523315976634537),(905,29319845722916825340444701),(906,1099011912292032595),(907,127558852468871),(908,136905372827879),(910,9150666051479402201305),(911,136129065361747252246513225262754831613958),(920,869287647553724561),(962,26599578134303431016529945),(965,1139544860908806301),(970,614073271366162132719808806943),(999,846779546028318867),(1022,783705507583754289),(1023,8855301942176215605295),(1024,3383583),(1025,176473763995670),(1026,1445673074652561430),(1027,1117019159009239136),(1028,1445681871819456550),(1029,10551947470165694996502),(1030,95668988412038),(1031,1292568830941724704),(1032,103366643826715),(1033,3449209),(1034,16242262106),(1035,36574286156377732283760672),(1036,133606435258599),(1037,3383599),(1038,240188176272918695816242397215),(1039,36574286124867380446691360),(1040,36574175471427282584936465),(1041,36574286124865180886564896),(1042,12986944725439260139551),(1043,13872496542763753201752),(1044,2892063),(1045,194065950040086),(1046,3088695),(1047,1400672816600907808),(1048,1121529913046130869),(1049,100617260703894),(1050,1121523315305160857),(1051,626472922410575466881732550811),(1052,3547423),(1053,62480856002389730732555937938690998304),(1054,828762948495417479),(1055,4169450593401801400362),(1056,103366643761179),(1057,11806425149669892284448),(1058,1080949679992873053),(1059,1734183115005916078102),(1060,828762948696744083),(1061,15839617219),(1062,12987016787981636935697),(1063,1523819),(1064,1288079525166710815),(1065,9664208929),(1066,8965991420966902775942),(1067,11437526296992653131814),(1068,1135043461982617785),(1069,166578159345690),(1070,91583030719768198914506783),(1071,15704998003),(1072,139104596893867),(1073,12618009843415447429145),(1074,139104396075240),(1075,1139547611231568050),(1076,139104396075234),(1077,2398346971950310744086),(1078,851266649557827642),(1079,9187577558973266985127),(1080,1139513522008596634),(1081,80273610948694),(1082,3514721),(1083,76473192009122789901680778),(1084,1085473625417785504),(1085,1292586425543950368),(1086,138550948094010),(1087,16912957498),(1088,2064579),(1089,851266649558089786),(1090,707150362641645626),(1091,2810231495501937724969208126683595740892250246),(1092,2028448957264014187371642338213922),(1093,133606502392039),(1094,1139531664957218976),(1095,176474837868582),(1096,64080595611984007657504902),(1097,3383607),(1098,36574286084320138514333728),(1099,2629943),(1100,19647073926779507122053142),(1101,1292563332980850710),(1102,1292563883072208918),(1103,16980418780),(1104,3449175),(1105,2810143),(1106,26599578080272879938953242),(1107,3383639),(1108,1292563883072307222),(1109,100065961238662),(1110,1116998272918667321),(1111,1040432131183337622),(1112,136351656386614),(1113,1116998272918749241),(1114,1040433231030509737),(1115,7158129430352400441490),(1116,16980418748),(1117,4464503924087350042641),(1118,8357145114802306061043868258205728),(1119,1139547611231617208),(1120,869297544769192109),(1121,133606032556210),(1122,16309330098),(1123,1139516821147631770),(1124,103366643826827),(1125,194067023913002),(1126,29319845722916825407553568),(1127,2064480),(1128,1058448728581857446),(1129,129758144192687),(1130,1085473625686343855),(1131,1139547611231699122),(1132,1094504467595583658),(1133,2398346971951317434400),(1134,9298280537558256320614),(1135,1139547611231748312),(1136,132506654728361),(1137,138550747488286),(1138,3247018808625517027353),(1139,1917114),(1140,1121529911972389045),(1141,849303339624973870246088081440),(1142,15503745190),(1143,2398328957551801262102),(1144,103366643761291),(1145,103366643802251),(1146,783706608773414958),(1147,116560246309013),(1148,85768349671451),(1149,138555110088899),(1150,1771099121151472033814),(1151,132502963691687),(1152,869297544702107818),(1153,16711983288),(1154,842274297670213779),(1155,10551794345579810914335),(1156,3481969),(1157,12618090910408166268950),(1158,15772131501),(1159,869298094592041120),(1160,1116994424628682904),(1161,11806208971939372072977),(1162,4169450606597081784362),(1163,132503567728809),(1164,72542670448848202592682128),(1165,1035927975893524519),(1166,103366643761203),(1167,103366642786347),(1168,102816753819802),(1169,74960522106096258303393944),(1170,76169411027718040785748122),(1171,1139547611097555175),(1172,13872496542762679066649),(1173,2398346971951317467168),(1174,828762948562706567),(1175,104090668383666041923131215432393180356741817929650889986219966495),(1176,76171218835662161023672476),(1177,13872496542762075086873),(1178,15772434571),(1179,96718529974000387191210001),(1180,1139543212648317098),(1181,96723400612527874823880736),(1182,13577312602189237452817),(1183,1139544862318485724),(1184,1116999922856960055),(1185,19647258430258388293386262),(1186,139100838338653),(1187,1085473625686335657),(1188,111230510447942460804562992),(1189,5131994357496891653403936064667680),(1190,626470506366937860168910078109),(1191,1134992874514653275),(1192,1693488158186602552),(1193,1896143544348508216),(1194,1139544860908855483),(1195,5132066189152146416907261819691153),(1196,869298093920878737),(1197,9335174000420196802651),(1198,8412710712439907877058),(1199,9150670557827942875336),(1200,13872496542762007986201),(1201,102815746965555),(1202,7084382990303103352984),(1203,75264635363109006095352008),(1204,1693488158186733624),(1205,233649442512938),(1206,1035929630799093894),(1207,69519986937908557633470598),(1208,8486326530506415587462),(1209,18438295717155610491609110),(1210,106115020226720),(1211,86444911419898189041623068),(1212,1094477526070509718),(1213,1094477526070542490),(1214,139104060383445),(1215,8486186851289478258712),(1216,1099011914909311159),(1217,136905372278929),(1218,12986944727638752886809),(1219,136905573990569),(1220,1139547609419415733),(1221,26599578134303431016529942),(1222,1292586425544015904),(1223,1139547609419391129),(1224,10551929440923711389721),(1225,1094498968359362743),(1226,101167352135815),(1227,11806479192865420607517),(1228,1139547611231748280),(1229,136905372786864),(1230,869298094524833945),(1231,8966176068551893532811),(1232,16174678121),(1233,134702725243050),(1234,1116946039942357079),(1235,10551803340134145040406),(1236,34155991687204313848217632),(1237,1121530462130938039),(1238,106394622148047674742071328),(1239,133606435250346),(1240,1139543212648267957),(1241,16926990841650492131721238),(1242,127008760471591),(1243,1121523314298642585),(1244,3247018815222586794006),(1245,76473413397078220452782240),(1246,1139516820946133145),(1247,2066283061724913590297),(1248,1139544311153000629),(1249,1950089428668301334),(1250,55917283791708376690819104),(1251,34156139369260889183813712),(1252,8194403001458791881268203455152162),(1253,1950088878576943126),(1254,869297544769020057),(1255,75264229273503114548084790),(1256,132506721984657),(1257,8486331036855090659496),(1258,72846340947973834312057026),(1259,136904701657257),(1260,10551929453568162258970),(1261,623996742166823858302160109778),(1262,1139544858761240749),(1263,2515308503280075497729613917339700),(1264,1139544311555596466),(1265,1139516821147566234),(1266,1089975025887764626),(1267,29319845686869884500394006),(1268,76473450479740094625972418),(1269,1396214294534086678),(1270,12987052816778924843040),(1271,846779546028187787),(1272,1058449279075721355),(1273,1058449279075852442),(1274,1058452027854921882),(1275,1094477526137757862),(1276,623997044361371742119478616244),(1277,1121502422705299632),(1278,1139544862318362829),(1279,132506923581645),(1280,455617245211614282398937907231),(1281,136904701657289),(1282,9187505488733100589209),(1283,1121502421899804825),(1284,76473302905787504613982402),(1285,1121523865061171353),(1286,11806479192865622130720),(1287,1139547610493149365),(1288,1139539913106481325),(1289,1139547609687875765),(1290,73146948904729977818603690),(1291,8929070911221921120426),(1292,842273746773524627),(1293,1121529912375042229),(1294,842273747780214938),(1295,1139539913106366621),(1296,1121523865061089449),(1297,1121523315305275561),(1298,9335174030111171870889),(1299,34156139337730741036646417),(1300,75264229494205337832972438),(1301,1121523863249158325),(1302,9003105611884274696278),(1303,8966176069101918019757),(1304,1139544862049927341),(1305,10551785325185745502233),(1306,1932097572362125344),(1307,1094478076094898330),(1308,1121529911972421813),(1309,1139544862318100653),(1310,138551015956659),(1311,74960153022580051544260728),(1312,76473745663680668939780273),(1313,1058470169729679498),(1314,9799082030),(1315,76473745672681269380055234),(1316,1139544861915447469),(1317,132506923147409),(1318,1012721393541574235948188950557),(1319,188022327369750),(1320,134702725243034),(1321,116009685147786),(1322,34156139337732940059901969),(1323,157240564908063),(1324,1288077325875019807),(1325,1067456478330593434),(1326,1121502422705299616),(1327,15503507561),(1328,1121528813937426601),(1329,133604757094517),(1330,132506655146185),(1331,1094477525197996179),(1332,136905372786914),(1333,238046415151126),(1334,3579082729846030458902),(1335,57128644878783260614418486),(1336,128655075008566),(1337,129758144094347),(1338,85772310036625),(1339,1058448728716075162),(1340,5050795416808349009648025416704087),(1341,995398333932773533),(1342,6899902033818785898550),(1343,4464548965583463874585),(1344,11806479223652350337056),(1345,117269494144196338226946082),(1346,122407096840658888262115334),(1347,122105197422654854925770786),(1348,869298094323531929),(1349,133605831155925),(1350,1139513521471725722),(1351,1058449279075868826),(1352,133056679428266),(1353,1094503917571219669),(1354,14564352146),(1355,1139544860908757171),(1356,1094478076094881962),(1357,1094478076094660755),(1358,8117414157133615882380),(1359,128108541165735),(1360,100065357209654),(1361,133053121519670),(1362,1121529913046163637),(1363,1040428282691272873),(1364,103366643761299),(1365,132506990387373),(1366,1288079523354763293),(1367,9335174031209139765404),(1368,1085466478122246230),(1369,238055474987055),(1370,1103514961828012178),(1371,69823804556050088738611222),(1372,873796744135196810),(1373,7158165463547868733606),(1374,132503836156077),(1375,238047489024042),(1376,873796744135131270),(1377,8966135548799832473746),(1378,16616688737389691836617105506075492358),(1379,1040432681274695830),(1380,684600475714592801),(1381,127008157278374),(1383,1139544860371943580),(1384,15369437304),(1385,279794095952418218034696757270),(1386,1445686270402904102),(1387,1035927976296177703),(1388,1280648894733702414715482391564296838933910298601080502880057453568034),(1389,1139547611231699156),(1390,9335174031210683580598),(1391,9187577560622870315190),(1392,12617969311018801094687),(1393,12886081569),(1394,12987070831177165439005),(1395,1139547607473168555),(1396,3209985700644520198175),(1397,8929021365024385925136),(1398,8929034874177625145458),(1399,73147133340642768407642226),(1400,564559297937638673671957897362),(1401,837768498281513018),(1402,8412526042313250930856),(1403,98967590600734),(1404,96764540297246),(1405,41375649455058338298481222114424905750),(1406,7158183480145401471146),(1407,7158183480145401471149),(1408,56826413414915840278855710),(1409,9335169527061300076717),(1410,9335169527061367193780),(1411,623976791680553264061052624928),(1412,864790096045736000),(1413,133053792608320),(1414,76171477315281164759933111),(1415,102816283992218),(1416,1116998273120755879),(1417,133606435250342),(1418,1094503917638443174),(1419,102816753819818),(1420,101716571013289),(1421,76473487157030168680571050),(1422,14832787602),(1423,139104395583661),(1424,1139539913509134509),(1425,837755298839748666),(1426,1139543212648366256),(1427,8892141388229699272872),(1428,138548934877277),(1430,1139547611231781052),(1431,284755528881373903497283764246),(1432,9335151511563211866284),(1433,626471413208682846405227020459),(1434,616555801939071663091001532552),(1435,1139513522210095274),(1436,129207784399023),(1437,13577884561541406867504),(1438,1058448729185837225),(1439,1121502421899878560),(1440,1099011912359174291),(1441,36574175493945280184918033),(1442,19647258430258388293517350),(1443,2821383224744546524356680387270780618653442139),(1444,139103993176234),(1445,128655344107691),(1446,13577348635934797389872),(1447,111225640025577860217970735),(1448,1085466478122246174),(1449,134705611301043),(1450,65289410570967669760229521),(1451,1139516821147680944),(1452,942110),(1453,1982494),(1454,626472924476768431873543446681),(1455,1139547610761617589),(1456,15704219678),(1457,1916958),(1458,1139547611097038878),(1459,136905372410025),(1460,9335174003719671251113),(1461,136905574195369),(1462,483358),(1463,1139544862318485692),(1464,1523742),(1465,16175169585),(1466,8929305058262517162031),(1467,1094503917571219657),(1468,9187573052624927580329),(1469,9187564022332975931565),(1470,869297544030929050),(1471,74959009283906837427200087),(1472,1121523865061171383),(1473,125906430140503),(1474,10201538649),(1475,16644243545),(1476,1121502422637977753),(1477,869295345141883040),(1478,1139516820946280621),(1479,96768768655499),(1480,8929061902373466046630),(1481,869298643206905886),(1482,1085473625149415454),(1483,1121502422503882782),(1484,136905372336297),(1485,100065758928919),(1486,16711983256),(1487,7822288785896996495509),(1488,9298276039463032750258),(1489,74960522106096258035064984),(1490,14564303000),(1491,869298094457921712),(1492,564558995521729838427049132200),(1493,851281496925184150),(1494,7121276478999942758446),(1495,16175112368),(1496,101167352037511),(1497,75264635363083714307678358),(1498,702641815480746077),(1499,9150675058121249792105),(1500,9150611980242568675448),(1501,1116991675178483832),(1502,1540364119910842390),(1503,139104395591853),(1504,85772310077578),(1505,995384038738034832),(1506,96218073235608),(1507,846779546229514387),(1508,68915893012529460567990440),(1509,846779546229465235),(1510,70729097265498520043225259),(1511,70729281732942006387622062),(1512,6789226075723660451986),(1513,9335137998014611202235),(1514,139104396075184),(1515,1139543211641372845),(1517,1067456478330634413),(1518,73450729886136926427553966),(1519,76171477310752275358351477),(1520,124806650757288),(1521,8412557571359201657000),(1522,869297544769167533),(1523,8670843516337842946223),(1524,12987016787981905428497),(1525,102816284008587),(1526,133051376689180),(1527,1589818500908843039),(1529,68915893003520062491336849),(1530,1094478076094898346),(1531,842270998262898835),(1532,842274297670353043),(1533,1094477526137757831),(1534,76473708734137883092770989),(1535,12349530247),(1537,828762948696760467),(1538,648580472037040158),(1539,1040432681274720431),(1540,69823878640316744065187990),(1542,132506654875817),(1543,8671010152272834715817),(1544,2064414),(1545,106115557187614),(1546,8375664084311025746090),(1547,1121521114201645228),(1548,1139513522210095258),(1550,76171477315255875388407976),(1551,623995229164649726271867469996),(1552,837768498281513075),(1553,1139516821147631786),(1554,1288115259294613535),(1555,136905372475561),(1556,98967590600800),(1557,79167052046361),(1558,8276094665860160089353457924046865),(1559,1139544861982597307),(1560,564555065922452710034360025104),(1561,8929251051358054056050),(1562,31131869213123432084135958),(1563,9150620988537844391975),(1564,13087752347),(1565,11437373169657520111647),(1566,1139544311555645621),(1567,11806425149670160719904),(1568,15200626059232718217248),(1569,86749282426886326252331040),(1570,11806208974138932191257),(1571,68915671629080378624622727),(1572,1121502422369714342),(1573,16443154528),(1574,1103488573884522677),(1575,19647110815760756311769105),(1576,16711983320),(1577,56826413437437686773571754),(1578,869298093786661009),(1579,157783140196394),(1580,227051298873370),(1581,19647258443765337676832797),(1582,127558852485289),(1583,810745251450986582),(1584,230284353616495751679690620950),(1585,6899789433930282745942),(1586,13208337187768711438383),(1587,1288112508703596570),(1588,1085466478122491990),(1589,132506923409578),(1590,133605830836370),(1591,106115020071065),(1593,1121529912375124149),(1594,1085473625216540847),(1595,794833976715789493584905240608),(1596,132504641470633),(1597,62128178995217),(1598,1139543211708489904),(1599,1139545412073922736),(1600,15237276345301798739990),(1601,11843075435739241242646),(1602,1288061931168718877),(1603,1139547611231649980),(1604,9187311813606010724438),(1605,9335174031210683621558),(1606,596758131481871397932275957916),(1607,16241369174),(1608,1121498024323154006),(1609,15772033197),(1611,15704498262),(1612,53332085841953),(1613,139104060121269),(1614,7158165463547868733609),(1615,626472924476817976968210743453),(1616,1139543212647915689),(1617,1139544311555612853),(1618,9335147005214604058805),(1619,6973162020229423120416),(1620,139104396075057),(1621,8966180598543021482157),(1622,9335156016807945764950),(1623,103916131229862),(1624,1085497264984948905),(1625,73146875104243433854066857),(1626,616566985941803192001534238888),(1627,1917053),(1630,16913006656),(1633,16912613392),(1635,8357145076113027251948350610014240),(1636,31904007499649246613700844516400168977),(1638,215421213909578445938965602321),(1639,1010189298781429888547734175761),(1642,299607786041963098112555999249),(1643,1950106471098482719),(1644,1445703312832987167),(1645,309514329519489523861447499805),(1646,1085494519024451751),(1647,6308998163284021731350),(1648,463045192032744552131226501151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2abc566c5250d95 0xbd45a38b2b87e2 0x8543644b478d7e 0xc7c4668b6517b3) (w 0x1a1c2038b4705f6 0x65435f8051029a 0xc31e811d14f2 0xffc64340518036)) (q (w 0x17a448584250ede 0x29642be88011142 0x656056811d0642 0x263631584071319) (w 0x1c8c3b081950d26 0x1440cac11d0d6e 0x333200dc0030036 0x20dc17a864d0376))) (q (q (w 0xc08e83210286 0x14943e340518e5a 0x17725a3c8bf14f3 0x2abc1288999063e) (w 0x2d1c1ee83f1177a 0x2284147817f0f82 0xe3c2be829f0abe 0x14434e88f90c56)) (q (w 0x1d8c3d6872d015a 0x474122801b0d82 0x22aa00dc0030c7a 0x6dc1ba80cf001a) (w 0x146168851908ea 0x144502800d1019 0x13bc0ea84af0932 0x15342a580f903da)))) (q (q (q (w 0xbc446488b91426 0xc840a18a7b05e6 0xd416880ce80a3 0x3e457384ae81f3) (w 0x2324075808100fa 0x31444c782f305e2 0x145a2eec3dd036f 0x85414f87b718fe)) (q (w 0xbec1a0833f041a 0x2f825a3c72b19b2 0x2ef627188d7130e 0x2fc600a801101d5) (w 0x300629285290fd5 0x20d42a18433090a 0x263c1768bf1130e 0x33a605c31f18a2))) (q (q (w 0x1c00780b5012e 0x150c219848303aa 0xb444c3883509de 0x302c17c84af006a) (w 0xc7c5a38bbd012f 0x31444c7863d0bba 0x256c2574c0b87ba 0x3ac040807d01f2)) (q (w 0x263c17982f11192 0x2b3260dc6bf18a2 0x1afc60d831f177a 0x302e1ee898f1816) (w 0x177418f8bbd1615 0xf744c78c0b0ec2 0x2764551872a8bbb 0xffc21285f31072))))) (q (q (q (q (w 0x2b9c0ea84990a9a 0x2764451890a9547 0x1eb439687c7015a 0xfc45028aaf1546) (w 0x35445c82f1036e 0xbcc46480eb002e 0x1afc5958c1a836f 0x25c5a341b7836e)) (q (w 0xc7c5de8c510c7a 0x85446640978636 0x2d9420386c91547 0x25c573c6bf0d0e) (w 0xbec31e811d032a 0x29e43d64097863e 0xc7c5de80971657 0x5342ee81b70636))) (q (q (w 0xc08e801b00a2 0x200462087b6812f 0x3545f889d91306 0xbe457d84ae968f) (w 0x18f439580ad168e 0x242c5ba834095f7 0x15f440088a10b7a 0x2a8a5a3c0ad13b2)) (q (w 0x2d745a3873714de 0xbe406a8bf11306 0x240c18d831f05f6 0x20e452c87369547) (w 0x109446685f3042a 0x10c424c863107fe 0x26641ae846d140a 0x2d764c1890311ae)))) (q (q (q (w 0x23345a382150e6d 0x2d745f6840701ba 0x2bec55184af1306 0xc6c18f82fb0c7a) (w 0x4740ca8ae71206 0x31c18f82fb0c7a 0x18ac4c18c42832b 0x1eb4396869d1852)) (q (w 0x25c0ca86c10ec6 0x6dc17d831f0636 0x1440a685dd0c7a 0x6e08e80030036) (w 0x1534245849f1675 0xe9426087b6812f 0x3f42a084270ad6 0x4740b4809707fe))) (q (q (w 0x1eda04bc64b0642 0x25c5f18471127a 0x84c0fc85f30c2a 0x18f408e87610c96) (w 0x146422d85171206 0x3f45088c00812f 0x6564ad832105ea 0x6520dbc5250fe1)) (q (w 0x174a2b5c09704ae 0x24f62928c0113e2 0x25c2b58be3085a 0x50c19089051206) (w 0x2d6c04bc2c304ae 0xc595825707ba 0x130a2b5c01b04ae 0x127c2868be3034e)))))) (q (q (q (q (q (w 0xffc3db854d0a96 0x7e42f984250842 0x240c3b0864b0426 0x6540c3893c9547) (w 0x25c060829b1546 0x2414481863d023a 0x95c0a183210586 0x65612b8b2a812f)) (q (w 0x6c001856b012e 0x25e00d825716b6 0x14640f681ad02e9 0x304509854d02b2) (w 0x265453d82f11192 0xc8404b8299052e 0x6c16189050006 0x71c24d8486812f))) (q (q (w 0x2a8e11a8bbe8ad7 0x15ac573c5230f69 0x1ed40e88b4895f7 0x1b9c009852306ea) (w 0x2bec5f1842d08ea 0x95c48289030f72 0xb0c28c851709de 0x2cae2b58c0095f7)) (q (w 0x4c5044b3b84ae 0x30042e98a098906 0x288c23a84330a4a 0x2bec59d8be3085a) (w 0x146412b89051206 0xb0c1ee851709de 0x2d1e0e884889677 0x61c2198a090dcd)))) (q (q (q (w 0x148c3da856b1812 0xa6c12b87b91206 0x2bec06083f307e2 0x2cba504c2c3120a) (w 0xdd400985d3176a 0x10cc04c84830932 0x288c07c84751802 0x95c4828903085a)) (q (w 0x145c27788f70a32 0x2cac5f140f98586 0x95c161890301f2 0x288e29285d281f3) (w 0x120c24c8a050026 0x30240c384331802 0x3e412b89051206 0x30459582c30536))) (q (q (w 0x95c001811d01f2 0xc59d8a0914f2 0x6c12b8097029a 0x232418f801081f3) (w 0x21dc0e38174830f 0x61c075815705f2 0x3044c78519035a 0x3e414c8297132a)) (q (w 0xb0c4818905012e 0x30a200dc0030036 0x1eaa04bc31f0636 0x14943d340f98a3e) (w 0x244c14f8c9f10ef 0x6ec0fe881b0b7a 0x1e7c08e883705ea 0x20de19082130eee))))) (q (q (q (q (w 0x20dc504c25710ed 0x18f40a1864901f2 0x2cae4008aac906f 0x3e43cc4b5d8b7a) (w 0x2ed6174848696eb 0xfc45028aaf0932 0x14a43d387a3117e 0x1e643bb879f0a4a)) (q (w 0x15862b084b497db 0x15ac60dc5290f45 0x1e645f680c712ae 0x20dc0a68b751412) (w 0x31e00d875f0f32 0x17a241bc01b16e9 0x1e84212817f0bfa 0x322c21583dd08b6))) (q (q (w 0x1e8c46b88bf1332 0x18f429285290f4e 0x17f63cc84070e52 0x168c18f895b05e1) (w 0x1a642fe82c905a2 0x1e643cd811d00a2 0x14640d6818680a3 0x26540608873131e)) (q (w 0xb0c4828299052e 0x1e7c063883700a2 0xa9c574401b8036 0x1afc3dd872b0ec2) (w 0x124c2334051823a 0xa2c1fd882e818f 0x2b41f182a7071e 0x166c0ed81fc905f)))) (q (q (q (w 0xa842bf88378b12 0x10f45748a590546 0x1f5c37c865b0426 0x1cca4adc0ad105e) (w 0x17bc22d845d1032 0x29f40d984ae9413 0x133449c84c1097a 0x282439b84930a92)) (q (w 0x1ce439a821304a2 0x256c31f88b10e76 0xb6c08e85250a52 0x3bc122852f0c7a) (w 0xd82504c3211172 0x5fc1d4839f0746 0xf5c1ec842902fa 0x157c45085e9051e))) (q (q (w 0x2b452c857d1002 0x1dc4321872307c6 0x47450487650eb6 0x10921b0c2450c7a) (w 0x204c43a8507128a 0x24dc1d4c5bf0b86 0x1b3431b83e3054e 0xc841b086b70d66)) (q (w 0x144001811d0286 0xd8631e801b048a 0xa3c0bb8b13186d 0x1fb452c857d0abe) (w 0x1494294882f0fee 0x582321c245015a 0xd0415682ab0612 0x1d9610a88430eb7))))))) (q (q (q (q (q (q (w 0x20be34784070df9 0x190e32189459162 0x1c8c504c3e31319 0x190c53ec7710d26) (w 0x142c1068af88c87 0x171440983431086 0x101c21285f30bd6 0x1b3434383e3054e)) (q (w 0xd8432186b70d66 0x6c31e811d00a2 0xa7c4894051848a 0x7e610985c503f2) (w 0x289c3db849315cd 0x1ee432583e30426 0xd86245863d0f76 0x190e3f984930fd9))) (q (q (w 0x195257cc5250fed 0x2a589c6570926 0x24f45818c41885a 0x2c1445c83611802) (w 0x2c2c3b04c438642 0x4740a18c431617 0x16f42e787649887 0x20041ce83a10756)) (q (w 0x26408a86d11316 0x122406a84331812 0x10b437381d105ea 0x124c5f187b7057e) (w 0x95429187b51606 0x1ec43bc86e50f5e 0x1eec1f182570f72 0x10b402a86e68757)))) (q (q (q (w 0x4741d5831f17c6 0xeae31e87b104aa 0x2c1417485230189 0x9243dc869b0756) (w 0x14943f540c584ae 0x20e46338c088757 0x109424485f30866 0x174c20380dd03a2)) (q (w 0x10b429287658d52 0x9545818be3057e 0x111412b8af907c6 0x30245da8b049813) (w 0xc08e80c51802 0x53458582570492 0x95c12a82491886 0x2d6c00d800300a2))) (q (q (w 0x289a028c05104ae 0x1eec32587b707c6 0x289c3f840c58916 0x2be41f185250cb2) (w 0x31b40628a278916 0x75424984810ffe 0xbc446480e703da 0x29ec190854d05e6)) (q (w 0x2ed631e811d0286 0x14f2604c40714d9 0x14f63538737080e 0x297c2854c438d92) (w 0x5fc3d98cd70c4e 0xa9c3238c3b02ee 0x1cac3b0869b07c6 0x1572323c6bf0f76))))) (q (q (q (q (w 0xa8c15085d10612 0x854421839d0682 0x11342158c3c94bf 0x8ec3f28c371776) (w 0x2f54445845b046a 0x297c621864310ca 0x1fb421283e107be 0x14a42ff85bd0bd2)) (q (w 0x3742be880113ce 0x2be40568a59080e 0x1be439d86cd0d56 0x319e31e87910fae) (w 0x2b4153821511dd 0x1a942498c4298e3 0xf8c4c6852918e2 0x1a9a63fc3e3105e))) (q (q (w 0xa9c4c686eb18e2 0xf8c63f882f07c6 0x8344d08c42905f 0x204c1a188430a16) (w 0x10942f985eb0b8a 0x1acc34382a7080e 0x18f463383e3105e 0x20bc53e86b6905f)) (q (w 0x4745da814d0c8e 0x144001801b0c7a 0x29f617d886a9343 0x265404c86e71192) (w 0x2ed635f89050532 0x310e15f82b50521 0x8545da8c67817e 0x47424d84930f6e)))) (q (q (q (w 0x61a5dac7b10c7a 0x10c446481890636 0xa5c4ca8c6d0dce 0x2f6a63fc7b1120a) (w 0x319c63f4bdb863e 0x1ed45ed85230f72 0x2ed600187b1176a 0x1b9a633c1d1090d)) (q (w 0xa4264ac905132a 0x2fc15f82b50ad6 0x32563d88c67192a 0x16f40dd881b03f5) (w 0xc7c10a884305e2 0xa7414887b702ee 0x2fc15f82b50dd6 0x148c3dc8c7f053e))) (q (q (w 0xf8c5da8c950f6a 0x4743dd87610f62 0x144001801b0c7a 0x31b451340bf9342) (w 0x75424984810ffe 0x23242a680e703da 0x29ec19082f305e2 0x1ffe31e811d0286)) (q (w 0x3ac044848109b1 0x289e17982f11192 0x187414c8a3f05f1 0x165c15f8481085e) (w 0xc6c2a18bb909a6 0x18765ed87d9144e 0x2be430e85290fd9 0xc6c62685488c3b)))))) (q (q (q (q (q (w 0x12bc15f8904947f 0xbcc1788a2f01d6 0x10b448285e6976b 0x2ed418f8bb9057e) (w 0x2be429487ed18ce 0x1f643c9861d147e 0x2ed662182988c3b 0xf8c60485290d49)) (q (w 0x29f2621cb611773 0x176435388c9042a 0x233253ec4931812 0x101c464821505f6) (w 0x29f434385bb0d92 0x2c40578c430926 0x11145ed8bb50132 0x176253ec3e30c7a))) (q (q (w 0x1a845da80b1015e 0x136c1ff881e8bb3 0xe52621c5490a9a 0xad4621831f0a52) (w 0x26414c829f057e 0x1f525dcc3e31772 0x2ed422084471302 0x176460480990a4a)) (q (w 0xf8c5dc8c670ad6 0x2c4057816298ff 0x15ac5da8af7192b 0x28fc29486c718ce) (w 0x29f463f86c30d76 0x310a30ec11d0c3a 0x2ed414f831f17b6 0xf8c60480990532)))) (q (q (q (w 0x1d9c35b87710d26 0x268405f87ff0c3a 0xc00d811d00a2 0x2fe29487c280a3) (w 0xd0c3e2820d17aa 0x18ac40085bd1086 0x313c32681430d3a 0x47439688b3015a)) (q (w 0x95c53c461d8ec6 0xafc15a8c288fff 0xbc4061854d03da 0x220c32687ff14f6) (w 0x14bc16d811d0286 0x1ffe2b18aac8187 0x124c1a082150f89 0x23242de87c305f6))) (q (q (w 0x45437488010a52 0x2ed404c80b1015e 0x26863df863d17b6 0x15ac5da8c951851) (w 0x28fc29487c318ce 0x30c47c81951342 0x1b043b187ad0c3a 0xc02887bf0efe)) (q (w 0x14600d863d023a 0x38c1f583ed0e3d 0x21d408b8425084e 0x170c05480a51002) (w 0x30e49b8c4f0b7a 0x141c07183ed0b91 0x200440984db022e 0x100405480a50a96))))) (q (q (q (q (w 0x16f42df83ff0806 0x24dc0618c4f0642 0x1dd408e8649029a 0x1d7c3cd86e10f3a) (w 0x26d425a40a58d7a 0x10bc449890910ae 0x210c3d085bd0b82 0x124c3d282150c1e)) (q (w 0x2d7442140a98916 0x319c02b8854832b 0x2a63bb82450152 0x1e942a1860f1459) (w 0x17062458493144e 0xda41b5841d1361 0x1e945ea895f1562 0x2a42e0888b032a))) (q (q (w 0x14943d385290f46 0x22b405281430d32 0x1d7c3cf811d0e52 0x1e6435e80f90f52) (w 0x6e31e801b00a2 0x21cc5ed8c4d1881 0x23242a6854b01ce 0x1e9c12b8a7b05e6)) (q (w 0x1e7c0a683210a4a 0x1443cc80f90eee 0x15443940a58036 0x802054c0b1015e) (w 0x2fd40dd85c190ba 0x25e418f829f02ee 0x95c0548bb50532 0x6c05285250f4e)))) (q (q (q (w 0x1d7c3cc86bd01f2 0x47431e80510f3e 0x5bc0f68a148037 0x2965e682f080a3) (w 0x2a6238823b097d 0x1212307c7d51865 0x27ca38fcbe1095e 0xc7c52d4857863e)) (q (w 0x257e24c8a04926f 0x11b4345843106ba 0xb444c3899907e2 0x111427182510c16) (w 0x6ec46584269343 0x232e2a682f507fe 0xa5a4dac31f17ad 0x2c00889f382ae))) (q (q (w 0x240c0588c46942b 0x24dc5824a278586 0x22e4179860b04ae 0xdcc20e889e926f) (w 0xc7c49b437186e2 0xc344354a2d82d2 0x1fd420287b6947f 0x1974202864a94b7)) (q (w 0x1a9c18687f494f3 0xcfc421834316e6 0x3743db4b5d8b7a 0x241c0ff4b738d4e) (w 0x17142b288391226 0xb2464449078426 0x30e15380c2979b 0x2cb25ebc4931659)))))))) (q (q (q (q (q (q (q (w 0x76c2c44c339626 0x311e3d783d49883 0xab463fc2ab1881 0x1594489834103fa) (w 0x15e42de4c898b8a 0x6de0db87b68af3 0x32562578bf105f1 0x17422bcc5790685)) (q (w 0xa6a206c411081a 0x802559c5f31566 0x25e442e81bb02ee 0x322242ec25717ea) (w 0x35451b4c898426 0x8ec47f829a9973 0x2f8c5da48ff857e 0xc0c056843c9977))) (q (q (w 0x1cac32587bd197f 0xa7c28c4cc18e8e 0x19040568465189e 0x1d22662c7210e9e) (w 0x1f2c396864d197e 0x3304296887c997f 0x6c31e811d1997 0x1d54450890a999b)) (q (w 0x3314645857d07ba 0x1d3c3a880ad14b2 0x25aa3a8c7210ea6 0x10f44b5c57f05be) (w 0x192c0568a590426 0x1d42662c7470e56 0x213c0bf8383074a 0x84c62788fd0542)))) (q (q (q (w 0x1d2c32080ad14b2 0x14b439086d90e82 0x1d062e5863d198a 0x1eb43a8c52d0e91) (w 0x333408e8741109f 0x6c5b8801b0b96 0x14b429087bc998b 0x3192668c87f199b)) (q (w 0x144c3a7842b08b6 0x138c6458add0bfe 0x1d542be83dd11ce 0x1a44292862b131a) (w 0x1eda632c7210e8e 0xd04106821517aa 0x269c40088e70b7a 0x1cac34d80ad0602))) (q (q (w 0x213c31e8c650a5a 0x2dc4669c5cb19a2 0x6c08e8cc50286 0x336617d843c998b) (w 0x1f7e3f4899b0fbd 0x19043ac83e31991 0x3302664c7210eae 0x172c6648c110a5a)) (q (w 0x330465f86c09983 0xa9c6274cbf8b96 0x1d5c66a86409983 0x192a664c7210d6a) (w 0x14b4660c7bb1982 0x222266acb6d015a 0xab420184010746 0x109441282fd05fe))))) (q (q (q (q (w 0x16f42f483411226 0x22c410988511002 0x1cac359863f0e76 0x335439786d50e4a) (w 0x1b0430e87ac85fb 0x47465f8cc905fa 0x6c2e58cc50c7a 0x1d5c504869085fb)) (q (w 0x191c30ec52d05ff 0x1caa444c84f0c7a 0x33263908cbf8a5a 0x1052444c5cb1112) (w 0x101c20ac3e3054e 0x1acc35a86bf0602 0x222434386cd0d82 0x1ec21f48898b96))) (q (q (w 0xbf40a18888887f 0xbf600d811d198a 0x222639f852d0ec1 0x287a17ec01b05fa) (w 0x9341ae8be1082e 0xa6c14c868b035a 0x266406083f307e2 0x239c3aa84e3117e)) (q (w 0xb0c481887f0a4a 0x6c17e814d0e8e 0x2814635886e998b 0x28a4126833103d2) (w 0xa6c14c8aaf06ba 0x266406083f10d16 0x239c3aa88bf09c6 0x240c3a3887d0a4a)))) (q (q (q (w 0xf7c2e8487d8586 0xc240cf85869453 0xd041a181ff060a 0x21f266ac59d0b86) (w 0xbf400d8cc50286 0x3316296864a90fb 0x2804181852d0f79 0xb0c31e8cc50426)) (q (w 0xfc41ae868a99c7 0x240c45f84e3193e 0x339429687b899cb 0xb0c50082fb0a4e) (w 0x33a61098cc499cf 0x4740a68ce319ce 0x339e43e82fd0c7a 0x239a675c9270d49))) (q (q (w 0x8543db8ced97aa 0x280431e8cef841a 0x14b431e869b0602 0x339c0a18ccd19e3) (w 0xbf4161801b023a 0x116c2f742fd90fa 0x339e45f899907ba 0xbf643e82fd16d9)) (q (w 0xc1e1f18213060d 0x219450f81b3047d 0x239c3a983ff17aa 0x32242f98421084a) (w 0x18f4320814d01de 0x147c3ac874b0db2 0x1bf20a6c747023a 0x5340a186911646)))))) (q (q (q (q (q (w 0x4743ab874707c6 0x53617e801b0b96 0xe4c08b82e10681 0xe9428088011036) (w 0xb7c55f423f8a56 0x239a16fc9ad0be6 0xb7c1ff854d0926 0xb9462c42df85f6)) (q (w 0xb7c1a0892b0b7a 0x1ebc3bc823f0f6e 0x14b429787bb0c96 0xc0462d423f99d2) (w 0x33ba16fc52d0d36 0x50c16f82e58a5a 0x4740a68ccd047e 0xbf400d85cb0c7a))) (q (q (w 0x29b20a6c01b109e 0x157414d840d0132 0xc2414f82ad02ee 0xd041a181ff060a) (w 0x173c1aa807685fb 0x1de5418a870bb6 0x22240a6801b16e1 0x182c5de401b8036)) (q (w 0x5dc14f829a829b 0x1cd2180c1ff0686 0x16f4180439397aa 0x14062bf88010b36) (w 0x2fec63688c902b9 0x1cbc2c3487d84ae 0xe8c5148c2c8b0f 0xe0c2ae8589073e)))) (q (q (q (w 0x17a43cc87af0ef2 0x4c440085bd0682 0x1f6c64f87d2943f 0x147c29285890f06) (w 0x9ac17d8903143e 0x53c0cf81db053e 0x7fc0fe89130682 0x15fc400859b0b7a)) (q (w 0x1e0e10980ef0262 0x287e3cc80ad0e55 0xac40af851f061d 0x4c417d857904d6) (w 0x2a3439e415f85b6 0x57c495851f0376 0x1c9454285b30b72 0x4c405680ab0daa))) (q (q (w 0x33920afc0d501de 0x1eac3d382b18642 0x13f40af851f0a4a 0x46450f81170426) (w 0x4c405b82db0f06 0x168c0568618861f 0xb241688579063a 0x1e0c08c830f053e)) (q (w 0xc3e16d81310426 0x149432e8ce50cb1 0x19722d9c64b0a3e 0x16e632583210a3e) (w 0x196414f88431865 0x14942d985bd0cba 0x2964400851f0a52 0x1924325863f0b72))))) (q (q (q (q (w 0xc3e098863d061e 0x289c2808a5710ad 0x27c437387838162 0x1ee413685230f6a) (w 0xb0c482813110fa 0x4c450048578426 0x1e0c49e4a298426 0x2414098826d1802)) (q (w 0xbec43e88570586 0xb0c48282131452 0x16e416185b28f07 0xc3e31e830f0f06) (w 0x4c43958a1f1981 0x16e637d87fa8b67 0x1cdc39a80c70849 0xa144ad40c79162))) (q (q (w 0x84c09880ad11fa 0x108429480c6850b 0x22c439d8c890be6 0x15e4142872f0daa) (w 0xb6c09885b90642 0x31e28f821301de 0x1eac45683210af1 0x4c4109851f018e)) (q (w 0x14a46388b12818f 0x147c32e83211886 0x18fc32d83e3054e 0x4c42d980c70c92) (w 0x14e429889c4818f 0x26b43de83e3014e 0x4c40fc85f30f76 0xa160988556814f)))) (q (q (q (w 0x54421b8781060d 0x24ac65d8bbb0dfe 0x15e404c82fb063a 0xa7c15f82b5189e) (w 0x84c09880a7050a 0x26b41b08466814f 0x4c431e81f90be6 0x10b45818cba82a3)) (q (w 0x54449e8c010162 0x15e414f890510fa 0x4c405383211172 0x29e31e8213018e) (w 0x15e414f890510f9 0x3e429283210f4e 0x4c410980a70f32 0x2a053c63d018e))) (q (q (w 0x195432c8019145e 0x14a429280e901ce 0x194415f82b5126e 0x54628f865d0642) (w 0x241443e85250cb1 0x147c32e832102a2 0xc3c06380a70c96 0x2cac34740a78c7a)) (q (w 0x313c48980ad0b7a 0x28fc3de40c78262 0x546098869b143e 0x10342e783df0849) (w 0x15740b0839f0746 0xc1418482a30706 0x241c21e8c4f0be6 0x1a6c3958a1f14b2))))))) (q (q (q (q (q (q (w 0x4c43d786e50ef2 0xdec1ed42858426 0x142c283af06be 0xe40df85930b62) (w 0x76c17a8aa901d6 0x166c52781fd0376 0x53c0bf817d0a52 0x10f447e857f0bc6)) (q (w 0x296448382a30542 0x84c16d8131015a 0x5f63ff8cd4800b 0x4c439786d50d1e) (w 0x2b466c8004860b 0x84c14280c7060a 0x29c098863d016e 0x289438f400589fa))) (q (q (w 0x1954589898f0ad6 0x195c28f85290cba 0xf841ef85bd14be 0x263440089e707ba) (w 0x2b452c80dd080e 0x18e4327863f0c6a 0x1432586510c8a 0x1605381310c7a)) (q (w 0xc343d58bed0bf9 0x16f44898341053e 0x1a641098aad1002 0x18f400286490f32) (w 0x333a002c0a70262 0xc241c1898d0aba 0x1e443eb86f90d56 0xa9c15182a1087a)))) (q (q (q (w 0x4c406380ad14b2 0x101c06140c78426 0x1e7437087a90d32 0x30e09880c70eea) (w 0x192432d8a090c69 0x142d989450186 0x1605381310c7a 0x15a41d181a3005d)) (q (w 0x2ac2a9806700ca 0x15e406b80f101b2 0x158c17d81170232 0x1a6c66a8a290ada) (w 0x2dc3d786e50ef2 0x18f410982830262 0x1a8a017c2c309fa 0x5f2032c6a719d6))) (q (q (w 0x149437a86a90fa6 0xbc51482fb10fa 0x18f41098283016e 0xb0c48284fd0262) (w 0x1e640be8698805f 0x13f4017879d0dc2 0x18f41098283016e 0x16f417e402f8262)) (q (w 0x29342bf88010b36 0xf8c41283a3081a 0x1de434d87bb135a 0x84c09887af0dca) (w 0x319c2ec40c38c7a 0x1ab453e8bb90ad6 0x1aac354830704ae 0x4c434a869f0d12))))) (q (q (q (q (w 0x3352063c63d0a4a 0x158c1f187d70df2 0x31c2038aad084a 0x84c14180b70186) (w 0x4c431e81f90be6 0x173c3ad89128187 0xfb41f5839f0b7a 0x2ab421284271002)) (q (w 0x1e643d48699080e 0x30c3ba879d0dc2 0x84c0fc85f3005e 0x165a017c1310c7a) (w 0x30e27188bf152a 0x149428f86590cba 0x31e32582c3120a 0x31c32d83e30df9))) (q (q (w 0x19243258635080e 0x1552017c131005e 0x12063c54f0346 0x12ba002c0a7005e) (w 0x1462017c2f117b6 0x120437f8a05162e 0x12f424b849506ba 0x1f9c3f7898314d2)) (q (w 0x29e3ee87f511ba 0x22e401780510c15 0x35e1ae845280a3 0x124c5ea82350e3d) (w 0x1c7c0e38a1681b3 0x1ef2028cc8b00a2 0x91423182f10642 0x30ec14781bb0676)))) (q (q (q (w 0x1b943d788fd0402 0x157c2bd862d0ef2 0x109c2bf859b0afa 0x17a421283df07c2) (w 0x3c60988a591002 0x7f415087030ba1 0x854421839d10d6 0xa7c477417d8262)) (q (w 0x11944cd8519041a 0x5fc3d9817d0f6e 0xf841ef80f102f2 0x17a4212842707ba) (w 0x15fc400859b0b7a 0x13f4098863d14b2 0x1cac3bc86e50f5e 0x11fc0aa40f1943e))) (q (q (w 0x2a0c226858b0996 0x80426182a108b6 0x166c3db8c3b051e 0x83410a855f0bfe) (w 0x296447e857d0afe 0x1b943d7813102fe 0xa8441b41558e56 0x23bc2bf81790a72)) (q (w 0x85452c88fd10d6 0x1ebc07782db0262 0x5e631e872b0dca 0x1464088804f1409) (w 0x2f8418c82c90122 0x11944cd835d046a 0x5e43db898314d2 0x3c41ff81550f66)))))) (q (q (q (q (q (w 0x3c631e87b1143e 0x4463ed82b10fa5 0xa7c39c8ce50e79 0x147c292817f05f6) (w 0x4c447e886b11de 0x9ac2c34155842a 0x210c1a0817b03b6 0x166c2de81ff03fa)) (q (w 0x57c08b857f1002 0x8540aa80ad0daa 0x55627e8131016e 0x98c14f811106fd) (w 0x30ec107821102a6 0x13f40bf88fd051e 0x4642be85ff0abe 0x1ce41908bd682a7))) (q (q (w 0x1cdc0afc73d0e6a 0x147c294852502a6 0x57a0a9c1550262 0x1cdc28f85290a4a) (w 0x54e0aa8153015a 0x22e441a898f00a1 0x3182028c7e30fd6 0x43c39e415587f6)) (q (w 0x147c2948525021f 0x127c24d87e882bf 0x2cb4168802f0c16 0x22e44c7805119ca) (w 0x4442c441798642 0xa84151814f03b6 0x23f443581fd053e 0x3bc16d82151086)))) (q (q (q (w 0x20042de857f0b36 0x2b82088c1310232 0x5e41ee881d07ee 0x147c31e8111014e) (w 0x15f445085250a52 0x1cca088c1310232 0x14a42928111021e 0x18f407881530a3e)) (q (w 0x2b40af8732821f 0x3c431e8153021e 0x43e12880a481e3 0x3394596849b1799) (w 0x1eac3d187a70642 0x1e6428f85290a4a 0xfc455740f181e2 0x255c2ee4111917e))) (q (q (w 0x306464a414f87ba 0x2a8c0a7892f02a7 0x57e4c187b10262 0x5e609881a103d5) (w 0x1aa40bdc3dd1319 0xbec0bc811100a2 0x16f44218341053e 0x200428f85290a4a)) (q (w 0x14610a813113b2 0x5e46058c611039 0x30ec147829f048a 0x27642be851f0abe) (w 0x1f8a0bec0ad0262 0x4440db83ab124e 0xd0c1a0829f05f6 0x14a429285bd014e))))) (q (q (q (q (w 0x4c44ec88010a3e 0xa7c17d81108343 0x171410a8843119a 0x6fa0d1c4250be6) (w 0x1ee407585230072 0x44455482f50b26 0xbec18481bb0b0a 0x54414f82a10546)) (q (w 0x854421886b03fa 0x1b943d782db0262 0xf8456c40398d36 0x1094213830d132e) (w 0x18b459481510f7a 0x20042f485bd0af6 0x1b943d7813114b2 0xffc50941518d36))) (q (q (w 0x2a8c0a78bf1084a 0x1edc4c1815102be 0x13f431e87b10072 0x17a42de857f0b36) (w 0x15f44508a4f1002 0xe609880ad14b2 0x5fc0dd884100a1 0x21ac47e81fd05f6)) (q (w 0x15fc2cd80ad042a 0x30ea028c13114b2 0x5e4053829f02fe 0x3544b140a78c7a) (w 0x8040be828f0376 0x15f42af80ad0c7a 0x4c452c857f0b36 0x8342b587de82a3)))) (q (q (q (w 0x3744c681a1029e 0x29c0a8817f00ca 0xe428f852900a2 0x18f452c857d0abe) (w 0x1400d80f10262 0x1cdc1c9873c8073 0x83410a851f0a52 0x2dc01c872b060a)) (q (w 0x1407884fd0c7a 0x261c2d140398036 0x2a438f4051931e 0x2abc24c87a50636) (w 0xf741f88a050346 0x1e8c271856b00a2 0x4c429285290f4e 0x1a6420387770f3e))) (q (q (w 0x1e6428f87ab0f32 0x18f400d80f10072 0x14c444a4039800a 0x9a403b40518a72) (w 0xe041dc84c7071a 0x20942d488ef0a0e 0xa9c2858ae1084a 0x1ebc37287bb07c6)) (q (w 0x15f44508813015a 0x4c452c88010bd2 0xa841518c4080cb 0x854421886b03fa) (w 0x30dc47e40778262 0x190c5ea894d041a 0x1fec19080770fe6 0x1f5c37c87930fda))))))))) (q (q (q (q (q (q (q (q (w 0x3bc16d81310fb2 0x2b841fb842480ef 0x147c294807707c6 0x166c2de85e900ca) (w 0x15f42bf88011142 0x4c431e80ad14b2 0x160c0aa842480cb 0x23344e4834280ef)) (q (w 0x2ac2a785591506 0x45c08c80e301be 0x17cc2e288391502 0x29e0988405084a) (w 0x45c06a8a9b1541 0x4c421285f31072 0x7f2055c73d0642 0x854421834118fe))) (q (q (w 0x1cdc2cd85bd0336 0x124c2bf88010c32 0x1534508811709d6 0x2ac1ff83fb0a96) (w 0x14a429287350e72 0x1cec053873d0642 0x1b54392872b1162 0x4c431e80650e5e)) (q (w 0x3bc01c800505b6 0x1e945ea8c1a80cb 0xc842bc820d042a 0x1e64456851f0f56) (w 0xe4098863d00ca 0x18f4417864680cb 0x147c3fd40a78262 0x18f432380a7160e)))) (q (q (q (w 0xc6c2bc40a78262 0x1e8c5ea820d1562 0x1e9428f85290f56 0x1e644568699032a) (w 0x18f401c8065014e 0x27da01cc0050262 0x9b44408bfb02ae 0x574636406581d2)) (q (w 0x192053c25717f6 0x3382032c2c3120a 0x1941618131147a 0x24f444240658c7a) (w 0x2b9a055c32105b6 0x24f437387b913e2 0x2414190805701bf 0x1941908ce50586))) (q (q (w 0x2cec17c40658586 0x3c64828a7481c7 0x114428a414f8586 0x24941ae8431189a) (w 0x27dc63680a7133e 0x24140a7826d04ae 0x1401c80650586 0x556600881482a3)) (q (w 0x126417c8a0515f5 0x1b9c0098c6703a2 0x289c1618903120a 0x744071415f8ad6) (w 0x57c29285d30eca 0x53c0aa856b144e 0xb0c48189050262 0x53e0e282f481c7))))) (q (q (q (q (w 0x1e9c0afc5250f31 0x54406180e282f3 0x14161890500ca 0x3a463140658072) (w 0x31b402b815c8187 0x38e07380e904ae 0x15c055415184da 0x2ae071815101ce)) (q (w 0xafc21680af110d 0x110418e8be1176a 0x287412b8ba105e6 0x37a071c0ab04da) (w 0xbcc216825704aa 0x28740718321126e 0x2407540ab8156 0x20045ae40df800e))) (q (q (w 0xdbc25484a5022e 0x165c217845110b2 0x2bc50c808912da 0xa7c586805501d6) (w 0x4c431e826d01e2 0x217206fc0df01aa 0x95c0c380eb015e 0xc7c14f81310c7a)) (q (w 0xafc1b882b517e2 0x2f6c12a8a7481c7 0x2fc418f80e3160a 0xdc407882bf056a) (w 0xe403280ab01be 0x14c43940df800a 0x23da029c9050bce 0x265406880c9079e)))) (q (q (q (w 0x14a071c0310162 0x14e09880e300aa 0x14c15a8a3d1249 0x1401c80650156) (w 0x1b9a029c0df0036 0x154078c0a71446 0x38e055890501c6 0x28b40a8c60b1929)) (q (w 0xdc407182bf056a 0x19405580df00a6 0x1601c80050036 0x215201cc31d029d) (w 0x30c2029c2f313e2 0x3b2032c00b002a 0x3b2055c0070012 0x15407640df8022))) (q (q (w 0x37e00a80de81c7 0x53e0988ccb0c79 0xffc54e81f30735 0x3341ee8a05084a) (w 0x3b4400808f0bd2 0x4c40268055022e 0x2ac4558c3901aa 0x23c071417d9206)) (q (w 0x5f406f80350192 0x5f648180ab1156 0xa040c3c4d504d9 0x17a421283ff153a) (w 0x3b440080870112 0x28140278055022e 0x5f404880cd07ba 0x22ac61c81311206)))))) (q (q (q (q (q (w 0x172c06a814f0156 0x68664988e6832b 0x7163a6852d0f61 0x130c3fa85210ea5) (w 0x210c13684d50a1e 0x200404380890b7a 0x15408b80ed0342 0xb2416881c501be)) (q (w 0x6c0a78195053e 0x142e581310c7a 0x13cc28b419581aa 0x7ae59a8a05006e) (w 0x7e6373852d0db5 0x239a100c05500ae 0x8040478107121a 0xf440c3420f809a))) (q (q (w 0x61e20d810b078e 0x98e2e58201029d 0xb4401a8ac10191 0x3c0478015030e) (w 0xccc1318009002e 0x71400d814f041e 0x7aa0c3c0050b96 0x41c20d804f06ce)) (q (w 0x2b7a131c0910592 0x11dc473826d085e 0x3c0e98c6a850b 0xd6c1da843106ea) (w 0x182413684d50d16 0x14541f983f1050a 0x98c13b82810a2e 0x7140c3816b0592)))) (q (q (q (w 0x172c00d814f041e 0x2d520a7c195000a 0x2a7420c8417140a 0x1341978171011e) (w 0x30e4098874101c6 0x1522055c0ab1156 0x111c222889f0202 0x5f416880de81c7)) (q (w 0x7ac20c854a81bf 0x40616484f1065a 0x38c08080ab01bd 0x2ae09887411872) (w 0x7e206fc0270169 0x1c2071c00d0026 0x38c20b80370342 0x134083810d011e))) (q (q (w 0x2d2071c171065e 0xdc23a80d10016 0x146428b84ef06ea 0x149c36d40b5940a) (w 0x15402b817d8ba6 0x2d41b783b510ce 0x13c084405584ba 0x34c1f98a05082e)) (q (w 0x1540478015006a 0x4c52188e680ab 0x40402a40b586ba 0x149c2e94055816a) (w 0x182c008800b11ae 0xb445798be1002a 0x2ac071810100aa 0x71409880b50e82))))) (q (q (q (q (w 0x156002801b029e 0xd40278a0501a5 0x13e04780150212 0x2ae0988ce310fd) (w 0x212205ac04301d9 0x1405ac0b5010e 0x7e2071c0550586 0x3b60068013002e)) (q (w 0x26dc23a860b13a5 0x42a0a7c2c31206 0x53c1ba809307a2 0x281419985190a2e) (w 0x24e161890303d6 0x106c14c82770665 0xdbc100808f015e 0x3b4055820f0126))) (q (q (w 0xb0c002801b01c6 0xa54068409380aa 0xdd44db838913a6 0x281428c851709de) (w 0x1532055c2c31206 0x38e19784190946 0x1b9c3c482130379 0x5c52180190db6)) (q (w 0x42e1ae800d0026 0x38c67280ab1721 0xb0c0b78169065e 0x145c0a78a468157) (w 0x240c502898f0a32 0x6b45c840e38586 0x2d20a7c519117e 0xcb401f40b58586)))) (q (q (q (w 0x2c0ab403f8122 0x22fc0a78b910022 0x182c50a41879206 0x9840d68998832b) (w 0x42405e82990536 0x65421681630096 0x10641618903030e 0xa6c0d580c88097)) (q (w 0x12c04780af002a 0x38c20c803f016a 0x240c098810b0156 0x5c0be403f8586) (w 0x339405ec00d0026 0x2ae161832f0156 0x106405a804f0095 0xb0c481810101c6))) (q (q (w 0x18f401f80ab01da 0x154002801b0126 0x12e0ad89f2807f 0x1401f813119a5) (w 0x23346548752809f 0x22fc17d83dd0346 0x239c29287550222 0x33c409887471646)) (q (w 0x334416181310c7a 0xfe002803f009e 0x2b420283e314d9 0x1c843ac87470eae) (w 0x13e2e58ccd0262 0x1da02ac4930dd5 0x2ae056809387c6 0x4c439087470eae))))))) (q (q (q (q (q (q (w 0xd0c6418942816b 0x14b43dd82a712e6 0x32fc05682e50262 0x13c2e5863d016a) (w 0x2d61d48342809f 0x1092071c52d0f75 0x45c64483fb0be6 0x1dc04c8501155a)) (q (w 0x2bca076c3e30262 0x264652829b0312 0x149403b874f0eaa 0x76c48a845d11ce) (w 0x3bc2c481d903ca 0x1b6429781310c7a 0x4061f187470e96 0x302421280991565))) (q (q (w 0xab408086911646 0xbec05a829f0556 0x18f43a383e30262 0x16f41fd8c588203) (w 0x4c40808341119a 0x1da080c3e30e8e 0x93406c41098262 0xa6429288e70eaa)) (q (w 0x1d3417d80b5053e 0x26c406c410b8e8e 0x42c46688e707fe 0x1904080875311fe) (w 0x14bc098863d01da 0x2643a586d90e9a 0x3663a383e30212 0x83410a8ced0ea5)))) (q (q (q (w 0x18f4668875701b2 0x4c44b5811481b3 0x140408b40ed85c2 0x4c417080ed0132) (w 0x116c40c87b281db 0x311c1e08503104e 0x204c4a5839d0742 0xd0446685bf07fe)) (q (w 0x1ed429387b901da 0xf8c29781310a56 0x24423c40ed8ef2 0x8ec445829f0e3e) (w 0x21943dc86eb046a 0x239c293849317aa 0xb7c07780ed0f6e 0xf8c098863d047e))) (q (q (w 0x14b431e8cef0f62 0x6c66880d901c6 0x1401f804f0b96 0xfe18f8a2e800b) (w 0x13e24d832f1659 0x27c43748255178d 0x23244ca81588123 0x15243e540d985e2)) (q (w 0x141429d848b09b6 0x13f43e08807169a 0x39c37440ed85f6 0xad44e9410181d2) (w 0x30a2084c16b0492 0x2cb416482d10936 0x42e3bf87bf193e 0x30a20bec2150af1))))) (q (q (q (q (w 0x2f542a4823b1896 0x1f120c3c4931496 0x313c326818702fa 0x18f439688b3015a) (w 0x14a43e1851f0f96 0x2c45da417d8f5a 0x5f412b8091145e 0xb6c3df88830216)) (q (w 0x14943e3851f0f96 0x143d685290f86 0xb24168802e8123 0x5f40888b2d1342) (w 0x15ac29287c70f7e 0x14a43e1879b0122 0x143d6851f0f96 0x8545ea87c482fb))) (q (q (w 0x2bc07541a1841a 0x95c5da82f31192 0x14943e387bf02fa 0x1f0c3cd80910ad6) (w 0x1eb428f87cb0a52 0x95c2e3417d800a 0x18ac08a872d0132 0x25c1a085bd1002)) (q (w 0x23e40d0817d05f6 0x1f1c3e180910d3a 0x147c29285290f96 0x143cd863d0f5a) (w 0x2c4401580d08123 0x3b4217871d08b2 0x16ac44989090c3e 0x91442a828b0062)))) (q (q (q (w 0x1f143e4877f0f7e 0xbcc02b81008057 0xa2c44b833c8063 0x1cb445980ad0056) (w 0x61c0188257048a 0x1f0c0d089f10216 0x14a43e588830f8e 0x1e6c3d6851f0a4a)) (q (w 0x48c429869d05b6 0x1431e801b0122 0xbc2002c005109e 0x30f412885490902) (w 0x6a422a401b9896 0x1435f402b836a 0x14367851f0063 0x12044d082f080af))) (q (q (w 0x2465968add0936 0x25e5af895f131d 0x3b65b080911599 0x11743648b511649) (w 0x9445a2827108b6 0x1314153852f048a 0x40636381c90d8a 0x120440989510a91)) (q (w 0x39c0fd8c6d0b32 0x40417882f30376 0xf8c0e486c502fe 0x2b3436382a70d7a) (w 0x4e442986870a52 0x1b341f182a7016a 0x18ba05ac6bd01da 0x3b62a4854b0902)))))) (q (q (q (q (q (w 0xc400280b50d61 0x15c35a80050d66 0x14743634031800a 0x2bc2dd40b58d9e) (w 0x95c0e88bb50162 0x2d8c5ad8bf5145e 0x1ad40028c111172 0x145a018c0050062)) (q (w 0x15a080c2c909ce 0x8343648b6317aa 0x143588031042a 0x1ef429487ee8063) (w 0x14a43db410b996e 0x306c3cc417d8fd2 0x1fd428f87b6830f 0x68e0e486c48343))) (q (q (w 0x6f618e831915ed 0x1b2c36682d1117d 0x233429283dd07c6 0x5443438139080e) (w 0xbec35f83710d7a 0x1418f83210636 0x1afc5ea8b6083b3 0x1ac40ec820d17b2)) (q (w 0xc400286b5000a 0x145b6403180ae 0x542eb40318062 0x134a02bc0110016) (w 0x1b020ecc4d10c2e 0x1d82002c0050062 0x1db2018c76b0a52 0x46a0edc45d10ca)))) (q (q (q (w 0x158c2f08ae107fa 0x224179411b815a 0x9140f5c4d918da 0xc8408d85ad051e) (w 0xf8c03b81250d26 0x5fc3b18add0ee2 0x1cfc39186b7015a 0x1d84292876f0a5a)) (q (w 0x4940bd898683f7 0x21b418f86931612 0x1d9c04b809109c6 0x1d8429787230eba) (w 0x116c0ed40918e7e 0xf8c08d8603089a 0x7ec21580910ee2 0x1d8429685250ede))) (q (q (w 0x1da40bf86b70ec6 0xc465e875f0e46 0xa3a048c0050e0a 0x139c28a4097848a) (w 0x25e04b82f082f7 0x1b720edc0050061 0x27c40c5805301ce 0x1dc092869310da)) (q (w 0x30f43b88b0907c6 0x1cfc2178c8b1642 0x147c296876f0ee6 0x2b43b0875d0a4a) (w 0x2440ed87230ebe 0x14e00287630d6e 0x14544e9847110dd 0x1452048c2c3052e))))) (q (q (q (q (w 0x49403b418b899a 0xfc58441fb8d26 0x138c048403f857e 0x80609286928123) (w 0x21f404c886d03f5 0x147c3af8299120a 0x1d84296873f04ae 0x1dc41f1803f03f7)) (q (w 0x1cfc08482570122 0x2c2c28f852d0ee6 0x76c3af87610d6e 0xfe00280530ec6) (w 0x3022048c4070d25 0xfc43454109824a 0x2c2c21788bf09c6 0x147c3b9420f8586))) (q (q (w 0x1d840ed820f046b 0x83e01f8053000a 0x1ada11dc0051615 0x14b439f41fb83f6) (w 0x7ec15f8b091642 0x1d7c1f18761194a 0x1d8411d8235085e 0xfc107877103b6)) (q (w 0x16002876300a6 0x1faa01fc1e7095d 0x14e42f87550a56 0x12ba0edc1e7142d) (w 0x7ee17982f90626 0x83e305801518d9 0x8d6194832517c1 0x21ec556423b8472)))) (q (q (q (w 0x69c22a423f880e 0x4bc31a425d8366 0xc945984261824a 0x14a43dd426382de) (w 0x182c05242718fda 0x8cc08782390466 0xa1660286c8821f 0x134a14ac60b18d9)) (q (w 0x43a150c2770502 0x3072151c1730622 0xa8c1a642ab8c16 0x2a22151c311058a) (w 0xc9454442ad8622 0x5d400a81948563 0x13ac31d854a832b 0x5ac0b78240856b))) (q (q (w 0x98409b863685bf 0x98651a859c826f 0x2bb2172c125134d 0x11142a1801503b2) (w 0xc9419482350906 0xffc4a4884483b3 0x200448485e9084e 0x14843fc42fd8afe)) (q (w 0x146c3aa43058a4e 0x542182c3050eb2 0x18341a88baf062a 0x52411e8731055a) (w 0xc540a28350860f 0xc3e0a48730861b 0x32406883cf173d 0x46406a809905f2)))))))) (q (q (q (q (w 0xf74130432d822e 0x2640dd80d103fa 0xd4c1068119065a 0x6ec245883e81a3) (w 0x3545b989e31196 0x1a72130c2fd022e 0xf8c2f7432d8242 0x1b2431b86bd0d9a)) (q (w 0x8d42414285850a 0x1c7c6378c8c846b 0xf442238bd50466 0x124c11a854d0a92) (w 0xcbe092898c846b 0x239c002823519a1 0xc9461081d88667 0x76647380050652))) (q (q (w 0x149c3d8820f0f71 0x83e5798be10a5a 0x1cac325812f076d 0xe941f184fe8677) (w 0x19043ab874f0ea6 0x236419d852d0e42 0x22342a483ff09ea 0x83c0f381f10462)) (q (w 0xcf61a8820d16e2 0x172c19e8c931851 0x26f4167833d86a2 0x1431e8c6f028a) (w 0xd7e0ec833311ce 0xd340a48c930481 0x18743ca4361869e 0x126c2a683ff0676)))) (q (q (q (w 0x4742e58b71041e 0xb14167833d0292 0x7641af83610c7a 0x213c00288e70666) (w 0x18342fa41d999a2 0x2bda107c145139a 0x124c2b5854909d6 0x14a429286c70d96)) (q (w 0x310a199c3170d7e 0xd4424f829f023a 0xa8c087815116ae 0x22e4138815507c6) (w 0x43e10786ed062e 0x1e5427580ab15f1 0xffc2a4871f0676 0x2f4c249856b026e))) (q (q (w 0x22e4199810f060e 0x76410786ed062e 0x32b42a440ab800a 0x14a43d184930ad6) (w 0xc5c055879902f2 0x30a2055c00503b2 0x1f1c3e1856b0036 0x2ac3d685250a52)) (q (w 0x6e00281d9062e 0x18dc31f811b0c95 0x189443a8423074a 0x9c40c383e30a0e) (w 0x15241ff84db02fa 0x17d40f88231111a 0x2e244e6830d053e 0x55c317028a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1135009921240342615),(2,12886327449),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,9335137968874465853593),(21,127008761127081),(23,626469297145776663035477639336),(24,15705047104),(28,842268248611438731),(31,1026919682966642856),(32,12013764763),(37,7158165463545855164550),(39,9335174031210683146397),(40,37783396393906147640672288),(41,16242262202),(42,626470506329548899088008151072),(43,8855464075063215849584),(50,8412526040113757683728),(59,29319808829440770737168406),(72,7084252339178893434944),(73,36573585121568229182136342),(75,93698687838172068329078806),(82,8633923006042299809964),(83,8965959894120512241802),(84,1121528814205477009),(85,5132043911672011332732061175980129),(90,16913350686),(94,16241942714),(95,15704260699),(97,842259452384034902),(98,5030631864558639159029524567818272),(99,16616688727486171559200521059907477510),(104,214028239228814063182389256006390058947760755063390239),(107,15571148995),(108,58639839069355527435075730),(111,12215050386),(113,16643981371),(114,85765866643483),(118,9335151513212546416811),(120,6899911046513921441926),(123,96217066455130),(124,16912179286),(128,1121529912375025817),(132,3579078226246335963158),(133,2064618),(136,76473745663652078550220953),(155,85771571437601),(166,626472924476817989062301679784),(167,626472923480504640305651679401),(168,8412557569709464420508),(169,626466575550004471832234918042),(170,1982698),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,942166),(176,14905419600110310195234),(177,873791246241448070),(178,7158183480145334345862),(179,873797843311214726),(186,107214464712872),(188,1982550),(189,1121529913448792245),(190,16108044400),(192,10847144912192706764806),(195,1917014),(197,9187573050975391776947),(198,26296534923593984359268377),(200,127008761045127),(201,128107668996248),(202,8412544060560386654376),(203,1035923583082487942),(204,126456052383911),(208,16913399920),(209,133606434193438),(219,16242311280),(222,851283145185796126),(223,10994736881380184383498),(226,1876154),(228,133606435250206),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(236,837769597927358617),(237,73146948904729977818587309),(240,1121530462466408600),(245,1094498966882967730),(252,102264380407942),(253,68915893003518413156712602),(256,7084252339176946802719),(260,873801143792541853),(268,1982589),(270,6789090952341407989849),(282,626470506329873212144564371609),(285,9335137993614752719025),(287,3579078221848356577309),(291,11289920815357093109778),(293,828762948898177171),(302,127008761061545),(303,1089971177462849682),(304,2821370970757806882682501527683057651856703519),(305,9335151511563211907253),(310,2064626),(311,511805285337479959051515661745160391819330),(312,16644915320),(322,614090800347856215019513708574),(328,68915671624575129729958038),(330,73450656274798817295270034),(336,133605830926517),(341,76171477315282263801692328),(342,869297544567718041),(344,1139516820744831129),(346,9335146979372926689461),(362,1116992773347090489),(367,1080963428250927248),(370,10551974491763392094230),(382,5821678026450393669356298902568992),(383,41209840783785283336580440055691345951),(384,792372905794208187097280798752),(386,16913416378),(387,1085473625618981009),(389,1116998270905163831),(390,869297544232149145),(391,106114214731921),(406,702614320642777105),(407,29319808829440772280672285),(413,614073270923440274953195937823),(428,819738700904062999),(432,594282250370174881764174266521),(434,1135039063264878779),(440,16980418716),(444,8966176081197418266670),(445,1468229558448218118),(453,869297544769151130),(455,26296202859679909463449626),(456,1187886),(458,1053941280395296874),(460,828762946549137498),(472,12470512453668838203410),(474,14228807826),(478,931043344219167655751412285492),(479,16617155269954822481323131769041731605),(484,133605831123122),(490,2515266406971510306941989988876316),(516,16912711773),(521,1105966),(522,299610809352780439751368302624),(523,9335079443521531822237),(527,1589818499365330969),(528,12987016787981636993041),(536,15705358563),(537,16242229475),(538,16242262243),(540,80273610948709),(541,8892357585753643434160),(543,4316911943906366947368),(551,1896143544348737592),(559,1121530463808970968),(564,132506654736553),(571,1080992019110232232),(573,1117024664621220008),(583,7121285487298574753916),(584,1024086),(592,41875712355463882592807881945441894431),(595,1080994218401956011),(597,1094498966211616915),(599,1026919682631098536),(601,36574286084320138514137113),(605,1139547611097211064),(622,14564352155),(623,69823878667341090608521391),(624,13724936101522781667380),(634,9150688575525389566132),(635,5132063722038993922395282962063532),(636,1135041812513849524),(637,1135043461982617780),(667,8965991420966903079050),(670,41210936098294595000270728518506381343),(680,1860017436120989718),(682,14315123789751604543522),(684,14942159955973048975366),(685,869289846577012881),(686,15089887040847405711394),(687,3449143),(688,1445717610041507888),(689,3514655),(690,3547439),(691,4464580488031405129753),(693,139103993028781),(694,3514641),(696,3449113),(697,3514649),(698,3547417),(699,3416349),(704,9187573042176412975271),(708,2515266397298923014271456770277404),(710,3187015),(711,37782510927659966457446429),(715,1099011913835569335),(717,3481903),(719,869298093920985248),(720,3186995),(721,98967590600790),(722,3055923),(723,1589801458478759958),(724,2066283061724913590294),(727,3547447),(730,3416379),(731,869298094524981417),(733,80273610948638),(736,3793251322183958780422254418460703),(738,3547457),(740,2028448957264014187361744988487686),(741,1523798),(742,3318087),(746,121509726724252),(749,3187027),(751,1544788004676763680),(754,1860102650487037974),(755,1116972981198831736),(759,34155991763778151360233489),(760,1053922586415644778),(762,9334921798841869369497),(763,3579060201952221806617),(764,75262753556496865591304345),(765,1121502422705283232),(767,3449191),(768,100065759379479),(771,1139544312562671847),(773,1026919683100868776),(774,1085473625619144864),(775,1089970077414260850),(776,1053937981860438171),(784,851278747542053002),(785,8633918497494601515146),(788,34156139261156903793066016),(789,86441553801710807428620317),(790,3416445),(791,134156727894237),(792,1139547611231781084),(798,1425454),(817,810742502202212376),(818,309521584070535900715876286496),(837,134156727894228),(838,73449401725068866288173190),(843,128654538801323),(855,1445722007819452472),(872,29319698112917294823981078),(873,11437373169657520209951),(875,819735405792378934),(878,864771402066083904),(879,299615645461891771489036132384),(881,14315123807345938333762),(883,80273610948698),(884,80273610948704),(886,139104932995265),(888,10551947485558790660121),(889,8539496118570289373311757392994342),(891,1139540462862344379),(895,1135006073687965820),(896,1288077324331507737),(899,950360688727310483),(900,10470252690),(904,1121523315976634537),(905,29319845722916825340444701),(906,1099011912292032595),(907,127558852468871),(908,136905372827879),(911,8707921674059747000488),(936,12483035227),(962,26599578134303431016529945),(965,1139544860908806301),(999,846779546028318867),(1022,783705507583754289),(1024,3383583),(1025,176473763995670),(1026,1445673074652561430),(1028,1445681871819456550),(1029,10551947470165694996502),(1030,95668988412038),(1031,1292568830941724704),(1032,103366643826715),(1033,3449209),(1035,36574286156377732283760672),(1036,133606435258599),(1037,3383599),(1039,36574286124867380446691360),(1040,36574175471427282584936465),(1041,36574286124865180886564896),(1043,13872496542763753201752),(1044,2892063),(1045,194065950040086),(1046,3088695),(1048,1121529913046130869),(1049,100617260703894),(1052,3547423),(1053,62480856002389730732555937938690998304),(1054,828762948495417479),(1057,11806425149669892284448),(1059,1734183115005916078102),(1061,15839617219),(1062,12987016787981636935697),(1063,1523808),(1064,1288079525166710815),(1066,8965991420966902775942),(1069,166578159345690),(1072,139104596893867),(1073,12618009843415447429145),(1074,139104396075240),(1075,1139547611231568050),(1076,139104396075234),(1077,2398346971950310744086),(1079,9187577558973266985127),(1080,1139513522008596634),(1081,80273610948694),(1082,3514721),(1083,16241090646),(1084,1085473625417785504),(1086,8965964399369474465938),(1090,707150362641645626),(1092,12886425664),(1093,133606502392039),(1095,176474837868582),(1096,64080595611984007657504902),(1097,3383607),(1098,36574286084320138514333728),(1099,2629943),(1100,19647073926779507122053142),(1101,1292563332980850710),(1102,1292563883072208918),(1103,16980418780),(1104,3449175),(1105,2810143),(1106,26599578080272879938953242),(1107,3383639),(1108,1292563883072307222),(1110,1116998272918667321),(1111,1040432131183337622),(1113,1116998272918749241),(1114,1040433231030509737),(1115,7158129430352400441490),(1116,16980418748),(1117,4464503924087350042641),(1118,8357145114802306061043868258205728),(1119,1139547611231617208),(1120,869297544769192109),(1121,133606032556210),(1122,16309330098),(1123,1139516821147631770),(1124,103366643826827),(1126,29319845722916825407553568),(1127,2064480),(1128,1058448728581857446),(1129,129758144192687),(1130,1085473625686343855),(1131,1139547611231699122),(1132,1094504467595583658),(1133,2398346971951317434400),(1135,1139547611231748312),(1136,132506654728361),(1137,138550747488286),(1138,3247018808625517027353),(1139,1917114),(1140,1121529911972389045),(1141,849303339624973870246088081440),(1142,15503745190),(1143,2398328957551801262102),(1144,103366643761291),(1145,103366643802251),(1146,783706608773414958),(1148,85768349671451),(1149,138555110088899),(1150,1771099121151472033814),(1152,869297544702107818),(1153,16711983288),(1154,842274297670213779),(1156,3481969),(1157,12618090910408166268950),(1158,15772131501),(1159,869298094592041120),(1160,1116994424628682904),(1163,132503567728809),(1164,72542670448848202592682128),(1165,1035927975893524519),(1166,103366643761203),(1167,103366642786347),(1168,102816753819802),(1169,74960522106096258303393944),(1170,76169411027718040785748122),(1172,13872496542762679066649),(1174,828762948562706567),(1176,76171218835662161023672476),(1177,13872496542762075086873),(1178,15772434571),(1180,1139543212648317098),(1181,96723400612527874823880736),(1183,1139544862318485724),(1184,1116999922856960055),(1185,19647258430258388293386262),(1186,614073271366162132170052993055),(1187,1085473625686335657),(1191,1134992874514653275),(1193,1896143544348508216),(1194,1139544860908855483),(1196,869298093920878737),(1198,8412710712439907877058),(1200,13872496542762007986201),(1202,7084382990303103352984),(1203,75264635363109006095352008),(1204,1693488158186733624),(1207,69519986937908557633470598),(1208,8486326530506415587462),(1210,106115020226720),(1211,86444911419898189041623068),(1212,1094477526070509718),(1213,1094477526070542490),(1214,139104060383445),(1215,8486186851289478258712),(1216,1099011914909311159),(1218,12986944727638752886809),(1219,136905573990569),(1220,1139547609419415733),(1221,26599578134303431016529942),(1223,1139547609419391129),(1224,10551929440923711389721),(1225,1094498968359362743),(1226,101167352135815),(1228,1139547611231748280),(1229,136905372786864),(1230,869298094524833945),(1231,8966176068551893532811),(1233,134702725243050),(1234,1116946039942357079),(1236,34155991687204313848217632),(1237,1121530462130938039),(1239,133606435250346),(1241,16926990841650492131721238),(1242,1139543211641364653),(1244,3247018815222586794006),(1245,76473413397078220452782240),(1246,1139516820946133145),(1247,2066283061724913590297),(1248,1139544311153000629),(1249,1950089428668301334),(1251,34156139369260889183813712),(1253,1950088878576943126),(1254,869297544769020057),(1255,75264229273503114548084790),(1256,132506721984657),(1257,8486331036855090659496),(1258,72846340947973834312057026),(1259,136904701657257),(1260,10551929453568162258970),(1261,623996742166823858302160109778),(1262,1139544858761240749),(1263,2515308503280075497729613917339700),(1264,1139544311555596466),(1265,1139516821147566234),(1266,1089975025887764626),(1268,76473450479740094625972418),(1269,1396214294534086678),(1270,12987052816778924843040),(1271,846779546028187787),(1272,1058449279075721355),(1274,1058452027854921882),(1275,1094477526137757862),(1276,623997044361371742119478616244),(1277,1121502422705299632),(1278,1139544862318362829),(1279,132506923581645),(1280,455617245211614282398937907231),(1281,136904701657289),(1282,9187505488733100589209),(1283,1121502421899804825),(1285,1121523865061171353),(1286,11806479192865622130720),(1287,1139547610493149365),(1288,1139539913106481325),(1289,1139547609687875765),(1291,8929070911221921120426),(1292,842273746773524627),(1293,1121529912375042229),(1294,842273747780214938),(1295,100061598179351),(1296,1121523865061089449),(1298,9335174030111171870889),(1301,1121523863249158325),(1303,8966176069101918019757),(1304,1139544862049927341),(1305,10551785325185745502233),(1307,1094478076094898330),(1308,1121529911972421813),(1309,1139544862318100653),(1310,138551015956659),(1312,76473745663680668939780273),(1314,9799082030),(1316,1139544861915447469),(1320,134702725243034),(1321,116009685147786),(1322,34156139337732940059901969),(1324,1288077325875019807),(1325,1135039055009685597),(1326,1121502422705299616),(1328,1121528813937426601),(1329,133604757094517),(1330,132506655146185),(1331,1094477525197996179),(1333,238046415151126),(1334,3579082729846030458902),(1335,57128644878783260614418486),(1336,128655075008566),(1337,129758144094347),(1339,1058448728716075162),(1340,1134986277444886544),(1341,995398333932773533),(1343,4464548965583463874585),(1349,133605831155925),(1351,1058449279075868826),(1352,133056679428266),(1353,1094503917571219669),(1354,14564352146),(1355,1139544860908757171),(1356,1094478076094881962),(1357,1094478076094660755),(1359,128108541165735),(1362,1121529913046163637),(1363,1040428282691272873),(1364,103366643761299),(1365,132506990387373),(1366,1288079523354763293),(1370,1103514961828012178),(1371,69823804556050088738611222),(1372,873796744135196810),(1373,7158165463547868733606),(1374,132503836156077),(1376,873796744135131270),(1377,8966135548799832473746),(1378,16616688737389691836617105506075492358),(1379,1040432681274695830),(1380,684600475714592801),(1381,127008157278374),(1383,1139544860371943580),(1384,15369437304),(1385,279794095952418218034696757270),(1386,1445686270402904102),(1387,1035927976296177703),(1389,1139547611231699156),(1390,9335174031210683580598),(1391,9187577560622870315190),(1392,12617969311018801094687),(1393,12886081569),(1394,12987070831177165439005),(1396,3209985700644520198175),(1397,8929021365024385925136),(1399,73147133340642768407642226),(1400,564559297937638673671957897362),(1402,8412526042313250930856),(1403,98967590600734),(1404,136355683172443),(1406,7158183480145401471146),(1407,7158183480145401471149),(1408,56826413414915840278855710),(1409,9335169527061300076717),(1410,9335169527061367193780),(1412,864790096045736000),(1413,16241918016),(1414,76171477315281164759933111),(1415,102816283992218),(1418,1094503917638443174),(1419,102816753819818),(1420,101716571013289),(1421,76473487157030168680571050),(1422,14832787602),(1423,139104395583661),(1424,1139539913509134509),(1426,1139543212648366256),(1427,8892141388229699272872),(1430,1139547611231781052),(1431,284755528881373903497283764246),(1432,9335151511563211866284),(1433,626471413208682846405227020459),(1435,1139513522210095274),(1436,129207784399023),(1438,1058448729185837225),(1439,1121502421899878560),(1440,1099011912359174291),(1441,36574175493945280184918033),(1443,129207784398987),(1444,139103993176234),(1445,128655344107691),(1447,111225640025577860217970735),(1449,134705611301043),(1451,1139516821147680944),(1452,942110),(1453,1982494),(1455,1139547610761617589),(1457,1916958),(1458,1139547611097038878),(1459,136905372410025),(1460,9335174003719671251113),(1461,136905574195369),(1463,1139544862318485692),(1464,1523742),(1466,2064470),(1467,1094503917571219657),(1468,9187573052624927580329),(1469,9187564022332975931565),(1470,869297544030929050),(1471,74959009283906837427200087),(1472,1121523865061171383),(1473,125906430140503),(1474,10201538649),(1475,16644243545),(1476,1121502422637977753),(1477,869295345141883040),(1478,1139516820946280621),(1479,96768768655499),(1480,8929061902373466046630),(1481,869298643206905886),(1482,1085473625149415454),(1483,1121502422503882782),(1484,136905372336297),(1485,100065758928919),(1486,16711983256),(1488,9298276039463032750258),(1489,74960522106096258035064984),(1490,14564303000),(1491,869298094457921712),(1492,564558995521729838427049132200),(1493,851281496925184150),(1494,7121276478999942758446),(1495,16175112368),(1496,101167352037511),(1497,75264635363083714307678358),(1499,9150675058121249792105),(1501,1116991675178483832),(1503,139104395591853),(1504,85772310077578),(1505,995384038738034832),(1506,96218073235608),(1508,68915893012529460567990440),(1509,846779546229465235),(1511,70729281732942006387622062),(1512,6789226075723660451986),(1513,9335137998014611202235),(1514,139104396075184),(1518,73450729886136926427553966),(1519,76171477310752275358351477),(1520,124806650757288),(1521,8412557571359201657000),(1522,869297544769167533),(1523,8670843516337842946223),(1524,12987016787981905428497),(1525,102816284008587),(1527,1589818500908843039),(1528,8412526040113757782171),(1529,68915893003520062491336849),(1530,1094478076094898346),(1531,842270998262898835),(1532,842274297670353043),(1533,1094477526137757831),(1534,76473708734137883092770989),(1535,12349530247),(1536,16242262107),(1537,828762948696760467),(1539,1040432681274720431),(1540,29319808829410534100279318),(1542,132506654875817),(1543,8671010152272834715817),(1544,2064414),(1545,106115557187614),(1546,8375664084311025746090),(1547,1121521114201645228),(1548,1139513522210095258),(1551,623995229164649726271867469996),(1553,1139516821147631786),(1554,1288115259294613535),(1555,136905372475561),(1556,98967590600800),(1557,79167052046361),(1559,1139544861982597307),(1562,31131869213123432084135958),(1563,9150620988537844391975),(1565,11437373169657520111647),(1566,1139544311555645621),(1567,11806425149670160719904),(1569,626468993438280442822187745312),(1570,11806208974138932191257),(1571,307037240588872625725987373084),(1572,1121502422369714342),(1576,16711983320),(1577,56826413437437686773571754),(1578,869298093786661009),(1579,157783140196394),(1582,127558852485289),(1583,810745251450986582),(1586,344407131318337374136675836155846715506719),(1588,1085466478122491990),(1590,133605830836370),(1591,106115020071065),(1593,1121529912375124149),(1594,1085473625216540847),(1595,794833976715789493584905240608),(1596,132504641470633),(1597,62128178995217),(1598,1139543211708489904),(1600,15237276345301798739990),(1602,1288061931168718877),(1603,1139547611231649980),(1605,9335174031210683621558),(1607,16241369174),(1608,1121498024323154006),(1609,15772033197),(1611,15704498262),(1612,53332085841953),(1613,139104060121269),(1614,7158165463547868733609),(1616,1139543212647915689),(1617,1139544311555612853),(1618,9335147005214604058805),(1619,6973162020229423120416),(1621,8966180598543021482157),(1623,103916131229862),(1624,1085497264984948905),(1625,73146875104243433854066857),(1626,616566985941803192001534238888),(1628,1094478076094898203),(1629,68915671624570731414888598),(1630,16913006656),(1633,16912613392),(1634,9664159760),(1635,8357145076113027251948350610014240),(1636,12483739702),(1640,2064570),(1643,1950106471098482719),(1645,309514329519489523861447499805),(1646,1085494519024451751),(1647,6308998163284021731350),(1651,5132066197312469189003489245921297),(1654,139104395673776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52412082df03b5 0xb3c088834f069a 0x13ac598410f862e 0xcbc352411b82de) (w 0x3120edc5290e6a 0x524621864b042e 0xc5c5ab8351053e 0xffc19d40c587c6)) (q (w 0x3140f882310dee 0xf8c0ed869b024a 0x2d8c138817d0c7a 0x55408d8151030e) (w 0xc5c45c80ab021e 0x2ae00d81d9000a 0xc5c2b585f506c1 0x2fe05f87ac818b))) (q (q (w 0x1400d80c50156 0x2ae085801b83b2 0x147c13687b10555 0x2e2430680c58dfe) (w 0x542087cc6f028a 0x2dd208dc2ad0c1a 0x240c08d81db8006 0x140ec801b059e)) (q (w 0x128428f833a841f 0xa8e09b84091822 0x43c10782ab96ea 0x140ec83070036) (w 0x83e28f87b0821f 0x2ac00d8c930189 0x7645c4830d18de 0x7bc0a840ab800a)))) (q (q (q (w 0x240c1568a07069e 0xe9411f4307859e 0x1af43cc87a5061b 0xc199c6490d32) (w 0x315219dc11d0292 0xa8c062833d8626 0x43c19d8307055a 0x140ec80ab0036)) (q (w 0x1f2a055c01b16ea 0x2ac467410f8a3e 0x85c673401b8036 0x1edc32587b90157) (w 0x2dc4632852d0a4e 0xb2c4de81370c7a 0x1400d86ed061e 0x8e467641d98b96))) (q (q (w 0x2512151c0050036 0xbfe2e5852d05fe 0x36c1f183a50da1 0x1edc50f87bb0c96) (w 0x2dc417f87470d36 0x4dc2e581d90546 0x6c18782cb137a 0x2b439c41d9800a)) (q (w 0x982151c52500ee 0xa8c130c64b074a 0xc5c09b81b716b6 0x44450583dd02f2) (w 0x2d5c1068317137a 0x2d8c0d18b5a836f 0x1b24366828508ba 0xe9432d41a3826e))))) (q (q (q (q (w 0x296403b82fd07c6 0x4dc4a2853d015a 0x1eda151c63d0346 0x98618b813704c2) (w 0x1a643d2830d0c91 0x6dc0d182610546 0x2d5c10682390366 0x4dc31e81d9062e)) (q (w 0x6c18782cb137a 0x8e45ea41a3800a 0x1f0c2958748836f 0xb2c11c81b716ae) (w 0x1f1c4d787c2836f 0x6ec3e085250a52 0x1eb447e81fd02fe 0x27642bf859b015a))) (q (q (w 0x1f143fe879b0d82 0x23e434e8121036e 0x68c39686c10c9a 0xc3c165863d137a) (w 0xcd20d1c0050036 0xd4c1a6814503b6 0xb2c0b4816b0472 0x7665c48cd0836f)) (q (w 0x17cc1d2883901a1 0xf740d084251986 0xd3c0d881b31416 0xb2c6688003167e) (w 0x76420481371822 0x3465ba830f036e 0x34415589cd19a1 0x6c18782cb0c7a)))) (q (q (q (w 0xcd200dc1a3000a 0xd4c1a681450006 0x68c00d88ce81a3 0x241418b887c8037) (w 0x68e15d8b7116b6 0x6de19483250329 0x766002823511cd 0x2f8c05888c901e1)) (q (w 0x8cc0ec89051976 0x26f41b881b7069a 0x3c6002801b0576 0x239a088c11102a9) (w 0x152408884f517ea 0xaec4de8371036e 0x7c41b081e705be 0x524078834d0482))) (q (q (w 0x26f41b881b7069e 0x3c6002801b0576 0x8e415d8b5719d9 0x44600280f10036) (w 0x1d5432080ab0ea5 0x3092055c5250a5a 0x192c0ecc4211052 0xf7405587470f6e)) (q (w 0x2ae09b816b029e 0x69c5c080c10535 0xc5c5ab834f0366 0xc3c15d89bd0156) (w 0x1a4418687528157 0x7620edc52d0c82 0x1edc3dd864b07c6 0x76609b81db0e8e)))))) (q (q (q (q (q (w 0xa6c57c80990125 0x21f410681a704c2 0x764482831716ae 0xc3c09b81a30156) (w 0x6c07882bb137a 0xccc31e8111000a 0x3c418781370222 0x1400d82bb137a)) (q (w 0x8e45ab87508127 0x27dc3a440ab8576 0x5dc292852d0f8e 0x2ac3e287fd03fe) (w 0x484556857f0b36 0x1eb4078830f0c9a 0xaec4de869d0d82 0x24c38780050036))) (q (q (w 0x2ae5c9834e8127 0x652001c0030235 0xc9c078c6ff041e 0x44615d8c6f133a) (w 0x46c5bd8be30bf1 0x44415d890319a2 0x5cc0b880c48237 0x46c6688b750006)) (q (w 0x24c002801b0222 0x3160498cd08007 0x3c208dc0991755 0xd4c15689190462) (w 0x44400180c50676 0x24c002801b0576 0xa5c51e8cd08007 0x5ac15d80d1034e)))) (q (q (q (w 0x6c0018b7502d2 0xd32001c093000a 0xc46740058466 0x7842a540038126) (w 0x1d52049c4f10037 0x19aa062c5250a5a 0x19a2068c1310256 0x44633980f18a5a)) (q (w 0x3143a385270f71 0x4c409f8660818b 0x138c0f08c868243 0x19cc29286808347) (w 0x2841f2807683b3 0x19ac068875f03b7 0x7d400187610d6e 0x1edc415884c841f))) (q (q (w 0x5e41f281db0c96 0x8d40508178846b 0x7640fa80030346 0x12ec1a781a3028e) (w 0xcac0fa8003057a 0x8dc15984ae846b 0xd441a78bf50462 0x98619581470b96)) (q (w 0x127c27589470b45 0xffc3d2854d0a96 0x1d12151c425109a 0x20e442881171972) (w 0x98432482a30be6 0x545f0829484c3 0x8c411b82b3052b 0xa8e0a38351069e))))) (q (q (q (q (w 0xe8c1c683b9188d 0x20042f48429084a 0x28432588bb0232 0x2c37342ab8ef2) (w 0xacc156c0150022 0xd441a78231046e 0x1ec43dd82ab028e 0x982155c0ef03b6)) (q (w 0x21dc3cf87990656 0xcac29782ab0f32 0x9860fa8003170e 0xa6427581a90521) (w 0x2fd45fe80ed053a 0x44433e809904ae 0x2e1c195852900ee 0xc33886730cf2))) (q (q (w 0x8d413081d903ea 0x2d6a03bc1f50006 0x68e19582bd0346 0x1b140e4c1c916c5) (w 0x1b34364828508ba 0xd3415a8b94846b 0x2e545df8af684c3 0x8d413082b30572)) (q (w 0x68c19586c30546 0x2d6c0fa800300ee 0x8c4331407780ee 0x68e097812b0c66) (w 0x2bdc5b88bfd16c5 0x6bc15982bd0346 0x1dc08e8351069e 0x1de0fa80030656)))) (q (q (q (w 0x8d63a7852d0f65 0x62423689991721 0x8c4049819484c3 0x27ec1a7814b046e) (w 0x1eec60486aa8127 0x1edc22e8234850b 0x9bc22d88651032 0x149c21283b90822)) (q (w 0x17a41be80c511ce 0x17dc36887851026 0xb9406d857d1002 0x1de43d7869b0e8e) (w 0x14bc088828503b6 0xa8e050811084df 0x9be5c385cb04de 0xbcc4648bc10531))) (q (q (w 0xd341a7814b17e6 0x55412b802e8557 0xbe1b882851886 0xa1633985290cf9) (w 0xbc14280a1030d 0xacc15c815117fa 0x9bc18b82ab053e 0x12d2017c371170e)) (q (w 0x122c22682e703ee 0x151c22d82450856 0x266443381e109a2 0x16d42ff890909c6) (w 0x15f42bf80c5074e 0x36c17287850af6 0x76c34d87470f6e 0xa8c0fa80030222))))))) (q (q (q (q (q (q (w 0x172c0fa8003046a 0x6dc0a7826107ba 0xdc417d8317064a 0x1dc01782bd0976) (w 0xaf404981f50006 0xdc40fa8003005e 0xae45f8402f80ee 0x95c15582f30566)) (q (w 0x2d8c5ad8c13145e 0x7d4001802f16e2 0x197a017c07706e2 0x1a1a049c12b024a) (w 0x24e0498661026a 0x7d40018077005e 0x15e3e88056805f 0x3152017c02f041d))) (q (q (w 0x1ec41564077828e 0x53e15b898881b7 0x1920dbc4af1845 0x7b444540658ca2) (w 0x9ec0ca41f7935e 0x2e044818233196a 0x1c043cc420f9356 0x296a137c6bf0ce6)) (q (w 0xa8e2128a790842 0x2f8c50e80e701b1 0xa8c11980db01b3 0x1e6415583e5028e) (w 0xd3c3d8877b0ce6 0x36437f42ad869a 0x2e1a06cc7dd0f2e 0x101421283dd041e)))) (q (q (q (w 0x3661a6823301b2 0x83e34283e50f55 0x13e41b38bff02b5 0x95412b80e91356) (w 0x23041c583dd170e 0x36416f82410546 0xab41a6834f0296 0x3660fa800319a2)) (q (w 0xaac2128b830f3d 0xab406c8147129e 0x33440fa8003069e 0x8cc4a984c281b3) (w 0x1dc08c82a30afa 0x36c3dd87990142 0x2e1c21284090ce6 0x1eaa03bc1f50006))) (q (q (w 0x1dc202868503b6 0xaf46088b87084a 0xc06c829f0566 0xc137407783ea) (w 0x2f4414c40d983ea 0xa8e50e824901ce 0x168c5ca87010cc5 0x45c47142338466)) (q (w 0x904460838b01aa 0xc0a582a30466 0x1bc43cf423383ea 0xaac36186790d42) (w 0xd3406c8233028e 0x20e40fa8003069e 0x19cc20f879881b3 0x2c345ef89608467))))) (q (q (q (q (w 0x198c5f08bbb0b46 0x95c60042a3853e 0x45c06a82f313ea 0xaf460882330546) (w 0x20e440980d90566 0xc03b85f30bd6 0x9b203bccd103ea 0xae41a681a713ee)) (q (w 0x18da03bccd100ee 0x198457b813d0462 0xd4415982b90346 0xc03b811d069e) (w 0x146c3ea407783ea 0x1bfc5f084471302 0x33441888313032a 0x146c30740d980ee))) (q (q (w 0x1bfc5f08b0d0347 0xacc15e8cd10626 0x2cfa06cc07701b2 0xd4a119c237028e) (w 0x3342151c237028e 0x27e2155c077062a 0x5ac0d381b313ee 0xf9453642ad8572)) (q (w 0xc33987990142 0x83a15ac40903ea 0x1bc435642e58a3e 0x20e428f86850f56) (w 0xad417284250be6 0x304c0fa80030812 0x5a40b582ab066a 0x198203bc07701b2)))) (q (q (q (w 0x18ca155c12f027a 0xaae15586370256 0xae403b80930546 0x1de0fa800301b2) (w 0x25206cc2b910f1 0x256083810d07a6 0x34433581db0ec1 0xc01780770d6e)) (q (w 0xbc03b875f03ea 0x1de568860a805f 0xfd2083c60b11ad 0x266445f8a8b08ea) (w 0xad60138978821b 0x307a173c1470ab5 0x9245e742fd8566 0xc540a3834a8493))) (q (q (w 0x16194800485ff 0x2922183c9dd1661 0x138c437430d8652 0x274c0d3834c8667) (w 0x13d4186433b852e 0x31221a5c3290936 0x9020abc01502ae 0x3743a3424183e2)) (q (w 0x85c2f7435f8d22 0xdbe0d9845486c3 0xdfe307851b0dfd 0xba1c1c85b03f9) (w 0xa0c1ac43898672 0xe6074803886b3 0x2f2a1a5c16f0695 0xb04130438b8106)))))) (q (q (q (q (q (w 0xe4e21784d084c3 0x10ea130c16b04c1 0x4e42c7439b975e 0x496092823e873f) (w 0x8fe32584070c69 0x6da1d1c1ed095d 0x79c0ea41b78c16 0xeae66286408753)) (q (w 0x19ca1d7c35b09a1 0x49e35f864b024e 0x1dc005801102ad 0x13f418882ad02ea) (w 0x1de0f782bd1206 0x19f20abc31305f9 0x23420bac7a307d2 0xf8c3a442ad8306))) (q (q (w 0xd9457e42fd8e8a 0xcb436043b7839a 0x2c9a09bc1370c9a 0x36431e822f12ea) (w 0xc9e193859e81b3 0x194a196c11f0d39 0x32ca1e7c7e1042e 0xc945d343d382d6)) (q (w 0xf865a5820a87bf 0xd4a1f5c2fd0ead 0x4bc21043ed844e 0xa5c10182f087e3) (w 0x10460e084ae881b 0x1b7a206cbe30819 0x48435b4419855e 0x14c4466441b81a2)))) (q (q (q (w 0x25bc50c441f8a66 0x10b612b8bea8847 0xbe417981bb194d 0xbcc12a8158886f) (w 0x20241a0443b85ea 0x23c0a180c8887b 0x80610086b6811f 0xbe60e6825505f1)) (q (w 0x111c50c8183095d 0x11464c98981010a 0x1a1a048c0910ec1 0x4e610081390262) (w 0x16ea100c3210875 0x2222229c6dd0262 0x14b43db44638262 0x95421144678ea6))) (q (q (w 0x8ac0c1820a8847 0x22e045870688f3 0x12aa23fc27b152d 0x4fc3194495810e) (w 0x118c5b841418282 0x110c22284bc88c7 0x210c10a888e8887 0xd661ac8600892f)) (q (w 0x12861e383d109ad 0xd741ad80171585 0xc2e1858722894b 0xaac33a8c2b0d81) (w 0x1f0c098876a8557 0x1afc09887608953 0x12d625486c68957 0x1a6a25dc3230bf5))))) (q (q (q (q (w 0x1ada263c6bf0246 0x132e349866b023e 0x1d82269c1290cbd 0xaa455b44d79592) (w 0x311404f880489e7 0x19d409d864c89eb 0x12ac3d641418282 0x13fe25d8c2889f3)) (q (w 0x134a280cc5112cd 0xb2c1f644d38246 0x1a7409186c08a07 0x452091c1390ec6) (w 0xda42ea4139913a 0x4744ac82aa8a0b 0x198409986868a1f 0x182a265c4cb09a6))) (q (q (w 0x1a32269c2510382 0x134c179451b93de 0x1340ea44d385ea 0x39c0ac40498092) (w 0x1365fa8a37008e 0xbc2293c0e702b9 0x146c42a80e702b2 0x3a4293451b93de)) (q (w 0xe601c801081d3 0xcfc10682fb15f9 0x14ae1cb88d28a4f 0x16fa298c2a70de5) (w 0x1174298453b8ae2 0x149c1a145318b7e 0x14f6538872a8a4f 0x23541178aff0be9)))) (q (q (q (w 0x89c305454f862e 0x7346118afd04a2 0x29022a9c3171172 0x2f840834557835e) (w 0x28dc0238bf4820f 0x2f8c58b82988ab7 0x2c6414d42918522 0x2ae22b4c2910306)) (q (w 0xd741d7457984aa 0x160e4e58604875f 0xd665cd83590d65 0xf1c28b896509a9) (w 0x228c1ed458589ca 0x162e4e185e28b0f 0x1caa2c7ca9f0415 0x30d43d04593937e))) (q (q (w 0x285a2cfc6bd0e52 0x16c65ab8317058e 0x16c416388b90821 0x10465ab831716d2) (w 0x4622d8cc770685 0x3c05945b398ae 0x4c436545b5800e 0xee403c85c88b73)) (q (w 0x210c29d80b880f3 0x78c00e80c68a77 0x1a408b80750076 0x76135811900ce) (w 0xf4010819f1589 0x45c0ff81fd00ea 0x9ac41c85650232 0x10ca010c3430682)))))))) (q (q (q (q (q (q (q (w 0x127c555403b8e32 0x1a6277845e80cf 0x1d638c81f11335 0xc02010c5c50041) (w 0x183a063c5c50aca 0x25820cfc2cb058a 0x200440985bd1276 0x22f20f1c2af0afa)) (q (w 0xe744ef43018b7a 0x118420f83c104e6 0x142c2838429084a 0x16fc2e1881310ea) (w 0x85415788430a76 0x13842d2824684e7 0x8545ea87f08783 0x107e0aa826d041a))) (q (q (w 0x7f2230c12b0d95 0x76c34044e1842e 0x1f1c00184ef8f4e 0xa5c2bc829a8a77) (w 0x2f8c59b45658306 0x1b2a2d2c7d50c1e 0x1dbc17d809910d6 0x1594106822711e6)) (q (w 0x15a42d282ad1632 0x15a60e6878f0faa 0x1b2a2e3c49b11a5 0x89c32c876f025a) (w 0x16942b482ad0452 0x9b40aa81cd0b8e 0x16c0ad412d818a 0x9545fb415b80ba)))) (q (q (q (w 0x15a626d8714855b 0xbc3b145c787ae 0x172613e854a805f 0x1b322e7c4f10a2e) (w 0x7a425745d196ca 0x174e28b827d130e 0xf5a2eacb17142d 0x162e0bf80a30b16)) (q (w 0x1c8a2ebc46501ad 0xc2a2ecc66b0146 0x289421a430b85aa 0x10d623888df0e22) (w 0x2c24e8a031121 0x1c645f080150022 0x10d422384f100ea 0x117c034846501ae))) (q (q (w 0x1d6291860e80d3 0x127c5b384f1072a 0x219425e85190a26 0x235c03a443591be) (w 0x2f84305839500eb 0x11c4221849f0926 0x1d42f8445f886a 0x2c30584af1272)) (q (w 0x110c5f080150022 0x55203ac43508e2 0x2cb42198939165a 0x1d403384c103ce) (w 0x12840aa406788be 0x105c2498acf0862 0x11bc2218a1316be 0x145c13e8275086a))))) (q (q (q (q (w 0x1d6062806709e2 0x321c2c28417159d 0x145c13e82b700ea 0x11c403384f1131e) (w 0x1a4221843508de 0x1dec292878e80cf 0x19c1ae836715b6 0x1a61128afe80cf)) (q (w 0x327203ac12909e9 0x73429343678582 0xfa405083d6886b 0x95c60180a68887) (w 0xa0413b84d4814f 0x117e15c85b684ef 0x2f9422f840d0699 0x28ca206c1730622))) (q (q (w 0x2ab43cc446f81ba 0x19c409a879a8943 0x1e6a09ac6990596 0x1af227ac75f1932) (w 0xb14338879b0256 0x172c08e8311069e 0xd4c18a81348a47 0x148c2d1823706a2)) (q (w 0x13d408e85cb067a 0x1e6c09786bc826b 0x1e9a09ac1350c92 0x1ea4332889514c6) (w 0xa7c16883dd152a 0x1eac09a80c90196 0x1d7c2d18033004e 0xc8418c80ff05d6)))) (q (q (q (w 0x39c17d8315063a 0x101421240338186 0x3fe16589cc8197 0x45a019c0fb0065) (w 0x16400140fb901e 0x16f42f4883a85d7 0x10162be88011026 0x28aa18ac31505e9)) (q (w 0xc7c59644f584fa 0x1236245848d0f56 0xa7c24685610685 0x144c28b85a308b6) (w 0x19c2246c135130e 0xa94477451385d6 0x252291c67106b2 0x88457e40498092))) (q (q (w 0x5ea04ac1c10626 0xc4c2d1417b858e 0x71c4d745858622 0x177600183f48b6f) (w 0x17860e088030a4d 0x2cc42f5c51d0f55 0x1e8c273816f095a 0x17be2e58aa5085e)) (q (w 0x1e8c2f7831b0bd5 0x17ae2e58aa5085e 0x275c2d181f31955 0x17be2f58187085e) (w 0x14743d584e31661 0x10bc4eb45f78f46 0x17bc0b484ad0bee 0x17e664b87aa8bef)))))) (q (q (q (q (q (w 0x1af41ac88a91465 0x91434c86710e52 0xa7c16780fd01aa 0xd341a882f505e2) (w 0x138c643830710c2 0x172c3d1851d0f56 0x17dc2d185ef095a 0x168c2e585b70bd6)) (q (w 0x782183c5eb0bee 0x1ddc2fdc8bf140a 0xb4a2fec4e30f3e 0xe5c2fe848d140a) (w 0x1eac2718c87165a 0x8542db87a30a3a 0x172c38583070ebe 0x168c2f7879f0eee))) (q (q (w 0x17e2183c5eb0bee 0x22dc0f888d9165a 0xc1c26987cf0382 0x17ac2f785f70b46) (w 0xc1e2e5879f0eee 0x2d5a22bc1b508ad 0x30f42d1802b04ba 0xed212ec42f1642)) (q (w 0xa840f5448d8112 0x9745ba41eb84a2 0x19c41ac827284bb 0x1e743cd8003170e) (w 0x4d438587a90eea 0xc1c262825d0ebe 0xeda12ec5cb030e 0x9ce0f98b2103e2)))) (q (q (q (w 0x168c0c2836f154d 0x9740e688d904e6 0x172c0c3842f03d6 0x2ce42e5425d895a) (w 0x117463d89a884e7 0x1d7c09a87a9115a 0x61a183c75f043e 0x664105427384e6)) (q (w 0xdbe64984308333 0x944178831b16e9 0x168a1dbc5cb039a 0xcc338436f86de) (w 0xbec19b86bd00ea 0x133453b82f101aa 0x1d7c18389990a2a 0x5a458c82270366))) (q (q (w 0xedc62f864906de 0x10c40e687a10e52 0xce2e5825d04e6 0x22b43d485310a4d) (w 0x1eac2a983330ebe 0x1ca409a87770922 0x6a40bb87a1095a 0xcc0cc81690416)) (q (w 0x172c1398431039a 0x31cc3d3403384ba 0x4241ee8b870a4a 0x51c0a4869906b2) (w 0x8c42d18585069e 0x1d62e586bd046e 0x172c03a8b5701f1 0x3e650288be80eb))))) (q (q (q (q (w 0x1d7c24b82a50a25 0x1c2c394817f026a 0x1e6c03a879884e7 0x1282139c27300eb) (w 0x5fc0ff859d0ac6 0x1c2c1398649042e 0xc1e35e8729026a 0x125c46d8c7b0039)) (q (w 0xc1c34c89cd0ebe 0x172c35e859f06b2 0x4d43ba86e10f3a 0x16742b1856d0892) (w 0x9cc324821703fe 0x76385872902fe 0x743d0825d191d 0x1fc10e83f084e7))) (q (q (w 0xbcc43a825f0f36 0x35404c83590b3a 0xe0c2d984e10362 0xb7c50b81bb007e) (w 0x9cc3d58b57062e 0x1e7c09a8649042e 0x97435e870b095a 0x1d400e87a10b96)) (q (w 0x1ca409a8522803b 0x1d610a80030d7a 0x76385801d0ebe 0x243a03ac0750e15) (w 0x27d434c84af028e 0x35406e89e31242 0xcf20d8c3170f3e 0x12210ec48f0292)))) (q (q (q (w 0x248454d8699028e 0x35406e81b113c6 0x9743d0817f0272 0xa7c3858729026a) (w 0x1d7c10e8359062e 0x172c00e852f00ea 0x6ec2ea404990ee 0x4d42cf85b304ba)) (q (w 0x1d43af8317003a 0x1c2c32482170b96 0x17540f68b048363 0x204c4b4830c843b) (w 0x7fc29485990f46 0x9743d0817f08ba 0xb1424787a9043a 0x85c0d88359059e))) (q (q (w 0x1c2c39480490c92 0xc5c297801d053e 0x1e642e580750ebe 0x7c459685d4803b) (w 0x7435e404983ce 0xcc3d3401d96ea 0x1c2200ec15f003a 0x17443940339552)) (q (w 0x268c2a440758396 0x73449c415f8636 0x83422d88168363 0x22b410ec4c1097a) (w 0x4d42d184f10f52 0x124c2a484db0ebe 0x168c18d801d0f4a 0x113c2df425d8b96))))))) (q (q (q (q (q (q (w 0x2484249861084e7 0xd32183cc9b162e 0x168c18b8239122e 0x8e600e87a50b96) (w 0x1a400280031221 0x1bb42e583170eee 0x2c72186c01d0f4a 0xcf64aa84d51682)) (q (w 0xc3411c825109d6 0x8e62e58179062e 0x2d041288b1d09a9 0x31a403a8afc861b) (w 0x1ddc2a58b41061a 0x127463c837480eb 0x13ac63484e90f3e 0x168c63484c10eee))) (q (q (w 0x172c0bc807509d6 0xf2203ac01d0f4a 0x163c218837505d2 0x1ddc261846908e6) (w 0xc6c63481790f3e 0x27f400e87a50b96 0x31f400e87a5127e 0x1e942e5831b18d2)) (q (w 0x9cc19f436f803a 0x150c3d488ad097e 0x31a41b784db09c6 0x1d417d831b0b46) (w 0x743d281350b96 0x1d611c875f02f2 0x130a09ac1350439 0x124c0c3421d841a)))) (q (q (q (w 0x1ea4456813504e7 0x743d284db09c6 0xdbe11c875f02f2 0x1ea2139c2730a91) (w 0x29fc33843b796d6 0xbec1ff879b0006 0xf2449f81868793 0x1d7c00e87a504e6)) (q (w 0x743d283b70472 0x61e03a85a306de 0x97460c861105e1 0x61c0b582510636) (w 0x1d411c85cb02f2 0x136424a83b480eb 0x1ea44568134830f 0x127c51d8b2d09b6))) (q (q (w 0x743d28075063e 0x8e43af85cb02f2 0x1d61e3848c803b 0x10c200ec01d16e9) (w 0x235209ac2f1039a 0x6bc01f4179858a 0xcfa01fc351069e 0x10c2bc4239900a)) (q (w 0x294c218899284bb 0x72c0e689f7031e 0xb16263876084e7 0xdbe3ab82a70e7d) (w 0xd4a068c0d10ec5 0x1de15e8a5d00ee 0x10321dacbc91751 0xc4c62943b78566))))) (q (q (q (q (w 0xf265f282210382 0x10363fb83e30f4d 0x250a0e7c1cf0911 0xa9409c82e305c2) (w 0x9fc30742e3813e 0x113e1a8834f035e 0x36a234cca117a9 0x2ad2239c60f0a4a)) (q (w 0x1246617848d8712 0x1276152809f11dd 0x127e2a589a3142d 0x86c1ce83a1077d) (w 0x3d421a8341084a 0x15dc2de85e90fe2 0x2ab42bd880108d2 0x1aa4203812501ba))) (q (q (w 0x183c17d83210336 0x9b40968a11093e 0x1e3c3e9878d0dea 0x3140aa81cd0f72) (w 0x3ea07ac7c70262 0x1ce406a820d054e 0x169417a8be70fee 0x5ac0b7831b1426)) (q (w 0x7343c7826d01ea 0x1f1c09880c502aa 0x12dc3f840f58d96 0x1ee207dc48b0926) (w 0x1b2c09880f50a76 0x3ec13640f58f8e 0x45c5ad40fb82aa 0x184c43a842707f6)))) (q (q (q (w 0x1bdc3e387b901f6 0xc5c4aa844f023a 0x55407a8b0b1422 0x2d6a092c0c504da) (w 0xe9432c814909de 0x1f1c3dc81250263 0x113c08e8bd30fe2 0x2c2c508831712aa)) (q (w 0x314136815501ea 0x242409884b6824b 0x1f1c3dc81250afe 0x2f4c3f886f70916) (w 0xc5c4aa844f023a 0x55407a8b0b1422 0x1962092c0c504da 0x101c1d286a9028e))) (q (q (w 0x1fdc1f7881f1046 0x9fc0ec860f16d2 0x8341a6829f033e 0x136c227811d024a) (w 0x2f4c4aa8a110fe2 0x31407a8b0b062e 0x1f1c3dc815504da 0x49629d8b5a81eb)) (q (w 0x1e3c062831717ce 0x4c60aa826d0f72 0x2c2c20f80590e35 0x1fc41d286590262) (w 0x1f1c0aa826d17aa 0x2a9c2194131841a 0xc7c2a2860f090a 0x1e3c0e68be70636)))))) (q (q (q (q (q (w 0x271c22a8bb6828f 0xfbc24584810fe2 0x6a43fb8b05164a 0xffc0b58b69036a) (w 0x71c0cf81d90262 0xd343e383890baa 0x18f420f8b0b062e 0x9b40aa80f5028e)) (q (w 0x1b2a10dc0c5041a 0x248407e86a908de 0x83418b8351069a 0xe8410d860e8743) (w 0x17540e3819f03b2 0xc5c1a683890e72 0x51c31e841f1616 0x4c421385f31072))) (q (q (w 0x55413680c5041a 0x3d41ff87c70f72 0x17b448480fa8263 0x3d41ff87c7084e) (w 0x4943dc40fb8262 0x9b407a8147024b 0x10920cfc155018a 0x86e2e18875081a)) (q (w 0x1fc41d2806f0cb1 0x57c1a7849301f6 0x1f1c0aa8a170baa 0x2c2c1368317033e) (w 0x2bbc38d43a1818a 0x2aa41d083891202 0x2c2c18b819f0f8e 0x4921d0c26d018a)))) (q (q (q (w 0x3140aa83a1039a 0xa9c09687388743 0xffc3e3821b0686 0x1fdc1d0813101ea) (w 0x16432c421b824a 0x170c43a812517d2 0x1f1c1d081310682 0xea098c0f507fe)) (q (w 0x4c43f881b10926 0x4940aa826d018a 0x57c239403b8436 0x9b4249822b044a) (w 0x4c60628155039a 0x3ec1d28a450cb1 0x2aa409887f111a6 0x7d40e6803b05f6))) (q (q (w 0x1f1c0aa80c5024a 0x11840ec403b833e 0x3ee01d87c70006 0x49609f813d15d5) (w 0x4f618b82b1142d 0x1a0409e85b91615 0x7340a3812d024a 0x3d401d811d01f6)) (q (w 0x55413680c50f8e 0x1eb419c84aa8077 0x175207ac03b0a4a 0x2c2c18b834f0576) (w 0x734136811d01ea 0x1eb207ac0c502aa 0x57c1ff848b14aa 0x8b4578864b08fe))))) (q (q (q (q (w 0x2f9c55487b7041a 0x1ec418b8c230a9e 0x107207dc1cd0ef6 0x15242c483d101de) (w 0x12e424581e5034a 0x2fa42f68909096e 0xe9416d83ff0a56 0x97414d412584d6)) (q (w 0x152c1218ab5034e 0xd0414f81251422 0x8641d28c770b62 0x3ec58586e50f5e) (w 0xbc4547826d01ea 0x1edc10681cd1552 0x1dec0aa8be70262 0x18401d8525018a))) (q (q (w 0x49601d85250f5a 0x50c44280270191 0x31416d8505006e 0x34a01bc03b0a4a) (w 0xdc1ba83cb00de 0x1ec45478b1704f2 0x88c239847f0a56 0x2f9c092864b0452)) (q (w 0x9b401d85250ef6 0x3140aa81cd05e2 0x2f9c092864b00da 0x55401d85250ef6) (w 0x2a9c5484037818a 0xc6c18f8473039a 0x3140aa826d006e 0x34e0e68a9080db)))) (q (q (q (w 0x21ac04c8ac7143d 0x2c2c17d80d316b6 0x1b410680f501f6 0xc6c18f84731632) (w 0xec2928037039a 0xde062826d02aa 0x31418d831f08e5 0x87c3db406d84da)) (q (w 0x2c2c02c8b250c96 0x82c18b806d035a 0x1dec136820d17ce 0x5540e6803b0a4a) (w 0xbe439540d3818a 0x1b9c08b849d01aa 0x34c02d805d16b6 0x55402c864b0276))) (q (q (w 0x76401d8525018a 0x3d62de8801006e 0x285c0e68b190ac9 0xd0417d8a8f0086) (w 0x164325813b01ea 0xec292877b02d6 0x7640628155039a 0x3da01bc0d3006e)) (q (w 0x2a3c01d85250086 0x73401b806d1552 0x1c2201bc0c502aa 0x2bc44dd847f01fa) (w 0x308c5f38aa9045e 0xdc585831713c6 0x55413680c5039a 0xec292877b0f62))))))))) (q (q (q (q (q (q (q (q (w 0x16cc0508798806f 0xb7c12f40d3823e 0x1eb424883890926 0x123c5ab834f0292) (w 0x149410c80d303b2 0xc5c01b863d0076 0x55406281bb04da 0xfc0a481d881eb)) (q (w 0x24127880d01a6 0x27d44f181bb01ea 0x1ec40aa869b0082 0xdc31e803b0a4a) (w 0x2d6c13680c5062e 0x3d6247899c81a7 0x1eb404f83890e55 0xfa07bc11d0b66))) (q (q (w 0x76407b834f04ea 0xc544fa81bb01ea 0x14943d881550432 0xc5c01b863d0076) (w 0xa4207ac26d018a 0x175415e82b90696 0xec29287b102aa 0x3de13680c5062e)) (q (w 0x3f43d6848d0a95 0x221401380f7069e 0x34c07a808705de 0xec29282db16b6) (w 0x31418b80370c7a 0xae42c940d384da 0x3142fa847303b2 0xa7c01d852504da)))) (q (q (q (w 0x3de07e804081eb 0x2d6c07a89f51422 0xd441a6811d04ea 0x55412280d3041a) (w 0x34e13680c5062e 0x13243dd89610f31 0x1ec425780f5059a 0x76414f803b0a4a)) (q (w 0x3140e3826d0bea 0x24a43d640f582aa 0x1cac3dd89bf0992 0x204c07a83df058e) (w 0x4741a481170afa 0xbcc06a803b0a4a 0x17d40ec829f062e 0x3141368c23038e))) (q (q (w 0x4ac3d640f582aa 0x3d41a8820d0706 0xdc31e803b0a4a 0xc5c17980d50376) (w 0x308c0e385f503b2 0x1afc0aa80c504da 0x2d6a07ac03b0a4a 0xd3c106811d0706)) (q (w 0x6ec06a80f516ae 0xdc31e8c2305e6 0x34c13680c5062e 0x3d609489be81a7) (w 0x3ee3958a1f0b51 0x14940698b5b09f2 0xa7c12281258076 0x6fc0ee8b4e825b))))) (q (q (q (q (w 0x15642c885950302 0x206c08b81fd007a 0x185404e809b1002 0x125c06388ef0b7a) (w 0x2c943db82151086 0xb040d781b50f76 0x1b943bc847d0336 0xf60948283053e)) (q (w 0x76401e856b08e5 0x149416d815504da 0x2c2c01b863d0076 0xa4c062827501a6) (w 0x11ca01ecb5b025a 0xf416182bf1606 0x9b40628275025a 0x10c1cc403d82aa))) (q (q (w 0x1edc10a8a008137 0xc8426384870926 0x9b404d82f505f6 0x18f401d852502aa) (w 0x9540698b0b006e 0x26e5ad803d018a 0x1dec0e88bff02b1 0x149401e809b04aa)) (q (w 0x26e06281550076 0x3ec435828711b5 0x1eb204ec72b042a 0x31e0a1864b07e2) (w 0xf74063804105e9 0x7642f980c9019e 0x1ebc062849d0042 0x1cac01e86e50ef2)))) (q (q (q (w 0x27945ad803b0a4a 0x9c04d825f04f2 0x34c5858215004a 0x762020c0370c7a) (w 0x31e08e81290192 0x257207ac2a501e9 0x32606480cd070e 0x47402088f10dcd)) (q (w 0x1dec3d880c50192 0x2d6c07a81d9007a 0x1edc13c82450e56 0x2c2c01d852516de) (w 0x126412f847f01a6 0x26c4f28ab50a92 0x26c06f826d02aa 0x33c03580cc8083))) (q (q (w 0x1eec153812480d7 0x17c5a4806b140a 0x24007808300fe 0x2d6c07a81d90082) (w 0x1dec3d8815504da 0x9140698b0b006e 0x149404d872b007a 0x3cc21240418076)) (q (w 0x27401083830be6 0x11a43d687b7042a 0xf74063808f0d36 0x54406806b006a) (w 0x24127808300fe 0x1de43d787b104da 0xf401b863d0dca 0x31402081c70376)))))) (q (q (q (q (q (w 0x2d6c07a81d902aa 0xec292809b0e56 0xd60698b0b048a 0x31c10a8a1f0b65) (w 0x2dbc01380250f6e 0x97c55a815904f2 0x7441748b5b006a 0xf404d80410376)) (q (w 0x1dec0aa826d018a 0xdc31e803b0a4a 0x13e2012c0d31616 0xd6069803b0a4a) (w 0xbc406a81bb0705 0x94062803d886e 0x34c585821516b6 0x10601a80370c7a))) (q (q (w 0x200408b80d5086d 0x10417d8c3f0b7a 0x18f40628215006a 0x940698b0b006e) (w 0x11a4036404196b6 0xf202fc26d02aa 0x31402f8bd5041a 0x34c58580370c7a)) (q (w 0x1043db8b5b004a 0x9b40aa803b0a4a 0x229c4314025806a 0x2b42c38a58806b) (w 0xee12b8024806f 0x1b143e0812b0cf5 0x1b0409480d0807b 0x19ea020c41b0cea)))) (q (q (q (w 0x1b143d087c103b6 0xc059405f8f66 0x240c1618b9c80d7 0x1fe050879a80db) (w 0x23e1db81830329 0xe2c0b385d706c9 0x2404188824903a2 0x2b440478195032e)) (q (w 0x2fe204dc2bd09fa 0x304c059809d99be 0x18f404d81890676 0x5dc4ca8077023a) (w 0x23c00182990132 0x312427e8ad11182 0x23d203bc2bd0076 0x23241c586e90712))) (q (q (w 0x23c03b83170137 0x2b444608299132a 0xec27e82bd1892 0x265404d829880ef) (w 0x274035409b8076 0xd4c08e863d1826 0x26c1888195034e 0x5dc4ca88c1011e)) (q (w 0xec14c8099052e 0x11044c081a2811f 0x1f740b688c102e6 0x23c2238445185e) (w 0x30bc1bf408f8076 0x111c0b884451302 0x23c15c82b30882 0x12bc1a282f08137))))) (q (q (q (q (w 0xae415983c9076a 0x30a41c48bac813b 0x1f2a062c2b90566 0xe24063c7c30a3a) (w 0x31418982f1038e 0x23c01d809b013a 0x5dc03f88468193 0x153453d8bc112f2)) (q (w 0x7b40dd88c9160a 0x1b0415d8675023a 0xae415981fb007e 0x274062831305e2) (w 0x1dc047803b0136 0x27431e83890192 0x1de01d808f0136 0x80c219848500a5))) (q (q (w 0xf7c13d8297180e 0x14e2a484eb1936 0x207a03fcb8d0329 0x143c03f829f09b6) (w 0x14c03f82bb170e 0x117c2a4854d07fe 0x2aea029c0771172 0x1fe11381830572)) (q (w 0x82c55d884b03ad 0x89c0c182b9171e 0x2bd41a28194811f 0xc9404783710137) (w 0x1dc02983290656 0xf4c1d78aba80a7 0x26c11381830572 0x11141948543064a)))) (q (q (q (w 0x1945a186628137 0x8bc11682bb00ae 0x15e57a8195041a 0x12a032c2b31761) (w 0xacc125806500b6 0xacc14b824d017a 0x15c1ef820700ee 0x26c22f848b088a)) (q (w 0x239a025c07700a6 0x1dc029804b0936 0x1dc29687568097 0x12e02587bb0096) (w 0x14e03b863d19a2 0x12c02bc07719a1 0x276290874680cb 0x1dc15e8b8d19a1))) (q (q (w 0x2f603b884f00ca 0xc12062c077109d 0x9ec1268bb30096 0x31403b829918ea) (w 0x194062404b8566 0x13c4060801a80cb 0xd1c0328057029e 0x2f1202bc04b0566)) (q (w 0x12c03289ab0182 0x15c1a682810646 0x21bc032404b8566 0xd3c657828109be) (w 0xacc02580d906a6 0x12e05e81f502e6 0x2f415e806d0329 0x7d402980578096))))))) (q (q (q (q (q (q (w 0x2ca029c0c51716 0x24b414d8017028a 0x23c03f809b066a 0x15c22f82270306) (w 0x12c0298065057a 0x213a025c077017a 0x12c03b863d0712 0x22bc5f58bc08097)) (q (w 0x6a449084ae80a7 0x19605183d880af 0xe2a014c0290569 0x230a036c2ad03d2) (w 0x7a402b807797c2 0x9f40d4825712f6 0x5741ad899280ff 0x2fd41c5808f82b2))) (q (q (w 0x1dc44b0866a8137 0x200440985bd067e 0x1fc51b40b38afa 0x1fe12b8299053a) (w 0x2c6a05ec5690885 0xf8c41340c182de 0x32656a8842818b 0x152a066c03b052d)) (q (w 0x55413f810b061a 0x344139829881a3 0x5bc0aa8bf5014a 0x34418d810a81a3) (w 0x1e8c0ba83d681a3 0x3660f4869681a7 0x16f440081150d8d 0x25e40998099067e)))) (q (q (q (w 0xa7c15f81a90cfa 0x37e0aa897b01aa 0x624156843118d9 0x1a9406f89f70532) (w 0xc7c190876b072a 0x55406c810b062e 0x55206cc2fb01a2 0x14c21840df885a)) (q (w 0x14e0aa849501ce 0x37c02980290be1 0x34a029c0d902aa 0x136c4538597074e) (w 0x5d419f88950b7a 0x1dac3f6867d0252 0xae416082bf0d8e 0x7041398395053e))) (q (q (w 0x14c03f897b0132 0x3440aa82fb01b2 0x25e4014809a80a7 0x3440e083950306) (w 0x5540298bf50ab6 0xb64596810a81a7 0xe243e140d982aa 0x156c04d80b101b2)) (q (w 0x12a42e040d982aa 0x6ec025876b053e 0x7b406c897902ee 0x18f4052816917ea) (w 0x554068805301a6 0x26c14c40a58d8e 0x14c2ad80a517f6 0x156c04d405382aa))))) (q (q (q (q (w 0xab403681d48137 0x264c218815d031e 0x114036c15514a6 0x5545fd89f70532) (w 0x114021897a808b 0x2fec4fb829900da 0xb1411c404582aa 0xc5c036c6bf0ec2)) (q (w 0xb6c44282fb0216 0x2f43b840a581aa 0x19ac3af82c10166 0x22842de833f1612) (w 0xa7c08a857d1002 0x204c2e385068167 0x16f42df83e9114e 0x1adc160833f0d9a))) (q (q (w 0x2cc3308af70d7a 0xa7c18b831f0996 0x55c3b940b385f6 0x264440085bd067e) (w 0x1ab43d58685023e 0x14740aa80b3016a 0xbec022829f00a6 0x2cc190810a8167)) (q (w 0x2c5c06a80a50162 0x14a40aa8bf512f6 0x264022829f00a6 0x2c622283a2814b) (w 0x2f82059c02902a9 0x23c2288431116a 0x7a4022827d0396 0x2940aa80b30136)))) (q (q (q (w 0x2d42da8622816b 0x2cc04d80a505da 0x1dc25740b582aa 0x1dc15f80b480ef) (w 0x2cc04d827d03d2 0x26e0228155014a 0x2fd458b831f01b5 0x2ce00182d8814b)) (q (w 0x7540f6816f165a 0x42c052804705da 0x1fc02289790352 0x14c29481550136) (w 0x1dc21889e0816b 0x25e40d481c1031e 0x42c02281550136 0x6a408580a5016a))) (q (q (w 0x14a4022809b12f2 0x116025815500a6 0x14e05081291371 0x12d2022c04511cd) (w 0x1de05f84ab0a52 0xea401f822f1375 0xd4445c82f3008e 0x47403b83171846)) (q (w 0x134201fc10b11ce 0x1bb4033407789c6 0x26e004842280cf 0xc1a050cc510299) (w 0x7bc02440a582de 0x2d609581da8093 0x17a03cc35700f1 0x31442e9403d807a)))))) (q (q (q (q (q (w 0xf5c21f850680bf 0x34610985b2817b 0x9a41e180730781 0xaa449980b90516) (w 0x16bc2ba83e90146 0x1ce453861f0bc6 0xf5a069c46d0861 0x11742b340d991d6)) (q (w 0xc5c19e40df82fe 0x3d61f1881e81e7 0xa7c1ff8271017e 0x138c26d803f16ae) (w 0x3ee085815501e6 0x115a08bc2050751 0x1bdc058811f8352 0x10c408b8b5701f6))) (q (q (w 0x308c18b82f3008e 0x42c0aa80f309d6 0x13a418b82f3030e 0x11e0aa810b01e6) (w 0x3ee3bd85290f11 0x2f82023c04711cd 0xbda08bc31f0636 0x2cb403a8397094e)) (q (w 0x10c423281170a96 0x235c27188df130e 0x496473810b02aa 0xdd42a583971659) (w 0x138c236846b022e 0x152c03a82f28253 0x55408588e709c6 0x4b462e8116825b)))) (q (q (q (w 0x10c41e281291332 0x9c446b8125118a 0x239c085815506b6 0x4944338270824b) (w 0x152a092c10b02aa 0x112c1bd4129822e 0x4b403d83da825b 0x16841de82470002)) (q (w 0x15742aa85cd0c36 0x674132830902c2 0x30ec369833f0686 0x15f4400855f0b7a) (w 0x2f2000c2a7015a 0xf9c184812d833a 0x16f4000833f0686 0x4e440085e30c4e))) (q (q (w 0x3743158cd7071e 0x162206ec0ad054e 0xd0c13281df033a 0x276440085bd067e) (w 0x2044056838f0272 0x37435281318642 0x14bc01f8155098a 0xa9c47382db0216)) (q (w 0x11c01880450a7a 0x1f343778b63024a 0x17840a940dd8a52 0xfc0cd82110c7a) (w 0xc415388e70216 0x2d8c0568125008e 0x1dec3d880450a7a 0x4c434d413381ba))))) (q (q (q (q (w 0xb6c085852f007e 0x11c01882a711ce 0x11429e8b63024a 0x4c606e87af0dca) (w 0xf9c19f83090179 0x200400081330b7a 0x35452c88ef15d2 0x1b94056810b0a5e)) (q (w 0x189c2f180ef0f5e 0xa9c06e813119ae 0xc4022853d024a 0x239c16d8b63008e) (w 0x2f60aa84c5007e 0x16f41f3812d0685 0x276418488010002 0x2f4036838f0272))) (q (q (w 0x3bc66b85e30c4e 0x37437287af0262 0xc41538b63015a 0x239c16d81250a7a) (w 0x5542628045008e 0x6085852f007e 0x7201fc4db12a9 0x239a000c0450002)) (q (w 0x2702022c04504ae 0x22e40db4047864a 0xcb433a406d862e 0x51419340bd8126) (w 0xfe01f803081bb 0xa62092c3210a35 0x2ce02588af0166 0xaaa096ca310a8d)))) (q (q (q (w 0xdbc39041318006 0x18dc15488208267 0x1acc36686610d92 0x13ea09dc6c10d8a) (w 0xc9c098413d879a 0x18c2098c11d05ce 0x283209fcc8703e6 0x21d45f44143854e)) (q (w 0xd0431485c30a6a 0x6cc0c54147843e 0xd7460b8367052e 0x32c20a4c18302d2) (w 0x60c23c8abb0902 0x24ca0a6c22b06ba 0x42c30f8301007e 0x412b853d0552))) (q (q (w 0x4da01fc8e7004a 0x27520a7c2ab18de 0x329464541538796 0x55e0b584f508ee) (w 0x1dc433827517c1 0x263c168810682b3 0x13520afc36d07e6 0xcfc12285bd0bca)) (q (w 0x1c405181411286 0x4140888cc91112 0xb340d783310206 0x9427181070582) (w 0x151464d829f05f6 0x18bc21788e680e3 0x40e0128cd109c6 0x141407c804f02bd)))))))) (q (q (q (q (q (q (w 0x243459640f986d2 0xcbc66441058936 0x172c4c3814907ba 0x46c6644141804a) (w 0xf2c1978109159e 0xa544c782c907ba 0x105c34881050282 0x2d4088800301f2)) (q (w 0x10c43a3874916e2 0x1d343a185cb0206 0x9466884e30c5e 0x246c17186be8207) (w 0xb3431e888909ae 0x10bc081852d1632 0x2cb42408cc90222 0x94271862f11ce))) (q (q (w 0x135c2ef88628237 0xa540ac817b074e 0x1c460b8cc90236 0xe141c3811103c2) (w 0xffc20b804f01f2 0x14b43d688e70b96 0x18bc22083dd0206 0x13e01284e3075e)) (q (w 0xe6c444820d0e25 0x40c1ff8157064a 0x239c01284e3075e 0x20a41f8407187ba) (w 0xeac09b8b71190a 0xcc45b5830f0f6e 0xfd4082807101b6 0x13c56785050d36)))) (q (q (q (w 0x138c47383dd0796 0x40c29687ad004a 0x151402f8486809f 0x9402784e311ce) (w 0xf9402986be80bf 0xb1c1d381111112 0x1404050815901f2 0x17c5968b6f0936)) (q (w 0x1eb402788bf130e 0xebc081852d0b96 0x18bc473842f0882 0x13e668802509c6) (w 0x14e08e850315c5 0x2b7a02fc22b1731 0x55a038c4e71062 0x13d400083850926))) (q (q (w 0x321c31885cf08fe 0x5fc2c1844c8143 0x44411a8cc90146 0x9c03540f9848a) (w 0x18f407c829b04b2 0x219c0d984810416 0xfd41e2810d0856 0x1264502845b070a)) (q (w 0x14442e583af0c62 0x41c4c3846d035a 0x13c44f813f0142 0x9e0128cd109c6) (w 0x332444480410319 0xbec43382450222 0x126450285cb190e 0xb3427183af130e))))) (q (q (q (q (w 0x9c4cc86310582 0x227c09f80a1020e 0x1ae0128cd1009e 0x44411a858b1991) (w 0x82c31e806b074e 0xb0458a8add0902 0x266414f81af0352 0x18c424c8a05004e)) (q (w 0x261c1ee85cb075e 0x227c09f80a1020e 0x9466884e3009e 0x38c3ab402791ce) (w 0xabc366404f804e 0x14c155406b8cc2 0xce01982f480a7 0x261a071c0e506bd))) (q (q (w 0xa943b040e589c6 0x39408340f98ce6 0x4160c480cc8207 0x15ba08dcaad12ed) (w 0xb4046837b0b1a 0x2e405d83bb04ce 0x22ec2be807b0ae2 0x2ea016c3e90232)) (q (w 0xb42be801f0ae2 0xfa404f89bf0232 0x12c349401f8552 0xb615482af0d1e) (w 0x197a046c27f0b91 0xd74244402d805a 0x944000409f839a 0x9f408340b982aa)))) (q (q (q (w 0x321c45f80e518a2 0x5060cc8002820f 0x41a0a4c85514ed 0xc4454c4107827e) (w 0x182c2ab8b6882af 0x56627180f302ae 0xdd20afc4e30bf5 0x1020b0ca9316ee)) (q (w 0x12c017416d8096 0x5c64bc8024805f 0x18dc31980b50c99 0x920b9c6490c96) (w 0xa40124045808a 0x51e1d281468053 0x9a0bac05d0005 0x2d4364417b8052))) (q (q (w 0x5b60ba816c8303 0xabc088883d0005 0x1c7a0bac04f053e 0x2efa0c3c1d3029a) (w 0x2ffc64d818703ce 0x33442498483090e 0xa40e280070052 0x1c5c11a4007808a)) (q (w 0x1c233845b08ba 0x1abc4214187809e 0x104a0c5c2af07d2 0x142c31385c51086) (w 0x5b442785cb07c6 0x13c444818702ea 0xa4003804b08ce 0x224042807e800f)))))) (q (q (q (w 0x95c4c98c6d02db 0x73448682f082eb 0x9fc04d883302a2 0x2314053808101ce) (w 0x3c0ba842f04ae 0x1eec05a86cc8103 0x1ea43e486830137 0x19cc0848674814f)) (q (w 0x225403582af005a 0x24942718b87014e 0x1a12016c04109b6 0x39e339806b8a3e) (w 0x10f20c3cb850965 0x6844fb821502ee 0x61c05380a9182e 0x30440688cc301ce))) (q (w 0x104017802d0402 0x6ec24084af0c7a 0x26405782fb04ee 0x28dc4bd8a77161e) (w 0x165c26d808100fe 0x446280070096 0x3c0ba835d04ae 0x2d82da))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,1425561),(2,1139543209829400749),(3,1499271),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,9335174031757284933784),(14,1491030),(15,20106642457449452346293632247106052113),(16,8782530966338704686193726175051807),(18,242),(19,2039994),(20,12550856839),(21,127008761127081),(22,133603213631635),(24,15705047104),(25,103366643761308),(26,15237447501882203758617),(27,3210102802481504583711),(28,8412557569709195894923),(29,12550856883),(30,15436284006),(31,124527993487391745445724185),(32,12886147105),(34,1917111),(35,1139544311153041589),(36,76473745411448850015985837),(37,1581239),(38,73449401725068868234485894),(39,1523832),(40,37783396393906147640672288),(41,96218610008097),(42,626470506329548899088008151072),(43,68915671633577930871070874),(47,136905372328105),(50,12617969311017995788313),(51,139104932995288),(52,8892204445222357557421),(53,138548666392600),(54,9334921798841533825192),(56,1121529913650462901),(57,6957173539756478022558477596229657),(58,14832787611),(59,1139547611231699154),(60,2028471242300489109506482273075206),(69,116010826260627),(70,139102986379445),(71,73449143448125039587704966),(72,864776896872423488),(73,85772108308513),(74,873804443132747949),(75,93698687838172068329078806),(77,1116958684795822105),(78,12483272794),(79,129205704024239),(80,1139547611231649973),(82,9335137971623983227054),(83,16644243576),(85,7121271967153038532638),(88,130304208887976),(89,74961924036126762446684310),(90,436899197472727065),(92,15705006261),(94,85772107784223),(95,1917024),(96,9335142475223409205418),(97,842259452384034902),(98,113643491678320666228826199),(99,16913350752),(100,279794095989347741577211330592),(101,12987070831177367224352),(102,102816686727334),(105,1121524965713928361),(107,15571148995),(108,42041297796418856933272514776873041942),(109,98967590600794),(110,869290946961055897),(111,36574175471421784959868953),(113,102265050619931),(114,1139547611231617193),(115,16912678936),(116,1022419930287661190),(118,9335151513212546416811),(120,102264782675992),(121,9335151513209727836338),(122,36574286124867380379582496),(123,121508048674971),(124,864774697379110967),(125,1917123),(127,869297543762387097),(128,1121529912375025817),(129,76473745663674070930456748),(130,1040434330609311913),(131,1139547611231650008),(132,3579078226246335963158),(133,2064618),(134,76473745663672969271255192),(135,16912220251),(136,12483493912),(139,1139535512979595432),(141,86444911419900391755874335),(143,15503663273),(144,83569393803297),(145,12886179873),(146,76473524082046261934661766),(147,83572548124705),(148,9335151504415446753448),(150,139104597278893),(152,106114483200033),(153,9150449853955188408377),(154,8486524694388450672815),(155,10470162465),(156,16926990787607296603275286),(157,74962256289190369471627294),(158,1135043461982658740),(159,1139547611231649965),(160,8486322025807008301209),(161,96718677800160054364004384),(163,37783101264002722077868049),(164,601709890642776143012215996550),(166,8892389114247288053929),(167,106115019964449),(168,8412557569709464420508),(169,72846340947973834647601346),(170,1982698),(171,1094480824873951402),(172,42041886288400676874919353235249922218),(173,106664641814674),(174,124804368777350),(175,626472924476817991812691542200),(176,73450914551760238665105602),(177,873791246241448070),(178,7158183480145334345862),(179,873797843311214726),(184,102816619479190),(185,10201726992),(186,133605830910135),(188,8892199941622327533721),(189,16711606407),(190,16108044400),(192,8854941611871271837721),(195,45943645779875041280000025),(197,299615645498780756036223762457),(198,26296534923593984359268377),(200,127008761045127),(201,128107668996248),(204,8486322025807343861928),(222,851283145185796126),(226,1876154),(228,16309346334),(231,129207784300683),(233,837765199746654346),(240,1121530462466408600),(241,710654055225011278907630157849),(245,133605830910133),(251,133606435250349),(252,102264380407942),(256,626456299680560257235109888134),(260,873801143792541853),(263,1134990677303369817),(270,16175136817),(281,1121502421430018193),(282,15436562534),(284,19647258430245742634549270),(285,9335137993614752719025),(287,702640713217318928),(288,8855504605810728960144),(304,9335174024610325127337),(305,9335151511563211907253),(311,157240364056608),(312,16644915320),(322,15704719384),(330,1094500065857601704),(336,133605830926517),(337,869295894494945425),(341,10201727009),(362,1116992773347090489),(367,1080963428250927248),(370,1134990675491381337),(371,106114483200145),(373,1253521),(382,102262702284858),(383,7121285486749087408273),(384,1020139065046356348182167224352),(389,1116998272919207993),(390,9003105604188365086901),(407,29319808829440772280672285),(409,76473745663680668939780263),(428,12215058455),(432,34155991763778151293124625),(444,8966176081197418266670),(455,26296202859679909463449626),(456,1187886),(457,1099011915513651410),(463,4612122915974116999197),(471,16376553667),(472,12470512453668838203410),(487,8855473062466562695215),(490,2515266406971510306941989988876316),(496,8633913992795529773222),(501,136351924822074),(502,869295894897696928),(514,710614156725252678529719926816),(516,16912711773),(520,626472924439766858985140256943),(522,299610809352780439751368302624),(524,299615645461891771488432029721),(528,12987016787981636993041),(536,15705358563),(540,80273610948709),(541,58639839069354975732777094),(553,7084207325725359611937),(561,105565599309857),(563,16107651184),(573,1117024664621220008),(583,7121285487298574753916),(594,133603750527158),(605,1121502422235349149),(617,73450656103665879947215002),(619,864774697849143329),(622,14564352155),(633,69823804556050088671256598),(635,5132063722038993922395282962063532),(636,12885639201),(639,75262753488934623635546208),(641,869290946692645017),(642,14832705692),(653,73449401725068867697614982),(659,792340264944765192415425789984),(667,8965991420966903079050),(670,15704965174),(680,1860017436120989718),(683,76473745663680668939722921),(687,3449143),(688,1445717610041507888),(689,3514655),(691,4464580488031405129753),(693,139103993028781),(697,3514649),(704,9187573042176412975271),(717,3481903),(721,98967590600790),(723,1589801458478759958),(724,2066283061724913590294),(727,3547447),(729,1771099123350495289366),(733,80273610948638),(738,3547457),(741,1523798),(743,1139547609688113333),(744,1139543208419590174),(746,8929070911222122463402),(748,7084369463005371957271),(749,3187027),(750,119311240331438),(755,1116972981198831736),(771,1139544312562671847),(773,1026919683100868776),(784,851278747542053002),(789,86441553801710807428620317),(790,3416445),(791,134156727894237),(798,1425454),(817,810742502202212376),(837,134156727894228),(872,29319698112917294823981078),(875,819735405792378934),(881,14315123807345938333762),(883,80273610948698),(884,80273610948704),(886,139104932995265),(891,1139540462862344379),(962,26599578134303431016529945),(965,1139544860908806301),(999,846779546028318867),(1024,3383583),(1029,10551947470165694996502),(1033,3449209),(1045,194065950040086),(1046,3088695),(1049,100617260703894),(1052,3547423),(1057,11806425149669892284448),(1059,1734183115005916078102),(1061,15839617219),(1063,1523808),(1066,8965991420966902775942),(1072,139104596893867),(1075,1139547611231568050),(1076,139104396075234),(1079,9187577558973266985127),(1080,1139513522008596634),(1082,3514721),(1092,12886425664),(1093,133606502392039),(1097,3383607),(1099,2629943),(1100,19647073926779507122053142),(1101,1292563332980850710),(1106,26599578080272879938953242),(1107,3383639),(1113,1116998272918749241),(1116,16980418748),(1119,1139547611231617208),(1122,16309330098),(1123,1139516821147631770),(1128,1058448728581857446),(1129,129758144192687),(1132,1094504467595583658),(1136,132506654728361),(1138,3247018808625517027353),(1139,1917114),(1140,1121529911972389045),(1142,15503745190),(1149,138555110088899),(1150,1771099121151472033814),(1157,12618090910408166268950),(1158,15772131501),(1163,132503567728809),(1165,1035927975893524519),(1166,103366643761203),(1167,103366642786347),(1168,102816753819802),(1169,74960522106096258303393944),(1176,76171218835662161023672476),(1177,13872496542762075086873),(1178,15772434571),(1184,1116999922856960055),(1194,1139544860908855483),(1208,8486326530506415587462),(1214,139104060383445),(1215,8486186851289478258712),(1218,12986944727638752886809),(1219,136905573990569),(1221,26599578134303431016529942),(1224,10551929440923711389721),(1228,1139547611231748280),(1231,8966176068551893532811),(1233,134702725243050),(1234,1116946039942357079),(1241,16926990841650492131721238),(1242,1139543211641364653),(1244,3247018815222586794006),(1247,2066283061724913590297),(1253,1950088878576943126),(1255,75264229273503114548084790),(1256,132506721984657),(1260,10551929453568162258970),(1261,623996742166823858302160109778),(1263,2515308503280075497729613917339700),(1268,76473450479740094625972418),(1269,1396214294534086678),(1270,12987052816778924843040),(1272,1058449279075721355),(1274,1058452027854921882),(1279,132506923581645),(1283,1121502421899804825),(1287,1139547610493149365),(1293,1121529912375042229),(1295,100061598179351),(1296,1121523865061089449),(1308,1121529911972421813),(1312,76473745663680668939780273),(1320,134702725243034),(1324,1288077325875019807),(1328,1121528813937426601),(1330,132506655146185),(1331,1094477525197996179),(1333,238046415151126),(1335,57128644878783260614418486),(1337,129758144094347),(1339,1058448728716075162),(1343,4464548965583463874585),(1349,133605831155925),(1354,14564352146),(1364,103366643761299),(1371,69823804556050088738611222),(1374,132503836156077),(1376,873796744135131270),(1381,127008157278374),(1383,1139544860371943580),(1385,279794095952418218034696757270),(1387,1035927976296177703),(1389,1139547611231699156),(1390,9335174031210683580598),(1391,9187577560622870315190),(1392,12617969311018801094687),(1393,12886081569),(1394,12987070831177165439005),(1396,3209985700644520198175),(1402,8412526042313250930856),(1406,7158183480145401471146),(1407,7158183480145401471149),(1408,56826413414915840278855710),(1415,102816283992218),(1418,1094503917638443174),(1420,101716571013289),(1423,139104395583661),(1426,1139543212648366256),(1430,1139547611231781052),(1431,284755528881373903497283764246),(1432,9335151511563211866284),(1433,626471413208682846405227020459),(1436,129207784399023),(1438,1058448729185837225),(1443,129207784398987),(1449,134705611301043),(1451,1139516821147680944),(1452,942110),(1457,1916958),(1461,136905574195369),(1463,1139544862318485692),(1464,1523742),(1467,1094503917571219657),(1468,9187573052624927580329),(1470,869297544030929050),(1471,74959009283906837427200087),(1475,16644243545),(1483,1121502422503882782),(1485,100065758928919),(1488,9298276039463032750258),(1489,74960522106096258035064984),(1490,14564303000),(1504,85772310077578),(1505,995384038738034832),(1506,96218073235608),(1514,139104396075184),(1518,73450729886136926427553966),(1520,124806650757288),(1522,869297544769167533),(1523,8670843516337842946223),(1527,1589818500908843039),(1530,1094478076094898346),(1539,1040432681274720431),(1542,132506654875817),(1543,8671010152272834715817),(1544,2064414),(1546,8375664084311025746090),(1555,136905372475561),(1563,9150620988537844391975),(1565,11437373169657520111647),(1567,11806425149670160719904),(1582,127558852485289),(1591,106115020071065),(1600,15237276345301798739990),(1603,1139547611231649980),(1605,9335174031210683621558),(1608,1121498024323154006),(1617,1139544311555612853),(1618,9335147005214604058805),(1630,16913006656),(1633,16912613392),(1635,8357145076113027251948350610014240),(1636,12483739702),(1640,2064570),(1643,1950106471098482719),(1645,309514329519489523861447499805),(1646,1085494519024451751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb40ae8043133d 0x1c12b800102ea 0x12042a4402d804a 0x5465184eb04fa) (w 0x70c14e82990306 0x334412c8001118a 0x2cc4b8402f805a 0x5bc0168027000e)) (q (w 0x96401781d302d2 0x1c0fc8025005a 0x20cc00a402f805a 0x6a404680148087) (w 0x126c462829d0532 0x9640008cd1090e 0x1c016802f03f2 0x180c43a89ec80ff))) (q (q (w 0x5dc427844d08c6 0x8d4027804b053a 0x172c03f83ff005a 0x121c249846708ba) (w 0x8d42158cd1009e 0x7e412c8001085e 0x1fe0168007005e 0x1214651849b0085)) (q (w 0x23140008cd100fe 0xb401781f904b2 0x2c52017c025000e 0x62c11a845b0312) (w 0x1040888b870832 0x9401380030b96 0xb4444804f008a 0x112021c63d0096)))) (q (q (q (w 0x119a03fc02f126a 0x444157841900aa 0xf8c668863d0006 0x20602785cb109e) (w 0x8d4427846300b6 0x114444807f085e 0xb4025802f004a 0x1d1c1708990805f)) (q (w 0x2d40c381e300ff 0x135408884db0a82 0x7e40418085015e 0x13c017800700b6) (w 0x942e58b7119a2 0x222442784630102 0x20e025802d008a 0x2d40c3840500fd))) (q (q (w 0x135408884db055e 0x7e45608085015e 0xf8c012804b1112 0x29cc02785cb109e) (w 0xbc00380831096 0x213c231808116e2 0x12c01680451112 0x534275801480ff)) (q (w 0x2b0404284d909aa 0x124c4258a7303f2 0x20403f8467163e 0x22240178007046a) (w 0x1140128cd1038a 0x12c016884f08c6 0x94022888b000f 0x10c0c18458805f))))) (q (q (q (q (w 0x119c017849b052a 0x1c2178ca50c0e 0x940168cd1038a 0x17146634007808a) (w 0x2982016c5e3114e 0x159c3e4402f88e2 0xa3a021c72d0cea 0xaa41464045912e)) (q (w 0x1961f4806480ff 0xf82040c1cd1345 0x140a041c169035a 0x18c2144085828a) (w 0x7bc60a40638176 0x63c1058c0705e2 0x20e04184c28153 0x2ce1e883c709a9))) (q (q (w 0x198a05dc1210ce9 0x34611982e70976 0x2090c4f71661 0xc5c5f38afd05de) (w 0x53429b88c6829b 0x53618b8afd0396 0xbbc03684eb01e5 0xc5c45c80570352)) (q (w 0x112c409850880af 0x44c45281390afa 0x3cc3c384db0d76 0xa7c02b82ef08b2) (w 0x2dfc3c98351023a 0xd6c03b800d0026 0x19bc051801706ba 0xc5c1a6852f091e)))) (q (q (q (w 0x12c0a68727003a 0x55c305400d81aa 0x1aea009c2f11632 0x344638245137e) (w 0x14bc247866f0026 0x4741a6829f1172 0x12c393831706a2 0xe3c35d400d829a)) (q (w 0x134c17880d5048a 0x47414f81690382 0x534006804b0e4e 0x12c00e834d06a2) (w 0x2cca006c3171172 0x884036815709d6 0xc5c006822f044e 0x2aa404f815a801b))) (q (q (w 0xc5c59881cd05e2 0x8144d14013845e 0x4e113806d0026 0x248404680fd1789) (w 0x123c1a8891700da 0x4842978317069a 0x12c20885d5039a 0xc5c0068013069a)) (q (w 0x4c0e080c08027 0x552006c04b001a 0x4e02580c1038e 0x21840f384e31745) (w 0x248a02bc3170096 0x12c1a783510092 0x2e8a024c16f062e 0x12c37b8c870482)))))) (q (q (q (q (q (w 0xa046c169062e 0xaa429e40c1801a 0x9c405f80f5050a 0x8c45e1808c81fb) (w 0x1240068b57000a 0x4c060805716fa 0xb5c07b8c86800b 0x145be816902de)) (q (w 0x30402b82f10092 0x1602583170026 0x322c56e848102b1 0x12c2718b2d1662) (w 0x1bb400283171172 0x16a2024c0250027 0x19ea02bc5b3123e 0x15c61b817f0552))) (q (q (w 0x37c362405791fa 0x198435986c90d9a 0x157c14f8c3a811b 0xf3c2be834d02fe) (w 0x23402b8119041a 0x157c04b40578096 0x464423857d0376 0x3cc012409782fe)) (q (w 0x248c060c27f04ea 0xc5c06fc04b069e 0x94407940f78092 0x1bc16f40f389d6) (w 0x3407b80c116ae 0x1f1422e804280df 0x10e3e48ad70f82 0x8dc1a6829f0b51)))) (q (q (q (w 0x15e025808d00ae 0x199c060c0b50e55 0x47418b824500ae 0x14037806d01ee) (w 0x18f404683590086 0x12c00e8049001a 0x29c06287b680af 0xfdc4aa84db007a)) (q (w 0x204c2f4842507fe 0x4544c5857d1002 0x23402b82f301aa 0x4745c3831706b2) (w 0x3431e804301ee 0x10e025801d0092 0x15e59884db01f9 0x1b02037c04b06b1))) (q (q (w 0xc5c3e0872d012e 0x12c07b863d023a 0x5ca062c06f001a 0x5fc2b3845b13a2) (w 0x12c00e80430c7a 0x29403640fd801a 0x8f44e8834d036a 0x3f432940a5862e)) (q (w 0x1400680a50cb6 0x7fa052c0430092 0x166c2b9887500c6 0xaa414685ab0b5a) (w 0x18e0bf80970ba2 0x1b143f2801f11c9 0x1840a580ef00c6 0x4740028317014a))))) (q (q (q (q (w 0x2e1c07b80430c7a 0x34025801d0092 0x198200fc0c500de 0xc5c00f867b012e) (w 0x3407b863d023a 0x304359401f80de 0x31400e86670087 0x9200fc01f0096)) (q (w 0x3034036406181e6 0x18600f800500c2 0x18e210823f0849 0x2d5c0d381b31629) (w 0x92015c42f0056 0xa12037c01f0392 0x46440080a7007e 0x2e1c00e805707fe))) (q (q (w 0xac036403f9736 0xfc012800501e6 0x47400f8005062e 0x1bc025804900c2) (w 0x1402480de800b 0x160068003062e 0x364cc80d300ed 0x1e1a00fc4d90049)) (q (w 0x13ac131402b81ae 0x1264338024807f 0x15e30282451395 0x234a030cc8b1481) (w 0x147c26a87fb0a86 0x22455480250002 0x92036c7bb010e 0x1742f3806d14ce)))) (q (q (q (w 0x21540aa406d80b6 0x3e00780090002 0x40a037c32f0ec1 0x14b43b9873f0ad6) (w 0x19ac08087610a3e 0xf741f183e50ee2 0x1d7c01887630ece 0x1d8c003872300de)) (q (w 0xc63af86930d6e 0x2b6c3178a8b020d 0xb4a037c10b09c6 0x128c57f815f0006) (w 0x45c094854903e2 0x4c220835d17c2 0x342368c5c8027 0x133c266810b0026))) (q (q (w 0x9c12b80b900de 0x10c4037400d8002 0x2e5c055400d801a 0x4c411980d10256) (w 0x1be08e80930556 0x1de4ed84ed0725 0x1c2043c8d90049 0x9440124071885e)) (q (w 0x2961298024812f 0x92053c4e70049 0x135401240ab89d6 0x31621780248183) (w 0x92068c8550049 0x138c01240d7899a 0x3ce1d9802481bf 0x9207bc4e50049))))))) (q (q (q (q (q (q (w 0x160401240fd84b6 0x44e47480248203 0x9208cc3790049 0x286c01241218d16) (w 0x53654580248297 0x920aacadf0049 0x2e84012415796ee 0x5765ee802482b3)) (q (w 0x920afcbf50049 0x2664012416d91f6 0x60e51c802482e7 0x920c3cc870049) (w 0x2de40124189917e 0x65615080248317 0x92076c0ed0049 0xe4c012419783ee))) (q (q (w 0x43608680248337 0x920cec3330049 0x134012419f8a36 0x6862698024809b) (w 0x920d1c4a50049 0xa5401241a58aae 0x6c656d8024835f 0x920dac3af0049)) (q (w 0x2c5401241b783d6 0x6fe18680248377 0x920e2c62f0049 0x1314012408f811e) (w 0x4fe09f80248393 0x92092c1250049 0x11c01241038206 0x2860508024808f)))) (q (q (q (w 0x92072c0e50049 0x41c012416182c2 0x5260a48024820f 0x920bac1750049) (w 0xfc01240b38166 0x1860308024807f 0x92018c0310049 0x3401240138026)) (q (w 0x1de03b8024801b 0x13a012c0710049 0x1eb2038ccc9054e 0x3140e241cb934a) (w 0x74e0628b3883a3 0x1d2417e832f0d69 0xa0c00e86910e8e 0x2dbc11d886883ab))) (q (q (w 0x53c57141d7964a 0x7661758ae2829f 0x66374812f0031 0x1582049c0930d81) (w 0x1aca0edcc3f042a 0x11ec01541dd816a 0x27c5f3402b86c6 0x111c220812083bf)) (q (w 0x85c47e412186e6 0x192c3db891b025e 0x642dd41e38d7e 0x48406e8af48033) (w 0x7a6090837483cb 0x4200ac1210029 0x48400540118242 0x7ae09089e88017))))) (q (q (q (q (w 0x5420f6c12115e9 0x4840d041518242 0xe609080388343 0x40a0d7c121035d) (w 0x4840a941038242 0x586090816082a7 0x1fa03bc12100ed 0x1740cf407f8146)) (q (w 0x30440028b708243 0x6f60de8b00833f 0xde1ab8355006d 0x2160428c6f03c9) (w 0x164322812f0ef9 0xde3ba86b9006e 0x1ae43be80b50cd9 0xdc00187790eea))) (q (q (w 0x4be0748336806f 0x1c920f2c9f10875 0x7b201bc037000e 0x31401284890386) (w 0x3cc0f441ed8316 0xf6466b85e281e7 0x1ec022834083d3 0x176c22683b10962)) (q (w 0xa8c371842b0ec2 0x330c2058539003e 0x10941d3869b073a 0xf5c57284290842) (w 0x335c2f185f30c0a 0x287c3d681e906ee 0x5dc3cc87af0d7e 0x14641ee81730f7a)))) (q (q (q (w 0x6a4003872b035a 0xc07c401f806e 0x18f41a687610192 0x2d1c2448b390c42) (w 0x1ecc00f824516a6 0x69c0bb800d004e 0x1c39581ad0a2a 0x55c2ee401f8352)) (q (w 0x145407b801f03a6 0x9c0d681a90a32 0x11b40dd401f801a 0x32f411b81e2808b) (w 0x28c0dc820d1132 0x177448d8673070e 0x12b43cc863d0006 0x51a03dc7ad0e56))) (q (q (w 0xbc43b0864b05f6 0x82c06b82270452 0x1eb403d81cd1672 0x5cc28a80f70f7a) (w 0x7c0228027000e 0x246c569407b801a 0x2cf431e80c98e56 0x1d8439586730146)) (q (w 0x51e16682c105a2 0x1140a3807b0a31 0x1e64013800d003e 0x28c02b80c080f7) (w 0x246c33983c5089a 0x1e6431e80030bba 0x554215872b0f66 0x116c02280070a1a)))))) (q (q (q (q (q (w 0x1ec0d988d108ea 0x15e013800d003e 0xbfc35f8cdb0d35 0x3241b087610c96) (w 0xc33980a307ca 0x18f439587990f5a 0x234402b81030f7a 0x1c03d845b0366)) (q (w 0x3400f8045028e 0x1e640b4816b004e 0x28c10e8898803f 0x19cc3b0872b1236) (w 0x130c0ae809c808b 0x11416081730f7a 0x1edc61384710f32 0x116001870d003e))) (q (q (w 0x69c56580f70bb9 0x11c4261802f16d6 0x17c00f87b7008a 0xfb200fc01f0f6e) (w 0x135c3d6402f859a 0x47401784f8808b 0x8dc093402f803e 0xc02282cd06a6)) (q (w 0x7e00f811d005e 0xb341a982370555 0x14a017c041023a 0xbe017800300b2) (w 0x2ce40ef812f0291 0x9c0b4816b013e 0x14fc21287ca808b 0x18b42f483dd09b6)))) (q (q (q (w 0x2004080886f0916 0x46c46888d30af6 0x51417d83350812 0x281c1a6819f003a) (w 0x5a40b580450096 0x62c168802f003e 0x17c02d805d001a 0x234401340458006)) (q (w 0xb4402f8045033a 0x116001800d0316 0x35c0a4812f05e1 0x73459c805d00b6) (w 0x69428a8027013e 0x11411582270366 0x5ac001800d0316 0x1f2a022c2d102d2))) (q (q (w 0x14e28f80e7016a 0x12c00e801f033e 0x2d5c0134057808a 0xb34025805700c2) (w 0x5ca02bc00d184e 0x11408f810d01a6 0x17e0a681b080b3 0x39402f80590861)) (q (w 0x2442d3898480b3 0x1d8c33585d90e46 0xa240c6897e80c3 0x1ee19f85bd1126) (w 0x1ec3968a6f0849 0x18419f85c310ea 0x7408c80270f16 0x7c14f82c11632))))) (q (q (q (q (w 0x5841ee8057005e 0x1145d280df036a 0x1644be848106d6 0xf2c0c382fb00be) (w 0x3941e28049048a 0x19fc0c689ce80c3 0x116c0b4816b03b6 0x1e2c01d801d0062)) (q (w 0x122c02b802f004e 0x9141e5818705f6 0x82c08c81730092 0x5840d28061033a) (w 0x6d40228ba503d6 0x17c4be848101be 0xdac07283c500b2 0x19fc0c087c480c3))) (q (q (w 0xe9c122804880f7 0x229c44983d70516 0x199a024c01d06b2 0x16f4024872d03ba) (w 0x1ada024c01d1086 0x1243b1866b016a 0x9a024c01d00f6 0xb04024863d167a)) (q (w 0xfd41c28173053e 0x6d402c81eb00c2 0x39406f83dd174a 0x15c022802f003e) (w 0x12605a86ce805f 0x7a02bc7cb0d0a 0x11434287cb0092 0x7c28f802f0f56)))) (q (q (q (w 0x100c20089de803f 0x2dc02b402f806e 0x66a022c7ab0f7a 0x21a02bc0770156) (w 0x1660f681c303e2 0x13418c831d035d 0x28840d680cc80c3 0x20b428340778582)) (q (w 0x1fe0bf807e80f7 0x10940658269005d 0xdf440985e90a0e 0x1b441c7857d1002) (w 0x21e05689d9114a 0x32c1348381005d 0x17a4283850b084a 0x26cc2be88011026))) (q (q (w 0xf52017c1150da2 0xdc0104091806e 0xde06185ca8043 0x2a52049c0bd0125) (w 0x52c08982b70116 0x21611780848117 0x2760f381ef05e9 0x27e13082c10209)) (q (w 0x2e00580110031 0x4647380050215 0x136c2d789eb0181 0x6621280f50be6) (w 0x19d410780df170d 0x173c0968662816f 0x2c40af40bd930e 0x1d40c140c3856e)))))))) (q (q (q (q (q (q (q (w 0x152406180131242 0x3c403ac1c5022e 0x83c05e8673130e 0x2e1c05b85170cea) (w 0x14bc07340b787ba 0x5942e540b7816e 0x15ac2e540bd8eee 0xdc01c82008187)) (q (w 0x3263bb85cb003a 0x3360c480df00e9 0x1dc0a585a3027e 0x2e1c172801d0b96) (w 0x2dc1f2879907ba 0x41a05bc84f00ef 0x2dc08780cd819a 0x2e1c1ee87ad003e))) (q (q (w 0x145a03bc0770392 0x24205bc92114a2 0xffc06c4091871a 0x132069c3ad165e) (w 0xabc02a404d8642 0x29fc29980f481af 0x142a028c2af00a2 0x101452c40d99026)) (q (w 0x154072c0b50f6e 0x13c6688cc916e2 0x1dc003801d05aa 0x1c04d801c80ab) (w 0x28c06284f281e3 0x16bc640828a81eb 0x119a07bc6270c3e 0x136c22d81d708ba)))) (q (q (q (w 0xf407b89330a16 0x67c05a874701ea 0xaa40518cd100ee 0x3de0628ab681eb) (w 0x3c444480f51991 0x239c003801d00aa 0x17a41d3803480ab 0x4ea00cc4250032)) (q (w 0x3dc072808d0722 0x144021804501ae 0x7403b83590136 0xc0201ac00705aa) (w 0x41ff82450aa2 0x10c0288019008a 0x7403b83590136 0x6601a800705aa))) (q (q (w 0xd635b80051821 0xe9c06084db1265 0x15f44dc80d11026 0x7402d8a5900ba) (w 0x16b42b1826e808b 0xf4022863d00fe 0xd405a877b01ee 0xd6404d80430552)) (q (w 0x154003801d00ee 0x2d401a403d8032 0x1c00e80550032 0xd40088760806b) (w 0x36200cc019007a 0x276409c857d0896 0xff407b87c10d82 0x147c039806507ae))))) (q (q (q (q (w 0xaa43d680bf0a5a 0x643e4872d0146 0x1c00e81c900ee 0x4ac0cf80408033) (w 0x1402040358032 0x1eb4427851f0f96 0x79200cc019006a 0x35433483210052)) (q (w 0x178c41c81151016 0x19bc069890b05aa 0x42432f86710d06 0x13201ac01900ee) (w 0x136c03d403d8052 0xbd412280ed0516 0xc2c01780d510e2 0x19a4190803d0cce))) (q (q (w 0x19bc33b80350a5a 0x42432f866b0d06 0xbe00c80770ce6 0xbc342882b0195) (w 0xbe00c867300ee 0x2ec017800706b1 0x64330866b0cea 0xbc0028110805f)) (q (w 0xa1400c80e70032 0x14140a940198032 0x283c2d180c9136a 0x1ddc2e5806708ca) (w 0x17ca017c01d013e 0x101c10a84250042 0x2f43d286990c7a 0x1e640bd802f0192)))) (q (q (q (w 0x5bc3ce86e100ee 0x1e6c00c801d013e 0x1a62010c5cb063e 0xa6401b829f073e) (w 0x5ec3cd803b161e 0x172c00e801900ee 0x18434c402f8f56 0x7c3cd810902f6)) (q (w 0x7400c80770f32 0x10c201ac7770b96 0x5d401780c30042 0xd404c82991922) (w 0x7400c85cb0076 0x62010c1c90ebe 0x64c28a402f8116 0x35405b8921078a))) (q (q (w 0x9c0c183a70f0a 0xd600c80a700ee 0xc7c00d40378042 0x247200dc01901be) (w 0xe7c34d8ae9063a 0x1eb439587bd01f2 0x3402981c70ec2 0x8403b80270036)) (q (w 0x1c01b82d3035e 0x6e00c81c9003e 0x1d4013402196b2 0xde06f813f03c2) (w 0x1d40f0403d8032 0x6405380270142 0x147c367803d035e 0x64010801f0d7e)))))) (q (q (q (q (q (w 0x3200dc0410036 0x9a010c019004a 0x147c0244025800a 0x6bc0cb800c807b) (w 0x640e4801f0042 0x1eb402986c08043 0x9601280188083 0x2644122891b1135)) (q (w 0x25406a82f10c7a 0x9c4fa8313038e 0x1dec01a80db001a 0x74021803d0d7e) (w 0x72400f804b06b2 0x6c01080250032 0x12c00e80250082 0x8cc27f40218036))) (q (q (w 0x1bc04982ab0262 0x8408e801b0032 0x72400f80368037 0x6c339806b0032) (w 0x137443840218cc6 0x1a140668183012e 0x6400f851f004e 0xbc333832f0cbe)) (q (w 0x19c433980770392 0x6c330801b0cea 0x640e4801f0042 0x6e17580198036) (w 0x1a2010c1c30911 0x8ac0414025957a 0x37400a800a805f 0x474281814f026e)))) (q (q (q (w 0x61422c400b8032 0x50405884c0802b 0x64001822f0096 0x1c840ea8756806b) (w 0x75416e8238806f 0x1c4664838f015a 0xc4071804f000e 0x3cc0b340318b96)) (q (w 0x73c4ff819114ca 0x6ba01ec0c500ae 0x560628021002a 0x10a41be802300f1) (w 0x21d41ec8ae1051a 0xb420780e11126 0x105411c85bd0b86 0x8615383030286))) (q (q (w 0x17cc57083f913d9 0x2b40438a6b0bc6 0x1d2c3ab813307d6 0x172c0e487490e42) (w 0x8ac5ea802e8047 0x8a016cb1f035e 0x242011c0070a5a 0x10a44f6837d0772)) (q (w 0x178c2f983d915c2 0x1eec0e5802114d6 0x1eb43958a1f0e8e 0x8c3b086e50f5e) (w 0x1c01880ef0b96 0x2dc400c81d9004e 0xf8466e8194800f 0x641178179007a))))) (q (q (q (q (w 0x860b7804b0346 0xfc02380ab03a1 0x64001802119a2 0x540084021800e) (w 0x1c00c80030042 0x51428181ae802b 0xbac005402181ba 0x56a005c0190006)) (q (w 0x2ac56780b3014a 0x31bc0018047064a 0x12c0d18cd10032 0xb2c4984023800e) (w 0xc0428035005a 0x8c00380150032 0xe9400d864a802b 0x287c0e587b70da2))) (q (q (w 0x5400585cb0a5a 0x1c025803701c6 0xc0118021109e 0x1c0cf80070032) (w 0x31bc06e81ae800f 0x9c003400b8032 0x2bc02d808e800f 0xec01481710152)) (q (w 0x5600c818f02ea 0xc6c05581bf0251 0xc7c0194021836e 0x238401081510382) (w 0x25c01e80008043 0xc003802102da 0x940a840018032 0x2384010816d0002)))) (q (q (q (w 0x600380190006 0xc00381d30171 0x2fbc03140218032 0x5f429e827107c6) (w 0x74c00e801b16c6 0x640018007002a 0x482000c1230002 0x1c0db831906ba)) (q (w 0x8e00c80030002 0xf8c06a8941010d 0x114c21c86e70dae 0x68403487cf037a) (w 0xc74112805d00da 0x8c01c81af0382 0x72400a801d11c2 0x400c8003000e))) (q (q (w 0xc640158120803b 0x6ba011c44902d6 0x8c224802b0412 0x96092810a8047) (w 0x8c0c288ed00ba 0xc000801d03a6 0x17a000c0070032 0x7c06680df0026)) (q (w 0x74c00640138392 0x400380190006 0x22402d80ea8003 0x10c40408a770182) (w 0x10c2006c1b7012e 0x7040ba815f121a 0x7bc3e780ea803b 0x7402d8199013a))))))) (q (q (q (q (w 0x7600681af0382 0xcdc04485430181 0x58c0a480d111a6 0x10c40e6805d0066) (w 0x16c0b4800d06ba 0x3ec0b14023803a 0xc02e8162804f 0x2ce407d800f0032)) (q (w 0xc00e805b0046 0x3e00080070032 0x1c00c801d0005 0x25c18c8134803b) (w 0xd740ad4029836e 0x3c18e82f10f9e 0x6400180070382 0x2ce407d815a8057))) (q (q (w 0xc743e782f10056 0x3c01481af0382 0x6400180070002 0x17407481488057) (w 0x9a016c35d0862 0x16c0168b3900ba 0x1c000800f0056 0x562013c0190006)) (q (w 0x2400b80fd024a 0x7c02d802d004e 0x3c01481c90056 0x6400180070002) (w 0x4c02c80c68003 0x1d8c0e085271166 0xc00380150efe 0x1932004c0010032)))) (q (q (q (w 0x6c3e28343043e 0x54400f88e11166 0x20042de80210012 0x1e6c34e81230c56) (w 0x1cb436087ad0ec6 0xc00381c9002a 0x92004c0010032 0xc004805d03a6)) (q (w 0x43bf80070032 0x3e59c80be8013 0x1c00c80030046 0x3a009c0010012) (w 0x24009805b005a 0x400380190006 0x254167816c8003 0x26002801917ca))) (q (q (w 0x840d78c0f0021 0x400c80030012 0x3fc0054009800e 0x4f4067400b8032) (w 0x22403e81ab0182 0x10c453b88d11782 0x1740b180d102b2 0x7c165822702da)) (q (w 0x2402d801d001a 0x400580050392 0xc8003000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h31 h59 h61 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1155 u7 7) u31 31) u55 55),Z2330,Z3789⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2733,Z3937⟩,⟨Z707,Z1503,Z3091,Z4017⟩,⟨Z941,(R u34 Z1811 34),Z3465,Z4088⟩⟩,⟨⟨(R u1 Z102 1),Z1210,(R (R Z2379 u109 109) u112 112),Z3860⟩,⟨Z519,Z1395,Z2795,Z3954⟩,⟨Z779,Z1536,(R u63 (R u61 Z3128 61) 63),Z4034⟩,⟨(R u18 Z981 18),Z2028,Z3553,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z598,Z1429,(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3972 u79 79) u112 112)⟩,⟨Z797,(R (R Z1630 u31 31) u64 64),Z3220,Z4051⟩,⟨Z1051,(R u34 Z2134 34),Z3617,(R Z4135 u112 112)⟩⟩,⟨⟨Z353,Z1286,Z2664,(R Z3919 u79 79)⟩,⟨Z632,(R u61 Z1457 61),Z2990,(R Z3995 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z3335,(R Z4069 u109 109)⟩,⟨(R u18 Z1089 18),Z2228,Z3722,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1167 71),Z2339,Z3816⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2752 u101 101) u119 119) u125 125),Z3941⟩,⟨Z719,Z1514,(R Z3095 u59 59),Z4021⟩,⟨Z952,(R u98 Z1841 98),Z3491,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1214,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z529,Z1404,Z2804,Z3958⟩,⟨Z783,Z1541,(R u63 (R u61 Z3138 61) 63),(R Z4039 u107 107)⟩,⟨(R u82 Z998 82),Z2065,Z3575,(R Z4122 u107 107)⟩⟩,⟨⟨Z275,Z1262,Z2594,(R Z3907 u107 107)⟩,⟨Z612,Z1436,(R u61 Z2919 61),(R Z3977 u79 79)⟩,⟨Z820,Z1649,(R (R Z3225 u125 125) u128 128),(R Z4056 u112 112)⟩,⟨Z1059,(R u98 Z2151 98),Z3632,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z378 u7 7),(R u18 Z1297 18),Z2680,Z3924⟩,⟨Z652,Z1478,Z2997,(R Z4000 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z3352,Z4073⟩,⟨(R u82 Z1107 82),Z2233,Z3758,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1187,Z2344,Z3830⟩,⟨Z497,Z1369,Z2778,Z3945⟩,⟨Z723,Z1527,Z3117,Z4026⟩,⟨Z962,(R u34 Z1918 34),Z3505,Z4099⟩⟩,⟨⟨Z172,Z1222,Z2537,Z3881⟩,⟨Z546,Z1418,Z2878,(R Z3963 u79 79)⟩,⟨Z787,Z1547,(R u61 Z3183 61),Z4043⟩,⟨(R u82 Z1008 82),Z2089,Z3582,(R Z4126 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),Z1268,Z2624,Z3911⟩,⟨Z616,Z1440,(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1656 u95 95) u128 128),Z3318,Z4060⟩,⟨Z1069,(R u98 Z2160 98),Z3641,Z4146⟩⟩,⟨⟨(R Z405 u104 104),(R u18 Z1306 18),Z2691,(R Z3929 u107 107)⟩,⟨Z679,(R (R Z1495 u95 95) u125 125),Z3004,Z4008⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),Z3434,Z4077⟩,⟨(R u82 Z1115 82),Z2265,Z3763,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1196,Z2375,Z3848⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2787,(R Z3950 u107 107)⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1532,(R (R Z3122 u123 123) u128 128),Z4030⟩,⟨Z967,(R u98 Z1950 98),Z3539,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z194,Z1226,(R u34 (R u18 Z2551 18) 34),Z3898⟩,⟨Z588,Z1425,(R (R Z2884 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z793,Z1606,(R u61 Z3187 61),Z4047⟩,⟨Z1021,(R u34 Z2122 34),Z3603,(R Z4130 u109 109)⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1277,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3915⟩,⟨Z620,Z1446,(R (R Z2964 u123 123) u125 125),Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),Z3325,Z4064⟩,⟨Z1076,(R (R Z2195 u47 47) u59 59),Z3649,Z4150⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1322 82),Z2697,Z3933⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),Z3016,Z4013⟩,⟨Z922,Z1766,Z3460,(R Z4083 u109 109)⟩,⟨(R (R Z1150 u7 7) u31 31),Z2283,Z3773,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1156,Z2331,Z3791⟩,⟨(R u65 Z446 65),Z1341,(R (R (R Z2747 u101 101) u119 119) u125 125),Z3938⟩,⟨Z713,Z1504,(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨Z948,(R u34 Z1814 34),Z3467,Z4089⟩⟩,⟨⟨(R u1 Z104 1),Z1211,(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z522,Z1399,Z2799,Z3955⟩,⟨Z780,Z1538,(R u63 (R u61 Z3135 61) 63),Z4035⟩,⟨(R u18 Z984 18),Z2029,Z3559,(R Z4119 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1234,(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨Z603,Z1430,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3974 u79 79)⟩,⟨Z814,(R (R Z1631 u31 31) u64 64),Z3221,Z4052⟩,⟨Z1053,(R u34 Z2137 34),Z3618,(R Z4136 u112 112)⟩⟩,⟨⟨Z372,(R u18 Z1290 18),Z2673,Z3921⟩,⟨Z633,(R u61 Z1466 61),Z2992,(R Z3996 u107 107)⟩,⟨(R u82 Z901 82),(R u98 Z1730 98),Z3337,(R Z4070 u112 112)⟩,⟨(R u18 Z1093 18),Z2229,Z3724,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1177 u95 95) u119 119),Z2341,Z3823⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),Z2753,Z3942⟩,⟨Z720,Z1515,(R (R Z3096 u59 59) u64 64),(R Z4023 u107 107)⟩,⟨Z953,Z1905,Z3493,Z4096⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2488,Z3868⟩,⟨Z530,Z1407,Z2805,Z3959⟩,⟨Z784,Z1542,(R u63 (R u61 Z3139 61) 63),(R Z4040 u109 109)⟩,⟨(R u82 Z999 82),Z2067,Z3577,(R Z4123 u107 107)⟩⟩,⟨⟨Z282,Z1264,Z2604,(R Z3908 u109 109)⟩,⟨Z613,Z1437,(R u61 Z2930 61),(R Z3978 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1653 u95 95),(R (R Z3226 u125 125) u128 128),Z4057⟩,⟨Z1063,(R u98 Z2154 98),Z3633,(R Z4140 u112 112)⟩⟩,⟨⟨(R u71 Z384 71),(R u18 Z1299 18),Z2681,Z3925⟩,⟨(R (R Z666 u79 79) u109 109),Z1479,Z2998,Z4003⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z3395,Z4074⟩,⟨(R u82 Z1108 82),Z2235,Z3760,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1190,Z2345,Z3831⟩,⟨Z498,Z1370,Z2781,Z3946⟩,⟨(R (R Z746 u7 7) u47 47),Z1528,(R (R Z3118 u123 123) u128 128),Z4027⟩,⟨Z963,(R u34 Z1922 34),Z3521,Z4100⟩⟩,⟨⟨Z175,Z1223,Z2538,Z3895⟩,⟨(R (R Z560 u79 79) u107 107),Z1421,(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z789,Z1548,(R u61 Z3184 61),Z4044⟩,⟨(R u82 Z1009 82),Z2100,Z3586,(R Z4127 u109 109)⟩⟩,⟨⟨(R u71 Z329 71),Z1271,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3912⟩,⟨Z617,Z1441,(R (R Z2960 u123 123) u125 125),Z3982⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1657 u95 95) u128 128),Z3319,Z4061⟩,⟨Z1070,(R u98 Z2161 98),Z3642,Z4147⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1308 18),Z2692,(R Z3930 u109 109)⟩,⟨Z681,(R (R Z1496 u95 95) u125 125),Z3007,Z4010⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z3437,Z4078⟩,⟨(R u82 Z1120 82),Z2269,Z3764,Z4163⟩⟩⟩,⟨⟨⟨Z88,Z1197,(R (R Z2376 u109 109) u112 112),Z3849⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),Z2788,(R Z3951 u109 109)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1533,(R u63 (R u61 Z3125 61) 63),Z4031⟩,⟨Z970,(R (R Z1955 u101 101) u104 104),Z3540,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1227,(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z590,Z1426,Z2898,(R Z3968 u79 79)⟩,⟨Z794,Z1617,Z3195,Z4048⟩,⟨Z1023,(R u34 Z2126 34),Z3613,(R Z4131 u109 109)⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1280,Z2647,Z3916⟩,⟨Z621,Z1447,Z2965,Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),Z3327,Z4065⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3697,Z4151⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1323 82),Z2699,Z3934⟩,⟨Z700,Z1500,Z3017,Z4014⟩,⟨Z924,(R Z1769 u39 39),Z3462,(R Z4084 u109 109)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u61 Z2286 61),Z3774,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u71 Z1158 71),Z2332,Z3792⟩,⟨(R u65 Z447 65),Z1343,(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨Z717,Z1512,(R (R Z3093 u59 59) u64 64),Z4019⟩,⟨Z950,(R u98 Z1839 98),Z3488,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1212,(R (R Z2458 u47 47) u64 64),Z3863⟩,⟨Z524,Z1400,Z2800,Z3956⟩,⟨Z781,Z1539,(R u63 (R u61 Z3136 61) 63),Z4036⟩,⟨(R u18 Z985 18),Z2031,Z3561,(R Z4120 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1235,(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨Z604,Z1432,Z2912,(R Z3975 u79 79)⟩,⟨Z815,Z1643,Z3223,(R Z4054 u107 107)⟩,⟨Z1057,(R u98 Z2145 98),Z3619,(R Z4137 u112 112)⟩⟩,⟨⟨(R Z374 u7 7),(R u18 Z1293 18),Z2678,Z3922⟩,⟨Z634,(R u61 Z1467 61),Z2994,(R Z3997 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1731 98),Z3339,Z4071⟩,⟨(R u18 Z1094 18),Z2230,Z3745,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2342,Z3826⟩,⟨(R Z484 u2 2),(R (R Z1366 u31 31) u59 59),Z2755,Z3943⟩,⟨Z721,Z1516,Z3111,(R Z4024 u109 109)⟩,⟨Z960,(R u34 Z1916 34),Z3495,Z4097⟩⟩,⟨⟨Z159,Z1216,Z2513,Z3874⟩,⟨Z531,Z1412,Z2859,Z3960⟩,⟨Z785,Z1545,(R u63 (R u61 Z3140 61) 63),(R Z4041 u112 112)⟩,⟨(R u82 Z1000 82),Z2076,Z3578,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z287,Z1265,(R (R Z2616 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z614,Z1438,Z2947,(R Z3979 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1654 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z4058⟩,⟨Z1064,(R u98 Z2157 98),Z3635,Z4143⟩⟩,⟨⟨(R u71 Z385 71),(R u18 Z1302 18),Z2682,Z3926⟩,⟨(R (R Z670 u79 79) u109 109),Z1481,Z3001,Z4004⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),Z3397,Z4075⟩,⟨(R u82 Z1109 82),Z2240,Z3761,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,Z2354,Z3832⟩,⟨(R Z509 u66 66),Z1381,Z2782,Z3947⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨Z964,(R u34 Z1923 34),Z3524,Z4101⟩⟩,⟨⟨Z184,Z1224,Z2539,Z3896⟩,⟨(R (R Z564 u79 79) u107 107),Z1423,(R (R Z2881 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z790,Z1551,(R u61 Z3185 61),Z4045⟩,⟨(R u82 Z1011 82),(R (R Z2112 u107 107) u109 109),Z3591,(R Z4128 u109 109)⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1273,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨Z618,Z1442,(R (R Z2961 u123 123) u125 125),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z3321,Z4062⟩,⟨Z1072,(R (R Z2191 u47 47) u59 59),Z3644,Z4148⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1316 82),Z2693,(R Z3931 u112 112)⟩,⟨Z694,(R (R Z1497 u95 95) u125 125),Z3013,Z4011⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),Z3439,(R Z4081 u107 107)⟩,⟨Z1129,(R (R Z2271 u107 107) u112 112),Z3765,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1199,(R (R Z2377 u109 109) u112 112),Z3854⟩,⟨Z517,(R (R Z1393 u95 95) u123 123),Z2793,(R Z3952 u112 112)⟩,⟨Z777,Z1534,(R u63 (R u61 Z3126 61) 63),Z4032⟩,⟨(R u18 Z971 18),Z2025,Z3542,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1228,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z595,Z1427,(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨Z795,(R (R Z1628 u31 31) u64 64),Z3196,Z4049⟩,⟨Z1038,(R u34 Z2131 34),Z3614,(R Z4132 u109 109)⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1282,Z2652,Z3917⟩,⟨Z622,(R u61 Z1454 61),Z2966,Z3988⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),Z3328,Z4066⟩,⟨(R u18 Z1083 18),Z2223,Z3716,Z4152⟩⟩,⟨⟨(R u65 Z437 65),(R u82 Z1325 82),Z2700,Z3935⟩,⟨Z701,Z1501,Z3071,Z4015⟩,⟨Z934,(R u34 Z1800 34),Z3463,(R Z4085 u112 112)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u61 Z2295 61),Z3784,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u71 Z1161 71),Z2333,Z3800⟩,⟨(R u65 Z449 65),Z1349,(R (R (R Z2750 u101 101) u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z718,Z1513,(R (R Z3094 u59 59) u64 64),Z4020⟩,⟨Z951,(R u98 Z1840 98),Z3489,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,(R (R Z2459 u47 47) u64 64),Z3864⟩,⟨Z525,Z1401,Z2802,Z3957⟩,⟨Z782,Z1540,(R u63 (R u61 Z3137 61) 63),Z4037⟩,⟨(R u82 Z997 82),Z2064,Z3572,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R u98 (R u82 Z2587 82) 98),Z3905⟩,⟨Z610,Z1433,(R u61 Z2918 61),(R Z3976 u79 79)⟩,⟨Z817,Z1646,(R (R Z3224 u125 125) u128 128),(R Z4055 u109 109)⟩,⟨Z1058,(R u98 Z2148 98),Z3620,(R Z4138 u112 112)⟩⟩,⟨⟨(R Z377 u7 7),(R u18 Z1296 18),Z2679,Z3923⟩,⟨Z650,(R Z1468 u31 31),Z2995,(R Z3998 u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1732 98),Z3341,Z4072⟩,⟨(R u82 Z1103 82),Z2231,Z3756,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,Z2343,Z3829⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2776,Z3944⟩,⟨Z722,Z1525,Z3112,(R Z4025 u112 112)⟩,⟨Z961,(R u34 Z1917 34),Z3496,Z4098⟩⟩,⟨⟨(R Z165 u2 2),Z1217,Z2525,Z3875⟩,⟨Z541,Z1413,Z2875,(R Z3962 u79 79)⟩,⟨Z786,Z1546,Z3177,Z4042⟩,⟨(R u82 Z1007 82),Z2077,Z3579,(R Z4125 u109 109)⟩⟩,⟨⟨Z288,Z1267,(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨Z615,Z1439,Z2958,(R Z3980 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1655 u95 95) u128 128),Z3317,Z4059⟩,⟨Z1065,(R u98 Z2158 98),Z3639,Z4144⟩⟩,⟨⟨(R u71 Z387 71),(R u18 Z1303 18),Z2690,Z3927⟩,⟨Z671,Z1490,Z3003,Z4007⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z3412,Z4076⟩,⟨(R u82 Z1113 82),Z2242,Z3762,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,Z2374,Z3847⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2783,Z3948⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1530,(R (R Z3120 u123 123) u128 128),Z4029⟩,⟨Z966,(R u98 Z1948 98),Z3536,Z4102⟩⟩,⟨⟨Z185,Z1225,Z2541,(R Z3897 u79 79)⟩,⟨Z565,Z1424,(R (R Z2883 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨Z792,Z1552,(R u61 Z3186 61),Z4046⟩,⟨(R u82 Z1012 82),Z2117,Z3602,(R Z4129 u109 109)⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1274,(R (R (R Z2645 u99 99) u119 119) u123 123),Z3914⟩,⟨Z619,Z1444,(R Z2962 u123 123),Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),Z3324,Z4063⟩,⟨Z1074,(R (R Z2193 u47 47) u59 59),Z3645,Z4149⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1319 82),Z2696,Z3932⟩,⟨Z695,(R Z1498 u125 125),Z3015,Z4012⟩,⟨Z917,Z1754,Z3452,(R Z4082 u107 107)⟩,⟨Z1130,(R u61 Z2282 61),Z3771,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1202,(R (R Z2378 u109 109) u112 112),Z3858⟩,⟨Z518,Z1394,Z2794,Z3953⟩,⟨Z778,Z1535,(R u63 (R u61 Z3127 61) 63),Z4033⟩,⟨(R u18 Z972 18),Z2026,Z3543,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1229,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z597,Z1428,(R (R Z2907 u119 119) u128 128),(R (R Z3971 u79 79) u109 109)⟩,⟨Z796,(R (R Z1629 u31 31) u64 64),(R Z3203 u64 64),Z4050⟩,⟨Z1048,(R u34 Z2132 34),Z3616,(R Z4134 u112 112)⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1285,Z2653,Z3918⟩,⟨Z631,(R u61 Z1456 61),Z2989,Z3992⟩,⟨(R u18 Z890 18),(R u34 Z1721 34),Z3333,(R Z4068 u107 107)⟩,⟨(R u18 Z1087 18),Z2224,Z3719,Z4153⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1329 82),(R u61 Z2718 61),Z3936⟩,⟨Z703,Z1502,Z3086,Z4016⟩,⟨Z935,(R u34 Z1802 34),Z3464,(R Z4086 u112 112)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2329,Z3787,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
