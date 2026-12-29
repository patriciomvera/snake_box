import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362034262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994466657705893576714) (lf 133605092925651) (lf 3522841)) (node (lf 10182981059645284720658) (lf 1466419) (lf 9150593986187843141784) (lf 3244381)) (node (lf 50029859659787) (lf 106115288719513) (lf 66528037642313) (lf 100065759117336)) (node (lf 106113677893785) (lf 1499311) (lf 68727329415253) (lf 16241279011))) (node (node (node (lf 92919001391241) (lf 16912449626) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 16443416787) (lf 3162407)) (node (lf 30238650327059) (lf 6863008549520194945170) (lf 53332555702301) (lf 3211631)) (node (lf 86322065875085) (lf 1531963) (lf 15839543466) (lf 100066027552796)) (node (lf 1400995) (lf 106115557171377) (lf 9298276040563618513108) (lf 131953073193006))) (node (node (node (lf 3154370567) (lf 16912449637) (lf 3154370567) (lf 3154370567)) (lf 11879702699) (lf 1777753) (lf 3391803)) (node (lf 118209782145171) (lf 12685090997) (lf 1585320401054597152) (lf 3506553)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 7584194641) (lf 100066161770526)) (node (lf 30239724216359) (lf 126458200129670) (lf 136905573990584) (lf 138550679928886))) (node (node (lf 3422740499) (lf 106114751783085) (lf 136904298930391) (lf 3342661)) (node (lf 6789122479188201341064) (lf 12282388631) (lf 1908965) (lf 100065222246416)) (node (lf 53328528777241) (lf 139101174472885) (lf 1666395641519816786) (lf 12214255651)) (node (lf 7046766631) (lf 7315628109) (lf 3187075) (lf 123158187999296)))) (node (node (node (node (lf 10872832134) (lf 126458199326806) (lf 10872832134) (lf 10872832134)) (lf 1417261) (lf 117661972979858) (lf 3522845)) (node (lf 117108257235091) (lf 32439284424723) (lf 190221686366234) (lf 3440993)) (node (lf 85232590957988797898440714) (lf 136901614297241) (lf 132506789404841) (lf 117657945423896)) (node (lf 123708011454621) (lf 1581121) (lf 112434676543674628493180980) (lf 16912449571))) (node (node (node (lf 106507) (lf 131956428636256) (lf 106507) (lf 106507)) (lf 15906349229) (lf 16443482325) (lf 3211569)) (node (lf 47832447049751) (lf 1482805) (lf 123709890928797) (lf 3391859)) (node (lf 121506572230797) (lf 1414163272302936090) (lf 13429734148748914294828) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 102266795671606))) (node (node (node (lf 44533509398537) (lf 136354877866086) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 66526963769431) (lf 3350935)) (node (lf 7896026205551422750854) (lf 16443220149) (lf 123709823844512) (lf 3375485)) (node (lf 18144022470681) (lf 68723570860061) (lf 7583965233) (lf 117658348077086)) (node (lf 56628540137479) (lf 5436416009) (lf 1711436585663037532) (lf 12482986042))) (node (node (lf 10403094675) (lf 132503030849705) (lf 136903762043033) (lf 3359063)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 7047274595) (lf 117657408552976)) (node (lf 35736342700049) (lf 139100905971869) (lf 134706483716307) (lf 12885426211)) (node (lf 7046897705) (lf 53331750363153) (lf 3326211) (lf 131954281152576)))) (node (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 4094042157) (lf 7852433491) (lf 3490079)) (node (lf 117108525703317) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3162467)) (node (lf 102265051635858) (lf 106115288604825) (lf 136905372803241) (lf 126454038577176)) (node (lf 123708011454609) (lf 1441187618913452080) (lf 136905641320629) (lf 105564793733166))) (node (node (node (lf 1155085) (lf 15435874405) (lf 1155085) (lf 1155085)) (lf 26941189349415) (lf 1761367) (lf 3326259)) (node (lf 118207768879251) (lf 3825639445) (lf 123160135106716) (lf 3277173)) (node (lf 6936696433977169445004) (lf 12685107355) (lf 139104396091565) (lf 126454307012636)) (node (lf 1417385) (lf 15302557896) (lf 1693419988130267192) (lf 12214550582))) (node (node (node (lf 87970662154376) (lf 138554572243056) (lf 87970662154376) (lf 87970662154376)) (lf 62126769446959) (lf 66526963769429) (lf 3506497)) (node (lf 48932092911641) (lf 11437233557518980268054) (lf 13060754226330580041762) (lf 3506557)) (node (lf 18144022437905) (lf 68723839311901) (lf 132506990739632) (lf 15369224222)) (node (lf 127005875314855) (lf 1908937) (lf 139104664527069) (lf 126456320278586))) (node (node (lf 12013723795) (lf 106114751766673) (lf 136904298930377) (lf 3539287)) (node (lf 50029859676187) (lf 66524279136281) (lf 15638257891) (lf 126453501706256)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 134156727894194) (lf 14362632278)) (node (lf 15637749927) (lf 50033618231379) (lf 3514795) (lf 14362001475)))) (node (node (node (node (lf 1237127) (lf 15435874394) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 6241820693) (lf 3227941)) (node (lf 17044108140563) (lf 133603213615283) (lf 68725718605901) (lf 3211625)) (node (lf 51131384569877) (lf 7084382990303170461848) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 352291) (lf 12953559225) (lf 139104933028053) (lf 123156980039726))) (node (node (node (lf 2080514059) (lf 16241279077) (lf 2080514059) (lf 2080514059)) (lf 401455) (lf 188022394642454) (lf 3506487)) (node (lf 100615582834823) (lf 12416622771) (lf 53332287299617) (lf 3375481)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 843823) (lf 138548935098396)) (node (lf 1876141) (lf 15503909065) (lf 136905641238713) (lf 126456051843126))) (node (node (lf 1204243) (lf 35737416572945) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 860261) (lf 85771570872336)) (node (lf 53328528793617) (lf 103916399599773) (lf 132506990739632) (lf 136350046027806)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 139104597409980) (lf 138550948364346))) (node (node (lf 14161436819) (lf 132504104607913) (lf 9150593986187843240136) (lf 3440987)) (node (lf 50031738724379) (lf 66524816023577) (lf 1908841) (lf 138548129792016)) (node (lf 123705863954585) (lf 1581215) (lf 2007157) (lf 15435874339)) (node (lf 15637749897) (lf 63227757748243) (lf 3277077) (lf 16107044931))))) (node (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 118211795902611) (lf 3244315)) (node (lf 10182981059645553156114) (lf 32439284441139) (lf 9150593986187708924056) (lf 3318163)) (node (lf 50031738740763) (lf 136902151184567) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 123705863938201) (lf 1499295) (lf 68727329415221) (lf 16241680498))) (node (node (node (lf 110511187435657) (lf 15033213024) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 14832836821) (lf 3309863)) (node (lf 47832446984211) (lf 8929061901273753084066) (lf 68725987057693) (lf 3285391)) (node (lf 103914386186389) (lf 33539064487963) (lf 1941613) (lf 102265050841116)) (node (lf 1466531) (lf 869298094524989600) (lf 9298276040563618513076) (lf 133052584837166))) (node (node (node (lf 3288473613) (lf 16913309820) (lf 3288473613) (lf 3288473613)) (lf 11879702695) (lf 53332287348821) (lf 3440955)) (node (lf 118208171532423) (lf 12416622741) (lf 123709890961569) (lf 3539321)) (node (lf 10805829783) (lf 68723839311931) (lf 7584194609) (lf 102265185058846)) (node (lf 56628540153895) (lf 1646665) (lf 136904768684216) (lf 105565599039546))) (node (node (lf 3422773267) (lf 97318524526737) (lf 123709622509721) (lf 3211601)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 1941733) (lf 102264245534736)) (node (lf 35736342732817) (lf 106115557073053) (lf 1666395641519816754) (lf 12215148598)) (node (lf 3825606697) (lf 62128917192781) (lf 3227907) (lf 12885729344)))) (node (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 3288703019) (lf 133055269986450) (lf 3359007)) (node (lf 99516339626131) (lf 63225878470707) (lf 190221619183642) (lf 3490145)) (node (lf 87421711769747) (lf 106115288703129) (lf 136904835915977) (lf 10201284632)) (node (lf 106113677861009) (lf 35738222010417) (lf 112434676557187076642734132) (lf 16912769148))) (node (node (node (lf 221195) (lf 133055940280416) (lf 221195) (lf 221195)) (lf 15906218125) (lf 14832803989) (lf 3162419)) (node (lf 47832446984199) (lf 3825639475) (lf 139103322218653) (lf 3424627)) (node (lf 121508719763613) (lf 1414162721943142426) (lf 16980517101) (lf 10469720092)) (node (lf 1384611) (lf 1745097) (lf 2039929) (lf 105565330604086))) (node (node (node (lf 97316510998665) (lf 138553901154406) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622125) (lf 53332287348761) (lf 3375425)) (node (lf 1253401) (lf 16443154581) (lf 15101296800) (lf 3391869)) (node (lf 18144022470673) (lf 68723839311925) (lf 13577312604388730732592) (lf 10603937822)) (node (lf 88859811084653856798556166) (lf 7047159881) (lf 1711436585663037500) (lf 123157785346106))) (node (node (lf 12013707411) (lf 106114751783057) (lf 136904298930389) (lf 3408215)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 57731273482279) (lf 9664413712)) (node (lf 53328528744465) (lf 139100905906333) (lf 134706483716275) (lf 12886237248)) (node (lf 7046766601) (lf 62128917192721) (lf 3350935) (lf 133053792796736)))) (node (node (node (node (lf 2617434119) (lf 15033172058) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 6241853525) (lf 3522847)) (node (lf 117110136348821) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3195235)) (node (lf 102265185853586) (lf 136902151184553) (lf 132506789159081) (lf 131951596797976)) (node (lf 7084274890716363292816) (lf 1441187618913452064) (lf 139104664576213) (lf 11677491246))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 48934106587159) (lf 3359031)) (node (lf 87421443301511) (lf 7852204085) (lf 138553297895580) (lf 3309941)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 1135039063399366828) (lf 131951865233436)) (node (lf 1482921) (lf 1761481) (lf 1693419988130136120) (lf 123157516910646))) (node (node (node (lf 96767761850508) (lf 136355683172466) (lf 96767761850508) (lf 96767761850508)) (lf 62125695688721) (lf 66526963769417) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 16309346531) (lf 3539325)) (node (lf 35736342749209) (lf 106115557187757) (lf 132506990739632) (lf 126454441230366)) (node (lf 127005875364007) (lf 1646729) (lf 139104664527037) (lf 131953878499386))) (node (node (lf 14161207443) (lf 132504104607917) (lf 123709622395033) (lf 3293529)) (node (lf 32437539397651) (lf 35737953542169) (lf 128108608643239) (lf 131951059927056)) (node (lf 88521357631633) (lf 1581243) (lf 134156727763122) (lf 737315)) (node (lf 12416589993) (lf 63228026200147) (lf 3547567) (lf 737347)))) (node (node (node (node (lf 1368199) (lf 16107044954) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 7852433429) (lf 3260709)) (node (lf 30238650343447) (lf 133602810945683) (lf 68725718605853) (lf 3342697)) (node (lf 85837127663781805736280084) (lf 9150449853405433594024) (lf 1941731) (lf 86871887822876)) (node (lf 417827) (lf 12953526449) (lf 139104933028021) (lf 11677769774))) (node (node (node (lf 2080514055) (lf 16242221170) (lf 2080514055) (lf 2080514055)) (lf 3154468903) (lf 188022327492630) (lf 3522871)) (node (lf 118207768879239) (lf 12685058227) (lf 1585320401323098192) (lf 3408249)) (node (lf 8117414157133615890572) (lf 1548349) (lf 201218144911406) (lf 10603487262)) (node (lf 1876149) (lf 1892567) (lf 136905641107641) (lf 131953610063926))) (node (node (lf 1543675923) (lf 62126769446953) (lf 123709622509781) (lf 3227973)) (node (lf 101715094462601) (lf 12416639155) (lf 893029) (lf 86871082516496)) (node (lf 53330676293663) (lf 139100906021037) (lf 1990771) (lf 138549069316126)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 139104597278908) (lf 12885450816))) (node (node (lf 7748434236364146507923) (lf 132503030800529) (lf 8265118743802991411352) (lf 3473755)) (node (lf 32437673615379) (lf 94298575369917379513745432) (lf 66528037642343) (lf 85772107743256)) (node (lf 123705863954577) (lf 1532087) (lf 68727597867123) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 102157552558725185994768402) (lf 3375385) (lf 16241279043))))) (node (node (node (node (node (lf 1335431) (lf 14362124374) (lf 1335431) (lf 1335431)) (lf 12550774955) (lf 133604958691475) (lf 3391773)) (node (lf 86321931657363) (lf 63225610018867) (lf 190221686366290) (lf 3375457)) (node (lf 50031738707987) (lf 101717107875993) (lf 136905372803303) (lf 105563317338136)) (node (lf 106113677893777) (lf 1433759) (lf 68727597867061) (lf 16643981347))) (node (node (node (lf 900812294115631238) (lf 15369764960) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 16443449557) (lf 3244331)) (node (lf 30238650327047) (lf 8929061900174174208146) (lf 105180088500219139439820828) (lf 3457393)) (node (lf 121506572230805) (lf 1414163272303001642) (lf 68727060930637) (lf 105563585773596)) (node (lf 1859747) (lf 680003) (lf 9150688575524852891828) (lf 136351119769646))) (node (node (node (lf 5435957257) (lf 131956831289446) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 66526426882133) (lf 3506491)) (node (lf 118209782145159) (lf 16443187381) (lf 15101296856) (lf 3187075)) (node (lf 87971601793174) (lf 68723570860085) (lf 7584161873) (lf 105563719991326)) (node (lf 30239724199943) (lf 5973352521) (lf 2072701) (lf 12482797626))) (node (node (lf 5570453523) (lf 132503030849709) (lf 136903762043081) (lf 3162451)) (node (lf 7969822190145161576596) (lf 1515577) (lf 2007269) (lf 105562780467216)) (node (lf 53328528777233) (lf 139101174472877) (lf 1666395641519685682) (lf 12482723875)) (node (lf 3288670217) (lf 53331750395921) (lf 3285391) (lf 15369502784)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 1744981) (lf 3408159)) (node (lf 117108525670547) (lf 63225610002451) (lf 1810525) (lf 3514795)) (node (lf 102814874558611) (lf 136902151184565) (lf 136904835915945) (lf 123155503644696)) (node (lf 123705863905425) (lf 35738221944865) (lf 139104933028083) (lf 100067235512366))) (node (node (node (lf 352267) (lf 136354475212896) (lf 352267) (lf 352267)) (lf 8707709976289488486540) (lf 16443416725) (lf 3277107)) (node (lf 87421443301523) (lf 4094074931) (lf 139103053717661) (lf 3506547)) (node (lf 103914386137229) (lf 12685107379) (lf 16175177901) (lf 123155772080156)) (node (lf 1417379) (lf 1876169) (lf 66528305946681) (lf 12214362166))) (node (node (node (lf 97317584773257) (lf 133057014022256) (lf 97317584773257) (lf 97317584773257)) (lf 35737416622121) (lf 66526426882121) (lf 3408193)) (node (lf 31338296188951) (lf 9002857885867424759956) (lf 15101264032) (lf 3416479)) (node (lf 35736342749213) (lf 35738221912093) (lf 132507057856689) (lf 123155906297886)) (node (lf 127005338443943) (lf 7047028745) (lf 1711436585662906428) (lf 12483076154))) (node (node (lf 14161191059) (lf 132504104607919) (lf 123709622493337) (lf 3424599)) (node (lf 1269787) (lf 66524816023607) (lf 7047274535) (lf 123154966773776)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 134706483585203) (lf 1335363)) (node (lf 11879653543) (lf 12396716465226405969936) (lf 3449251) (lf 136352327729216)))) (node (node (node (node (lf 1122439) (lf 827482) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 7852466261) (lf 3178789)) (node (lf 954862087519248530) (lf 133602945179827) (lf 53332555816989) (lf 3309923)) (node (lf 1286173) (lf 136902151184537) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 8265006124671624741008) (lf 1441187618913386528) (lf 139104664576181) (lf 117659421818926))) (node (node (node (lf 11543904397) (lf 16107044965) (lf 11543904397) (lf 11543904397)) (lf 3288719403) (lf 188022394642514) (lf 3408183)) (node (lf 100615985504407) (lf 4094074901) (lf 1843297) (lf 3342709)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 925799) (lf 133051376877596)) (node (lf 1876137) (lf 1892553) (lf 1693419987324829752) (lf 12214640694))) (node (node (node (lf 96767761850504) (lf 138554706460786) (lf 96767761850504) (lf 96767761850504)) (lf 35737416605713) (lf 66526963769369) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 1089997568963535010) (lf 3383707)) (node (lf 53328528793625) (lf 103916399665309) (lf 16175169712) (lf 131951999451166)) (node (lf 127005875298439) (lf 15638143177) (lf 139104664395965) (lf 133053390143546))) (node (node (lf 12013756563) (lf 132503030833297) (lf 136904298930329) (lf 3359067)) (node (lf 50029725442067) (lf 66524816023605) (lf 15638257831) (lf 133050571571216)) (node (lf 123705863954589) (lf 1581239) (lf 1099011914909499570) (lf 1335386)) (node (lf 15637815465) (lf 63228026216531) (lf 3383707) (lf 15033172035)))) (node (node (node (node (lf 84122371432583) (lf 16241279066) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 14564368595) (lf 3309861)) (node (lf 47830836387863) (lf 133602945163411) (lf 68725987057749) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 9150449853405433594008) (lf 15906660523) (lf 10940022812)) (node (lf 811043) (lf 12953526433) (lf 136905641074869) (lf 15369355310))) (node (node (node (lf 3154370577) (lf 16643981413) (lf 3154370577) (lf 3154370577)) (lf 385067) (lf 14430134423) (lf 3211577)) (node (lf 118209782161559) (lf 12148170901) (lf 1585320401323098144) (lf 3424633)) (node (lf 1302559) (lf 35738222026805) (lf 1974385) (lf 10940039198)) (node (lf 1026919682631073954) (lf 1761415) (lf 136905574121688) (lf 133053121708086))) (node (node (lf 1812111379) (lf 62126769446929) (lf 136903762043093) (lf 3260741)) (node (lf 101715094446217) (lf 101717107957911) (lf 958565) (lf 10939924496)) (node (lf 18143888220177) (lf 139100906021021) (lf 64329148555315) (lf 11677319203)) (node (lf 1384489) (lf 7315529805) (lf 139104060407996) (lf 117660629778496))) (node (node (lf 15944596496403) (lf 132504104607889) (lf 9150593986187843240088) (lf 3490139)) (node (lf 50029859659795) (lf 101717107974297) (lf 66527500755017) (lf 86871619387416)) (node (lf 123708011454623) (lf 1532079) (lf 66528306159701) (lf 16107044899)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 3424537) (lf 16643981379))))) (node (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 133605092909203) (lf 3490077)) (node (lf 99516071190675) (lf 63225878454323) (lf 1558296054712647706) (lf 3408225)) (node (lf 50031738707979) (lf 136901614297257) (lf 132506789404873) (lf 10201096216)) (node (lf 123705863938193) (lf 864793395251757214) (lf 112434528969722038816768052) (lf 16644333688))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 14564368533) (lf 3309867)) (node (lf 47830836371463) (lf 8929061901273685835922) (lf 139103322218709) (lf 3359091)) (node (lf 103914386186381) (lf 1414163272303001626) (lf 68726792233005) (lf 10469531676)) (node (lf 368681) (lf 811075) (lf 9298262528114529304756) (lf 138550143057966))) (node (node (node (lf 5436219409) (lf 133056342933606) (lf 5436219409) (lf 5436219409)) (lf 96768768688294) (lf 53332287348809) (lf 3522875)) (node (lf 6715326495144419672198) (lf 12685058197) (lf 123709823844512) (lf 3219847)) (node (lf 1318945) (lf 68723570860077) (lf 7584161841) (lf 10603749406)) (node (lf 56628540203047) (lf 7047094345) (lf 68727329235005) (lf 117660227125306))) (node (node (lf 10134659219) (lf 97318524493969) (lf 119311441666201) (lf 3342675)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 1892455) (lf 9664225296)) (node (lf 53330676293661) (lf 139101174472861) (lf 1666395090623021106) (lf 12483584058)) (node (lf 7046832169) (lf 62128917192777) (lf 3293443) (lf 126456722931776)))) (node (node (node (node (lf 188423) (lf 136353804124246) (lf 188423) (lf 188423)) (lf 7315234859) (lf 5973385299) (lf 3440927)) (node (lf 99516339658901) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3539297)) (node (lf 102815008776339) (lf 136901614280857) (lf 136905372803273) (lf 15369175064)) (node (lf 123708011454617) (lf 11806208974138999439392) (lf 136905641320661) (lf 102266258800686))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 9003002018649834406036) (lf 3309875)) (node (lf 100615582834835) (lf 7852171315) (lf 138553499295956) (lf 3539315)) (node (lf 121506572181645) (lf 12685107371) (lf 16980484269) (lf 15369207836)) (node (lf 1482915) (lf 1876181) (lf 1693419988130267224) (lf 117659958689846))) (node (node (node (lf 792721505079361672) (lf 136355548954736) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622097) (lf 66526426882073) (lf 3440961)) (node (lf 48932092846103) (lf 1499191) (lf 1859683) (lf 3441021)) (node (lf 53328528793629) (lf 68723839311917) (lf 16175169768) (lf 10604027934)) (node (lf 100616656707719) (lf 1777865) (lf 1711436585126035516) (lf 15369453626))) (node (node (lf 10403111059) (lf 132503030849681) (lf 136903762026649) (lf 3490135)) (node (lf 32437673631771) (lf 66524279136297) (lf 6913024039) (lf 15369109520)) (node (lf 53330676293649) (lf 9298023808194401697964) (lf 134156727894226) (lf 14362001443)) (node (lf 12416524455) (lf 1728595) (lf 3482023) (lf 138551351017536)))) (node (node (node (node (lf 11208417415) (lf 1876058) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 5973385237) (lf 3195173)) (node (lf 1237015) (lf 102816485367955) (lf 68725718605909) (lf 3342691)) (node (lf 51129237069845) (lf 136901614182553) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 319523) (lf 1441187618644951072) (lf 134706483601589) (lf 11677679662))) (node (node (node (lf 11544002701) (lf 16108003440) (lf 11544002701) (lf 11544002701)) (lf 3288719399) (lf 1540279456911474710) (lf 3424567)) (node (lf 118208171548823) (lf 7852236853) (lf 53332555800609) (lf 3252619)) (node (lf 8117414157133615939724) (lf 12550824107) (lf 925743) (lf 136349911810076)) (node (lf 1482925) (lf 1646727) (lf 136905641238745) (lf 15369420854))) (node (node (node (lf 792721505079361672) (lf 138555109113976) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446957) (lf 66526426767385) (lf 3178821)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 827491) (lf 83572547584016)) (node (lf 35736342749201) (lf 139100906021045) (lf 16175136944) (lf 133051511095326)) (node (lf 6715398561535624495238) (lf 14564270217) (lf 139104597410012) (lf 136351925076026))) (node (node (lf 14161240211) (lf 106114751733905) (lf 136903761928345) (lf 3391835)) (node (lf 32437539397643) (lf 66524816023593) (lf 127558852821158) (lf 136349106503696)) (node (lf 88521357598865) (lf 1581231) (lf 133605831098546) (lf 15033720928)) (node (lf 15637881001) (lf 50033618214931) (lf 3178773) (lf 15435874371)))) (node (node (node (node (lf 92919001325703) (lf 16643981402) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 14832804051) (lf 3326245)) (node (lf 47832447000599) (lf 133603213598867) (lf 68725987057741) (lf 3309933)) (node (lf 121506840682651) (lf 9150449853405433495704) (lf 1941675) (lf 95667980976156)) (node (lf 1368227) (lf 12953460897) (lf 139104664330421) (lf 126455514972206))) (node (node (node (lf 3154370571) (lf 16644874360) (lf 3154370571) (lf 3154370571)) (lf 385063) (lf 118761685926038) (lf 3359035)) (node (lf 118208171532435) (lf 16443154611) (lf 1585320401323032608) (lf 3449251)) (node (lf 18144022454295) (lf 35738222026797) (lf 7584194665) (lf 95668115193886)) (node (lf 1368103) (lf 1892487) (lf 136905574121656) (lf 136351656640566))) (node (node (lf 3422724115) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3293509)) (node (lf 119309428007049) (lf 12416639143) (lf 1876195) (lf 95667175669776)) (node (lf 35736342732825) (lf 106115557138589) (lf 64329148424243) (lf 11678277678)) (node (lf 3288670247) (lf 5436448781) (lf 3162371) (lf 12885639232))) (node (node (lf 46731190542357) (lf 7084346957107568115856) (lf 9150562459341049888920) (lf 3539291)) (node (lf 32437673615371) (lf 136901614297269) (lf 66527500754985) (lf 95667712540696)) (node (lf 88521223381137) (lf 1532063) (lf 66528306159669) (lf 16107462768)) (node (lf 32438747504683) (lf 102158438020455122562727954) (lf 3490073) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94e129825d0f21 0x94c36f82510dc9 0x211429b879e84a7 0x14d429c87a0908b) (w 0xf43784845908a 0x216e36a860a90b3 0x217e0a0885d8c96 0x192a430c4550e21)) (q (w 0x115438948638daa 0x502432c84f1052 0x17cc32948678206 0x209a434c3970ca7) (w 0x1af2430c84910c2 0x21b6327886b8d7e 0x21c61cb886f8b62 0xec2439c1030f95))) (q (q (w 0x1afc344446788ce 0x130243bc6bd10eb 0x40c3e8487982b6 0x216c342487b9032) (w 0x21fe36a86b890fb 0x22062f686bd0b65 0x18fa441c6d50d09 0x221e34288858daa)) (q (w 0x6a432f86830c39 0x18ca445c3a91113 0x17c4360487f90fe 0x184e2f98612911b) (w 0x223e40d84950e65 0x56c448c0a910cd 0x22561a087329127 0x225e0ad81570dd9)))) (q (q (q (w 0xa7e0d1829f0011 0x1854315c6c50c55 0xb4a44cc1a90522 0xd0c1c8489b85da) (w 0x227e15c82a0913b 0x228610d821f0bb1 0xc94451c8850c95 0x56c1a18393114b)) (q (w 0x22a6295854e914f 0x15ca0e9c1d309ed 0x11cc26648ab8b1a 0x1b2c3668686915b) (w 0xde41bb873e915f 0x22ce3b880089163 0x1a2a45ac5f50d91 0x22e632888b78d1a))) (q (q (w 0x17b431b48bb897e 0x22f645a860a8c6f 0x193245fc87d097d 0xe54460c6cb0d9a) (w 0x231636a86749187 0x17c432248c78d0a 0x190636686409193 0x232433e48cb8c1a)) (q (w 0x1dd63ba80089193 0x22466c8c50d91 0x1dac00448cf8f16 0x1dde3bb80088ed7) (w 0xec23b3c7670011 0x1334468c47308da 0x235625383b091a7 0xe52233c45f08cd))))) (q (q (q (q (w 0x205c46948d79172 0x236e36a863291b3 0x16ca446c88d0b65 0x236c32548dd90da) (w 0xc9a470c2d711bf 0x17c431c48e38502 0x239e30882d711cb 0x183c474c6bf0cd9)) (q (w 0x19a2476c43911d7 0x23c635c88ef8daa 0x22479c6370c1d 0x223433747638ec6) (w 0x1ebc176880e911b 0x11243df48f58fba 0x1a1247bc7b30f5e 0x1b3436548f991de))) (q (q (w 0x17c62f8861091f7 0x20b2308c4690b81 0x23f63d987e105da 0x18b247fc7b711a5) (w 0x179630d82930bca 0x18b640387710379 0x17623b8c6570751 0x6f2480c4e309ca)) (q (w 0x140a3c5c8430f16 0x187a421c5370a72 0x22222f5c1a90bd6 0x10e2158c3a90562) (w 0x16342e0461f8cd2 0x137c27285708cd3 0x240e32086349113 0x15c2482c2d9064e)))) (q (q (q (w 0x134c29049078b1a 0x242e36686769213 0x243e243890d8cd6 0x244640585051011) (w 0x2062489c2e50b81 0xd0439c491587ea 0xd0439849178686 0xd043ea49198fa2)) (q (w 0xd443d3491b8e6a 0x1d7c004491d8e3e 0x137c272856e923f 0x117c201843e9243) (w 0x7660cf81d89247 0x24960f681f10aad 0x249e27084e50b7d 0x1a92494c3d50aad))) (q (q (w 0x11243d245ef8bde 0x126c40946a58f2a 0xc72495c72d105e 0x1aaa18ec31f0366) (w 0x1aae321831f8d7e 0x192c496c6d50d4d 0x24c64608392925f 0x1b3431a49338b9a)) (q (w 0x1a9a49bc6a9126b 0x221435c48b5916a 0x17342f686ce9273 0x2fc00445ed8d7a) (w 0x23ec35d46bd8186 0x24f62d885c91277 0x185449fc6c50bbd 0x16c24a0c1a90002)))))) (q (q (q (q (q (w 0x15f42d9494389f2 0x251622a85b28afb 0x1aa24a3c57b0eb1 0x24b435c46a98d9a) (w 0x252e12485549293 0x1a9e2fa86a70ac5 0x1d6a012c3d70049 0x177c0004947928e)) (q (w 0x15ec2b245df8bc2 0xb5c43f85b48bc3 0xbac176871690ff 0x253e4518328929b) (w 0x25463c682ed0f21 0x191a4a9c2eb0f51 0x148c2e745f38be6 0x251617889448c8f))) (q (q (w 0x13560d284df09a9 0xe5a4aac8850d91 0x14ac290495785da 0x256e2bc856292b3) (w 0x176a4aec5790bad 0xb4a4afc5790676 0x14ac2eb49619206 0x2596176874492c7)) (q (w 0xb524b3c28b0acd 0xf4376496991be 0x240c192496b8e9a 0x177416485d69207) (w 0x25be145832692db 0x224b8c277009d 0x153a4b9c0b3015a 0x148c2a749758a0e)))) (q (q (q (w 0x25e6124855692ef 0x19924bdc4290bb9 0x7ea332c6570d8a 0x1bca4bec3d307a2) (w 0x94e12987a1049e 0xec24bfc2f10fd9 0x10fc4c0c3b308b6 0x107420f84c49307)) (q (w 0xecc4c189858762 0x26261d983b0930f 0xec24c5c3490e49 0x7d428b498d8846) (w 0xec24c7c54f0aaa 0x132a4c8c42507ae 0x11c41d8499382ea 0x265e1e783b0932b))) (q (q (w 0x252a49ac9350ced 0x107c1d849998a46 0x170c16285a69337 0x113c2d9499d8b7a) (w 0x26862bc85bc933f 0x16f42e081f70a29 0x26961e784cc9347 0x17d62fa86c90b9d)) (q (w 0xea4000893f0cad 0xa0c1448940927f 0x175416485a88513 0x6ae0d580088bab) (w 0x1ca24d3c4250bad 0x1bfa4d4c80101f2 0x12f24d5c78d05d6 0xfac26048d791ae))))) (q (q (q (q (w 0x26be214856e935b 0x26c62de81f70b81 0x1b824d9c3cf087d 0x26de3c689b5807a) (w 0x17622f2c5e50351 0x23ac21b49b9865e 0x26f643e84bc9377 0x2740a049bf8282)) (q (w 0x270e366860c9383 0xa2c243893505a9 0x134c2b749c587ea 0x27264658328938f) (w 0xe4a4e5c461087d 0x23741c949cd86a2 0x12142fa867491bb 0x273e13c85508beb))) (q (q (w 0x9e00a83d3004d 0x13024e8c5050aad 0x19da47cc43911f2 0x122443389c39386) (w 0x13e42ab49d38206 0x16d44ebc24913ab 0x26524ecc2f9072e 0x21f4260499588d6)) (q (w 0x2776077814093b7 0x270404e844b11d9 0x1b5c0a586fa93bf 0x278e249848893c3) (w 0x121c4f2c8c70979 0x158434686ac93cf 0xe342e749e98cfa 0x51c1c9438d897e)))) (q (q (q (w 0x2396472866e93d7 0x23cc16a49ed85aa 0x6f24f7c14111e7 0x26c44d182b90a5a) (w 0x21d425e49f18b82 0x276c0a0466d8cda 0x276e476814090eb 0x142427b49f38152)) (q (w 0x55437f49f583a2 0x27e61ae871e93ef 0x27ee24984950f4e 0x1a1430fc6d50c3d) (w 0xea24fec0a9097a 0x39437f46618cc2 0x10e417280cd028e 0x1a1c33585b3097a))) (q (q (w 0x172436586cd0d76 0x164c21687a70926 0x382066c579084a 0x13143cc49ff803a) (w 0x280e05e86fe9403 0xb5425e88830c65 0x173a441c09b02aa 0x5b41c98a059182)) (q (w 0x22c43c84a078686 0x282e0c788d29413 0x1e3a506c8af0b91 0x19ba507c7910686) (w 0x25c21c466f8d1a 0x284e0c684cc9423 0x285621f80710011 0x1d7c00480710199))))))) (q (q (q (q (q (q (w 0x163c3d285770a46 0x1cfa50bc51b0ade 0x285c5004a1986fe 0x15bc3cb8429084a) (w 0x1a945004a178a36 0x10a42128a171437 0x1e5428d856f0b1e 0x15bc2bb8425142a)) (q (w 0x18ea50bc51b0ebe 0x6421f463b8caa 0x22c41bf8a0e943b 0xdd45074a1f8e7e) (w 0x28440664a0f86f6 0x172436586cd0cd6 0x163c3d285790926 0x109450085930f4e))) (q (q (w 0x28743ca8a1b0852 0x15bc212858f0852 0x285c29187970a36 0x1b2e1a48326819b) (w 0x170a500c1470995 0x11844d14a17860e 0x1e7406683b088c3 0x286e46384be819b)) (q (w 0x19ac4f886a50869 0x124c24286770d9a 0x15c4422852b0f4e 0x100420e84210f2a) (w 0x1e743af851b0762 0x27c63cc80cd07de 0x1e5a510c0a90281 0x1b1432b49f193e2)))) (q (q (q (w 0x27c232bc3a90d22 0x27c6066879d130a 0x162432f86830d65 0x23a421b4a238752) (w 0x13dc0f785c2944b 0x1e741d84a278a1a 0x1b3433584349453 0x28ae24286778cee)) (q (w 0x196c1d44a2d8f2a 0x10141df80088cb7 0x1d7c4f880cd1452 0x27c622084c4819b) (w 0x287a517c5050b79 0xc941958a318206 0x28d62c685d69467 0x2c44fbc9f70e7d))) (q (q (w 0x1af63af80090d7a 0x28de0ac816f1411 0x122251cc1f10a29 0x197c1d44a3b8206) (w 0x15dc15f85a88cbf 0x21dc2d74a3d8ade 0x29064a88392947f 0x28260aa816d1411)) (q (w 0x115421f80b10dfd 0x27e43c74a438882 0xea24fcc10301e2 0x287450a46658cca) (w 0x1e3250ac75f08ba 0x40c4fe878f06f6 0x29161ca879093fb 0x278c4fe88b1143e))))) (q (q (q (q (w 0x1a3436a86510cea 0x124c25e868b0d0a 0x1e4413e86de8d17 0x38a4fec15b02b2) (w 0x25cc04883c1002a 0x59c37f871f08de 0x1cfc458879102da 0x1d7e3af814713fa)) (q (w 0x19d416a84330909 0xe5c32586d50c66 0xb6c1cd878d0f22 0x1a2c22085c105ca) (w 0x163c2aa82490ebe 0x3343ca88450502 0x28cc3c746338926 0x1a2e14081fd066e))) (q (q (w 0x19f23afc46f0b81 0x232424449738d1a 0x1c7c3c780f9064e 0x1234256833b065a) (w 0xa042c78a350bb2 0xcb431987a6865b 0x502196c799019a 0x1b5405480f10c16)) (q (w 0xe5c0bc864b0e7e 0xe6c0a387910632 0x1554266871f0492 0x1e3417284c50952) (w 0x26c42e082b905b6 0x1e5419689951346 0x15cc066879d142a 0x1e3a196ca290b1e)))) (q (q (q (w 0xcb43cb460b9432 0x18ce4318674865b 0x211233ac0a905a9 0xcb4066879d131e) (w 0x3c407c860a865b 0x221e443832690c7 0x28560ad8103097a 0x1e444a882f91405)) (q (w 0x28a643683929407 0x129c2eb4a338b6a 0x2a43c64a478b26 0x132c21184cc9493) (w 0x293627c85509497 0xcce199821b040d 0x293e21284290989 0x134c3ce83b10ade))) (q (q (w 0x13e42d74a51865a 0x173451889e294a7 0x1b5434686c90cfa 0x1a2c3c7863f0c8a) (w 0x1e9c3cb8493066e 0x15dc2bc89090b26 0xcb406684d30ade 0x1732196ca510f32)) (q (w 0xcb41d8463f92aa 0x14142a7432d8f3a 0x1a2e0a489c08cfb 0x1b56196879d1309) (w 0x75a152c1a30549 0x13942d041d7833e 0x169627285a48b43 0x81a2d3c4e50b4d)))))) (q (q (q (q (q (w 0x67c0ed42078342 0xa9e0d182a683b7 0xa8a2d1c4e50b45 0x68c15042a38346) (w 0x16a627285a88543 0x146228ac4e10a29 0x138c299451989c2 0x145e27085168a67)) (q (w 0x94a44fc1a3113d 0x13944c842538712 0x175621485d4930b 0x802199c1a30665) (w 0x136428142018332 0x162626e85888a07 0x161a2c5c4dd0b15 0x66c149458789ba))) (q (q (w 0xa460cd82908527 0x14a2147c19b051d 0xe941ff452989b6 0xfee1d283fa87ff) (w 0x72a1fec3a507f9 0x67426841cb832e 0x210e26c884289a3 0x2262491c0b11245)) (q (w 0x179c00048998336 0x17a62f480008bcf 0x6a2000c5e30001 0x185c0d445e38c2a) (w 0x185e30c81a88c2b 0x6a230cc61b0351 0x19641d441a98c3a 0xea632e83a88c37)))) (q (q (q (w 0x181229dc6a10a75 0x1afc2fe46058d9a 0x17fe34685fe8bfb 0x1802303c68d0c0d) (w 0x195430446018caa 0x187636286908c13 0x1a4a310c6c50c41 0x1b1c30a46558d8e)) (q (w 0x186e363861a8c2b 0x185a000c6b70001 0x1adc32d46178d6e 0x186635186188cb3) (w 0x19ca1d4c6a30751 0x1a0c2f3465b8d06 0x1976341865e8bcf 0x17a2318c6490c61))) (q (q (w 0x67c00445e98c92 0x6be0d78008833f 0x220d2c1a50011 0x68c00441a18342) (w 0x6b60d680088347 0x22324c76d0011 0x1dec004465f8e7a 0x1a0e3c180088ce7)) (q (w 0x22346c77f0011 0x1e1c00446918e3a 0x2636e80088d27 0x6f2002c0050379) (w 0xe9c2684007800e 0x13942ea41bd89ae 0x17560aa89de89a3 0x227a350c0f90d95))))) (q (q (q (q (w 0x140d142dd85ba 0x1ade1a083928d47 0x1afe20480790ae1 0x13f627e84ff1115) (w 0x18ba362c6530729 0xd0c19346c78bce 0x16cc47884368d97 0x1b7607783268d9b)) (q (w 0x18ec16a471d8682 0x1db60788a208e7b 0x15da3bdc41f135d 0x122a3bfc5710842) (w 0xefc0d14783921a 0x26461a785ea8f0f 0x3e42e788cd0911 0xe4a4d7c3490936))) (q (q (w 0xe524efc34305f2 0x17a434b4a31940a 0x29560c384ca94a3 0x295e1cb886d0b69) (w 0x15542a7824909f2 0x1c002891e94b3 0x29761f7857294b7 0x3c44e04a5f8502)) (q (w 0x62437f871f14c3 0x28c2531c147031e 0x153c2ab85230492 0x113c5124a318a0a) (w 0xdd45244a258c1e 0xdec3c74a499162 0x299e466848694cb 0x274243890d086d)))) (q (q (q (w 0x1722534c3f5089e 0x263c2918141117a 0x29a43ca8983012e 0x63c39f86ff01e2) (w 0x1e8c2bd841f02fa 0x1c7c26681470daa 0x1e5c25387a70952 0x108c3d28845091a)) (q (w 0x121a45ec79d0762 0x280c1c94a6b90c6 0x29ac1fa87951306 0x1b4c3648653118a) (w 0x22f43c8891d0b9a 0x1b543d1857b083e 0x12a438f84cd028e 0x12343cb84a70f4e))) (q (q (w 0x1e741d884230f4a 0xd2436485cc917b 0xdcc243878f118a 0xeec3ca4a0390c6) (w 0x280c537c3f514db 0x23145378a6a9407 0x1e4448e85cd0d92 0x1c7c3d3848d1406)) (q (w 0x1e942bd87970952 0x129c3d386d50f46 0x22f645e879d0762 0x121a366c09f0d99) (w 0x1e4443189cd0c66 0xb942668147073a 0x217c4e64a0387ea 0xe740a187910e7e)))))))) (q (q (q (q (q (q (q (w 0x133404b814710c6 0xb9450187951306 0x123436a87a30b82 0x129c3d38797083e) (w 0x10a421184a90e3e 0x218e45e879d0762 0x1e74186831314b5 0x280e4e18486917b)) (q (w 0x1cfc37f80f11382 0x29ae0a3817d031e 0xd2407c8a670b99 0x1a842af848694cf) (w 0x21741c94a6f8b9a 0x29ce43184c494e3 0x176c38f842d0269 0x27e607689f901e2))) (q (q (w 0x173253ac28b13dd 0x15ec24d83511186 0x29de1ae85da9187 0x298c512c09d1449) (w 0x1bfc0be873f07ea 0x27c21b4a63831e 0x29ee14589ec94f3 0x1b3253ec8630995)) (q (w 0x17b42d946cd85e2 0x15ec24d83510bdb 0x2a062bc856094ff 0x23743c6834314c9) (w 0x299617c857b0d9a 0x1ae41c9895f0b65 0x2a0e33888ef0ca6 0x2a16294865d0d3d)))) (q (q (q (w 0x1a642814a87842e 0x29440de46998c2a 0x1e9c541843494a3 0x298c3c882f914ca) (w 0x11b43ca86ff07ea 0x51c539844108b6 0x218c3ce83b114fa 0x116e36a87a30f4a)) (q (w 0x10fc50e806f123d 0xb542af85b290c7 0x116e22d879694c7 0x1e52532c49b14cd) (w 0x11ac5394a6787ea 0x116e22d879d0762 0x1702539c3ef087d 0x29ba53ec2e50af2))) (q (q (w 0x121a537c49b01f2 0x1772544c0f10936 0xb242d24a8b8592 0x2a3e18f8678951b) (w 0x1772548c9e90909 0x296a2ebc5d7151a 0x59c46b4a5b8f3a 0xff633283fc951b)) (q (w 0x27ee24689fb0bb9 0x1774549c4ad0761 0x2a5e11085dc952b 0x108c4d34a998aaa) (w 0x2a6e50484bc934f 0x1bfa54ec9a70bad 0x5b41c94a9f82da 0x173410b85289543))))) (q (q (q (q (w 0x1a742944aa38b92 0x172427c89768a53 0x27f42aa469d8b5e 0x17342918a1f154b) (w 0xfbc2434aa78b92 0x2aae1e8854e9553 0x1e42556c34f0351 0x9f42ab4aaf872e)) (q (w 0x2ace2698a3c9563 0x16bc2da82b30b11 0x2ade2ca8570956b 0x27f450f4295852a) (w 0x158403283fa9573 0x2ec4fb4abb8ac6 0x2aaa061c6bd0186 0x22bc25e46bd8a56))) (q (q (w 0x12f255ec5cd13ef 0x2a8a55fc3931172 0x2aea34fc65d0d3e 0x840fd46658cca) (w 0x2a8e31181ca83f7 0x2a3255dc3d109ed 0x22fc0a04a8d8682 0x2b061ea88a8917f)) (q (w 0x247a561c3730f21 0x1ea562c0bb0162 0xbdc44e4ac7810a 0x27421c4ac984b6) (w 0x2b364c084c49597 0x1a72567c09714e5 0x25234ec8fb10d6 0x19e07480eb00ce)))) (q (q (q (w 0x80204acacf090d 0x19f2312c6170c4a 0x22bc2e74ad18a56 0x6c0eb48af897e) (w 0x11042e04ad389ee 0x10fc05f891e95ab 0xb7c5694ad7943a 0xb7e27b8a270b86)) (q (w 0xec256cc3150f21 0x2b764ce8adb8a1e 0x2b7e232845d0761 0x2b8624e84430975) (w 0x2b8e23b846f0761 0x141451784291339 0xeac287899c95cb 0x173453e839295cf))) (q (q (w 0x7cc52d4a7d8686 0x15442cd85c30442 0x14ac4b185050bba 0x2bae18a85c295d3) (w 0xe52576c3430725 0x141416f4aef8686 0x166c1ab85da95e3 0x55404e88f895e7)) (q (w 0x2bde0f9855695eb 0x2be62a7852d14b6 0x2a4204ac0950281 0xb7c548c579099e) (w 0x2ba42828a2f091a 0xdac2ee4ae987ea 0x2a0257ec52f15f7 0x7cc2e14a81837a)))))) (q (q (q (q (q (w 0x2bfe29585110aa2 0x1e42580c59b14b5 0xeac22d4a9f953e 0x14540d985a69607) (w 0xda41b58a5a8a2b 0x2c1e1a188d6960b 0x176a584c14700a1 0x123424a871f160a)) (q (w 0x125457e871e9617 0xcfc2f14b0d891a 0x2a9655284bc961f 0xb7a588ca2715a5) (w 0x9d42ac4b1389a6 0x2c561a18a308ab3 0x1c7c1b281670f21 0x2c5e1608b0514b6))) (q (q (w 0x130258cc09b0281 0x12342e74b1b82da 0x1e442258b1a963b 0x2c6e18483030dfe) (w 0x124c36489770b91 0x22f41878a9e92ef 0x26842e44a9f94b6 0x2c7e019804e9343)) (q (w 0x170a50cc15b1431 0x14c42ec4b2185ca 0x1afe35f856e9647 0x2b7a537c34914dd) (w 0x23bc21a4b258f3a 0x2ca657186fe964f 0x2c9c34284bd1412 0x1e541fa84410f3a)))) (q (q (q (w 0x1e643cb87a3164a 0xfbc56b873e9657 0x23144f184850206 0x250256bc4bd0d0a) (w 0xa140e181c9069e 0x26ac44182d70726 0x1e7c04b8ac50dfe 0x12141f783bb087e)) (q (w 0x1e4404a810101fa 0xdfc1b9878d0e7e 0x184c31d88c506f6 0x1a3c342878f0ca6) (w 0x1e4c3cd84bd15ae 0x1702441c7a30eba 0x22f452d8ad78b3a 0x185431448bd84e6))) (q (q (w 0x2ab4499425f84be 0x70c142855f0bce 0xb5424281010022 0x236c462809505ae) (w 0x147c2aa409590b6 0xcec1248339050b 0x2543258393072e 0x31c4d5805900e2)) (q (w 0x28744318097158a 0x1d743c9879b087e 0xdfc39f837b0f1a 0x274c3c783730f22) (w 0x25c05f873f0186 0xef448f8403087e 0x1e7c4228ae70762 0x1e9c3d1879d0776))))) (q (q (q (q (w 0xeac2cc89a2812b 0x16644dc82068c53 0x143c29083b10432 0x2114454852b0aaa) (w 0x2543ce83bb09aa 0x162a04acb2b0f32 0x218e2b08567055e 0x1a144d5c8c50909)) (q (w 0x56c3054aad87ea 0xc543c687910516 0x159c2bc85c11636 0x2b642e0460b8ac2) (w 0x17242a58579071a 0x13e428287a10a4a 0x14ec29289a0871b 0x1a5432a865d071a))) (q (q (w 0xc7c364860b037a 0x19ec33c88c50bde 0x2b8427387930f36 0x112c37f8447097e) (w 0x2ab41fa84850976 0x12ee2258a9a871b 0x17041728315155d 0x15042a485c90af2)) (q (w 0x28bc32a8a808a4b 0x152e27387a10a76 0x152c29284b90869 0x194c474831f0d92) (w 0x121433f8679118a 0x2ab41c684bb0dfe 0x14bc2ec438d87ea 0x170454f8b170a4b)))) (q (q (q (w 0xb7c28583b10b32 0xc7c30584cf144e 0x282437f84850cf2 0x26ac342879d097e) (w 0x6f4431454b87ea 0xea432e86b10d2a 0x17bc22184348bdf 0x121433c88e9063e)) (q (w 0x1e842a583e307ce 0x1e6c1c687a715d2 0x139c1fa85ab0f26 0x2cac04a87950f46) (w 0xfd4515438d8f32 0xd3c12c85ea8a97 0xc543c88393072e 0x198c2e083ed05ca))) (q (q (w 0x198430d85790b06 0x1d743c9879b0d3e 0x186e13a855487db 0x26c41878a5b0a5a) (w 0x1b7c2e485790b82 0x12fc1f683e507ba 0x2c6c169878c87db 0x15e42ae85c105ca)) (q (w 0x12e430584ef154e 0x111c22586ff07da 0xc7c34386c90a96 0x231420686530c76) (w 0xec433f86791216 0x1e743d38ae7090a 0x14d442287a307ea 0x26e21f6c7950f3e))))))) (q (q (q (q (q (q (w 0x86452d82070b36 0x14ac57f85210aaa 0xe3442284d507da 0x2563cc8b2b012a) (w 0x1e5a1c6c44b14f1 0x540734095812a 0x152a00ac3c10032 0x1e641dd87950d4a)) (q (w 0x10d21f6c7a3012a 0xfb43cb44b987ea 0x294c4bb43ed908a 0x1a1c34e86888a97) (w 0x1bfc504855d897a 0x15ec220879d08ce 0x2b044c7460b8f46 0x1e7430587a70a56))) (q (q (w 0x30c441460b8f4a 0x247c201843f1486 0x263c29583b10f4e 0x182c3d2879d077a) (w 0x30e3cb83bb0766 0x14ac56089a708f1 0x2c9c35c854a8c17 0x25422a5c3f50af6)) (q (w 0x16d439f88b10706 0x1a1435c84f9154a 0x1e9c2958b271152 0x1e5435283f50a96) (w 0x1e643cb83ed0186 0x2563d180950f4a 0x30e2da8547072d 0x17321f6c08900f5)))) (q (q (q (w 0x21dc25e46638af6 0x95c12d85ea8cf7 0x1a7e1fa8b268d3b 0x2b0a3aec2ab1131) (w 0xecc196479f9432 0x220e20283b090ef 0xefc1da891f065a 0x1acc2c349518f3a)) (q (w 0x15e435f49778cba 0x254404a49a18b92 0x10544bb49ab908a 0x30421f42b7856e) (w 0x163c2b749b9880e 0x173c15b85c89433 0x289e1db891e856f 0x1a92515c0ad01c5))) (q (q (w 0x289c1d84a438776 0x10741964a798f3a 0x2a6e05686fe9503 0x153c28d85231341) (w 0x10d24d0c3ab0a1e 0x23ec4d0832d07de 0x1e54342868711de 0x268425d8b289343)) (q (w 0x1e6459287950f3a 0x12ee3d389ab012a 0x21dc200840714f1 0x2c4a4d0c09510ef) (w 0x164457c4a798a0a 0x1e5a54fc5bd0b86 0xcb41f78a2d945a 0x12ec4d08a9f0a1e))))) (q (q (q (q (w 0xe4225dc9ab012a 0xb9432983971572 0x12142e087910cfe 0x1e5c2c78249117a) (w 0x3341d883ef0aaa 0x2a7c2878511065a 0x1e9422087a70f3a 0x1e9404a87990976)) (q (w 0x269c1d844bb9356 0x16fa45ec52b1582 0x1e7445e49a195ee 0x258c20f832c953f) (w 0x143c2c6879d0762 0x12ec54f858d0b7a 0x12ee4d580950f4a 0x1e741d884010659))) (q (q (w 0x11e254fc095079e 0x16ac04a83cf1502 0x28b2540ca9f0976 0x16ac19683ef0d4a) (w 0xaee15d82a0945b 0x273a54fc3430b99 0xe0c52049cf8a12 0x287e3c8873f143e)) (q (w 0xe52520ca490871 0x2a4124878d141e 0x287c1e884390aae 0x194c3d38a410f22) (w 0x12f434288ef0d1e 0x28b42d586a50f2a 0x21c5154a0f90ee 0x27f413d8a5b0e7e)))) (q (q (q (w 0xf4455585570a5a 0x1bfc0118147144e 0x283c51b86df1412 0x1e645408877145a) (w 0x1b7e25d89ab012a 0x1e742958951131d 0x12ec36f86bd0b56 0x1a1204ac0951356)) (q (w 0x1e5a25dc4bd0d3e 0x2543cc87a70926 0x21de0bf81348dbf 0x27ec4d5c2070a41) (w 0x21144fdc52b161a 0x29b4507c4d513fb 0x25436f87990f2e 0x289e35c85ae943f))) (q (q (w 0xf9c2808a3f0981 0xcec1b38a448a03 0x16bc2bc85db1457 0xf9c2a285490bde) (w 0x1aa434486b90982 0x19ac47488ef0ca6 0x1e4c3cd84350ce2 0x123c24885c5091a)) (q (w 0x1e6404a84950e3e 0x1e5c3d18a1f07ea 0xf9e3d084e70dbe 0x28aa2f7c66f0d59) (w 0x1abc2a886530492 0x15e458285610a12 0x14ac4b184cf0bba 0x1c7c24683e713f6)))))) (q (q (q (q (q (w 0xfd43cc8095092a 0x1b7c3cb87a3143e 0x1e6404a86df141e 0xc5c2e143e78f2e) (w 0x2c045854a0f8a1a 0x1e6404a8a0f161a 0x1e644fe86de9457 0x1bfc51584d5012a)) (q (w 0xf9c22086a50896 0x1e643cb8a1f0862 0x249427b43e78dbe 0xcb24fec5090d4b) (w 0xed40664a1f876a 0x15142604a2b946a 0x1acc34486b9156a 0x10d432e88e911de))) (q (q (w 0x1404066895c8d67 0x28ac3d286b30786 0xeec3ca8a1f07de 0x1e6c26989fb0f42) (w 0x156c2e2848d0f26 0x1e5c04a848f0922 0x33636f83e70f32 0x2c1419685131151)) (q (w 0x14ac4b185dd0ad2 0x125438f848d13f6 0xcb40668844865b 0x25436f83e70f2e) (w 0x26c458540cd8f32 0x1e5c2208a430b1a 0x33404a86df07ce 0xcb442240cd8f32)))) (q (q (q (w 0x1e5c1f386df019a 0xec2066c799012a 0xfd421b43e7876a 0xeec533848a8a03) (w 0x1ace1df891e8ad3 0x1cfc0a28a091535 0x242c2b480ed13f2 0xec41fa84350cd6)) (q (w 0x1e741dd83b50f2a 0x12dc24686b3028e 0x2543cb86df019a 0x512359c7a30f32) (w 0x248c1d8479b8216 0x1e541d983bd123e 0x21123d0c79d0972 0x254442246b38d66))) (q (q (w 0x2b40a246b38d66 0x247c07681030e7e 0x27ea2b4c3bf0ad2 0x19ac485856909aa) (w 0x1bfc25b81470f42 0x1e7c3c787a31412 0x25436f87970d66 0x1acc1968799019a)) (q (w 0x1b7c3cc80950f2e 0x3362bd88dc812b 0xcb604a83cf08b5 0x116a25bc095098a) (w 0x10ea2b4c095134a 0xce2359c485121a 0x21142a7851f053e 0x1e3c35983f50f46))))) (q (q (q (q (w 0xedc3ca809d13a6 0x116c1da83b307a2 0x60c39f86ff012a 0x51c08f812b02ea) (w 0x12dc24687970ad2 0x12cc265412b812a 0xce609580951606 0x25222dc3bb1089)) (q (w 0x1e9225bc79d1302 0x24742e6857b132a 0x29ac59387910d92 0x110425b879507ea) (w 0x1e5c24d879d012a 0xce4095871f0f4e 0x12de46483288673 0x2c0c19c84b30989))) (q (q (w 0x131219cc12b012a 0x4ac58184b3079e 0x25419c87a30daa 0x23541da88448257) (w 0x2543ce832d098a 0x1af446a43398256 0x4ac19684c50ad3 0x25619c80950f3a)) (q (w 0x16fa095c59b0b81 0x10a41d8432d884a 0x132c23888d48673 0x16542ed4471899a) (w 0x1b5604f89c48d7b 0x169a36fc3130b85 0x15c22d3c5bf084a 0x3e4243471f89a6)))) (q (q (q (w 0x5c039819e8f1f 0x1f041ae8720802f 0x2c1a3cbc493092a 0x105c15847998926) (w 0x46c0f1821307be 0x42c3b14213823a 0x105e17c87be8563 0x1e7624988bb15dd)) (q (w 0x2bba3cfc3490b9d 0xbe455f47a1940a 0x3fc2f447a788aa 0xd2c1c945e981f6) (w 0xacc2e6491d85ea 0x178a159c34b0726 0x2bba48fc24b049a 0xec24a7c343129e))) (q (q (w 0x254626284a98952 0xe4a4aec4951519 0x6a2179c33d05e6 0x1d8a4d2c24b049a) (w 0x15824e2c7b7000e 0x124c2ae49f98af6 0x12544f3455d8af6 0x271600289c493f7)) (q (w 0x5b43708ab10f55 0x1ebc233870102d6 0x21ac2d784f90a96 0x124c2ae85c90d9e) (w 0x152e2bd84410f6e 0x1576212841d0add 0x294a504c3850e81 0xddc3d54a1f8af6))))))))) (q (q (q (q (q (q (q (q (w 0x1e32515c5b305f2 0x134c2ae4a2d870a 0xfd44dd8866946f 0x12e41fa87829377) (w 0x1ea43de81030f07 0xe141be855d0e82 0x22f43e04a3f8882 0x1edc3de84bb0926)) (q (w 0xde43d54a418882 0x5640b78a438e82 0x1c044ef87aa948b 0x6240a389df8f7e) (w 0x108c265846b08da 0x2926278854e88db 0x299e25c83f5121d 0x28aa535c4930909))) (q (q (w 0x23443df87010af6 0xfd453587b3132a 0x23bc35c866b1216 0x1f0422087b10972) (w 0x1edc1e783b1134e 0x1efc50f854e9457 0x287e22087b7132a 0x1eec50f8a6b0f65)) (q (w 0xfd4515878d0a6e 0x23bc35c866b1216 0x1f0422087b10972 0x1edc1e783b1134e) (w 0x1e32515c7bd143f 0x1ee426a8539147e 0x1edc1e783b10f62 0x5545204a3f8f5e)))) (q (q (q (w 0x11ac23787b30e02 0x11b4318828e88df 0x1ecc0de82ab0d2e 0x152c2b285610b66) (w 0x16423787bf0af6 0x28fc27383bf0ec6 0x1ae435486710ca6 0x1c84515852311de)) (q (w 0x19ac48583f51512 0x1ef422087af0972 0x1edc1e783b10f62 0x4e4076848a851f) (w 0xa3c299822b0452 0x108c2e28a890e42 0x19ac48583f5084e 0xf3c1d887b10972))) (q (q (w 0x28ac3de84410f6e 0x40c245428f8f5e 0xfd41ae87a9084f 0x1f0425c866b1216) (w 0x2344345870088db 0x3c453384950f66 0x1f042ed846d0e42 0x12e43388613051e)) (q (w 0x109421184410f5e 0x1edc1e783b10f62 0xd0c3d3428f8f7a 0x1f043d587a90926) (w 0x1e3445e837706fa 0x14d429c81550f76 0x1ee43d987010f7e 0xeec4c0846715be))))) (q (q (q (q (w 0xa3e3db87b1051e 0xeec3dc85391459 0x11be1478a0888db 0x15ec3d989950f7d) (w 0x148c2e785cb0926 0x1ea43d58343143e 0x22f43e0837f06f2 0x11bc3c685370f76)) (q (w 0x1ebc25c866b11f6 0x1ef4147874108da 0xa3e3db87b10882 0x23443d78acb0e01) (w 0x11b622087b71302 0x11b43d984931429 0x40c19386450cde 0x1eac3d482810686))) (q (q (w 0xddc1be85730e82 0x10742128441070a 0x10763db83cf0762 0x11b62e789990729) (w 0x1e3445e841d0f81 0x1ee429a85390f76 0xec43d8828f146e 0x176a147c3cf0f6e)) (q (w 0xde43a0441d86d2 0x152e1a180cc88df 0x122a345c5230aa9 0xeac24046778cee) (w 0x1edc4e2447d88fa 0x266608681348903 0x27161b1835f0901 0x4ea045c08b1331)))) (q (q (q (w 0x1772034c13700d2 0x76a4ccc221044a 0xf541d841db83e2 0xa642c88570942b) (w 0x28ae1108554943f 0x28b618583110901 0x91a51fc1650e35 0x158a520c1bf0492)) (q (w 0x14544d14a678516 0x24dc16b4515933a 0x170c2bc82e50ac2 0x9942aa499d8b7a) (w 0x2a06470839694db 0xa82546c0710345 0x15dc2b78a9b857e 0x2a061758a80954b))) (q (q (w 0x2a9e1a081630729 0xc9a556c08501c9 0xee41d8496192c2 0x2ad61458564955f) (w 0xb4a55cc927107d 0xeec4194abf8516 0xe9c26b89409587 0x2b2e2a78836958b)) (q (w 0x2b6632588db05a5 0x2bba118c2310649 0x24ec2e54ae1849e 0x2ba628284f69277) (w 0x2b4c58881ef0659 0x26342654af989ee 0x3d403e811a9603 0x3d6287854e80fb)))))) (q (q (q (q (q (w 0xcdc290852f0d45 0x16f444f82b909c2 0x1afa581c5c11362 0xcdc29084e315be) (w 0x16fa582c58d0ae2 0xa8444f81bb142a 0x1e45818b05142b 0x2c0e2c685710ade)) (q (w 0x1a8c297835b0bb1 0x16f444f82b909c2 0x2c0a582c5c11362 0x15bc03c8b050aba) (w 0x14ca581c58d0ae2 0xc640d881f30aae 0x2b8c1d883d50b7e 0x287c1b9852109c6))) (q (q (w 0x1e45818a15066e 0x28562ae85710ade 0x1b9250fc0a9086d 0x2c163f0874502b2) (w 0x268a583c52d0a41 0x227c1028b070f0e 0x26c42e082b90d46 0x1e450a85bd09c2)) (q (w 0x16f41e885710ade 0x1434142b9942a 0x143b347879076 0x197a4d1c0070f9e) (w 0x1d440038751000a 0x24ee49d85b0942b 0x1f9400280070ed5 0x19ee33d85b29617)))) (q (q (q (w 0x1692586c4d309ed 0x14c453645a592f6 0x2c4e297852092f7 0x16942d14b178406) (w 0x124c24a87388b47 0x1f2c24a87228b4b 0x2c9629585509637 0x2082594c4030761)) (q (w 0x16962d2872b0946 0x1762595c57b1039 0x19b42804b2d8b1a 0x29762bc8a5c8cdb) (w 0x24aa597c3ab0965 0x110426445a58b4a 0x31a495c5b3091a 0xe4250ec43f143a))) (q (q (w 0x99450a4ad995b2 0x80c5834b3184d2 0x17041ea8a389667 0x14dc39f4a398b7e) (w 0x1dec262473f8702 0x144c3524b358aba 0x9d413d8a148d4b 0x2ce62b584d4966f)) (q (w 0x258a59dc02301c5 0x1542545c52b1516 0x14c45154b3d8a0a 0x166c1ab85d8967f) (w 0x2bda5a1c52b1683 0x14444d04b458a22 0xad41ed888a9343 0x130425e82110832))))) (q (q (q (q (w 0x1a141c9839701a6 0x5b430f864b0bf6 0x1bf41e182eb013e 0x2b7c57183b10e92) (w 0x1d3c3a3873b0ea2 0x7741bd87410882 0x1d1230fc9a10b32 0x187e30f888b86e6)) (q (w 0x1d4430f89950e99 0x268657b85c28c3f 0x2d0c50a85110c3e 0x2bde2cd85bc8c3f) (w 0xff25a1c8d50bb5 0xf7c03f83c50896 0x46c25f84bd0516 0xc9c3c7807d023a))) (q (q (w 0x22144628605116e 0xe4c325864d0ca2 0x1d2c38d834101f2 0x5b42ed848d1526) (w 0x1bf43a08b430e9a 0xc3418782ff0e8a 0x1d1c3a882e50582 0x1f6287859b0e9e)) (q (w 0x170203fc52b0bb1 0x28542cd8af700fa 0x1f630f874315fe 0x143c4c685b712c5) (w 0x1f6454807d0ea2 0x1d521fec24910d1 0x124c3a545b78e7e 0x1b0445b84bd0c3f)))) (q (q (q (w 0x1cfe0b682f90b66 0xefc3a888830cbd 0x101432f4883876a 0x2bfe28684f695ef) (w 0x220c2b7858f0761 0x220e1da84d30ea2 0x16ba5a1c5370ea9 0x1c6c27c86a11272)) (q (w 0x6c410e813915a6 0x1d0c14082070666 0x285428485528667 0x147c1998b331662) (w 0x2c1c4fe8a148667 0x13143a684490666 0x8a409c871a8667 0x148c29989af0456))) (q (q (w 0x146456949398eb6 0x1cfa4fec1b10406 0x1bf43a6874508aa 0x7e40738b3506ee) (w 0x81c0e684f703ee 0x24e448489fd142a 0xa7403a87430666 0x1d6c32f829f151a)) (q (w 0x165c21685930e96 0x1dfc57b856f0af2 0x1d641d8877b146e 0xefc1da87491106) (w 0xcce26987510776 0x1bf4216c44f0d99 0x1cfe28383b08d9b 0x1c02441c3f50d65))))))) (q (q (q (q (q (q (w 0x1c3249cc7bf089e 0x20b24fec449089e 0x27f64fe87170896 0x2bde40184550e11) (w 0xafc2b680790549 0x27f457b880e8adb 0x2d1e45a85ca95ef 0x2d2638a844b1055)) (q (w 0x2d2e1b1835f1429 0x28525a6c0350275 0x2a6a5a7c27904e6 0x10fc2b7807105c2) (w 0xb863bf855d0802 0x159a2aec3330ead 0x2a6e1fa85010bde 0x2c625a8c5110aad))) (q (q (w 0x5bc3a64b198292 0x26da44bc8970db6 0x14dc3dd4b5384fa 0xde43a08b5316ab) (w 0x12025a9c3770f1a 0x1d025abc27104ee 0x26de1bb8379136e 0x3aa5acc9810999)) (q (w 0x167c1d84b5b811e 0x2b8c1878b5a96bb 0x2b4059876296bf 0x2d8e0bd84ca96c3) (w 0x145c1ea83d901d5 0x2d4e1ba8b5296cb 0x2c12180c3011459 0x2d45b04897912e)))) (q (q (q (w 0x22e1aa808a816b 0x2b9a351c0070d45 0x5245304a2d875a 0x2b160ce8ac494c3) (w 0x28f2573c4e30e7d 0xebc3144a3d9242 0x25de26e89768c53 0x28e257ac44b15e9)) (q (w 0x6ec5af4a39924e 0x13f626c84fc960b 0x1ce23d3c16d0f4d 0x268a5afc82f029e) (w 0x16a42b849a38f9e 0xd444994b618efe 0x12e42bd888c96cf 0x6c27a81da911b))) (q (q (w 0x1384271855089eb 0x2dae0b0872496d3 0x2db627b8abb0a31 0xbee30a863d05f5) (w 0x81a30ac03300a5 0x198a31ec9090432 0x14cc2904b6f8692 0x14003869296e3)) (q (w 0x1404401483f907e 0x15ec4084b739026 0x108421f4b75901a 0x31e03780c696ef) (w 0x2de654488cd0b99 0x2c8a5bdc3f50ac1 0x29a25bec5310b46 0x6925bfc0f10936))))) (q (q (q (q (w 0x2e0626f8005000e 0x21320cfc007033d 0x207a5c1c8510af6 0x1eba5c2c7370936) (w 0x10c08e4b879272 0x2e262d185d88087 0x10fc5c5c3cf1319 0x2e3e2278500971b)) (q (w 0x2e462cc84230b81 0x198a5c9c6a90ac5 0x29742e64b95916a 0x14d43a94a5d890e) (w 0x113c04f887e972f 0xa2c16a487f85e2 0x2d1e5a385629733 0x14145888af9132d))) (q (q (w 0x1c00281a095f3 0x16fc2e985509623 0x2e6e13c8b508ba7 0xec25cec5990761) (w 0x143c5ce85db1722 0x2e462d58ab90aae 0x2e7e2ec854d0b7d 0x2e425d0c0ef0e55)) (q (w 0x14145694b9f973e 0x140d089589747 0x166c5d2cb81000e 0x9cc5cd8b9f09ca) (w 0xddc52d4b919722 0x16ac55c8ba494b7 0x2ae65c8836106ca 0x16fa5cdc31f0c1d)))) (q (q (q (w 0x40c5d04b9f8b1a 0x9e428885d29743 0x17622e9cb911572 0x14e43394ab98b72) (w 0x1429c88329723 0x174c189830d1722 0x13841d08550974f 0xc4c2958ba7000e)) (q (w 0x13942ec85d3061a 0xc342958ba7000e 0x8bc5d185d30626 0xc341898b810606) (w 0xc4c1868a5b0ba6 0x16e459143038ba6 0xd9413985d30aa2 0x1c22181c52b0606))) (q (q (w 0x1dda1d0c0a90136 0x1c6a2a8c007000a 0x1c8a2dcc0f90206 0x2743e345d381e2) (w 0x1eba52dc7030e86 0x2e9e1d08701013a 0x2ea60a881550dd9 0x19ca2a8c8250aa1)) (q (w 0x2eae4198007000a 0x1d0a3c3c0070f0d 0x1d5a5d6c6e3007a 0x2ec637a8baf807a) (w 0x2c4a5d9c0a905ad 0x21745104b13840a 0xbac0a98392976b 0xc9c0178200976f)))))) (q (q (q (q (q (w 0x12bc09a4bb9864a 0x1cfe39f8ad2895f 0x153a55ac3f51569 0x14145d18bbb8a36) (w 0x22a42d04bbd8366 0x14ac4ba83b0977f 0xdd45de45a18b42 0xdd439f4bbd86ee)) (q (w 0x6cc5de85a109a6 0x18c435a473f86ee 0x18c615782910b0e 0x16f256ac57915a9) (w 0x22725dec4e509c2 0x201c4684a05940a 0x54c3a94bc188c6 0x126c5bc4bc38e22))) (q (q (w 0x1c421f4b7986a2 0x2f1e0bc88ac978b 0x1a2225bc4b70911 0xf43a44bc98bfa) (w 0x26425e6c6e91797 0x127433049918696 0x69c0e54bcf893e 0xa2c55f80131772)) (q (w 0x2f4644288db1732 0x22ca5e9c0130395 0x6cc1504bd5821a 0xd6c1ab862c97af) (w 0x20345ba8a6697b3 0x72e31081ca94cf 0x2422310c0130bc6 0x124c4004bdb8406)))) (q (q (q (w 0x2f7e1ec805497bb 0x2b4a5f0c1b716c1 0x1aac1924be383da 0x24b43324be58ac6) (w 0x11442298493093e 0xe4c06689330c96 0x124c08184b68ccb 0x3fc2ef4be78686)) (q (w 0x2fae29a880897d3 0x2d942ab4bed89a6 0x227438481470492 0x22143258bb70726) (w 0x40c4004bef8686 0xd0c5f7832917e3 0x14142df4bef83fa 0x2fd629a880a97e7))) (q (q (w 0x17025fbc8090aaa 0x24ac3314bf995c6 0x171440788f516ea 0x11d42e0492b901a) (w 0x2fde1208bf697f7 0x134c57fc1cd15fd 0x2f9e5f3880097fb 0x14a25ffc7dd03fa)) (q (w 0x134c5fb45298c2e 0x202a28ec5710a3a 0x185e404853517de 0x13dc5b68ae70aa9) (w 0x185c26982450482 0xb142cb82cb11ea 0x1f743d781b30b22 0x2ff45b046178e92))))) (q (q (q (q (w 0x293c2d44bef89a6 0x155c5fa4a4f8b8a 0x25f41d84bf583ee 0x293c2c78bf5100e) (w 0x80c31682450482 0x185c3168bef1012 0x200c28e82030b8a 0x202a28ec74917fe)) (q (w 0x202429a8241050a 0x23d44f5892a850b 0xc3c5fd46178fba 0x11d44d8492b8c2e) (w 0x1b24321886b0c2e 0x22143258bb70e12 0xd0c406828b064a 0x18b24bec7af0fba))) (q (q (w 0x190c435897d1256 0x192c5db87090d92 0x20341458325110a 0x24ae3d787dd0686) (w 0x150c4bec1470729 0x13dc23a89110992 0x133c24682450c2e 0x15e42b185cb0b9a)) (q (w 0x1c2414284e71256 0xc7c32586c9176e 0xc94321888510d6 0x200c28e880d0516) (w 0x1f741a187af17fe 0xa1610181fd0e92 0x1334246814708d9 0xd0c29a880b098a)))) (q (q (q (w 0xa143e3446d9012 0x200408189e2850b 0x185e555898e8a3b 0x192c495c8c50a39) (w 0x27ae1a1815b0726 0x40c24588cd0b95 0x15dc400857907de 0x185c291851b0ae2)) (q (w 0x227230bc343100e 0x1b4c32985570492 0x1dfc2bc8ae70b96 0x242426985230ae2) (w 0x1d2430b88cd8686 0x2fb45f08b708c2f 0x171447a86171016 0x18cc51d46178fba))) (q (q (w 0x51c40083930c67 0x265426284cd091a 0xd0c40389eb1006 0x170c2c78ada93d7) (w 0xbac3848ae30b82 0x14d440589eb05ca 0x27ae3a48809100e 0x27ac269877f07cd)) (q (w 0x1f743d788070c2e 0x11b446887088c2f 0x201c32586c9176e 0x25cc28e88030686) (w 0x40c1938645110a 0x203414583431002 0x6f42f4869693d7 0x2e641938a670026)))))))) (q (q (q (q (q (q (q (w 0x236c442892d1136 0xd0c2e2876f0fe2 0x2a12527c80d0516 0x104c1e583e10a86) (w 0x16c433185cb042a 0x1ae4364889d0b66 0x23d45ba8a4f0c96 0x171440287f1101e)) (q (w 0x1ebc40687dd0686 0x199c1fd8566842b 0x28427b85e9099e 0x2e6419381bf0026) (w 0x236c442892d05a6 0xe4c24e84930c96 0xa2c1a1815b1462 0x2b9426243fb8a0a))) (q (q (w 0xfec401849d932a 0x17143b788070fe2 0x189c5e843fb901a 0x28401785e70c46) (w 0x2e64527c3270026 0x192c46d888505a6 0xd0c0ad88a70726 0x293c19248a78516)) (q (w 0x236c44282d31732 0x2c742654a4f8516 0xe4c44e81470a86 0x200c527864b0d92) (w 0x1fc41fd880b114e 0x139c40683430ede 0x2b8c2e143fb93d6 0x201c527c505114f)))) (q (q (q (w 0x21e456a85ca95b7 0x1b241ca85490a86 0x202c495864b0d0a 0x24ae1a1815b15b6) (w 0x2b564428bf1064d 0x12342a1897d0995 0x192c36485cd0b96 0x1704488857915aa)) (q (w 0x24ac40184750b86 0xfec17282eb0e12 0xd0c4f584e7042a 0x1ebc406828b0fba) (w 0x8bc30b8749042b 0x185e58084cc87f7 0x24ae220848d0989 0x2dd4066897d9266))) (q (q (w 0xb624f5c80d0b8a 0xa141fd4adb8022 0x234c40142858f8e 0x1c24403814702b6) (w 0x5e426643fb82a6 0x15dc3bf84089603 0xa161c28284963b 0x297647d890b14b9)) (q (w 0xf741e2841b12ed 0x173c25f811b0b9a 0x278a4bbc4a3097a 0x40c193864512e6) (w 0x164418685c097a3 0xa161bb828497c3 0xe545f7cad50c95 0xd0c5e8880097eb))))) (q (q (q (q (w 0x1f1c5e8c2810fba 0x24425fbc1831006 0x11b42e1825d09ce 0x200c0c684750dd2) (w 0x23d417682e712ee 0x1b241c9839505ca 0x221430388b70c96 0x1ca407783270c8a)) (q (w 0xa043d787f117ee 0x156c3e387dd0686 0xbac4b48bb688db 0x25de3d78709174e) (w 0xa125fbc3fb0fb9 0x2f463a487c717a2 0x2f44401880711a5 0x1d244bb8bf708da))) (q (q (w 0xa1414087dd0686 0x1f1c11782150f8e 0x2942ef42158e92 0x11b60fe8246850b) (w 0x22141688325037e 0xbac5db864b11b6 0xb463d78709174e 0x8524bbc2490729)) (q (w 0xf1449f4215870a 0xa420d805b001e 0x12f425f85cd07be 0x1b2408e811b0282) (w 0x221430385f1116e 0x3bc25183270c8a 0xddc10a400f8692 0x14d458688088053)))) (q (q (q (w 0x9a40fa81ed1016 0xda41b5862c80b7 0xf7e288880a842b 0x1552303c5091649) (w 0x14bc5ed4bd18a62 0x2f4440585351012 0x250e2bc894297b7 0x192c4628aa90ae5)) (q (w 0xb9440083970206 0x23c2ed82cd091a 0x924132862d0b2a 0x4c2554c05b042a) (w 0x134c55d4bf78446 0x15525fec809039a 0x219c4004bff8a56 0x300e325885b1803))) (q (q (w 0x301612482eb072e 0x2024269890716d9 0x16c554880b0a6a 0xa440887c70486) (w 0x202a121c7490fba 0x7c44048535164a 0x11b419441f1839a 0x2db65f88aa9910a)) (q (w 0x7c43ee83930c96 0x14345f54bf1842a 0x23d45ff8b9f1016 0x2fae10a8bf105ca) (w 0x165431681f116d9 0x28ec4004b6d8bb6 0x192c4628b6d091a 0x2a4a5b6cbdb0726)))))) (q (q (q (q (q (w 0x16342e085db08ee 0x2fac5b682e511ea 0x155a5b6c7dd100e 0x201c1d885138a26) (w 0x14d45fe83b097d7 0x16543168beb1016 0x2fc640385db0b26 0x5fc603c02300a9)) (q (w 0x12fc0238c098dd2 0x23143298685072e 0x14d45fe4c0b8cfe 0x174431685551016) (w 0x170447a4bfd8b2a 0x121c2208c0b05ca 0x2ff42b983ef13ce 0x123454988010206))) (q (q (w 0x2db419d8bdb17e2 0x132a5b6c7dd100e 0x200c5fec4ab0306 0x1d243e3824316da) (w 0x18b2121c0291022 0x266402d82150d7a 0x1ebc602874880b7 0xcec6018bb68d7b)) (q (w 0x1ebc3848ba70f8e 0x2db65ed8bf09333 0x1af401488111332 0x1f1c3848749174e) (w 0xfbc4558af69333 0x242c3428487097a 0x40c433860d10b6 0x123425588011006)))) (q (q (q (w 0x1f1c1218ba71332 0xa440887490fba 0x266624a878e8487 0x202a57bc5070aad) (w 0x2f6e2b88bed12c6 0x1dc404084a10235 0xa0c01685df0bee 0xc9c19480a1014a)) (q (w 0x216c442860513ba 0x114c228864b0c9a 0x203c47a88dd0726 0x1fc45ed85790b1a) (w 0xd043d7876f100a 0x20606580ef0fba 0x201c08dc8d10989 0x204439480811006))) (q (q (w 0x1d2412187c70052 0x179c31382008103 0x284052802d041a 0x18144ee8329023a) (w 0x192c326885b110a 0x8bc3b787f1072a 0x1ebc12480ef0682 0x80624687490fba)) (q (w 0x2fb4106cbff1015 0xc411644a18ae2 0x9140f8811d0c5a 0x192c3268aa90c0a) (w 0x13442e888f50726 0xd04250858d0b2a 0x80424680ef0fba 0x1d2401488110102))))) (q (q (q (q (w 0xc63e382430e52 0x206077885b1631 0xd04040864b176d 0x1f743a487290e12) (w 0x1ebc3e382430062 0x206208858a8063 0x47619d85db1021 0x2e6427681e10c41)) (q (w 0x203c47a85b11136 0x2034145876f100a 0x1f7419e833f0f5e 0x7d457e862c83c3) (w 0x6fc277880909ee 0xb41954201899e 0x2840528ac501fe 0x2afc16c82e90487))) (q (q (w 0x158c0f0859b0402 0x24b4435811d0af2 0x192c32788db110a 0x1ebc406828b1022) (w 0x4763ee833d067e 0x158c100824305b1 0xa2c46d8885125a 0x11044d64201901a)) (q (w 0x99c40585c30dd2 0x18b4401826903ea 0x166c100868515fa 0x23d417485db0af2) (w 0x1ebc08e839705ca 0xcec1248811045e 0x4763ee833d067e 0x474100c18311a5)))) (q (q (q (w 0x2fd208ec749100e 0x1d243ee811d0492 0x4763d7880d0516 0x2bf42208a0f0c59) (w 0x14d42a4880910f2 0x221423683248487 0xf7a236c80d0516 0xb9447a85bf0486)) (q (w 0x192c3428393072a 0x176c10a81f108da 0x7c63ee87af083a 0x202c5e88beb0c59) (w 0x23d42cd85990486 0x192c3428393072a 0xa440881f115aa 0x1ebc406828b0fba))) (q (q (w 0x80440141f18f8e 0x1a9a0f8c80703e2 0x16c434b86b9037a 0x23d41cb85470d3a) (w 0x1f743b78805101e 0x14d40de42158a6a 0x178c5f5861d1016 0x166c2cc862d03ba)) (q (w 0x24b4435856303c2 0x2014325864f11b6 0x2034145822f0ede 0x1f7419e833f0f5e) (w 0x14ac40541e18af2 0x1ebc406828b042a 0x15e42ee87dd067a 0x283a10ac33b0bb6))))))) (q (q (q (q (q (q (w 0x202c29a880915c6 0x166c2cc862d17d6 0x176c57e81e1042a 0x1f1c40381f10676) (w 0x229a0f0c0291022 0x78210ac3170a22 0x1d2401487c7023a 0x201c5fc41e18062)) (q (w 0xdb410d85208487 0x18b21b6c4cf0bba 0x85640382150a62 0x1a741efc6970379) (w 0xdb410a880b0a6a 0x90c2bc859b0ac6 0xe5417288f505ce 0x20443b788050726))) (q (q (w 0x192c321831f0052 0x20341458327110a 0x1ca41a080ef0f5e 0x7841b6c7c70fba) (w 0x4720f0c0310e92 0xc9c077872900b6 0x9241ca864b110a 0x16e3a487dd1022)) (q (w 0x1f1c47a8bef0725 0x15ba08ec2810fba 0x85403c880b17da 0x28d42ed83690542) (w 0x20440f8811d0b1a 0x1634121411d8052 0x192c1c982e511ea 0xdb40778327110a)))) (q (q (q (w 0x1f1c02d811d0e52 0x1d243ee80291022 0xd202dc1e10502 0x6dc09a813902fe) (w 0xa9c151807500d6 0x5fc1158034823b 0x1d403581350272 0x17742b5856d154a)) (q (w 0xd04394811d0bb6 0x1f1c0f0805b0676 0x16e3ee80291022 0xa0414580311019) (w 0xe3a018c7af0f8e 0x1d245d3824912d2 0xb443d7870905d6 0x2e9c35e411d8e92))) (q (q (w 0x7863ee87090e92 0x47419d8b6d1021 0xc402d81e10fba 0x300208ec7c70052) (w 0x20345cc86390be2 0x1c245d382eb023a 0x1f743d787c700b6 0x25cc51d405b8e92)) (q (w 0x40c193811d8c8a 0x78624687491002 0xcaa0f8c50f0aad 0x2942ef802d023a) (w 0x85608181410142 0x121c25e83f308b1 0x183442d890b0d0a 0x196c334880d042a))))) (q (q (q (q (w 0xba423b85e30352 0x1fc417288f505da 0x32c3d7876f100a 0x90e3ee81030786) (w 0x8542f182591811 0x9243b788050fe2 0x18344858a3a842b 0x18cc1218397042a)) (q (w 0x2a4c25588011006 0xcfc1a0833d0e52 0x1f743d7880703c2 0x20020f0c48d0e92) (w 0x7845d3848d13a6 0x20443e3803100b6 0x1d241fd87490052 0x10942ed40298fba))) (q (q (w 0x16e2c685da8063 0x25ba014c3850051 0x18b20f0c64b110a 0xddc014421586ca) (w 0x195a121c3870053 0x114c22881bd093e 0x33606686651266 0x18f42918bdd1409)) (q (w 0xa8e12487c70686 0x1fc44068b750199 0x173a066c811100a 0x20041a184930d16) (w 0x193447d80cd0546 0x202429b880b0726 0xd0c40187950a72 0x1e6a066c7c71022)))) (q (q (q (w 0xefc45982a3815a 0x59c0b687290e12 0x14e440480cd028e 0x203c47a88030f2a) (w 0x33612187dd0052 0xb7a121c4d315f1 0x1c24571867d0a36 0x24445ee8a3102da)) (q (w 0x14dc29c880b1012 0x3341a18795100e 0x204401487c71006 0x2cd41f340cd8fba) (w 0x12342f642a789a6 0x51c26684cb0882 0x203c47a8b7513d6 0xa9c24e88110fba))) (q (q (w 0x14dc29c880b1012 0xec2168c795100e 0xb4406642df9252 0x204401487dd0686) (w 0xf437440cd8f8e 0x2d821b6c18505a3 0x134c3bf85710e7e 0xf0e48182d2871f)) (q (w 0xb4a1f3c4531085 0xe3c140851d126a 0x147222cc811100e 0xa04192864512e6) (w 0x1f1c4088807071e 0x14e440485371016 0x2842f3438f8f2a 0x18dc16c803f0082)))))) (q (q (q (q (w 0xc940de86430d2a 0x20345ba828b17ca 0x1ebc3b787f1071e 0x1e5429c80cd0f8e) (w 0x200c11f880f0052 0x8f43a480290f2a 0x11621c7c0290f2a 0x202c40187af047e)) (q (w 0x1d2429c88090a6e 0x1f1c0148795019a 0x16cc1f385b088b3 0x6f4533892d0d72) (w 0x20142f586970d36 0xd141a385390ede 0x27521a2cb751022 0x1ae437485b104fa))) (q (q (w 0x70416988db007a 0x20345ba828b068a 0x3343d787c708b2 0x14dc40588030e92) (w 0xe3c40780290f2a 0xe8c13e82d0868b 0x14dc405834505ca 0xd24394836d0676)) (q (w 0x3343a48811071e 0xd163e380290f2a 0xd144888ab105a1 0x1e5429b85391016) (w 0xb463a480cd0052 0x294a1a2c0fb17d1 0x148c262854f0882 0x1b2433185cb091a)))) (w 0xc94321888510d6 0x2f041da847e86db 0x1ca40c48a4b099a 0xe3e3ca85391012))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(2,1026919682631073927),(3,1026919682631073939),(4,80274013601808),(7,20771215915279992755492794126762762269),(10,69521204585161303841251476),(11,14161338519),(18,977373487780929670),(19,11275534473),(20,963872587053916246),(24,1139531666568159420),(33,703177749821777115434740563985),(45,1139547611231649980),(51,534854176828936409132123234440),(52,8117414157133615882380),(62,9335174030106943537182),(63,139104597450940),(64,13724936103172250427444),(69,8117409665079062012051),(74,1425454),(90,87421443301430),(97,931027628072796158036596424736),(99,6715326496793754263686),(102,9298122889035471306838),(122,136905372827849),(141,125359426863257),(142,1418684466263973919),(149,1139547609419415733),(207,8412526040113757872262),(208,11476811910),(209,12013682822),(210,15234908294),(212,14905419600110310195234),(213,11342594182),(214,11611029638),(215,12147900550),(222,23757373539),(229,14352026281799475060742),(233,1044962122311065775),(235,819750800968704134),(236,1035923583082487942),(237,1049465169229701254),(240,11843327642267988451354),(248,136905372541104),(253,70124486732194071539032209),(256,125359426347161),(259,102266259734699),(262,1139528365280985174),(265,212523165492200682788326650029407069528578917757329434),(266,76472454166387487000559702),(280,94902890714777104454901799),(289,75264598474125008059154606),(297,1080959577744744497),(303,2271877479334687806636249575604240),(322,963137299869344482792256454666),(324,16616688732438838669006218255830958086),(327,14564114486),(328,11289920813158069854226),(329,11289920815357093109778),(330,1139544311555612853),(335,133603213598854),(336,837769598330101906),(337,720663362091032723),(338,1089973376486105234),(339,133606166790369),(344,6715331001493094449206),(345,114859759342597481028821024),(347,517249969341432039186687935647780430217282),(348,1121530463943147702),(349,851282596369686674),(360,76170591740939246939390038),(366,837771247530205330),(367,1085492869086216368),(368,1094498968695120058),(377,11806208973589042167833),(381,2028399433919380983149711151349784),(384,869296444452053046),(385,139104932995265),(398,1116998273120780440),(399,3449203),(406,1121523865128444088),(409,133606166216734),(412,134705477034184),(418,117570471193471488694116358),(438,40047557224702996404623559126872899626),(454,12618009843415447429145),(455,74961702814816612937023516),(464,963853886832238615),(468,14794739153262386675778),(481,18136064262251954405982246),(495,27381252195),(502,64383048328715367900954771),(509,963817603619627039),(510,1950155949793017888),(511,12470512453668838203410),(523,9150404751430072582169),(526,1139544860908757149),(531,1558295504352665631),(534,4464634531228745654297),(557,16107888814),(560,616567892894588977933727752392),(563,125358889951385),(567,106115086336030),(568,1139547610225057952),(574,1117015867454570648),(576,819754099772031030),(590,76171514204273961842016481),(596,1026944424931295389),(599,623989487467996329737205268628),(603,3394610770117956812826),(604,1540294300586934359),(605,34760196396652087829258272),(618,16242229475),(634,15637856423),(638,2454431560583041301546289728946210),(640,12618090910408166268950),(641,13282160193960348811304),(649,132504641470633),(650,5111783787408652626005325860470984),(651,1117020816129196200),(652,1117024664621220008),(658,139104597016749),(660,277331515718200797126260490274),(665,138554573168812),(669,215511796072494),(677,309521584070535900715809177632),(680,1008905284121591904),(684,1085497268139040913),(686,127004197142558),(692,1139543212178546909),(694,134704335896755),(702,13872496542212319518776),(707,13724918087124272185396),(708,13724936101522781667380),(720,74962440810706742990897364),(721,9150688575525389566132),(722,138553498763357),(723,76171514204269013099806900),(724,1135043461982617780),(731,131953677549598),(732,711654509138894875),(745,6862891406993494630427),(746,436896994691334169),(747,9335169527061367455956),(751,14351864145614343323654),(752,13651153631026661179442),(753,14315123789751604543522),(754,2312442300355490579888528234397714),(755,14942159955973048975366),(756,123615100291544634567647238),(757,15089887040847405711394),(759,3039575),(760,3514655),(761,3547451),(762,4612172457770786373692),(766,3449113),(767,3514649),(768,3547417),(770,3416349),(771,1139543212379472041),(772,3547421),(773,9335169526510806311126),(776,1121530462063755417),(777,3547423),(778,792728652911714449),(779,125359426699424),(780,14794739135668052885538),(781,132506990256273),(782,3187043),(783,711637467111596062),(786,247603725590029681966163705866),(788,9335174029561080512725),(789,3186995),(790,963869287847886934),(792,36272091640008663909163026),(793,1445706064028196895),(795,3449143),(797,3547447),(798,8966180596340978229422),(799,1418702609883824188),(800,3416379),(803,1711498158918041660),(804,9798991939),(809,3547457),(810,3219811),(812,14647165200672710262850),(814,14942313105852063088706),(815,86871217586206),(816,15052993570294320398402),(817,14020088512500852293692),(820,1139547611231617208),(822,284755528881373903497283764246),(823,3514711),(825,126453636186214),(826,11437373169657520209951),(827,409875950441480218),(829,36574286124867380446691360),(830,136905372827879),(833,133050705952882),(838,131951194325104),(840,85771705958428),(841,136349240836216),(844,2271889873848535090615370251567138),(846,123616834470152191827386402),(847,1860049874130239575),(848,11585118278274758623261),(849,1026919683100868776),(850,1085494518957547689),(852,3416435),(853,3039547),(857,414381199336292374),(859,11806208973589243494429),(863,1099011914909532372),(866,1950094376806252576),(867,11326598117525976858630),(869,11585118263981107462170),(870,391234996059960054005507743774),(874,2332704912893443004169322554933273),(878,11584825526706189361181),(879,1121523865061171369),(910,11584848044704326213661),(911,134156727935154),(926,1950089428668399638),(942,282280554205729115229634494482),(943,1121530461929537689),(945,100065357119542),(947,102264380375098),(949,105562915258432),(950,86441553801710807428620317),(952,14315123807345938333762),(954,9798991962),(955,123155101302880),(957,133605831188693),(959,133605831123122),(961,517963990832963610),(963,8929251051358054056050),(965,1135006073687965820),(967,12765561280206010277917),(971,57128644878783260614418486),(972,309514329630174497402702397472),(973,720663362091008147),(974,309514329630138468605683433504),(975,14020088505352482938909),(976,309517654212968340240143351840),(979,4464548965583463874585),(1055,1116991675178483832),(1058,16108011694),(1068,1035907085977903135),(1069,3383583),(1070,2629919),(1071,1445673074652561430),(1072,9150621011629736509529),(1073,921139219441970303187357958226),(1074,9150666047626010296409),(1075,10551947470165694996502),(1076,1950094376537817120),(1077,3449209),(1078,3088705),(1079,1445722008624889912),(1080,36574286156377732283760672),(1081,8264979067335235330075),(1082,29319698112917294823981078),(1083,66497856761726133561622673),(1085,1035930175721955355),(1086,2892063),(1087,4464580488031405129753),(1088,1896081971361808440),(1089,517964540790104086),(1090,3383611),(1091,1589803657770450970),(1092,16309330098),(1093,102814940921886),(1094,37783396492986990254022712),(1095,1080949679992873053),(1096,86441553801713007995387935),(1097,708131022280062442320593084447),(1098,8855139778499468304443),(1099,1008911880251637793),(1100,282280554095039643588122443794),(1101,11437526296992653131814),(1102,11806479192865622130736),(1103,837771247731761298),(1104,139104596893867),(1105,2629947),(1106,1445688469694595114),(1108,16980517096),(1109,1139547611231568050),(1110,123708548317337),(1111,37782916796576829731733536),(1112,12952387614),(1113,117657543163990),(1114,3121523),(1115,3514721),(1116,2892097),(1117,1445708812874547232),(1118,139104396017881),(1119,29319845686869884500394006),(1120,3121473),(1121,309521584070549411513952895005),(1122,3383643),(1123,2892123),(1124,2842939),(1125,2580767),(1126,4929222290608325355627419372314680),(1127,138548264091772),(1128,125359426838681),(1129,125359426371737),(1130,1139536065151606984),(1131,29319845722916825407553568),(1132,123705796796506),(1133,3383607),(1134,36574286084320138514333728),(1135,2629943),(1136,1445686270402805782),(1137,1414228693312036890),(1138,2810167),(1139,1292563883072208918),(1140,3449175),(1141,2810143),(1142,157785824878614),(1143,3383639),(1144,3088727),(1145,1292563883072307222),(1146,9150548936445525671993),(1147,9150593984536427307062),(1148,3579064714900986396694),(1149,3416445),(1150,9150593972441799458873),(1151,1013409982455160886),(1152,16980418748),(1154,18136064257745605194104854),(1155,1139547611231699122),(1156,133606502359210),(1157,3416411),(1158,2842967),(1159,1544785255830536218),(1160,9187528005075795230806),(1161,136905573990457),(1162,1035891143059628115),(1163,1134992872366907451),(1164,8486340029205837258813),(1165,8929061886975671803965),(1166,11806479223652350337056),(1167,117269494144196338226946082),(1168,16309330130),(1169,118211795427475),(1170,16174620839),(1171,16711983288),(1173,15100256345),(1174,3383667),(1175,3039553),(1176,1715907196183052320),(1177,37783211921949166198521888),(1179,3039543),(1180,9150404799260976144438),(1181,37783396497499936803749944),(1182,37783396497499936804012088),(1183,2028448957264014187361744988487686),(1184,2028404384168011861222355525255174),(1185,1693488165703065656),(1186,13872496542762679066649),(1187,9298275992726473170974),(1188,3088755),(1189,16175169585),(1190,1116976274834137143),(1191,37781330205425513064038426),(1192,1026944424595751069),(1193,6863008486290155315225),(1194,3121467),(1195,11806461178466844147744),(1196,139104396001450),(1197,1666466560019808306),(1198,29319808829428677921341469),(1199,139102985822269),(1200,18136064262251954405949466),(1201,139104597450972),(1202,7084261359569871495198),(1203,13651108582383788974135),(1205,1008893187614048303),(1206,139104060407989),(1207,11585073225236054728730),(1208,7121204408759574691976),(1209,3514715),(1210,132506990731465),(1211,1441249191900184608),(1212,16175136817),(1213,139104395583661),(1214,557110800890329562071922311200),(1215,9150449786876590481433),(1216,125359426838743),(1217,1026944424528724118),(1218,16443449481),(1219,125359426822294),(1220,15302582484),(1221,7084252354570109820987),(1222,125359158403272),(1223,9150670557827942875336),(1224,123617277192009961460531234),(1225,123709823377565),(1226,136904500322521),(1227,15302598868),(1228,12765583798204147130397),(1229,125359158354120),(1230,5050894460773731803735194545209366),(1231,13872496542762007986201),(1232,1121528813937426601),(1233,837768498281513018),(1234,122105197422654854925770786),(1235,139104060383445),(1236,963856087936098331),(1237,1062973769357050028),(1238,12987016787981636993041),(1239,563009333156601885),(1240,136905573990569),(1241,118211594494102),(1242,819734300642893855),(1243,106115087073334),(1244,1094493471136735379),(1245,284753715345052498618726211606),(1246,1292586425544015904),(1247,29319845722898681519357974),(1248,10551929440923711389721),(1249,2842911),(1250,7121294492848293650486),(1251,134156727935186),(1252,1292566082363932698),(1253,1121520016703504534),(1254,11806479192865420607517),(1255,1085497268072095913),(1256,136905372786864),(1257,3394610769566388969494),(1258,16174678121),(1259,16174096433),(1260,931027632500050764523907579929),(1261,3247018787734728949782),(1262,10551803340134145040406),(1263,6490985149463174725240367836741664),(1264,5756068777307792465944),(1265,1558314197057232922),(1266,1562802403186245664),(1267,29319845736440270149648410),(1268,1562812850090295378),(1269,40213710944530646991690677667374759968),(1270,1544765462205054998),(1271,16926990841650492131721238),(1272,15101296729),(1273,3247018800379179819034),(1274,1085494518957400233),(1275,1715924790516842528),(1276,13651153631026661310546),(1277,29319808829438021958082586),(1278,1117015863091470423),(1279,55616491349509745386070151),(1280,15101296673),(1281,1292583676697788442),(1282,309517654212968340240143417392),(1283,309517654397557380915957006361),(1284,100067302621214),(1285,125359426642073),(1286,1589839395724034140),(1287,1121523315305160857),(1288,188026622509143),(1289,123709554892945),(1290,810742502202261534),(1291,1121523865061089449),(1292,1121529913046376658),(1293,1562802403186180128),(1294,65289927304997658451706002),(1295,12617969311018801094687),(1296,10551929453568162258970),(1297,2515308503280075497729613917339700),(1298,10588976081698453446681),(1299,1855549574715605080),(1300,1697892797673570336),(1301,132506990387373),(1302,9298280542513911234761),(1303,1121530463808970968),(1304,616566985867709920896671514656),(1305,36573843362462369485094944),(1306,1139547611231781084),(1307,133606166700245),(1308,9187577558973266985127),(1309,1558296054712459295),(1310,9298276039463033012434),(1311,5829873742162616893457),(1312,96218676338727),(1313,100059853537310),(1314,819708462119526417),(1315,1139544312227045589),(1316,132506990731491),(1317,15101239456),(1318,132506990280809),(1319,9187564043226448330905),(1320,30831261152755906758393862),(1322,123709823361169),(1323,36573843362462369216593952),(1324,72846488039968136470396960),(1325,7896044219949998620695),(1326,1032515441575152628765896966170),(1327,134156726722611),(1328,10551947485558790660121),(1329,7626953570371634206016490371997718),(1330,4612208486017445355549),(1332,299616249518986732073845473305),(1333,1558314197057232978),(1334,132506990272685),(1335,940939013525403965817992208413),(1336,1292568831210225696),(1337,118761685434451),(1338,284744042757759830836367278102),(1339,1139544860908806301),(1340,9187573055923462799534),(1341,12654984380961251581974),(1342,7708108006276379231926934898696224),(1343,309521584070549424159477661725),(1344,19647073926779507122053142),(1345,849303339624973870246088081440),(1346,277331515718236839119298248748),(1347,277331515718236839119298248765),(1348,12765709898993713274909),(1349,139104395952309),(1350,12013723782),(1351,3039579),(1352,9039926976461186752594),(1353,1139536064882999453),(1354,9335115476166841434269),(1355,1139540462862213293),(1356,1139543212715376813),(1357,34760233285634986286137366),(1358,9335169527061367455961),(1359,14020088509750529499195),(1360,11806353092076122865689),(1361,14905428604010761609222),(1362,8966135548799832473746),(1363,11806208973588706598929),(1365,16175169737),(1366,65288783381671362860073107),(1367,127008895590612),(1368,132506721984657),(1369,76171477315283916290687186),(1370,111829918476942290041921591),(1371,1139544311555596466),(1372,9335174027362258354361),(1373,127008761258150),(1374,37783211944482009621430304),(1375,11437499272096421175334),(1376,139104395927753),(1377,15369691238),(1379,63475173277808086433841299),(1380,96718677800186443045756969),(1381,129757943210096),(1382,125359426863319),(1383,118761684885527),(1384,139104932995303),(1385,8560329705972183711912),(1387,1121515068766748853),(1388,19647258430258388293517350),(1389,1396146124410241031),(1390,76171514204273961640591572),(1391,136904500256983),(1392,96718677547955175890878481),(1393,136904500256921),(1394,623997044361412295409798979800),(1395,1085497817962438868),(1396,1121528813870399654),(1397,1121523865061171353),(1398,11806479192865622130720),(1399,11806479192865622065184),(1400,9187564043226314375342),(1401,1139547609687875765),(1402,436896997979709465),(1403,132506654941360),(1404,75264524642111067545583790),(1405,1139540462862180509),(1406,139102986281117),(1407,1121523315976298665),(1408,123709554942105),(1409,1139547611231699126),(1410,9187293788211378331784),(1411,132506319167658),(1412,79723989368865),(1413,864790096045736000),(1414,133606233923750),(1415,960671696029296940649682370594),(1416,1026919682631098536),(1417,139103389049005),(1418,616566985867709920896671506464),(1419,139103388950701),(1420,10551785325185745502233),(1421,8264979100320718872634),(1422,1094498968627724434),(1423,6494033124652764766344),(1424,136904768684089),(1425,1139544862318100653),(1426,139104396050608),(1427,227055057428562),(1428,1026938926702067859),(1429,1089939837421527130),(1430,1139547611231781052),(1431,138553297805468),(1432,8892141388779454971934),(1433,132506319184045),(1434,133605831221461),(1435,8892141388778314014750),(1436,134705611301043),(1437,65289410570967669760229521),(1438,1121528814205984944),(1439,139104395698349),(1440,1139547610761617589),(1441,131951998918686),(1442,136905372410025),(1443,37783212025555599678210098),(1444,8929233021562488823895),(1445,7121294485151041167390),(1446,66497856829283426775498896),(1447,8892199937224012447774),(1448,136905372336297),(1449,12953460790),(1450,131953609588783),(1451,7121262966551994310710),(1452,125359426822304),(1453,65288783476248604570755208),(1454,1139545411201597621),(1455,9298167905236373741599),(1456,9298276039463032750258),(1457,123709823377553),(1458,614088687900872197106937569428),(1459,37783211921949165929889821),(1460,16175112368),(1461,7084252339176946802713),(1463,114852565094406981989916701),(1464,1135039062660710570),(1465,103371422682229364935557142),(1466,9298249001915302977622),(1467,1103500670391722134),(1468,37783211917454912755327005),(1469,13651113095330339184727),(1470,76473708765689468830515373),(1471,309521584070549423607439925273),(1472,124806650757288),(1473,9298249016208954138736),(1474,1116978477884440669),(1475,9150548930945954291766),(1476,9335169527061367193780),(1477,15302631641),(1478,1026942225505468566),(1479,103367622207080622914215958),(1480,126453636186159),(1481,1878064824006230066),(1482,13688047119174080364604),(1483,126454441320478),(1484,11437499272096421175318),(1485,3039519),(1486,1139547611365933256),(1487,1139547611231748280),(1488,85765866643483),(1489,75264524642109965081100456),(1490,9335137994163635978408),(1491,963870386016215063),(1492,1008885483583037465),(1493,1035926881885814886),(1494,837756401773658159),(1495,1089957978893049873),(1496,1089957980906864687),(1497,11437373169657520111647),(1498,11843201538727830872090),(1499,11806208974138932191257),(1500,94911671369464737698267180),(1501,16175136995),(1502,16711983320),(1503,9150688575525725470932),(1505,8486213926217247629345),(1506,972895731106341011),(1507,123708548309145),(1508,2892057),(1509,963857187447627793),(1510,963857191340261423),(1511,123315045737123898500644930),(1512,139104395591853),(1513,10847144907794660253719),(1514,7896048723000072126550),(1515,837769598262911122),(1516,9335016375533689962582),(1518,963839046244343894),(1519,1049449225908387985),(1520,1121529912375124149),(1521,70126220951324129169359015),(1523,529876119325061410424229281823),(1529,1121530463808970936),(1531,56826044448500371395133588),(1533,1121530462734844057),(1534,139103321694361),(1535,16980517040),(1539,905320292863385745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c1a4823d06d9 0x202c408880f16ea 0x203414587950a6e 0xe6c4ca85c286db) (w 0xa9c1b6891113a2 0x14dc29c880b1012 0xa9e3ca87af100e 0xb42050c0a10509)) (q (w 0x1f1c01480cd054e 0xa9e4ca84cc850b 0xa12168c61d0379 0x1e52066c0cd06f2) (w 0xdb601482858a72 0xe3e295863d0aa9 0xa43ca85371016 0x8d41e143e7819a))) (q (q (w 0xf9c406828b15b2 0xa43ca87af0f8e 0x11661f388088787 0x8dc11d88a50721) (w 0xf0c22c880d0516 0xa43ca87af0f8e 0xdb43ee88f51012 0x14dc568880a8787)) (q (w 0x2042b3446d9012 0x187435a81bd0ac6 0x1e52040c5e30bd6 0x1286066802908da) (w 0xf0a268c4d31605 0x11621b6c36d0942 0xf0e01487950a72 0x12b45498507177d)))) (q (q (q (w 0x202c29585dd0bb2 0x20241e188070a6e 0x33401487950a72 0xdb41a087290676) (w 0x11b21b6c7dd0f8e 0x1e541b683c38a72 0x8521b6c0cd0052 0x10a42d0421586c2)) (q (w 0x273c10a85dd0bb2 0x14dc1f3880b0a56 0x3340148795100e 0x1e5429c880906da) (w 0x14dc3ca42158052 0xc0c405802907cf 0xa61b680cd042a 0x336020803f0bcd))) (q (q (w 0x176a10ac0790541 0x944106436d8b26 0x14dc405420d8492 0x11b65d3874888b3) (w 0x297216fc42305bd 0xa2250c4930206 0xe0c014451d8702 0x162e1c187488ad7)) (q (w 0x2f9a2d0c56b0e91 0x14743ca87c7047a 0xe0c40888030e92 0x238c25045ed8052) (w 0x9d431644a18206 0x18c3ae462184f6 0x1e5231ec329064a 0x1f7232bc0290702))))) (q (q (q (q (w 0x14e440445ed8bda 0x19960ad858a8cb7 0x1a2e16282c10bb1 0x2e7c02d83d51525) (w 0x8845be46a78cd2 0x196c32b46bd8c5a 0x1ba41c18bca8e7f 0xa5626982948ebb)) (q (w 0x192c421c8c50911 0x1ca41a0839510f3 0x201c54988011352 0x1f741248975091a) (w 0x1f1c5458bff0a56 0x9ec3ae48a58bda 0x8bc1c786bd0052 0x195c39f88a517fe))) (q (q (w 0xe3e32b84590bda 0x16c42da84150b11 0x195c1e1838e8b13 0x25d454a438f8bda) (w 0xa4332838e8bdb 0xa421c7c7dd1006 0xa0431788cd05ea 0xc9c03080cd03fa)) (q (w 0xd0c08188670652 0x2004442885b0ab6 0xb3c3e3876f0fe2 0xa41c187490fba) (w 0x2bdc59a83b080c3 0x1843258aef0492 0xe3c3ee87c7100e 0x196c407845909a6)))) (q (q (q (w 0x1c22030c8110cae 0x27ac26582f90306 0x29bc3318729091a 0x193444288c511f6) (w 0xa4640683430c96 0x155c0c68a4b15cd 0x1ba417c87090aaa 0x2bbc57083930492)) (q (w 0x202c40083430522 0xe3c32d80610a6e 0x203c3ee87c71022 0x61c15340618cae) (w 0x194c1198aee8523 0x40c51d84b70cfe 0x2654262848d1002 0x1f743e38343100e))) (q (q (w 0x1e540308811071e 0xa41c187490a3a 0x1ca45fe870880c3 0xe541cb834105f2) (w 0x131445e84588467 0x23144038a3b091a 0x834119864b0b16 0x203c030838f0052)) (q (w 0x1f1c28e87950fba 0xf0c3ca420d9002 0xa410680610702 0x8364ca84c880c3) (w 0x1682119c18d0995 0x1863ee806107f6 0x4ea1c7c2fd16b5 0x15ec39c43c38066)))))) (q (q (q (q (q (w 0xbb439044598e6a 0x162e36382928a3b 0x168642b8493103d 0x1ae41c985c70b65) (w 0x195e12789568c5f 0x1592332c03d0eb5 0x14242ab456587ea 0x430181088d7b)) (q (w 0x19741ee85ce8003 0x10ea084c2e7134a 0x18c2c54603874a 0x9641cb40638336) (w 0xccc5cb458b85d2 0x7e407346c78eaa 0x2a44798a208e13 0x1d7624985cc8e7f))) (q (q (w 0x2a223b7c03d0de5 0x3c44df48a587ea 0xfac224884e914f 0x155a466c4bf097a) (w 0x1c02471c51104f6 0x1c1220bc94d082e 0x21a2479c94d12fe 0x1bf2481c68f0472)) (q (w 0x24a62188ba7013e 0x1bd249ac205160d 0xc3c2e04957807a 0x26f24bfc59b12d3) (w 0x1fa24d4c76d092a 0x1d524dfc5370a56 0x229a4f5c5370a56 0x248441d48a7892a)))) (q (q (q (w 0x1e1e41d878694a7 0x299e37b82ed0dc1 0x2a261ca8393049e 0x214230fc61f0eb5) (w 0x206a54ac73306a2 0x1baa554c73301e2 0x8ec1954ac5807a 0x15743a94ad585b2)) (q (w 0x221411e832895b3 0x253a570c3950c96 0x253e0818239047a 0x2db626e84d90b5d) (w 0x1ec25dfc5050b85 0x2a1a5e0c8010152 0x2a1e2e485cd07ba 0x18525e5c8df1765))) (q (q (w 0x2f2c1cb4bdb84ea 0x4da5f2c15b1797 0x1c00441378066 0x134c4224be7800a) (w 0x2fae08187a897d3 0x4da5f6c02300a1 0x23c070413786d6 0x23c1b4813497df)) (q (w 0x8e40ad8ae097e3 0x2fd613d86bc95c3 0x8b2289c27b0a25 0x81601982050a5a) (w 0x1b625fcc02101c1 0x1702600c16702de 0x16d2601c30f0b22 0x18b2602c2ed0892))))) (q (q (q (q (w 0x147439b435586aa 0x1204176883e8a3b 0x1400386909813 0x303604880e49817) (w 0x303e00280070d19 0x304614583f50acd 0x4ca116c0330459 0x13a099c36f044e)) (q (w 0x41c2f34227844a 0x53c3924105820a 0xdbe22084b8820f 0x2c42527c309149d) (w 0x53c3914c138432 0xd941b08b80982b 0x53c0ac86d8982f 0x306e3518b1c9833))) (q (q (w 0x1b6a5afcb5f0eb5 0x277251fcc19147e 0x138c4d54c19829e 0x307e0a5872c983b) (w 0x2b52332c6650df1 0x183430786410c6e 0x26a60a789a89843 0x1fa23b7c76f0ea9)) (q (w 0x1c12611c71302da 0x1bf2612c15b02aa 0x306a613c15b02da 0x1dd260dc0071702) (w 0x1bea614c007000a 0x1c6a615c155029e 0x30ae61586fd02c2 0x303a616c52b139d)))) (q (q (q (w 0x40c3eb4c0f906e 0x205c6144c2f903e 0x30c622a87d69853 0x215a5f3c6ef17cd) (w 0x1c0a619c71908aa 0x112c37e4c319862 0x9c413e8c0e986b 0x5640b586fc986f)) (q (w 0x1b6c0aa86d69873 0x112c3884c399872 0x1c4c0b087329877 0x11ee2ce847a82c3) (w 0x30f60c282710745 0x30a261fc35f0f0d 0x241a620c36306be 0x14ac4d54c438d46))) (q (q (w 0x30f61b18c3c988b 0x311e3ec81031041 0xf437581030dc5 0x3c39b4c498282) (w 0x1ff43c2883d10ae 0x140cf400f8fae 0x14961b28524833f 0x120e21f83cf0905)) (q (w 0xa9251cc58d1471 0x168c2924c4b857e 0x1f22292c3650a5e 0x61409a45a39636) (w 0x1af613c86bc830b 0xbea626c0f10f91 0x844b841e983d2 0x6e00d81d885f7))))))) (q (q (q (q (q (q (w 0x7664ee88670e55 0x202a4b8c72f1815 0x1f1a605c7130896 0x14ca627c7030896) (w 0xb3c494422b8456 0x30de13b8c369253 0x812292c1b70a49 0x6dc5be420584ea)) (q (w 0x2a1626d8a8496fb 0x234a294c4db0a51 0x66c1444c5182fe 0x8161ac82048513) (w 0xb7a502c3431409 0x53c45342df96d2 0x87e10f8b10914f 0xc924fdc0f913f5))) (q (q (w 0x292c23f4c53841e 0x3e439c447f899a 0x315e0a886d898ab 0x1cca4f0c9e10df9) (w 0x154262cc7550292 0xd7c1d14c5b86be 0x27840a48c5698bb 0x13341e7847e98af)) (q (w 0x318630187f098bf 0x318e39880f91031 0xebe27283af0d7d 0x1afe3e384490f95) (w 0x173c2e5849b08b1 0x1d3222cc5cb1656 0x1f1e51f86ed183e 0x2cae41784491021)))) (q (q (q (w 0x1c4a60fc3810129 0x5243964c5998b2 0x3e007882c98cb 0x23141938a5f0f1d) (w 0xd2436e4a5f910a 0x2dbe24d8b6e8dbb 0x319e265827d05bd 0x278438d815d0db5)) (q (w 0x14d43e849e198ae 0x14d44134c578fa6 0x11242a84c699052 0x20a2635c62d107e) (w 0x31b6427880b0892 0x207a637c6bf0fad 0x2e843a54c71892a 0x9dc1d14c738b72))) (q (q (w 0x31de29a884898eb 0x6845b84c79909e 0x15cc212848298f7 0x101c4dc829d0182) (w 0x3094613874498fb 0x5ae0b586e498ff 0x32063e1816d0e05 0x320e34685350ce5)) (q (w 0x2112642c4290ae5 0x27dc3ae4c878702 0xe0c3a949f78926 0x322e0b587049913) (w 0x3236042817f01c1 0x4dc09a8369000d 0x21401080231526 0x41e0838744991f))))) (q (q (q (q (w 0x4c2648c4010ae5 0x21ac0614c9382fe 0x30e34786890ca6 0x13042a4854514ad) (w 0x56c38d40c38186 0x41e083854582ce 0x295e3f3815b0ea5 0x96072802501c1)) (q (w 0x32563b5815b0cbd 0x66e0cd819d0acd 0x18f20cec5390fa1 0xe4c1258235049a) (w 0x194c2f9834315de 0x14e434788310fce 0x3222126c493097a 0x14e44254c89929e))) (q (q (w 0x256410d8b7c992f 0x32244254c99988a 0x326429c87e70fa2 0xdd41bd809509aa) (w 0x9344254c89990e 0x25416785390fa2 0x2aac549424d8892 0x2b8419d89190bba)) (q (w 0x1f9c41987d10206 0x14ac1c185390ea6 0x9362ad8095049a 0x6bc0d1895916c1) (w 0x1820d0c1a50342 0xdec6438375049a 0x2484233424d9912 0x93420389b918fa)))) (q (q (q (w 0x321c25a8c890342 0x14e440c424d8702 0x14b45364921983e 0x936126892095c3) (w 0x307a63ec5390129 0x15ec55e4c898a72 0x326e29c87e6957b 0x32761e783d301cd)) (q (w 0x1a3a64fc3850129 0x32741e043fd87fa 0x1d403b8576993b 0x5bc0b686d69943) (w 0x32960ad8b0a9947 0x2541c1853914ad 0x1a42126c24d06ea 0x5943724ca782ce))) (q (q (w 0xf020b2cc010e4a 0xe041264c018046 0x1d440ad87e4849b 0x212429c87a49953) (w 0x21223d2c381049a 0x6e460e4cab8a72 0x164c6484c1d89be 0xecc59489829923)) (q (w 0x1384271854e9653 0x24c649885ca995b 0x25ba657c3770129 0x24a423646ab8d56) (w 0x1dec4cd8a3c88db 0x28f60b186d69253 0x1b62658c1470999 0x1bea659c15f02d2)))))) (q (q (q (q (q (w 0x6b463d4a3d947a 0x88c01b4c7b834a 0x1322111c05100aa 0x43c3464cb582f2) (w 0x32de41b83b0821f 0x294265cc37f0fa5 0x32cc51e4a51874e 0x32ce47987aa947b)) (q (w 0x1b6262acc551041 0x121a65dc157029a 0x219c4e18cbd8206 0x1c345d4874c997f) (w 0x56c3ef4ba99872 0x5343954c398e96 0x5243a24cc18e96 0x1bea661c7250e0a))) (q (q (w 0xd2425b4cc582a6 0x5d426644b781f2 0x33264a78c1e998f 0x332e5db809b10bd) (w 0x1bb2666c591145d 0x328e651870d02d2 0x285261ccc391025 0x155c2aa85110a5a)) (q (w 0x9ec13a8c28999f 0x334e2888c2899a3 0x51266ac511142d 0x6242664cd782e2) (w 0xbbc0e182d699b3 0xb7603882dc85df 0x128266dc25d0de1 0x62415344a18c82)))) (q (q (q (w 0x56c50d8a3a99bb 0x33160a68cc49437 0x1eaa66fc6c90eb9 0x14d44284ce18702) (w 0x279451d4ce39096 0x5343a649e582b6 0x41e08387e10e5a 0x10fc55280710aed)) (q (w 0x239e473814099cb 0x38a57bc26f15ed 0x1caa673c0850162 0x2772674c7df02ce) (w 0x1f82675c34114e2 0x1332645cca31916 0x16e419341918322 0x225644a87e899db))) (q (q (w 0x297a677c417072d 0x57c38d4a5f81f2 0x330e6618cc50dfa 0x321250ecbc51439) (w 0x118c2664bc5883e 0x33c60bd84cc990b 0x33ce38d81630db5 0x33d639981671051)) (q (w 0x1d6267bc5371051 0x1d0267cc82d02b6 0x310a67dc7b302b6 0x32ec6794c439702) (w 0x2dbc4aa86a09977 0xc9c4aa866296df 0xe5c52082d692ab 0x1d62520c6530c76))))) (q (q (q (q (w 0x270c244400f801e 0x1b7e28886de99e7 0x1b7a67ec30d15ad 0x6cc28883130b4e) (w 0x11b43a043138606 0xb6c44f446d974e 0x169e4f6843685b7 0x10ea25bc49b096d)) (q (w 0x23243c748eb91d6 0x50443385d2974f 0x33fe1ba80288ba7 0x252680c49b13a5) (w 0x91c04a4d03807a 0x341e1be80949a0b 0xc62567cacf0915 0xde43f54319858a))) (q (q (w 0x342e01e8c1e9a13 0x1ef2686c18d1909 0x5fc5564d0f86f6 0x106402e893e955b) (w 0x142418281fa8833 0x8944e841d183a2 0x1740a041fb8cfa 0x1cd202ec09901a6)) (q (w 0x1d5c0a381670f36 0x4a4028409982b6 0x21ac27c8c04844b 0x193c42980290a9e) (w 0x227457184670a46 0xb9402a8249140a 0x1ef441d80e301c2 0x484028493f8faa)))) (q (q (q (w 0x24fe249893e9a23 0x49c3c382c50bb5 0x1545ed805104f6 0x3444070893f10aa) (w 0x14dc426493f844a 0x207400e893f1a27 0x1e8c04c81450d06 0x1bd41c1837f070a)) (q (w 0x1c540b3873502de 0x51c0ad875702da 0x24fe68987a28133 0xec25f6cbed1525) (w 0x1a0a68ac0510046 0x1c5404c80ad0166 0x2660ad816d0eae 0x9dc3c34d099a12))) (q (q (w 0x364047804f187a 0xc2c3c340d781ae 0x345e29a884681b3 0x1a0a06cc31101b1) (w 0x15268cc06f0032 0xd7c3c38d1b8042 0x347601980d90746 0xd7c5ad8b8b0309)) (q (w 0x9dc0258787011e 0x20ec01980d91a3a 0xbec3c341858e6a 0x4c41b1835f05f7) (w 0x346439a818501ae 0x5640a787150dea 0x51c684875702aa 0x15a06bc0990fd6)))))))) (q (q (q (q (q (q (q (w 0xd8c61e813101ba 0xbea0c2c2710066 0x30fa17dc185011e 0xbec07081310042) (w 0x1e1a17dc18501b2 0x364047812d18ea 0x12c62e8786987f 0xbec61f80e10042)) (q (w 0x1bd439a818501b2 0xde43ab8159029e 0x35c04c87eb028e 0xe8c02580e0830b) (w 0x185217dc1270242 0x2fe43c3461584e2 0x48e06c835f0246 0x39409d80231319))) (q (q (w 0x9dc3c3808f01c2 0x36417d81230746 0x53c37a87350c2a 0x1fac0a3883b02b2) (w 0x35e0c280d70132 0x35c06cc3790ead 0x36206bc0990fd6 0x1fac06b871502aa)) (q (w 0xb7c26540998132 0x48e29b87a281af 0x319c0c2c84d06ee 0x26441581470322) (w 0x1bd40a880d885f7 0x185a06cc71505f6 0x20ac0a388ad1076 0x36606c82fb8132)))) (q (q (q (w 0x4ea30ac4ab0995 0x8ae299822b0452 0x12a430bc3cf19e1 0x1d5c04c882b1076) (w 0x1cd40b486f502a6 0x1fac17d871502be 0x54c3ab8b6301b2 0x5a437a80991056)) (q (w 0x3643f582fb0e2a 0x3661dd880c8133 0xed446a42fb8892 0x7bc19683b097f3) (w 0xcb628684f7076a 0x12f4463c8c70911 0x1f5439a849501f2 0xcb43c38af306d2))) (q (q (w 0x269c2ed852f0a36 0xf3c4c683b1084a 0x265441580990882 0x1f7a196c81d1076) (w 0x54438249a78a02 0x15ec478899e95e7 0x15ec4cf4c3f971e 0x319e145873e98bb)) (q (w 0x176a63ac3f50915 0x34262cd85c10582 0x2ad22f7c5ef0875 0x1f43ac46ab8d56) (w 0x34764e1848a9a33 0x340a68fc995145d 0x153455c4d0386fa 0xa2c3e94ab997fe))))) (q (q (q (q (w 0xa2c081873e9a43 0x3c468e876c9a47 0x1c1404f87aa9a4b 0x85c10783289a4f) (w 0x85e20b8cb2841f 0x19aa659c48d0909 0xa2c2d34b939726 0x258614589608b4f)) (q (w 0x34a625581870991 0x1eea695c28b05b1 0x5d42644d2d8706 0x25d446a4d2f8956) (w 0x3d2698c4c50ba2 0x14c457d4d338a62 0x14446568ba495f7 0x2e742ec4ba59152))) (q (q (w 0x2cfc454850f195a 0x121a5cec52b174a 0xb0455c4ba587ea 0x22a45ce859b0b82) (w 0x1f2c35b872c9573 0x174c3e44b9d8fc2 0x54c54041d983b2 0x54c6654d358136)) (q (w 0x1ab44b9848a9997 0x270269bc1030ace 0xdfc5e64d3982a6 0x34f600e80549a77) (w 0xfec030837f0e91 0xdcc67f43fb8712 0x132a1fdc3fb0fba 0x15aa69fc8ad0952)))) (q (q (q (w 0x33fc030456b86fe 0x33fe24984bc80c3 0x3506030801917a9 0x200a6a1c5571015) (w 0x201c2208cff1a7e 0x200a69fc68507f6 0x14dc6a14d4593c6 0x7cc0fb837d0f2a)) (q (w 0x23142658d449a8f 0x38407481251a7e 0x2f5400f80ed1a8e 0x351603088011a82) (w 0xf3c549803108f1 0x351e5e68d068063 0x13c018812101c5 0xcc44038d4718a2))) (q (q (w 0x1845ea801f0ad6 0x20446a0831703e6 0x15ac6a340319a8a 0x384090805100c2) (w 0x2f5400f8d410062 0x89c316401f80c2 0xc6a018c08f0242 0x2202113c5bb058a)) (q (w 0x11dc307880f11ea 0x38404b83b10282 0x15e421282270062 0x110407683fb100e) (w 0x92447a88688637 0x12f402b8ae30d1e 0xc6c2ed848d0252 0x2f5400e83fb100e)))))) (q (q (q (q (q (w 0xc6e22087dd1006 0x204424988431a7d 0x3b43a4831b08ef 0x7c2b583311002) (w 0x201c628880300c2 0x25c01880e28637 0x16ee07683fb0282 0x3aa421c2491a79)) (q (w 0x210c1cb82e50062 0xc6c2dd885b0c96 0x7c2b5874907f6 0x1f740308bd5003a) (w 0x2f5400e8d108063 0x25c42f83968637 0xc6c07580e305ca 0x2f5400e80ed07f6))) (q (q (w 0x204445b8cfe8637 0x89c1cb85d90ca2 0x11043ee83fb05ca 0x204409485dc8b77) (w 0x50442d8d3f00a2 0x3b43a483fb012e 0x742b583311002 0x4a6018806117aa)) (q (w 0x11da434c8c513c5 0x4a407081250bba 0x3b43a4831b0b76 0x7c2b583311002) (w 0x200c0308bd5003a 0xc43ee880718a2 0xdcc0308bd51086 0xd641aa401f80c2)))) (q (q (q (w 0x4964038c508063 0x2b8c40788f50185 0x49440183fb100e 0x4a601483730fba) (w 0x21418dc0190191 0x7cc09480eb01d2 0x5fc02a802102fe 0x188402a41298042)) (q (w 0x6cc0bf81291016 0x7cc02a41298042 0x1104010817f01d6 0x640d543318252) (w 0x21402a81f301d2 0x5fc09484410662 0xa2094c56b0042 0x24468a433186fa))) (q (q (w 0xc440380330262 0x5fc00f80290252 0x12f41fe805486ab 0xb5a1fec48d0882) (w 0xe5c32588db047e 0x11dc124805488ef 0x23d41fe80e3012e 0x200c3d783fb160a)) (q (w 0xdcc3ee81350f2a 0x49400f862d011e 0xa4094803102fe 0x1ea23bc33106aa) (w 0x10a420f82cd01b6 0xa5c23b80230762 0x18b404781351166 0x4a4018880706aa))))) (q (q (q (q (w 0x1ee0bf801f0052 0xcc02843558032 0x11de0bf808f0c5a 0x18b418583fd0fb9) (w 0x384071803305ca 0xd5423b81350262 0x200c1fd807b003a 0x7c01481290062)) (q (w 0x16f200fc17f024a 0xc642e1403189e2 0xdcc014407b8b7a 0x4a65718668824b) (w 0x284a18cc17911a5 0x8cc46a835588e6 0x11de15685e487fb 0xf9e014837d07cd))) (q (q (w 0x27322b5c1e70d31 0xfec3ee88f510de 0x142445445bb8b56 0x17641ab835b0c5a) (w 0x18845e646998a56 0x92427c88709003 0x153c40788f51087 0x1a642bc867d0aaa)) (q (w 0x13541fd83730fba 0xf9c405852b0052 0x1554421854e8d33 0x23d45ba851b1087) (w 0xf9c40583fb101e 0x1a6609287dd0d32 0x1a64437c51b0cf9 0x1a661f3880b09aa)))) (q (q (q (w 0x11042628bdd1005 0x21ac2e485b3091a 0xe5c326864f11f6 0xfec4078b7511ea) (w 0x2be4401c7dd1022 0x14e440488a9024a 0x153c2ab85230492 0x1e541f3880b100e)) (q (w 0x176234cc6990662 0x210c2bc8b7517b2 0xdfc236480787f6 0x8dc37482d7003e) (w 0x194c31d88030cae 0x16ec2d887290d86 0x148c295881116ea 0xa43ee88f5100e))) (q (q (w 0xcc43ca87af07f6 0x1414407850909f2 0xdcc1f3880b0d32 0xcc43ca865b0052) (w 0x200e1fd88428d33 0x2cb42bc880f11ea 0x202c1ad85311646 0x4943ee869907ce)) (q (w 0x14ac40148078052 0x15e42c6880f11ea 0x1f7434c83e71016 0xf9c405807f024a) (w 0x202c4008b249007 0xdf43ca837f07ce 0x2006401802906ae 0x18b440085090cb5))))))) (q (q (q (q (q (q (w 0x1e54403880306ae 0xa41f3880b06fa 0x14e438f88088cb7 0x195c374471f8d32) (w 0x1b0c3948653003e 0x1ebc1fd85b10b76 0x1f7427c865b1022 0x20242698b06803f)) (q (w 0xcdc14c862d0a72 0x1a6400f85790e3e 0xdf43ca83e71016 0x8e4677401f8052) (w 0x442c280628533 0xb5416b85b10056 0x216c46d886b0282 0x11b414c864b0c9e))) (q (q (w 0xdf43a48795003e 0x1ebc1fd87f106fe 0x204434c855b0642 0x203c27c80290cb6) (w 0x7e09288f50fba 0x142440483310509 0x7e00f83e71016 0xf9c00f85391221)) (q (w 0x34ea00fc0291a0e 0x134c56941258c42 0xcc400f86991012 0xcc43ca81b30a72) (w 0xa14092880a850b 0xcc43ca802907ce 0x7c1f38d428053 0x16b455a401f8052)))) (q (q (q (w 0x18ec0548a1f1732 0x19e418f88e90cfe 0x14ac2ee402987ea 0x110c2238660824b) (w 0x192c35c89d8850b 0xcc607c84888533 0x250219bc57b14c9 0x7940058211056a)) (q (w 0x3541cb805d01a6 0xf941f4877083cb 0x206c55484888423 0x53435b42b5891a) (w 0xbf41828c0e87cf 0x7960f28392860b 0x31606080c50d19 0x1d2a2ddccc10fbd))) (q (q (w 0x188625c84391782 0x195e3eb82ed0f85 0x196e3ab89f30f79 0x1f4a34ccb8b0995) (w 0x1f82374c81b0206 0x232c36e471f984a 0x27c53d84388dbb 0x22f455c4795889e)) (q (w 0x2e6446f8aec8f5f 0x200e1dd88469003 0x40c56748078a6a 0x147c123480f90ce) (w 0x15541dd81db0a3f 0x213413783bd0aae 0x31f40edc381100e 0xffa403c3bb108e))))) (q (q (q (q (w 0xffe21c843b081e 0xddc207c5370129 0x21542cc842e9023 0xbec249808910a6) (w 0x1234262882b1692 0x20741d886831476 0x20ec68b83bf076a 0x21c6220860d1216)) (q (w 0x1c5441582011235 0xbb422784490726 0x1fac04c83211076 0xb2c10f82469103) (w 0x542e084f50a22 0x1c542ab855513a2 0x2bb45db824905ca 0x2154516834315de))) (q (q (w 0xe1c44088531572 0x10c4190883b0fd6 0x264220813d059e 0x2efc29c8846843f) (w 0x148c4d74247862a 0xe7c2aa8735103a 0x91c5a484cd19ba 0x110441d830310aa)) (q (w 0x1332123c377012a 0x112438a882b031e 0x11041238853089e 0x1cd416f8992848f) (w 0x2641cb86b70492 0xde43f5837f0faa 0x132c0ba84588597 0x21541a18a05091a)))) (q (q (q (w 0x13e42ab82490a56 0x193c47d886b0b6a 0x296429182cb0c9a 0xdfc3ea84410132) (w 0x1fac1c187bd05da 0xe1404a8d1306f2 0xb7e1c2893e8597 0xe1464c8a4909a9)) (q (w 0xb7c295837f0b56 0xe7e2248a5885bf 0x12f222cc4931039 0x211c22c809905f6) (w 0x2bb432888b70a72 0x25404c82df10aa 0xbb41bf87d5070a 0xde43f583830f7a))) (q (q (w 0x2314198881c85bf 0x331c39a86b70c96 0x1f5404c84c5091a 0xe0c3de82ed06fe) (w 0xb7c41583790fd6 0xcc667f881c85f7 0xb7c41582cb05f5 0x2ae419688468597)) (q (w 0xe1404a82df8a72 0x211a17dc2cb10a6 0x25441d8539093a 0xbec1658853070a) (w 0x211c22c8a3085f7 0x26442a83430a72 0xdfc3ea8385012a 0xb2c42983790fd6)))))) (q (q (q (q (q (w 0x214c16f82fb1056 0x344c1c280950596 0x211a165c385012a 0x21545498535076a) (w 0x1f5441d891b0686 0x26444880d885bf 0x207417dc2cb0eae 0x211c42d83810f7a)) (q (w 0x14dc29a864b0f46 0x1f5404c82df072a 0x25fc507878685bf 0x1c544298afd15c6) (w 0x215417582ed1236 0x192c5778397072a 0xe043de82fb10b6 0x14dc29a87a3108e))) (q (q (w 0x20743ea80991076 0x40c40e42df85be 0x10e217dc2cb0eae 0x207424583ef10e2) (w 0x1834307890b11d2 0x203405482fb1442 0x1bd41c087bd03b6 0xb7c128825d0f46)) (q (w 0x1f5416587570132 0x155427a851e83b7 0x9461c0826f0aae 0x1ebc64c84f1131d) (w 0x20ec29588a91556 0x94404a894f10aa 0x1d5c3ea81db109a 0xb7e40e80990596)))) (q (q (q (w 0x1c54233880f1039 0x1ef4054809b101a 0xbec3d181410702 0x192c42d88c5007a) (w 0xb2c3ab80991076 0xec44918682865b 0x203438a83bd0766 0x20ec0a08a210136)) (q (w 0x1ef416587570132 0xbcc58744598702 0x248c2ef87151996 0x1fec1de868300b2) (w 0x1d5c04c87811072 0x87c21c42f38596 0xbcc10fc80d0152 0xb2c3ab883b0762))) (q (q (w 0x23a41c087bd0712 0xbce17d84590c1e 0x1d5c17983b3043d 0xe043de83890596) (w 0xbec22c860f11d2 0x1e8c1c087bd0b16 0x26401d803d0072 0x1bd419682cb0eae)) (q (w 0x1f540ed884d05be 0x87e1208bfe83b7 0x1faa120c6990999 0x196a0c2c1db030a) (w 0x201c406824705f6 0x1d5c04c803d0dea 0xddc04a83750596 0x6140ed87eb0faa))))) (q (q (q (q (w 0x76e1658756830b 0x22a2123c17f1675 0x39a0facbff03ea 0xf5c4c6406d80da) (w 0x181a16fc0e101ca 0x43409842f38492 0x47e08f822485f7 0x16fc2cc89970b85)) (q (w 0xcb60c58056844b 0x1d4c41381550e21 0x12760a9871e88b3 0x13d663f870d0e9a) (w 0x147e1ca88c10eb9 0x83625481870419 0x20a232dc9a70fb9 0x187c3a646999816))) (q (q (w 0x1e0665488248e3f 0x1d023eec2630129 0x16445f947fb9a06 0xe043df480785fe) (w 0x21c604f8438901f 0xedc1d848818896 0x1b7636e89dc9167 0x2352460ccad0481)) (q (w 0x32b426684cb079e 0x24462af875c91eb 0x130248dc4490979 0xc441d1493f8892) (w 0x52c372494184ee 0x264e65d87250e8a 0x15ba4d3c3730309 0x32c24e456f8b1a)))) (q (q (q (w 0x62e0c58940893b 0xeba0e8c27b03a1 0x63446943af89be 0x263e656898e9283) (w 0x10fa312c1990c49 0x13642b549d980f2 0x15ae178879489b3 0x1452310c4310c41)) (q (w 0x5fc5f64515977a 0x28162728d308f2b 0x932084c38b0211 0x1c44ec424d8b56) (w 0xc44185800493b3 0x292654184369463 0x2e02532c4490cf5 0x1d021adc35b06ae))) (q (q (w 0x22e448d496592ca 0x1d143a68393159f 0x2c1e07c872c95f3 0x1d2c3ac83f50bc1) (w 0x2c965d08c4c9647 0x1f2a16ec2dd0ae5 0x31943864b3b9902 0x26c3d84b759856)) (q (w 0x4cc09a4bcd8e16 0x1c0c17c87d68267 0xaae155806297ab 0x1d625ecccf90fd9) (w 0x195c3d44bdd92ca 0x1fa4176884e8caf 0x10942d44bed8f76 0x16c1148a34984b))))))))) (q (q (q (q (q (q (q (q (w 0x31361768aec946b 0x3232632c3431995 0x119c6734c818162 0x330663287e09977) (w 0x245c39183510fb1 0x331e2ca841c922f 0x214266ec1130269 0x1e82673c7190532)) (q (w 0x5c03647a18686 0x232419540178812 0x1b61fa828b0916 0x239616c88e50875) (w 0x26541da83390989 0x32b41004cf99a3e 0x1fa429a87e69a23 0x345e29a884a9a2b))) (q (q (w 0x215268fc3851089 0xca419583430516 0x34ee5718aea9a63 0x1cb43f081630dd9) (w 0x9a45a8416582ca 0x740bb80e28ddb 0x1dc03a88aa96a3 0xbc10586249a7f)) (q (w 0x1d626a0c327064a 0x33b26a1c6fd05f2 0x84a676c71b0682 0x99c50a4213878a) (w 0xddc27a4d4584c6 0xbee04282fa9a8f 0x2732667cb31199d 0x35263a2871b1986)))) (q (q (q (w 0x7ec4c68a171429 0x1d4436388070a0a 0x285e4c68ae4900f 0x16da572c537183d) (w 0x1d4446a8807142e 0x1bf417c8d488b6f 0x93c46148078e8a 0xe040a386db012a)) (q (w 0xdd43a28c851a1a 0x1d2c1fa8484849f 0x343412787489a1b 0x198c36488c50e96) (w 0xdd43a283510eb2 0x151c2ab8754849f 0x16c41c884f90492 0x194c12788068a8f))) (q (q (w 0x1d141a886630da6 0x1d643ad871b06ea 0x235425485b70aba 0x25ba127c48d0ea2) (w 0x16e43c785b79192 0xdf420748078692 0xfd440387429a1b 0x1c6c1dd87491a1a)) (q (w 0x2dbe1458b6e900f 0x12a43a5848d100d 0x93c19987570e82 0x201e3a888d50eb6) (w 0x1d0c445c3511115 0x201e40387549a93 0x1d240c783f50d99 0x11043a283bb099a))))) (q (q (q (q (w 0x1d044a385b30a8e 0x1b4c329874b049e 0x1d5c33186cf10d6 0xccc50b8759091a) (w 0x1d4446a875b100e 0x1b361b98bdc8a8f 0x155427c85231279 0xfd4216493d8aae)) (q (w 0x1b3444585469a97 0x285c3ac8b6f0e86 0x1d041998757100e 0x23543ad874b049e) (w 0x93e3a884a90e36 0x29fc5b384411961 0x1d0c36683730e8a 0x1d2c246874116de))) (q (q (w 0x1d64254871b0eb6 0x1d5c3a888d5128e 0xcce12787531912 0x2fea2a3c7510671) (w 0x1d444c646cd8612 0x29bc49a8742900f 0x193444288c511f6 0xbfc1c98a150c96)) (q (w 0x201c66a85c105ca 0x1d2c2a386cd1986 0xccc12784d50eae 0x1c6c1ba874506a2) (w 0x1d4446a875b0952 0x285e29a87549117 0x222e12787531116 0x22c253fca170ea5)))) (q (q (q (w 0x93c5b3c7530a72 0x353e40384cc9a9b 0x1d4c6a8c5391a0d 0x244c35b4d53849e) (w 0x16e44b788850c96 0x353c0a38d530e86 0x1d142a3880706a2 0xccc44587411a9a)) (q (w 0x23543ad874b0eae 0xcce3a884a90e36 0x9442c889690325 0x14e404a88b1199e) (w 0x93c3a884a90ea6 0x1d4415384c30666 0x173c1a48d488987 0x12a438d875b091a))) (q (q (w 0x93c261898f0a46 0x297a127c75111aa 0x1b246a987430692 0x1d6c3a5848d049e) (w 0x1d4446a84a90e36 0x93e3a883390666 0x336a19cc3330d8e 0x14d439944c38a6a)) (q (w 0x151e62b83411232 0x235465b85351065 0x3c46794591894e 0x1cc4404871114c2) (w 0x2982403c7531032 0x206c38982b51386 0x14d43aa87331016 0x2e2c1d98cf1100e)))))) (q (q (q (q (q (w 0xeb4255848d06aa 0xe043dd43558b22 0xad433f86131442 0x51c42284ab1552) (w 0xecc40583cf099a 0x1c3c2b442b58b22 0x32b42b448338e26 0xad41c287548ad3)) (q (w 0x1d52445c569108a 0x15a441b82b50632 0x14f444542b59066 0x151c1bd87b88ad3) (w 0x194c30983951442 0x3c426184890cfe 0x2f1c50587531a2a 0x206439888090e22))) (q (q (w 0x12ac24682b50a6a 0x13340a383b306aa 0x15a42c883ad079e 0x14d41c28806856b) (w 0xad444580cb108a 0x12342b485910766 0x52c39742b58956 0x278446987510dde)) (q (w 0xeb618583a286ab 0x263a1aac4ab06a9 0xbb442144c387a2 0x3a416180e28a8f) (w 0x15a60a683968587 0x164607885b90e45 0x1f222dcc7e511a9 0x5022c8cba10b22)))) (q (q (q (w 0x14c44ba48079406 0x222e2c689b09067 0x2ad214cc44f0531 0x1aa4320896f12be) (w 0x1c2c17587de9227 0x1eac0ab86e092bf 0x1f7c0ab86ea92d3 0x280e5f587b09387)) (q (w 0x1cca530c2690c0d 0x1bf25d0c755029a 0x22b25f5c759089e 0x110467f4cb7831e) (w 0x12fc10984bc999f 0x192c34283950726 0xd04306885b0c0a 0x1404486878e8427))) (q (q (w 0x156c516460587ea 0x336e0f883b0945b 0x222c5de82c11885 0x32825dec05b0cd2) (w 0x117c21f4c4389a6 0x23cc550445f8802 0xdb2479c7170fda 0x59c382436d895a)) (q (w 0x1cb2678c6fb0e1a 0x1cfc3a6472d82be 0xf2420c4d498f66 0x18fe31f83289a9b) (w 0x9fe5ff81f504fd 0x2e8a51aca351779 0x7b65748b3d03da 0x1fa437981570ea9))))) (q (q (q (q (w 0x25a64b487409747 0x1f94372820115e5 0x1b5c377820095e7 0x225c579815302ae) (w 0xa465e46ef9326 0x15ec55a4af387ea 0x265e51b8996977b 0x1f9a6a7c0b30289)) (q (w 0x2541ba8539077e 0x354e1ba876b0702 0x1c426aac3f5084d 0x355e3a988091a72) (w 0x1d5c4068d390e29 0x212c1a887309ab3 0x20e45bd88049ab7 0x135e26e84d7102a))) (q (q (w 0x1d2a402c4490869 0x54c3ac48399386 0x14dc3e949c38e2e 0xa942c788b296f7) (w 0xc57185c1057e 0xc2405c82e3124e 0xe0400d42a586f6 0x75615281cf03aa)) (q (w 0xa9629c83bf0fa1 0xafe1ba838309e9 0xe0417181cf0035 0x6e18480b9077e) (w 0x133426281830965 0x15b4625856f1432 0x2fec23a801b1672 0x6e1df80030612)))) (q (q (q (w 0x2e62c784e51165 0x13144cd82db0ae5 0x22cc1d5846b0b82 0x219a05cc0b90006) (w 0x2e20e7caed10ba 0x31d40c240b9875e 0xebe306890b00c2 0x40c1d78c891aad)) (q (w 0xebe1df80031aa6 0x1c643ad8c471381 0x1d4c1d7881888d7 0x14e400d80b9077e) (w 0xefc0ce8381012a 0xef41c18381012a 0x253c40c401b86f6 0xebe64b80b98ea6))) (q (q (w 0x1eba152c2a50a72 0x14e405c44e5995a 0xe0c27282a48173 0xe040ea8095057e) (w 0xefc001837b1aa6 0x14e4413401b8036 0xefc00d8c8683ab 0xa960a6872e8037)) (q (w 0x1d4215fc4631961 0x264a152c7e5054a 0xa9466181071282 0x41a2b6c375054b) (w 0x51c469456f9962 0xe240838cc50e5e 0x7e428c47af8e36 0x194c31741f987b2))))))) (q (q (q (q (q (q (w 0x17821ecc67111de 0x20043258433125a 0x150c2a488ae8c5f 0x169e1fa85a690bb) (w 0x2bb2457c43d1549 0x2e0457448b39172 0x2f8c27b419f833e 0x10fc16e85c09173)) (q (w 0x268216ec4010b1e 0x26c43349278a22 0xd7c1b180069343 0x2ce661d882695d3) (w 0xd125f1c9730909 0x168261dc1410076 0x2d62625c48d1516 0xdf40c24cc5830e))) (q (q (w 0x355e5c584cc9aa7 0x6163de837b0309 0x1e8c29b8bff1099 0x9d454587869abb) (w 0x124c42a8d5d04f6 0x1e8c29b884d091a 0x12d45a480d89abb 0x36448184bc81b3)) (q (w 0xbac6ae8539108e 0x1fac38a816d0f46 0x3660c2881d134e 0xb2e3d182cb1761) (w 0xbac0c240d981b2 0x5ec6ab8b62830b 0x90641d82409207 0x3c429c88031ab1)))) (q (q (q (w 0x269c3f587a3103a 0x20ec481875710b6 0x36441581870e6a 0x192c12087578596) (w 0x269c3f58099072e 0x192a120c0d91056 0x61c39a89cd0eae 0x21544d387eb0132)) (q (w 0x20ac120824917fe 0x1332165c2cb01b2 0x20ac16580d781ae 0x344c120824901b2) (w 0x1fac38a81850f46 0x22b44c640d9934e 0x5e45d74185899a 0x1e8c4a086f5030a))) (q (q (w 0x20ec08d883b01b2 0x4bc075411b81b2 0x90611c87a2830b 0x20ac22480990661) (w 0x343c3ea42cb8236 0x194c1cb8aef05da 0x1fac04c82cb0d1e 0xb2e1dd880d134e)) (q (w 0x1e1c2de82c50b85 0x238c0fd850515c6 0x3643d18539108e 0x13407243319076) (w 0x1e1c172808701ce 0x182c295827514b2 0xb2c42a8bff03ea 0x11244d387eb0132))))) (q (q (q (q (w 0xeec406882b10a6 0x36408d83bf0d06 0xbb411f8be4809b 0x214c02680af0f7a) (w 0xeec40682410662 0x14e442383bf0d06 0x269c3f5882b0f46 0x48c42680d90236)) (q (w 0x2ffc54b827e809b 0x2cfc5be40878a56 0x1344ab409984fe 0x1366a981db0f46) (w 0x122206cc2f105ad 0x113c43840e79216 0x48e0c784ca8237 0x34da0edc2ed17c9))) (q (q (w 0xe043c8424187ea 0x260213fc53706ea 0x194c4bb42cb8e1e 0x1224291867f0aaa) (w 0xd0c24d89af01f2 0x182e6a887108663 0x85c37e86ef15d9 0xddc1c282510e0a)) (q (w 0x1c0c3298539012a 0x1c142468a9e8d07 0x14e404a8377098a 0x1c6416586830da6) (w 0x1a0e30587030e22 0xd243cf8a5f0d91 0x263c25485230df6 0x1c2c246860b0e06)))) (q (q (q (w 0x15ec02684c50af2 0xb2c38b87190d06 0x1c421a4c3b30e1e 0xd261a4860b9912) (w 0x1bf44e680f110bd 0x51c1ce81430e0a 0x272c2e082e5012e 0x1334262841f0852)) (q (w 0x1c2c37d83b10596 0xd2426283b30952 0xeec38c82cb0e1e 0x13141d988d48287) (w 0x50e165870f0286 0x1c42165c2b50989 0xe7629a83498776 0x1c4a341c4ab0991))) (q (q (w 0x13da0a1c143073a 0x14821cec54f0a36 0x81c1ce84f10a9a 0x9c0eb837f00aa) (w 0xefc5ed838317ea 0x14e43898711004f 0x81e1c286ff0a6e 0x1bd6220807b13f9)) (q (w 0x1bee24784910ee1 0x33c237fcb030099 0x328c6138389040e 0x2afa103c70d028e) (w 0x132118c28b0462 0x233441644a18942 0x27c3dd47158dee 0x26c0a147358e26)))))) (q (q (q (q (q (w 0x1e1e1f789ca8eaf 0x18322bbc5770099 0x123465f47919226 0xdcc4d5479f9226) (w 0x1ef624689128f47 0xc0c5f08cfd15b9 0x1fae455804c8fab 0x34921d0c7570741)) (q (w 0x724144475787ea 0x9bc06b42898386 0x7ec666819e9007 0x14640fb80ea901b) (w 0xce411941f783f2 0x15bc239899303f3 0x7e645681f88adf 0x2522b7c56f1985))) (q (q (w 0x81c69346ed8dda 0x81c382481d813e 0x1dac0b780089057 0x99c6528d449077) (w 0x55c3f3426784c6 0x22743a148478de2 0x1b5a426c7450eb6 0x1bf2429c6db02a6)) (q (w 0x214e429816902ae 0x271a365c1030d95 0x350242acab30b2e 0x217e0f1828b05ce) (w 0x1d52438c9090099 0xa6c02648ab86f2 0x165e2cb804c8537 0x1322cac5950099)))) (q (q (q (w 0x15cc02645718ae2 0x15d62ba804c8ae7 0x132269c4d30099 0x1634026429f853e) (w 0x164e2c9804c8b1b 0x132200c4010099 0x156c2054405880a 0x101e203804c8817)) (q (w 0x1322c7c58f0099 0x156c26a429d853a 0x2336523804c89ab 0x1322ebc55b0bad) (w 0x1dfc026477b8ef6 0x240e53c804c8eff 0x2a72484c9b90099 0x28dc02649138ab6))) (q (q (w 0xae615c804c92af 0x13228ac55b0a29 0x241c0264977966a 0x269e5b0804c920f) (w 0x2e0a4d7c55b16f9 0x2cb402649b98ab6 0xb86170804c946f 0x2e22523cab70099)) (q (w 0x2e7c0264a798ab6 0x2a76552804c952f 0x13202dc05b0099 0x1a9c02646698cd2) (w 0xa5614a804c8d4f 0x13254fcb1d0099 0x13440264a5d94ba 0x90e121804c89a3))))) (q (q (q (q (w 0x132363c6c70099 0x156c2924aa597d2 0x271e4e3804c8a4b 0x13251cca390099) (w 0x324402649299252 0x2ade2ad8c989567 0x1320d0c1a10099 0x33940264add9942)) (q (w 0x297e52f804c9607 0x132189c55b0625 0x2f840264b1d9836 0x4a6094804c965b) (w 0x132586cb0d0099 0x286402648899112 0x2cd669f804c9433 0x34c25a4ccc70099))) (q (q (w 0x222c0264b618ab6 0xcce2ad83329117 0x1321b6c36d0099 0x265c0264b7d9886) (w 0x2662ad8098932f 0x13226bc55b09ad 0x28d4026455b915e 0xb7616e804c915f)) (q (w 0x13222fc45f0099 0x20340264a35978a 0x2e0e601804c901b 0x1b92026c8550099) (w 0x22543e9485594ce 0x5ae0b6816a94cf 0x12225c4cc711059 0x1a825cfc0f90936)))) (q (q (q (w 0x236c5cc4ba7974e 0x2d742ed4baf8c96 0x112440f4b5d8376 0x266439b4bb19026) (w 0xf0c1804bc5905a 0xfd451243c386ce 0x53c2374a259382 0x2fa61fe86e097c3)) (q (w 0x5f60be8179042d 0x13a601cb530745 0x5b4521404f825a 0x524521412d82aa) (w 0x12ac521c72102be 0x306e380812d0f66 0x58c5f4cbe90f65 0x2fa2613c7b702ce))) (q (q (w 0x11bc3db814f0296 0x306c5f4cc270f56 0x12ac52287b2984f 0x353a522cc270e42) (w 0x2d40a2411f823e 0x47c638c2b11887 0x47e3db8a930046 0xc2c1808b57163d)) (q (w 0x33ec3d583671806 0x29143708023023e 0x309c3908a930956 0x47e0a387b71836) (w 0xc045ab80dd163d 0xd9c601830b0786 0x47c0a38cfb0f56 0x89a1e1c7b707fa)))))))) (q (q (q (q (q (q (q (w 0x2d4407085db03e6 0xac40908127016a 0xde402a80511886 0x4dc5f88480824f) (w 0x49c00e80210562 0x49e08f81470786 0x49e0938be90e41 0x4de0938a430e01)) (q (w 0x5b43d9828f1a51 0x49c38083790f56 0x18543d941f3826e 0x4dc0f9874102aa) (w 0x49e0a381270e02 0x1c043d988d10991 0x1edc3a0815102b2 0x49c370811f028e))) (q (q (w 0x23fc380411f86f2 0x1eac0b781690f66 0x49c3708147023e 0x1c845f087b2823f) (w 0x49e1478147099a 0x4de0a3828f0999 0x49c3d581670f66 0x61426341278e42)) (q (w 0x2d4c3d5416991a2 0x51c07080b519f6 0x310c67d87aa830b 0x614047812116ae) (w 0x1edc028805502d2 0x1d8a028c127028e 0x38c04281211a9e 0x49c1478147016a)))) (q (q (q (w 0x2d46288cfa816b 0x1edc01983010f56 0x1465848051024e 0x2d63db8c51024d) (w 0x27143d58c7119f5 0x8400e8127028e 0x31c2090c0b500a2 0x14400e8127028e)) (q (w 0x1eac06d8c0282d3 0x51c05a816919f6 0x14a06dc0510242 0xa3c072830104e2) (w 0x2d40b48cfb0f56 0xb7a029c14701b6 0x1edc02980330602 0x33ec3d58127028e))) (q (q (w 0x14e06d80b502d2 0x23c06e8b570745 0xe8a06dc127028e 0x4ec019804b0602) (w 0x33ec3d580db00a6 0x14405a812102d2 0x26dc028c127028e 0x5bc26587b280a7)) (q (w 0x1b840a380530f56 0x2f1c254405380a2 0x1eac4b4816f0f66 0x14437081270f6e) (w 0x564237405380a6 0x1edc0298a0b0f66 0x2e0a028c0510dc2 0x4b43d9405388ea))))) (q (q (q (q (w 0x1460288701026e 0x2d614781870999 0x132a06dc05113bd 0x6245ac41218312) (w 0x1ea431980da824f 0x13340ba87410ff6 0x123425587c10f62 0x2d614780b50dc2)) (q (w 0x131206dc3bb08d9 0x336405a412d851e 0x1e3205ac28f025a 0x14d43dd412d9412) (w 0x12ac26241378f72 0x92429187a082d3 0xdf40f880f50f52 0x12a429c878d016a))) (q (q (w 0x5a43e084c5091a 0x1edc0c481830f56 0x4dc3dc828f00a2 0x254205ac28f099a) (w 0x2d414787b7076a 0x5a62a185ca816b 0x26ba0c2c34315de 0x186c0b241f1967e)) (q (w 0x89e1b589ae83e7 0x164c0dc8aab0761 0xac60f885310bb2 0x14c4180c2730aa9) (w 0x14c451582b08787 0x1c8c0b387ca8563 0x51c23844c98f86 0xac418181f28a87)))) (q (q (q (w 0x143c2ac41f38a62 0x15645498afa8ab3 0x2ae22acc5310372 0x20ac0dc859395c6) (w 0xc0c0f9855902d6 0x164c651416b8562 0x7cc2ac816b0fc2 0x150c15883030372)) (q (w 0x2a4a0b5c1b90562 0x7ce57d81b91a66 0x151c3f34227844e 0x21c465588710a72) (w 0x2ffc1328c13012a 0x5ac0dc81b1036e 0x89c2ec857903e6 0x14c4180853106d6))) (q (q (w 0x1afc4d4874283e7 0x7c39187c90f96 0x2c4c3e84227859e 0x150e59980948603) (w 0xc0626a83010a72 0x14e42a3ca6d0129 0x252c1ca45598a62 0xd044b788850c96)) (q (w 0x156463187310fce 0xf0c0f9816b0a62 0x23f45ce416b8602 0xf0e298867c8603) (w 0x16c22accb071025 0xf0c0f845939452 0xbb42c9416b82d6 0x176421484b083e3)))))) (q (q (q (q (q (w 0x14c45e882210bba 0x88615a81f383e6 0x8840dc883311a9 0x7ce2988a9903e6) (w 0x88616a8bd305a5 0x9d45b2868b000d 0x25d42aa854f01ea 0x2a4c0a385130a56)) (q (w 0x13d404288970f02 0xf0e13a8b1e81eb 0x2da41d88bdf1561 0xc4400344b184fa) (w 0x2404289c2df0616 0xd4042813100de 0xd9c15884b11752 0x51c25680f50606))) (q (q (w 0x1d440a7872e81eb 0x8c19644b1904a 0x15ca196c27d0762 0xdcc391853195e6) (w 0x2a3405880730e52 0x164e18187370006 0x1cac2c980890a25 0x123401b832d0852)) (q (w 0xdcc29882268b27 0x144c54680b107f6 0x107c2148813105a 0x164c196814f0112) (w 0x12c4001848d16ea 0xac40a387c7006e 0x41c1ba811f0606 0x18142b9453181ea)))) (q (q (q (w 0xfec1b982270892 0x1d2c04b8a8d0162 0x22420f84290a26 0x1d3438d8c2b065a) (w 0x12c401b85311a32 0xdd4181811f0562 0xc07a81070f8e 0x3aa01bc48d028e)) (q (w 0x10ac32f8a31003a 0x301c1d840f58846 0xdc3a68c2b01ea 0x51c3e3827d0962) (w 0x3d608383030562 0x34f43bb814f0d21 0x1f1c13e80f516ea 0x3d601b8147020e))) (q (q (w 0x22196c27d17fd 0xe8a211c77702b2 0x108c518800504f2 0xcb401a8131011e) (w 0xd9c01b81470226 0xc0c15880f506e6 0xcb61968ba88227 0x51c02a41138226)) (q (w 0x108e44b84f50046 0xf3c07589bf0d15 0x9ec04a8b0b011e 0xf0c0ad842304de) (w 0x3d444b84f50046 0x2ec3bb4423828e 0x8c3ca812f01c6 0x225c211814709ea))))) (q (q (q (q (w 0x3d425680370762 0xc6c16140e38226 0xdc13d8551071e 0x51c07a80230786) (w 0x8c0a380e300aa 0xec444b842309ea 0x2b0408980f5095a 0x38e07a84ad0762)) (q (w 0x3d42568ac10761 0x2d6c4f5868a8227 0x1541378b37012a 0x225c27a80230226) (w 0x12b407183b1028e 0xf4c5ad411381ea 0x9ee1d88b4f0616 0xb0e1d18a310cbd))) (q (q (w 0xac416183cf04f5 0x44c1818367065a 0xdc0a380e30762 0x240201bc0f5095a) (w 0xdc4128ca906ce 0x2d0c458403781ea 0x3d6408882881c7 0x4f4255803709ea)) (q (w 0x1c8c57987368227 0x1814385427b8e56 0x110413d81490e06 0x27840a3819108e2) (w 0x2dd41ba811f0742 0x4f4661837307f6 0x5243974191891a 0x2d640c841498e1e)))) (q (q (q (w 0x4f40a38b750292 0x5240aa81128293 0x44c29b87128227 0x13d41bb8095006e) (w 0x44e09e81490956 0x52637e83791055 0x6462558379006d 0x64445585371161)) (q (w 0x142c27b41918226 0xec426784ef0fce 0x3440df87e51536 0xb64175895f042e) (w 0x9ee14582cf1732 0xac632d816d16e5 0x112c40983f50875 0x9ec31c866f0562))) (q (q (w 0x9ee1fd82cf103a 0x9ec158c38300a1 0x44c25681491676 0x526255819109ea) (w 0x5240c8837f09e9 0x1f944c441498956 0x262213dc149095a 0x20ac13d816d104a)) (q (w 0x12ac25681490322 0x6460b6872c8293 0x20ac0c88b6b0fc1 0x57430b86e48323) (w 0x330c39287050b72 0x1cba13dc1490322 0x88a0afc70f02be 0x6440a384cd07ae))))))) (q (q (q (q (q (q (w 0x9ec0af88d5147a 0x18120afc1490322 0x3e404f86d501a2 0x9ee1bc815e81a3) (w 0xfec1b980d10e85 0x1bf43a5871b16b2 0x12340a3827b0ea2 0xdd408f81490226)) (q (w 0x30ac3a640d182be 0x5240688379023f 0x1f1a068c15f0226 0x25c2089c16506f2) (w 0x5265858be702c6 0x6d40b1c8ad0761 0x129c06881470292 0x234a0a4c3790226))) (q (q (w 0x34408981490376 0x6e40b14149828e 0x129c06881470292 0x51c1aa41498226) (w 0x1402089c1490226 0x3d20a4c3f5121e 0x20443994163829e 0xb620b1c16304f7)) (q (w 0x59c39842c3838a 0x2742196c8270fce 0x15ec216435584de 0xf0e18789a2871f) (w 0xf4e55f89371821 0x1daa1ebcb951779 0x27ec3994423994e 0x16dc4cc442d8fa6)))) (q (q (q (w 0x1f4c39987bb14ce 0x28bc162819e88e3 0x9961348265177e 0xe4a162c5a11059) (w 0x262c3f744a785da 0x1b2453e44ad922e 0x1d42277c6530963 0x2b3c2534513870a)) (q (w 0x138429a8aca8a63 0x6ec0da8bab09c6 0x14dc41b44e38372 0x138c0e98095195a) (w 0x2afa2c9c4e109be 0x85452945b791b6 0x8562c981bb1112 0x164e17684490185))) (q (q (w 0xfd447280a90a25 0xa2c40b8ac30c5a 0x6fc60e81d30f6e 0x1f3c27084df09ee) (w 0x139c0dd81b9036a 0x103c1be821509c6 0x1e8a0daccad106e 0x6d41fe41b986ee)) (q (w 0x74e64a87768377 0x85621b88f10b69 0xff643381031a39 0x131a207cb910129) (w 0x56c3f444df831a 0x138e3b7809489c3 0x2c72129c2530729 0x6b421e81ab0816))))) (q (q (q (q (w 0x6d40398019035e 0x144e59588568817 0x12b625689170f85 0x16e640d85351031) (w 0x1c0a302c53910b1 0x1c2a30ac74302aa 0x1f1230bc74b02aa 0xff43d4462d86fa)) (q (w 0x75404a46338f62 0x14e464f467d870a 0x103e1c2840e8d17 0x3312348c3771089) (w 0x14e45d546bf836a 0xdd400280c90776 0x6b2002c1b50616 0x15ec28941ad8176))) (q (q (w 0xc6a36ac5b10b6a 0xddc04a8005035a 0x6d41d8400586ea 0xc6e0da88d4835b) (w 0x260a1d8c1b508cd 0x6d44c34467836a 0x1ca60da89808e1f 0x2652230c1b508c1)) (q (w 0x6d4468472d836a 0x1e0da80068e5f 0x22f23a8c1b515bd 0x6d45714781836a) (w 0x1e560da89508f1b 0x1a8a3d1c1b51525 0x6d44c646a3836a 0x1f1e0da899a8f6f)))) (q (q (q (w 0x1a9a3e7c1b51719 0x6d42f646a7836a 0x90e0da82428bdb 0x3142153c1b5054d) (w 0x6d458847e5836a 0x205e0da8a4e8ff7 0x2ca240ec1b51251 0x6d45664825836a)) (q (w 0x20de0da8aae9067 0x2c72254c1b50951 0x6d41004859836a 0x4a60da81288403) (w 0x2d62444c1b51715 0x6d44a048ab836a 0xc660da83189163 0xb7a45ec1b51825))) (q (q (w 0x6d414842df836a 0x8360da820c8523 0x28c2112c1b50449 0x6d469d48d1836a) (w 0x23560da8cda91a7 0x355a478c1b519f1 0x6d44cb48ff836a 0x67e0da819e9203)) (q (w 0x1f52487c1b515d1 0x6d402647d5836a 0x20360da880c809b 0x2fe248bc1b51311) (w 0x6d45054929836a 0x25060da8c8e926f 0x32ea093c1b5024d 0x6d4132494b836a)))))) (q (q (q (q (q (w 0x36604f80d8836b 0x9960a680a919d5 0x3524a8c3ef0fd5 0xf6e1ed80d31a9a) (w 0x2544b4c53915b1 0x260413680d69303 0x12ac3ad8c3f0d8e 0x48637e81890242)) (q (w 0x5a2136cd0d0ea9 0x17143a2884d0686 0x5a63a186cf0c9e 0xdd4091846d0241) (w 0x15ec218826d02d2 0xdf40b441218eaa 0x1c6c0908749024e 0x15ec2e2849b0e3e))) (q (q (w 0x1d5429b8095091a 0x31cc07341218e96 0x2a463041698936 0xe9c4fc426d8fe2) (w 0xdfc3a3484d874a 0x261e1c287469307 0x1ab433786030152 0xe941d3828b0ace)) (q (w 0x34e419186749313 0xe4a4c5c2eb176e 0x1fd40ad8a210646 0x99433a87270402) (w 0xc8e3ed898b0e0e 0xe5a4c5c3bb0fe1 0x2544c6c2eb0472 0xdf457687c4932b)))) (q (q (q (w 0x266e1bb87da932f 0x26be1cb824917fd 0xe9c4b349b785da 0x2efc3fe4967874a) (w 0x18ec19182e505da 0x180c33886530c26 0x1f6c1dd87f10152 0x24044c4898a8647)) (q (w 0xc8e1bb862d0646 0x2a4245890d18c1 0xeec3f987f10206 0xe942134989874a) (w 0x8f611e832a884f 0x19240458bf5000d 0x51c01e86e7040a 0xcec43b408b891a))) (q (q (w 0x1f6c4ca83950e0e 0x19240d68373011a 0x22c01e82390dce 0x3c439383bf076a) (w 0x194c485848b01da 0x1acc338866b091a 0xe9421880a918c2 0x26243e283230f26)) (q (w 0x260c045c98b0fe6 0x1fcc25b872681e3 0x1ac03a877b0272 0x269c3ff81ad0542) (w 0x6dc0f9821b043a 0x2aac0f689ab03fa 0x1f1426982cf10e2 0x22c3a3838501e2))))) (q (q (w 0x14244928b0c80d7 0x14ac26989a70d46 0x124c2fa41398a5a 0x2b9c4bb87f50fe6) (w 0x240c09c81b315a6 0x14ac3ff89010686 0xde43ed806b0a46 0x1d1c16783a5070a)) (w 0x3c43e284d30116 0xd7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,58337496848404739299401874),(3,98967590600851),(4,80274013601808),(7,5111781306086415294320222111416352),(10,69521204585161303841251476),(11,534854782325003509357771694216),(13,16711606407),(15,14362787926),(18,455612715245090992391564951686),(19,596756920821823638349232144529),(20,859166961513258265664530341919),(24,1121530463137849560),(27,9335137991967364071457),(33,703177749821777115434740563985),(38,9298276032864889249906),(39,57128238951367436309504136),(40,12214255649),(41,1121520014421336178),(45,1139547609687883890),(46,708186330525489717430808944659),(48,14362820694),(49,282270278373146871828672757766),(51,534854176828936409132123234440),(52,8117414157133615882380),(53,1085494511440257079),(54,34759975013187610776780826),(61,75264192533143952200892568),(62,9335174030106943537182),(63,139104597450940),(64,503638508511097501600358499547805483597858),(67,9335137989766394790032),(69,1085494508286042143),(74,1425454),(76,76473708761158930228445299),(80,117570471175457090184601610),(90,123707273224246),(92,69519064361954161272938528),(97,36574175444400737622622240),(98,1080982120351064176),(99,6715326496793754263686),(102,14942159963120948469778),(104,1139532211961094177),(107,132506252083360),(108,11437526309087280939033),(109,1040431580085157911),(113,131954348638238),(115,229254349152282),(122,131956429299808),(130,122407096840672632358789126),(131,1008911880251736097),(132,284361177655804617240852458975203837999482091549876258),(135,8855279415932480438384),(137,9335047882586253582369),(141,1540297598853111833),(142,1418684466263973919),(143,8264852999535111446558),(144,8519206292509740666384859980562462),(145,123709823656089),(146,139104395952316),(147,123709488111773),(148,1139547607271678066),(149,1139547609419415733),(150,100059182383134),(153,5111711971772808855189187672096916),(155,131956831862838),(156,9150670558377765404786),(161,123709487775768),(164,34760011924706101771321366),(175,9335047902377999753249),(176,8855139800492855271457),(177,8855446067810457100319),(178,1008911880117420065),(180,126036346568582651135352861),(181,1139543208486658103),(190,9150598470542459920441),(194,940931148534666677368243314720),(197,869298093518168209),(200,1008911880117485601),(205,203417369329699),(206,126456319918127),(207,9187564043223227007144),(208,1117025208538022002),(209,12013682822),(210,15234908294),(212,14905419600110310195234),(213,11342594182),(214,1736904),(215,12147900550),(218,9187564043225642967215),(220,129757540262060),(221,139103321661585),(222,23757373539),(229,14352026281799475060742),(231,309512515282083774287235506198),(232,8892371075658583056529),(233,8265006123021551845409),(234,126458870366255),(235,819750800968704134),(236,10552375365456609140758),(237,299610809168213914324107051039),(240,11843327642267988451354),(242,239478555724302879372056982676053456799775627191435274),(244,2129900615736198756450881027457048),(248,36574286156377732552253472),(249,139104395567159),(250,16980517033),(251,614090803631881119930512515220),(252,8301755495981364944926),(253,136905372786861),(256,15100780697),(259,1008889883777048600),(262,1121520015696437393),(263,1414190210337841178),(264,117269494288329120636485649),(265,390660774542806199975480254115423709274138),(266,36573843362474465589395478),(267,1116998272919207993),(271,139104395583659),(272,767611684168065468537604784168),(273,87971400392840),(274,139104932921528),(275,554661821994100195746759786551),(277,76171182140351087295832212),(278,71333560125763489681875089),(280,6369444173129812637842476311650351),(281,123709823328401),(286,1414162721943183386),(288,34760233285634434651275295),(289,9187564043223361241202),(291,65289410557456870878118033),(294,1035928528602734689),(295,8892344074953620176926),(296,16174669969),(297,96722920790031218923503648),(303,2271877479334687806636249575604240),(306,26296534919090934823247901),(307,475423383278404302773246763041),(310,1540348724801626143),(317,131954348621852),(319,12281847872),(322,123314123386405015691821122),(324,2089335797133432116889645822042122),(327,14564114486),(328,136904298438801),(329,11289920815357093109778),(330,1139537711600148594),(332,124528251295933721028591641),(333,99517816004722),(334,100617327632498),(335,102816350781554),(336,837769598330101906),(337,720663362091032723),(338,105563720744993),(339,16711950496),(341,282270278373169389826809610246),(344,10670751777),(345,114859759342597481028821024),(346,139103657795805),(347,517249969341432039186687935647780430217282),(348,1121530462801936498),(349,851282596369686674),(351,123709487783969),(353,11437229051170372370439),(354,1135043460572577885),(357,139103657795800),(360,26106183779),(365,102266997989522),(366,9187451444438664429682),(367,8154289630882257092756),(368,1017931727581429874),(375,11437526317883373985814),(377,1139543212379414577),(381,56826413324833400894414988),(384,6490985159134950370192605347315744),(385,139104932995265),(386,8855270421928506237040),(393,1121528811319795827),(396,15100797081),(397,139103322218696),(398,1116998273120780440),(399,3449203),(406,8486511185786510819361),(408,72842392727663139342254109),(409,8302030238648714027038),(411,37783396492986989851140125),(412,1013431425616298014),(418,117570471193471488694116358),(420,118207701368856),(426,1121528813869981841),(429,1139535512979595432),(438,1139527816330846322),(439,1540350377290588247),(454,12618009843415447429145),(455,37783396492984790827851801),(462,132506722295974),(463,596758430023459518457370312736),(464,1013393482733314071),(468,14794739153262386675778),(470,7121289988699447361689),(471,623991298864090029919002026016),(472,14564384921),(481,75262495293066586417733690),(489,284755831075917288663650066470),(491,2535600816705977789725482202652727),(492,849264650346164774728439889952),(493,209530010150096005081521412084636491548285924710367238),(495,27381252195),(499,11806208973589243486237),(502,64383048328715367900954771),(509,14362001441),(510,3357676749022323531798),(511,103375628089504463476408338),(512,118211795902578),(514,117112149532786),(515,118211661160562),(517,1728663),(519,126454508699782),(523,1116992773347090489),(524,16617236399593237087901235419493253126),(526,1139544860908757149),(529,7084252366119679828001),(531,1558295503346032671),(534,4868238865723254535751849076211744),(556,8486511167094544711713),(557,16107888814),(559,968391028141899890),(560,75264635363109005894017224),(563,123709488251030),(565,708177871660773686612589207584),(566,963870386419859479),(567,106115086336030),(568,326702977488978606511650112342177929117722),(571,2312442301262406305528384630046738),(573,616568194535689516738900566168),(574,1117015867454570648),(575,9150598488137263218840),(576,819754099772031030),(577,74961665925842512922214550),(590,1008911871862104089),(592,1032479775902164654429017956383),(595,11806461178467179749408),(596,123709890822301),(598,1135012671697158205),(599,623989487467996329737205268628),(600,8357145113593232685493246939848736),(604,1540294300586934359),(605,34760196396652087829258272),(609,1117025214578630886),(612,8265006138415385100321),(616,1139547610426032242),(617,15504007282),(618,15436898419),(619,203424013377637),(620,277330306866150144393750085666),(623,1013430876934185105),(624,8855301908088200896543),(625,1080959578684915824),(626,16980582641),(631,8783303496237146274366720655712288),(634,1008911880251703329),(638,2454431560583041301546289728946210),(640,12618090910408166268950),(641,13282160193960348811304),(649,9298276029016866521177),(650,623997044287575771271648575603),(651,1117020816129196200),(652,1117024664621220008),(654,9150404801458388541468),(655,309520072249192106574746091552),(658,1139547058120007795),(660,33853944681719847509622818),(664,299610809352780439751368302624),(665,138554573168812),(669,215511796072494),(673,132506319167534),(674,711654509541597217),(675,132506990256174),(677,309521584070535900715809177632),(680,1008905284121591904),(684,1008892084880891931),(685,68312241745947839861768306),(686,127004197142558),(690,13651113095329869389874),(692,11806208971939439173661),(693,4464630027627574779929),(694,100615918420001),(695,8301899611169641209886),(696,134155586650226),(697,134154512908402),(698,1099002567986659442),(699,124258908258418),(702,13872496542212319518776),(707,13724918087124272185396),(708,931043344219167655751412285492),(709,11806208971389213605905),(710,139104933027954),(711,136905641074802),(712,837756402578743323),(713,36574175444400187866800160),(714,139104664068210),(715,134704470073458),(720,1135043453593067613),(721,1008908581582118970),(722,138553498763357),(723,284753715345052498620337020950),(724,1135043461982617780),(731,15237528551280588808230),(732,16108011610),(733,864778000343449633),(745,86445058993852977741291542),(746,436896994691334169),(747,9335169523761758765171),(751,14351864145614343323654),(752,13651153631026661179442),(753,14315123789751604543522),(754,2312442300355490579888528234397714),(755,14942159955973048975366),(756,123615100291544634567647238),(757,15089887040847405711394),(758,9335137998565105172637),(759,203965246095382),(760,3514655),(761,3547451),(762,4612172457770786373692),(766,3449113),(767,3514649),(768,3547417),(769,188022327369750),(770,126453501255711),(771,1139543212379472041),(772,3547421),(773,126456119361560),(776,1121530462063755417),(777,3547423),(778,6862900447730471485473),(779,711652310518546465),(780,14794739135668052885538),(781,132506990256273),(782,3187043),(783,1134993974026280990),(784,12618392688418651570263),(786,30225064158939170161885194),(788,9335174029561080512725),(789,3186995),(790,11744600122),(791,3579439765654531617179110517549393493321203744),(792,36272091640008663909163026),(793,56221765596247945306693654),(795,3449143),(797,3547447),(798,52174511276858908223245567086349860904),(799,37783211921946417352228890),(800,3416379),(803,1711498158918041660),(809,3547457),(810,3219811),(811,9150449853955188408377),(812,14647165200672710262850),(813,103371053648268698405306390),(814,14942313105852063088706),(815,86871217586206),(816,15052993570294320398402),(817,14020088512500852293692),(818,1134993977180651567),(820,1139547609419415666),(822,284755528881373903497283764246),(823,3514711),(825,126453636186214),(826,11437373169657520209951),(827,409875950441480218),(829,36574286124867380446691360),(830,126458870882400),(833,1139534415279685789),(837,1302631),(838,131951194325104),(840,16108011713),(841,136349240836216),(844,8855446079355061403737),(846,123616834470152191827386402),(847,1860049874130239575),(848,11585118278274758623261),(850,1085494518957547689),(851,9335174000970690699378),(852,3416435),(853,287236849089221411937397956634),(857,414381199336292374),(859,11806208973589243494429),(862,132506654875817),(863,123709487816849),(866,1950094376806252576),(867,131951999467550),(869,94905288935630121780789279),(870,1121530462734835865),(874,7626810007714493832351594782195768),(878,37781108803955435071840278),(879,1121528812863496361),(884,1080966172666748955),(886,136905372278830),(887,864777999537676319),(890,574471885158684338592804446295),(893,117269494288334069109948482),(895,1139547610090487922),(900,70427898814747242390536340),(903,15101255830),(906,7140022271288687504652877993533472),(910,11584848044704326213661),(911,1135030262003638302),(916,15101272279),(918,16711950553),(919,15101272217),(922,8855256894083166822423),(926,1950089428668399638),(927,26296202859679909463449626),(936,16711885015),(939,34759975013185410209931293),(942,14020088509750865256508),(943,1121530461929537689),(945,100065357119542),(947,102264380375098),(949,105562915258432),(950,86441553801710807428620317),(951,1080950781652107311),(952,14315123807345938333762),(954,9798991962),(955,123155101302880),(957,124259646742642),(959,124259109585010),(960,16980517081),(961,517963990832963610),(963,1121520016703012947),(965,1135006073687965820),(966,16711884953),(967,12765561280206010277917),(968,5821678020403071053908916688052250),(970,123709555277981),(971,57128644878783260614418486),(972,309514329630174497402702397472),(973,720663362091008147),(974,309514329630138468605683433504),(975,4650049758758457268843672161872494016852082710),(976,37782916774043986778521632),(977,139103053611165),(978,1117019163707097185),(979,4464548965583463874585),(983,711654507393851420),(987,14832836808),(990,8458391237142673787398800298926106),(995,14832787656),(999,121510464995478),(1002,1121528812863496373),(1006,97318390079534),(1010,123705595469969),(1013,1139547609016713330),(1021,98967590625448),(1024,309519768837001462063827255318),(1025,1085491216999776401),(1026,1540297599524462674),(1027,27808651527870649867649046),(1030,9187564043225642893426),(1031,136351186878518),(1032,1581169),(1035,1121528813870047385),(1038,9298276030116848533618),(1042,123709487759507),(1045,1008911879848075288),(1049,15101296855),(1051,15503909076),(1052,864777999538143265),(1053,7084207329023894495265),(1055,1116991675178483832),(1057,72846488039983529633185824),(1058,16108011694),(1059,8486367044206531452959),(1062,1666400589724934211),(1065,711652313672458273),(1066,9150449851753615007760),(1068,963869287847886962),(1069,3383583),(1070,37783101264017565484982304),(1071,52174531559270023069093006316749070382),(1072,9150621011629736509529),(1073,921139219441970303187357958226),(1074,9150666047626010296409),(1075,10551947470165694996502),(1076,1860055372091056154),(1077,3449209),(1078,3088705),(1079,136905372786915),(1080,129757875617906),(1081,8264979067335235330075),(1082,29319698112917294823981078),(1084,176477791019034),(1085,1035930175721955355),(1086,2892063),(1087,4464580488031405129753),(1088,1540284404713578521),(1089,517964540790104086),(1090,3383611),(1091,1589803657770450970),(1092,1810649),(1093,1139547609419292786),(1094,37783396492986990254022712),(1095,1080949679992873053),(1096,86441553801713007995387935),(1097,708131022280062442320593084447),(1098,8855301932278463569979),(1099,1008911880251637793),(1100,282280554095039643588122443794),(1101,11437526296992653131814),(1102,11806479192865622130736),(1103,837771247731761298),(1104,139104596893867),(1105,2629947),(1106,104576695600647841765384221),(1107,3579078226246335963158),(1108,16980517096),(1109,15101255840),(1110,123708548317337),(1111,1139547609688113266),(1112,15100747921),(1113,13023964301730452537376),(1114,3121523),(1115,3514721),(1116,8560329705972183736494),(1117,1445708812874547232),(1118,98967926169768),(1119,29319845686869884500394006),(1120,16175079584),(1121,309521584070549411513952895005),(1122,3383643),(1123,194069977063450),(1124,2842939),(1125,2580767),(1126,1139540463198052466),(1127,138548264091772),(1128,869296444452053127),(1129,136904768495769),(1130,136905372631216),(1131,29319845722916825407553568),(1132,123705796796506),(1133,3383607),(1134,36574286084320138514333728),(1135,2629943),(1136,1445686270402805782),(1137,136905372278929),(1138,3210102794234831880214),(1139,16926990787607296603275286),(1140,3449175),(1141,157785757728790),(1142,157785824878614),(1143,3383639),(1144,136905372786913),(1145,792356585627693820369307140151),(1146,139104395993248),(1147,9150593984536427307062),(1148,3579064714900986396694),(1149,3416445),(1150,9150593972441799458873),(1151,15101304992),(1152,15503925362),(1153,9187564043225642942578),(1154,18136064257745605194104854),(1155,1139547610090455154),(1156,972895729294139506),(1157,3416411),(1158,2842967),(1159,869298643206906003),(1160,940872213031940002235445379123),(1161,9335169523761758806131),(1162,1035891143059628115),(1163,1761492),(1164,8486340029205837258813),(1165,12987052816778924843040),(1166,11806479223652350337056),(1167,117269494144196338226946082),(1168,15436537946),(1169,118211795427475),(1171,136905372663977),(1172,139103724904669),(1173,15100256345),(1174,3383667),(1175,3039553),(1176,37783211994006760236449824),(1177,37783211921949166198521888),(1178,132506319282349),(1179,15101075609),(1180,9150404799260976144438),(1181,37783396497499936803749944),(1182,72844274448711835198390328),(1183,12987052816778589241376),(1184,626446022704158281875865084041),(1185,1693488165703065656),(1186,13872496542762679066649),(1187,9298275992726473170974),(1188,3088755),(1189,7932820613957418115208),(1190,1116976274834137143),(1191,37782289463144991374442527),(1192,1139547606868705363),(1193,6863008486290155315225),(1194,309521584070553912365539541018),(1195,127008157376626),(1196,139104396001450),(1197,1666466560019808306),(1198,29319808829428677921341469),(1199,864774697379110967),(1200,34758831188952601950732314),(1201,139104597450972),(1202,7084369466306188484638),(1203,1666395088542457911),(1204,86869069389854),(1205,1008893187614048303),(1206,139104060407989),(1207,11585073225236054728730),(1208,810742502202245148),(1209,3514715),(1210,132506990731465),(1211,124259915178098),(1212,16175136817),(1213,139104395583661),(1214,557110800890329562071922311200),(1215,1139547609419391129),(1216,95668115750942),(1218,16443449481),(1219,11744600094),(1221,15502852163),(1222,11806208971389616259097),(1223,1117025214578606280),(1224,123617277192009961460531234),(1225,864778000343892001),(1227,96720522492582923742937120),(1228,12765583798204147130397),(1229,11744600128),(1230,5050894460773731803735194545209366),(1231,13872496542762007986201),(1232,86441553675610017862246425),(1233,837768498281513018),(1234,122105197422654854925770786),(1235,9298276030114096889970),(1236,29319808829440772280672285),(1237,1062973769357050028),(1238,12987016787981636993041),(1239,11807055750375351451680),(1240,136905573990569),(1241,118211594494102),(1242,819734300642893855),(1243,96723400707105666021908512),(1244,9298239943588489093232),(1245,284753715345052498618726211606),(1246,1292586425544015904),(1248,10551929440923711389721),(1249,9150296712871999447073),(1251,134155922456690),(1252,1292566082363932698),(1253,1121520016703504534),(1254,11806479192865420607517),(1255,1085497268072095913),(1256,136905372786864),(1257,3394610769566388969494),(1258,16174678121),(1259,16174096433),(1260,118761685672083),(1261,3247018787734728949782),(1262,10551803340134145040406),(1264,711654513233231905),(1265,1558314197057232922),(1266,29319845736440269009018911),(1267,29319845736440270149648410),(1268,1562812850090295378),(1270,1544765462205054998),(1271,16926990841650492131721238),(1272,15101296729),(1273,3247018800379179819034),(1274,1085494518957400233),(1275,37783211944481459865616416),(1278,1117015863091470423),(1279,55616491349509745386070151),(1280,15101296673),(1281,837769589873172507),(1282,9335156015712394027224),(1283,309517654397557380915957006361),(1286,1589839395724034140),(1287,1121523315305160857),(1288,188026622509143),(1289,123709554892945),(1290,810742502202261534),(1291,131951999377438),(1292,1121520566325100658),(1293,29319845736435870962507807),(1294,65289927304997659861041304),(1295,12617969311018801094687),(1296,10551929453568162258970),(1297,2515308503280075497729613917339700),(1298,299616249482075199291347124249),(1299,1855549574715605080),(1302,9298280541962477576307),(1303,1121530463808970968),(1305,36573843362462369485094944),(1306,121510330515570),(1307,1139547610761625714),(1308,76473745650164369412382834),(1309,1558296054712459295),(1311,711654512695975969),(1312,1072108970797933207916078432278),(1315,1139534962686836850),(1316,42041297796418856933272514776873041942),(1317,15101239456),(1318,132506990280809),(1320,3763581666092763922438),(1322,123709823361169),(1323,8486367051903113371681),(1324,72846488039968136470396960),(1325,7896044219949998620695),(1326,1032495794575179479632694444058),(1327,1022612221130992629449635618845),(1328,1139543212379463849),(1329,7626953570371634206016490371997718),(1330,36574286124867380379582496),(1331,8855301948774091194429),(1332,299616249518986732073845473305),(1333,1558314197057232978),(1335,940939013525403965817992208413),(1336,1292568831210225696),(1337,118761685434451),(1338,284744042757759830836367278102),(1339,1139544860908806301),(1340,9335169523759611019379),(1341,12654984380961251581974),(1342,7708108006276379231926934898696224),(1343,131956831666206),(1344,19647073926779507122053142),(1345,849303339624973870246088081440),(1346,33853944717761840547381292),(1347,63140865388219903148654454255768895554),(1348,792356585258722879859044245536),(1349,139104395952309),(1351,3039579),(1352,9039926976461186752594),(1354,9298239962829606625341),(1355,1139547610493157490),(1358,8338874179505261527154),(1359,1017931175476478066),(1360,11806353092076122865689),(1361,14905428604010761609222),(1362,131956630470770),(1363,11806208973588706598929),(1364,1080949679992332315),(1365,16175169737),(1366,65288783368158364753354897),(1368,132506721984657),(1369,1139528917520367730),(1370,111829918476942290041921591),(1371,76473708761177622731669619),(1372,139104932995288),(1373,127008761258150),(1374,309521584070576447957808676896),(1375,11437499272096421175334),(1378,79170877382687),(1379,63475173277808086433841299),(1380,96718677800186443045756969),(1384,139104932995303),(1385,8560329705972183711912),(1386,777520038599202472565867233302),(1387,1121515068766748853),(1389,1396146124410241031),(1390,124255217016946),(1392,16174669997),(1394,1499249),(1397,1121523865061171353),(1398,11806479192865622130720),(1399,11806479192865622065184),(1400,9187564043226314375342),(1401,299616249518986732075724759071),(1402,436896997979709465),(1403,1085494517279613073),(1404,37222278495847171376844260680000602142),(1405,1139543211641249949),(1406,139102986281117),(1407,1121523315976298665),(1408,123709554942105),(1409,68312278770055771986509938),(1410,9187293788211378331784),(1413,864790096045736000),(1414,127558852329586),(1415,960671696029296940649682370594),(1418,616566985867709920896671506464),(1419,139103388950701),(1420,10551785325185745502233),(1421,8264979100320718872634),(1424,136904768684089),(1425,916150588301731650907580809246),(1426,837755294678491163),(1427,227055057428562),(1429,9298167937122211668057),(1430,1121515067424546930),(1431,138553297805468),(1432,8892141388779454971934),(1434,1139547605325471858),(1435,8892141388778314014750),(1436,8486511163792654278743),(1438,1121528814205984944),(1440,1139547610761617589),(1441,131951998918686),(1442,136905372410025),(1443,37783212025555599678210098),(1444,1139531664151781490),(1445,7121294485151041167390),(1446,66497856829283426775498896),(1447,8892199937224012447774),(1449,12953460790),(1450,131953609588783),(1454,1139531665427103925),(1455,9298167906338033598497),(1456,777502511240898437642916806682),(1457,123709823377553),(1458,614088687900872197106937569428),(1459,126456790499358),(1462,206716307021912),(1463,37783396492986988307603485),(1464,1135039062660710570),(1466,8264852999535111446559),(1467,1103500670391722134),(1468,37783211917454912755327005),(1469,131953878057007),(1470,127003996086386),(1471,309521584070549423607439925273),(1472,124806650757288),(1473,1121515066619011186),(1474,1116978477884440669),(1475,9150548930945954291766),(1476,1117015860944019485),(1479,103367622207080622914215958),(1480,126453636186159),(1481,1544798451580813362),(1483,126454441320478),(1484,11437499272096421175318),(1485,3039519),(1487,1558314196654317597),(1488,8855148809891133005857),(1489,8855301933380123099169),(1490,12765664863547799822362),(1491,37782326473739374294351901),(1492,1008893188151312417),(1493,1035926881885814886),(1494,837756401773658159),(1495,11843327641718031310870),(1496,1117015858930720855),(1497,11437373169657520111647),(1498,11843201538727830872090),(1499,11806208974138932191257),(1500,94911671369464737698267180),(1501,16175136995),(1502,916113412467674390415538610231),(1503,1121528813870317752),(1504,963870381855465495),(1505,8486213926217247629345),(1506,856729468851143229779579912251),(1508,2892057),(1509,215421213946507966182341214239),(1510,819738701105192983),(1511,123315045737123898500644930),(1514,9150422813657874776121),(1515,837769598262911122),(1516,9150593972440189042721),(1517,1085462628690796689),(1518,9150449851754554531870),(1521,235851418918994),(1522,240186664156269352916145717279),(1523,810742502202146832),(1525,9150296712869919252510),(1526,9150666030035837517881),(1527,55617266144289887205113992),(1528,76472675473257231524511897),(1529,1121530463808970936),(1530,132506654679185),(1531,56826044448500371395133588),(1533,1121530462734844057),(1534,139103321694361),(1535,16980517040),(1536,8486466128349022462086),(1538,113643491624268673533354039),(1540,74960116241692341310070841),(1541,8855401009271242760281),(1542,65289853400915678606860438),(1543,1080962878159519856),(1544,111829881506892948957519927),(1546,6862891410292029530143),(1547,1139535513248047272),(1548,10551974491763392094230),(1551,1499182),(1552,86742604520875811462660118),(1553,8855301930079440609313),(1554,1135043461982658740),(1556,98967590600794),(1558,1139543212379611305),(1559,1116994970222583835),(1560,9150422813660022513722),(1561,9298275989428407902297),(1562,5829855727767865974814),(1563,869293696008462448),(1564,1008911880251195425),(1565,7890565457472423925014783756255249),(1566,869295894763380881),(1567,309521584070549423609117614102),(1568,869298643206905946),(1570,9335137993064527020204),(1571,1135009369000501275),(1572,86445058939785592957034518),(1573,9150670527583990063197),(1574,96718677800160054364004384),(1575,7896044216647773003834),(1577,11585046203638290464813),(1578,1134992876326314011),(1579,131956831895610),(1580,8855148809893817745441),(1581,67706967192906584519057504),(1582,113643639274792352479641625),(1583,1117016417008615576),(1585,1035913683047768091),(1586,37781330205429360616488985),(1587,284752505349182113926925770778),(1588,131956832206944),(1589,74961665921321318558793817),(1590,9150666047630171045977),(1591,9150593984536695742522),(1593,86871888060443),(1594,1558308699096408090),(1595,136354877866097),(1596,136355549855864),(1597,138554572423302),(1598,1425511),(1599,864778000075071521),(1600,64986551913254707258335368),(1601,131956831568006),(1602,123709487841433),(1603,16108011703),(1605,1008911879848984609),(1606,55616380669045303061651592),(1609,56825306493165181198278796),(1610,7084261373318934568993),(1611,138553901154351),(1613,126456722620463),(1614,69521130663051179376935046),(1615,1302574),(1623,1581102),(1624,15101263905),(1625,190230343409746),(1626,1013430876934234265),(1627,123708548587673),(1628,131952066560058),(1630,12765561280206010277919),(1631,27808651527885493341773846),(1632,4543735157975533664551676160458777),(1633,864778000343957537),(1636,55312968343251016309014559),(1637,2398346975798534291481),(1639,12987485177736650776608),(1640,1085466478122246234),(1641,9187564044322738634842),(1642,1121528812863414441),(1643,716158662750707862),(1646,544750443661998666759114227858),(1647,15200680130468276559932),(1648,105564860842038),(1649,138554573111420),(1651,8356976724428044529208138765180960),(1652,864776896872398881),(1654,777474102996887604790609461278),(1655,96723215973969593341706272),(1657,157786093346842),(1658,8855446047466539458593),(1659,131956428505135),(1663,12987070831177367224352),(1664,37782289436108549129478166),(1665,12549611537),(1666,96768433111086),(1667,1531950),(1668,1139547609688113333),(1669,12281176081),(1672,132506251927705),(1674,131956831944768),(1675,138553901154417),(1676,9335137963375833579550),(1677,792726453888426129),(1679,16108011679),(1680,8855274888140710928435),(1681,284753715308032908034016804895),(1682,27506272499027047348428829),(1683,7084369463005371957271),(1685,11437499272096353927190),(1686,131952066560054),(1687,1139534415279677597),(1690,2398324453952576544793),(1691,34760233285631685872205855),(1694,792721505616273543),(1697,9150296712868308394014),(1699,1008902534402867233),(1700,4543710409148386094868209466605594),(1701,36574286205931623916429337),(1706,12765664862997775343647),(1709,9298194926832661831741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c3f9848d0f1d 0x3c61d28201196a 0x5ac11b889d0ffd 0x67c3c987db157e) (w 0xe1457582e5061e 0x1ff42828bbf141e 0x1c1c07887f50892 0x10d43018441013e)) (q (w 0x194c0458747074a 0x25cc33786af0c76 0x262c03589670d5a 0x1ac1bf87c480d7) (w 0x29aa035c08b0e8e 0x2ffc3ff408b874a 0x55c1cb89970492 0x19fc32982510dce))) (q (q (w 0x1f143ed8747084e 0xe141bb837d0fe6 0x5ae213898681e3 0x3c40dbc5390f25) (w 0x1fda078c06b0fee 0xdf403581ed836e 0x14842918b46840b 0x15e42c784d50516)) (q (w 0x2b5c3fd421d8b82 0x143c0d6821d0406 0x1ac1d383430b86 0x8143e280f105ca) (w 0xbb44cd42058f1a 0x81210ec0f10ffa 0xddc3ed85c30a22 0x874272878d0ffe)))) (q (q (q (w 0x266a102c0f105ca 0x3c4102870705d6 0x1ae03587f7036e 0x1e4a078c3a51009) (w 0x1ac0dbc7f90a6e 0x1fe429a87f6840b 0x2434136406b80d6 0x1d1c3f983bb02d6)) (q (w 0x18b40358205070a 0xe043d6406b840a 0xdec3d6416b80d6 0xe0c3a3420580d6) (w 0x9b629c87f6843b 0x1e4a0b5c16b03d9 0xe0c3d641ed8702 0x2404481432380d6))) (q (q (w 0x1eb466a880c8863 0x243407844b780d6 0x24a4262408b8116 0x256445e8bfe8a23) (w 0xa5626989f5052a 0xe0c3c9894f0e8d 0x1fd42668381028e 0x1f1414a87ff0116)) (q (w 0x1ff41dd87f1040a 0x1eb41ba87db096e 0x22e48087f300d6 0x5aa25bcccf14f9) (w 0x14dc0f6408b8116 0x22c3fc806b0f5a 0xe045df81b68117 0x112c3fe87070612))))) (q (q (q (q (w 0x1fc421a80f10882 0xeec03587ad074a 0x1d1c213867911d2 0x1fcc0b587f50646) (w 0x1c9a078c2050f8a 0x16b43ff84ab07ce 0x11042b0884d098a 0x19e433b8653063e)) (q (w 0xe9c21381030cfe 0x1eb41ba87db074a 0x874078808b00d6 0x1f1447887fd0fe6) (w 0x1ac3d680f106f6 0x1e4c29b87f91316 0x1eb41c0879304da 0x101450c406b80d6))) (q (q (w 0x3c62e884c48117 0x25dc0b5c3b50359 0x29c40a041b789a6 0x16cc2bf84d883db) (w 0x100c1f642058b6a 0x9b64e48140843b 0xb645d9802b0555 0x1ac309863b1442)) (q (w 0x1b940a887448557 0x9b20a8c8530e0a 0x254c381426d8206 0x1a3c3298799072e) (w 0x283467f432399fe 0x123c51143a58926 0x212a1d3c06b0922 0xf9e11785390486)))) (q (q (q (w 0x1f4a1f6c9430ae1 0x1fa43dd884f189a 0x100421f442790a2 0x13664808837086b) (w 0x7a2bfc22f1089 0x236c5d985d18776 0x8fc11c83970c96 0x15fc1c48bed0f76)) (q (w 0x5ce0b9879a8c07 0x271a316c6a710a1 0x15c2026c04d0b2a 0xdac11646498af2) (w 0x1a8e59c8808845b 0x21e2353c44b0981 0x299c66546e78936 0x78c31e47078fd2))) (q (q (w 0x194c2f983950726 0x5c4533825283c7 0x30ec108463d82ee 0xde43f4421180d6) (w 0x1d1e1bc8c228e4f 0x246a3c7cc250ae5 0x1a6c281479390fa 0x1a6e1be87d28a07)) (q (w 0xbac04d81531001 0x3064465871c8f5b 0xc441858c0e8e3b 0x1f6e5d786b68f8b) (w 0x1ccc41480f908e1 0x1fc6190817102f2 0x23143f9c9e310a1 0x94c552864b0dfe)))))) (q (q (q (q (q (w 0x3e60b380f9070a 0x3e40bbc1770289 0x223c0b3891b109e 0x1ccc1bc8a670fd2) (w 0x211207cc81b0fa6 0x5e40a24167836e 0xdfc05680f91052 0x51c31e40f999ae)) (q (w 0x1fa41c2837f028a 0x1a3c32980ad06f2 0x1f4c3f8814482f3 0xde440d83f506fe) (w 0x3e2129c80b015a 0x94c40580ad02f2 0x5e61c2845a81f3 0x20a207cc38301f2))) (q (q (w 0x3e4085888f0632 0xa2c1fa8ba684a7 0x1f4c40d884516fa 0x1fc667a87268c7b) (w 0x11c23fac1791015 0x21444278b3507ea 0x1fa4533863d0a62 0x3b440d8379070a)) (q (w 0x42c3998003021e 0x42c3f887f50f76 0x20a4129838301f2 0x2fc26c40f98632) (w 0x223c0b084bc817f 0x1014046842e8217 0xbc44cf816b0af2 0x123437f884f08fa)))) (q (q (q (w 0x206c67f84bd10a2 0x23bc342810b0d72 0x1eec389880b1102 0x20a405f8c0b0706) (w 0x20a43a380f9036e 0xe144228aa5036e 0xbac39e408d81f2 0xe343f4828b0ce2)) (q (w 0x1eec39a83790fa6 0x3e4389838306fe 0x206c046880b07ea 0xbac4f685008217) (w 0x1fa4220810f8516 0xdfc1bc84cd0fa6 0xe0c39a87bb02ea 0x3e4389808d1036))) (q (q (w 0x42e405810b1052 0xe144228a4b02d5 0xdfc216425382f6 0x94c414869902c2) (w 0x23440583f501f2 0x1f6a0b0c10b1036 0x1bcc0ae872705d6 0xe0c39a8cb90f76)) (q (w 0x1ccc40580f90e26 0x236046810b02c2 0x3e624988bb15d9 0x10fa046c1790119) (w 0x202c058840708c6 0x1c4c4588ba28217 0x58647f84ca82bb 0x5e60468d0b0ea9))))) (q (q (q (q (w 0x94e0b081870de6 0x176c374833b1995 0x1c4c255858d14ee 0x10b60c487e90306) (w 0x10be3e986e918c9 0x254216885106fa 0x1d5412987bb007a 0x1fa40c18713011a)) (q (w 0x5840c386f30312 0x10b4685831c885b 0x6240c1808d0eaa 0xc760b081870de6) (w 0x10b619d83430c59 0x11c60c38d030de5 0x11f6046875502c2 0x176c2bc89f10b65))) (q (q (w 0x12ac435884f0c5b 0x2144307833b085a 0x1ba421789a11996 0x1eec175847d0fa6) (w 0x1c4c3f4831d04a6 0x5840a381830312 0x60e04687551036 0x1fa41a1837b0fa5)) (q (w 0x33243e9431d86ea 0x2ad2216c7551036 0xa9c427447d8d52 0x1eec2558851071e) (w 0xfd4100871304a6 0x206c0c188ab1016 0x1ba453a463d8996 0xbac23887278fa6)))) (q (q (q (w 0x51c38981890fd2 0x1eec10083a10c7a 0x2343aa818304a6 0x242c63a881a8307) (w 0x60c55481410c1a 0x25ba129c08d0eaa 0xdf43e98377112a 0x2343aa81831552)) (q (w 0x2aa40a0860d0c82 0x116c04687550306 0x202a129c2531016 0x133422084630292) (w 0x1bcc0dd88510936 0x94c0a38c590296 0x60c55487331036 0x13120a4c08d0eaa))) (q (q (w 0xe841dd82b508c6 0x1d540a480a91016 0x1e1c4274253811a 0x126c1458b6f174e) (w 0x25c40d88510d36 0x138c12980a91016 0x1d540a481830e66 0x202c2318a13011a)) (q (w 0x1d540a480a90742 0x2e842164149811a 0x2341ba87e910a2 0x60c0a487bb06f6) (w 0x52468587ba84a7 0x27438981bb0de6 0x94e129808d0eaa 0x504306890b18e9))))))) (q (q (q (q (q (q (w 0x1d54554881b04a6 0x1eec1ba87e91742 0x94e04681830292 0x94c40580c51049) (w 0x1792062c1490f76 0xab41a6864b0b16 0x9944f781ed10b6 0x1eec5f680a90eda)) (q (w 0x1fa40a588350efa 0x8cc379812302f2 0x131423184751016 0x2aa4399881b00b2) (w 0x31404687550306 0x52e23987b68293 0x19344e6838117d9 0x1fa4428873301ce))) (q (q (w 0xa943aa8aa91036 0x5e449482b482f3 0x3140a4848d02ce 0x7b20bcc183011a) (w 0x17043dd82e50152 0x163c25942338d9a 0x52c5548a950466 0x138c1be8a6684a7)) (q (w 0x94c0dd858d0466 0xa940a58aa902f2 0x3140a4810b0fd2 0x24dc04687550306) (w 0x5261bb81668217 0xe043dd837d0e0d 0x5243898aa902ce 0x60c06287550216)))) (q (q (q (w 0x2a94324410b811a 0x5a0a4c15b11ba 0x1dfc48081ad0046 0xa741718aa50aee) (w 0x31b40a482e5015e 0x321c427829d0776 0xe0404a803d0de6 0xdd43f4810b1052)) (q (w 0x2a5a00bc08d0eaa 0x253a0a4c90709e6 0x52451c414b82b6 0x5240a588508293) (w 0xdec1c087d3012a 0x1d5440d830905c6 0xa740858829011a 0x52605783750fd2))) (q (q (w 0x11e20bcc31d10a1 0x5fc3b74183879e 0x2541dd818301ca 0x2341b68381190e) (w 0x2140bc80af0216 0x60e0a480170676 0xcc0988aa515b9 0x21404684e302fe)) (q (w 0xc140a480170676 0x299a0c1c3810306 0x52400b818306f6 0x18c4193401786ea) (w 0x279c34784110be6 0x5e42498cff13ee 0xdec3e987eb10a2 0xb3c40d80590b56))))) (q (q (q (q (w 0xdd43f4815b053a 0x42c414808d0eaa 0x5264848441080e 0x5242418957190d) (w 0x42c20380c11212 0x175440540c1802e 0x1d5400b87130182 0x5e0858829011a)) (q (w 0xc9c50f828112a1 0x29dc19d84410fa6 0x21442c6805b115e 0x206c246888f0926) (w 0x183c474860d0c82 0xfbc65f85e48183 0xe5c3f582ad03be 0x1fa410482810726))) (q (q (w 0xc546078bb30e7e 0x222c334897f05ca 0x18dc05488350efa 0x288442d864b0c1e) (w 0x12f422086990fe6 0x216c48586850182 0x20a440d8a210c1a 0x8460740c19016)) (q (w 0x1e3418a80eb165a 0x1ccc18a8c3d010a 0x53c3f487130de6 0x51c0ad815502b2) (w 0x42c41480590182 0x2343aa80170f76 0x1cc038878e8293 0x841b38c8d01d6)))) (q (q (q (w 0x6cc0c080850316 0x21441b38b4c82f3 0x1a1425e8cff091a 0x1bcc0ac8a2110b6) (w 0x3920c1c9a90e66 0x12bc0378c8d130a 0xa6c16685950b2e 0x60c0bc890f181e)) (q (w 0x26a43998181010a 0x42c414814918da 0x202c00b87bb1036 0x2fda0bcc08d0eaa) (w 0xd8c01283a300de 0xc0bc81b1187a 0x26a43998181010a 0x42c414814918da))) (q (q (w 0x202c00b87bb1036 0x16a20bcc08d0eaa 0x15cc01184290f46 0x4c403a807700ae) (w 0x1bcc13880330276 0x1f1448789f302b2 0x6040bc83110616 0x31b44d48733010a)) (q (w 0x206c08588290292 0x1d5440580170f76 0x56c4f94023811a 0x27ca03ac7bb0fd2) (w 0x1d4011871302aa 0x1d54405814918da 0x1eec0858829011a 0xf1c1d34023802e)))))) (q (q (q (q (q (w 0x16d425e8cff055e 0x216c43586850b66 0x50443a89ef0c1e 0x5e61d8843e8293) (w 0x26c3898407012e 0x42c414884f0292 0x2343aa88351036 0x60e01180170f76)) (q (w 0x1c4c0bcc0b102f1 0x101c3dd818305e2 0x60e00b884f0046 0x1c4c011840702f1) (w 0x20a4046875502aa 0x10fa0bcc1830216 0x110443281838162 0x8c203810b02f2))) (q (q (w 0x124c679814082f3 0x1fac389885102aa 0x10fc04b80710162 0x2343aa881b0882) (w 0x8c203810b1052 0x332c3f4423382f2 0x214402d833b06ce 0x1a1425e8cff091a)) (q (w 0x504453885b0e66 0x60a129c1550136 0x8cc129871308d2 0x1eec011840702f2) (w 0x2343aa881b002e 0x179a00bc10b1052 0x1ac32c402380d6 0x60e03583a882f3)))) (q (q (q (w 0x1dc2119c06b0cb9 0x1ac330425380d6 0xb3603585de855b 0x17a215bc06b056d) (w 0x1ac27e42e380d6 0xc760358a84860b 0x3321a6c06b179d 0x1ac05040cd80d6)) (q (w 0xd1603583448143 0x2084c06b0211 0x1ac543400180d6 0x18e035806286fb) (w 0x1062082c06b0209 0x1ac0f243a780d6 0xa16035828483cb 0x1bea109c06b0425))) (q (q (w 0x1ac14443a980d6 0x1ae03583da8513 0x1a1406981190979 0x2c64307885b0bfa) (w 0x56c175809b1996 0xf6e19080608233 0x2c92208c13d16e9 0x4f42c84419822a)) (q (w 0x47e208811e885b 0x1fa2208c13d0ad9 0x23ac510445b84fe 0x2be43ac44718152) (w 0xbc4035447397ba 0xa34166825288f3 0x298a129c2d50afa 0x5b41cb428d85da))))) (q (q (q (q (w 0x1e2c329830d0fde 0x12e41728b450ce2 0x109438c882117e6 0x7ec220878d1202) (w 0x274412488f1105e 0x1e2a186c3b5035a 0xc3451789270b3a 0xc360fd83b5035a)) (q (w 0x109638c86cb0e15 0xbe192802f064d 0x54c41487e50e25 0x1d545d08ba302b6) (w 0x7434644838fd2 0x5fc07280e9010a 0x7860f0839481d3 0x12be175809b0e4d))) (q (q (w 0x18225cc3f507f9 0x13f639f84e38776 0x15b637487d30516 0x20d42bec02d0c49) (w 0x11a4074458d845e 0x28840a08061012e 0x163419586450be2 0x1f4c145833f14ce)) (q (w 0xb9425787130dd2 0xe241678bed05d2 0x100c346458d85ce 0xecc1de843f035a) (w 0x504030809708d2 0x25bc32285f11442 0x1c4c37487d30b1a 0xe241678bed095e)))) (q (q (q (w 0x192c1c982550de6 0x25bc11c8095110a 0x95637487d303c2 0x97c2c6c0390141) (w 0xba417382550bc6 0x192c0a083930472 0x78432288850be2 0x1f4c3be883512de)) (q (w 0x3a437942558dd2 0x25c05084690072 0x1df4510814100c2 0x20d429c857c81d3) (w 0x1904354832b0102 0xbb42f180e90c1a 0x20d417282e917da 0x1ba414582cf0efa))) (q (q (w 0xcfc19e84af0e26 0x9541a1838914ce 0x83c2e740e98fa6 0x2c0004389868e) (w 0x601580d500ba 0xf240058491074d 0x35406984bd0982 0xac31c85ff116e)) (q (w 0x26c0aa82d513de 0x2c080806a8057 0x3540a084bd0982 0x5542ff85f1116e) (w 0x157c4f3400b8136 0x60c14981010922 0x17dc2fc862b059a 0x3402f841b0106)))))))) (q (q (q (q (q (q (q (w 0x55406a80d3079a 0x94c031405d855e 0x4040088491078e 0x1a3c0a084bd0982) (w 0x1742fd860110b6 0x25142da82d7055e 0xac00586c10c72 0xae22a81550136)) (q (w 0x351a02ec2cd0bc5 0x17e06584b5070a 0x1d64178871f1279 0x2ffc4e889470eb6) (w 0x11641ba827d00a2 0x13d44c08ba90eaa 0x25429c85370196 0x55402f837900d7))) (q (q (w 0x9c3f34083896a 0x51c04181910fd2 0x14e429b816d0196 0x55402f806b012a) (w 0xde46454027896a 0x55402f806b004e 0x1d52013c4b50196 0x2f9a02fc6f302b2)) (q (w 0x1552035c30b0622 0xe6c50a80838a5a 0x60e1bc8ba90616 0x197c03780350261) (w 0x9cc5a7808f004a 0x2ea40a381830746 0xb7a012c3791696 0x2d3c0478b4d0032)))) (q (q (q (w 0x20a037c3a304e6 0x9403788d10736 0xde45d481471696 0xeec591801e804b) (w 0xcec2e586c9125a 0x1d6c4a385230746 0x181c4e783110626 0x1d0c145802504f2)) (q (w 0x1440a389810ea6 0xde45d4837306ea 0x961bb80950a72 0x25429c86bd0de1) (w 0xd7c5f3406f86ee 0x13c44d5418386c6 0x2eec56942538a9a 0x51c1d1827304a6))) (q (q (w 0x1aa0c1c18306ea 0x1bc0c1839b0106 0x17c01281590de2 0x2545d485370a72) (w 0x12d41bb837906e6 0xc9411d8094804b 0x941bc8a3e80bf 0x1ae1c28896804b)) (q (w 0x17ba037c2a30011 0x133c2698c1107ea 0x1bc41df806e8307 0x51c03580950a72) (w 0x59444b80271056 0x592035c4b5004a 0x1dac0a388970f36 0x1a2c3f3406f877e))))) (q (q (q (q (w 0x2cc056876a82cb 0x1ac0b7816500de 0x12d4012882b112e 0x134c54e406b804e) (w 0x2ce1df868c80df 0xe1404a8537011a 0x1cdc350885682cb 0x19fc2248ab70be6)) (q (w 0xfd41458c750cee 0xe7428284f116fa 0xdfc0bb84c901da 0x840eb8423015a) (w 0xe0c028822319d2 0x9c4158147070a 0xeec1fd83bf096a 0x5ca0b7c06b02ca))) (q (q (w 0x22340d040ad815a 0x31146358c09119e 0x6ac0d2819f107e 0x2b43b581af0eea) (w 0xfec0b78bdb06fe 0x5941c283bf0776 0x20ac03581470706 0x32520b2c4b5004e)) (q (w 0x13843aa416f877e 0x5be0b2816e82ef 0x75e3e1815b0e85 0x88e3ad815b0fdd) (w 0x4ee019836b0275 0x31fc25a8d1b112d 0x19b2129c269028e 0x23245d242798926)))) (q (q (q (w 0x34843dd42938652 0x12342ee871e8547 0xb7e2758562855f 0xbc41cdc09b13dd) (w 0x228c253439d8516 0x1e8c5ae43a792de 0xc1c61443cd86d2 0x40c3e142ff85fe)) (q (w 0x98444b43078fbe 0x2440d6426184c6 0x106e60a874284c7 0xd2216ec45d05b9) (w 0xddc1a4c0950a72 0x50c3864423804e 0x14e41dd882688ab 0x30f462d44c1812a))) (q (q (w 0xddc26044c98746 0x108e35f842309c3 0x47a275c4d315a5 0xde40a384231156) (w 0x2ea409389e0823f 0x321408fc379023e 0x2ec0d54127828e 0x6ac02780e08357)) (q (w 0x62c01083111902 0x13e0a3811f04ee 0xe8c66e80dd00a9 0x21409d800681c3) (w 0xd9c1d1830b01c2 0xd7c1b1878a8277 0xcc03480e08357 0xe8c185878b04ef)))))) (q (q (q (q (q (w 0x47c027813b0356 0x9dc614413b828e 0x108e62083a30616 0xc2c2a8836304ed) (w 0x4ec21184930992 0x13c0a3811f024e 0xddc02f413b891a 0x4fc31d85f305b2)) (q (w 0xa2c33189550da6 0x10fa02fc37500a2 0x324c02b807701be 0x2c404280070066) (w 0x10fc12387c681bf 0x15a09fc3b119ba 0x4fc06e80e1025e 0x141d1830b01be))) (q (q (w 0x47c1d1830b01be 0x252002c04f028e 0xa2c4828377047e 0x102c54e40578206) (w 0x2e041ba809700ae 0x19243ae40579346 0x23142f986c912de 0x40c5c08cbd0cfe)) (q (w 0x17c2ba40dd9346 0x10fc2348c25107e 0x154402b80dd07de 0xaec0d58b811346) (w 0xd8c5a5890f1882 0x1419d836706be 0x47c1ba80510276 0x161b9804f024e)))) (q (q (q (w 0x1a2027c0bb13fd 0x3204072804b1112 0x13c0d7808f0162 0x30da025c30b011e) (w 0x47c025804f8a6e 0x141358095028e 0x12c1af804e8097 0x16002826b012a)) (q (w 0x25c450a814f0aa1 0x49c0a784e08097 0x14dc0418732809f 0x9c40278377012a) (w 0x1408f818b0096 0x20c3aa404f824e 0x9c41bb80950a6e 0x47c0c5804b009e))) (q (q (w 0x158a027c005024e 0x1d644a38663116a 0x11a42788aea80af 0x148426784d500ae) (w 0xddc4c040578516 0x106c251805700bf 0xd4c10d822916be 0x47c1ba805106ca)) (q (w 0x49c3a6804f0676 0xaea02bc0050e36 0x19c0758ab30112 0x311461684d480cf) (w 0xddc02f80e300d3 0x15c50a837306e2 0x58c02bc04f000a 0xdc2041c127000a))))) (q (q (q (q (w 0x20c1bb837300d2 0x13c09380050096 0x8a413885548113 0x9ea044c04f0112) (w 0x22402b8005029e 0x15e093808901ea 0x9f402782290aa9 0xec403340838106)) (q (w 0x12c1b880210622 0x13c02b83730106 0x1408f8375028e 0xeec5b2404b824e) (w 0xb2416386110aae 0xc2c13e83a30366 0x12e0258147023e 0x13043aa814f0e65))) (q (q (w 0x49c1bb80950a6e 0x25fa002c04b000a 0x944b5404b88d2 0x49c0028377012a) (w 0x6940d189a6800b 0x121c54785e0809f 0x161bc800480af 0x19e16d8bef0541)) (q (w 0x1f2a041ca57104d 0x1afc0a8408983ae 0x1afc661408f9986 0x88c41740bb89ea) (w 0x26cc49181ac81bb 0x1dc0028191016e 0x2dc0a381450222 0x130203bc0050322)))) (q (q (q (w 0x9c41540df870a 0x37e06f8005016e 0x37c1dd8173081d 0x1dda06fc077077a) (w 0x322c05b83bd0f36 0x20ea070c147000a 0xef40a380e10f36 0x37c0028c8b016e)) (q (w 0x51c455407780ee 0x5dc414407780ee 0x10042c7857281bf 0x544642889681c3) (w 0x25207ac005028e 0x14e4241811184a2 0x32c404180f50a6a 0x2ec1d8800500ee))) (q (q (w 0x1de03b800501ea 0x14205dc9c30fd9 0x1da07ac0950702 0x99c04a40778776) (w 0x49e1378094823f 0xcc1ac82fb03a5 0x13d403b83bd028e 0xce0028897020e)) (q (w 0x6b400382970439 0x2c404282470042 0x74c1d8894b021a 0x13d408388970066) (w 0x1dc1de8005028e 0x84065808e8043 0xafc0a14005800a 0x1dc1bf8021000a))))))) (q (q (q (q (q (q (w 0x860d7804e800b 0x31f2019c315177d 0xa1421c404f86ee 0x236c56d4077893e) (w 0x23b4510408f8152 0xea427681ca8197 0x16d41e4800d03d6 0x1ae406a80d91236)) (q (w 0x23bc300863b0d0a 0x27c08d88f90ce2 0x2f2406a412f85e2 0x4fe1c080da8277) (w 0x50e4488b9b1779 0x7920a7c501103d 0x3fc32986130c02 0x58e35388750d1e))) (q (q (w 0x276a0b9c8b319fd 0x45401541778206 0x1d943e682270e86 0x40c2ea41158f52) (w 0x62e3d887a90e82 0x21ac5b641a585e2 0x219c081860f0292 0x2604117812e8357)) (q (w 0x69408a81ab0e9e 0x11e208ac01f0316 0x35416b84bd001a 0x3fc300863b0d0a) (w 0x27cc57a867111de 0x1d4363400d9102 0x408b84bc80eb 0x184c300868501a6)))) (q (q (q (w 0x27cc006867111de 0x1f22000c2f11102 0x12ea006c46b187e 0xa3421b40d38926) (w 0x45e435863711d2 0x4be3e482790fb1 0x62e1fa8493197d 0xbac4e0810103c9)) (q (w 0x1f3432986130c02 0x19c43d487c30eca 0x69604e85011376 0x17fc2f8864b03c9) (w 0x27bc31c88db01fe 0x1f24175828b1732 0x1dcc40a87df0f62 0x2efa0d2c09d034a))) (q (q (w 0x1f2a0e5cbf308f6 0x21cc40941d7825e 0x2e641c5885e83cb 0x192c04782e283d7) (w 0xa2c34e8aef03c2 0x45c0a7421b8686 0x53e474865b11d2 0x40c41e83a9100d)) (q (w 0x112422380a907ea 0x88e1ed88f71762 0x2bba114c48d100d 0x194c31d85f303d6) (w 0x91e5458a1483d7 0x34a133c0a91a55 0x2a40c5426b8892 0x23dc22485130eb2))))) (q (q (q (q (w 0x112463b8c6c84e3 0x2f74061875484ef 0x183213cc7450eb2 0x2a44dd427b8f3e) (w 0x1f0444887d8851b 0x229439042979042 0x131a15dc0b50f62 0x2d439042bf8952)) (q (w 0xb1e1a18337074e 0x201a164c57b0d55 0x6aa16dc42d1636 0x2a428e87370892) (w 0x207c176826485e3 0x1f5a17dc7b10e56 0x274a185c7a9044e 0x1e4c4484311892a))) (q (q (w 0x10e21acc49306a7 0xbb41a1853107b2 0x16541b4807e86bf 0xd96137855486c7) (w 0xe541c9825d10a9 0xd7e224835e86e3 0x12a21c2c48d14b9 0xd041d3438b8a1e)) (q (w 0xf2629585ec8747 0xdac1ca82f3107d 0xbce1e4833b06d2 0xf6657d896d1701) (w 0x1efc42b834312dd 0x80438543db8fda 0x1f7c09e85bb02a6 0x108e1a183a6881f)))) (q (q (q (w 0x52221bc2010e49 0x210461987190136 0x136421e8b028873 0x134c0a484411656) (w 0x1820a4c841105e 0x10f604b80a909b2 0x40c21e81cf0291 0x1cc064414985da)) (q (w 0x1ce07580e5003a 0x32609e840f1871 0x1c0a207c31b0989 0x1aba234c6e31162) (w 0x1584124846b8d8a 0xf642bc833b0c0e 0x12342d189630bba 0x1f0c3e58c6f0976))) (q (q (w 0x1841fa84cf0a56 0x11ee224867688f3 0x2adc243c4f11151 0x8042e9449f8702) (w 0x13e44bc83968947 0x31bc08b82150c9e 0x85603080a90fae 0x69430784a30e05)) (q (w 0x8542888441022e 0xeec03083f50152 0x1f0c3eb87a90cae 0x2a41fe4117893e) (w 0x352210ac3f50f7e 0x23dc224828b05da 0x40c09e867707fb 0x112414644a387ea)))))) (q (q (q (q (q (w 0x128c3d587e10983 0xa341474215842a 0x18410a85110882 0x45e24f81170776) (w 0x1843e58c6f01a5 0x2f5452d8c3e842b 0x1c8c10a82010e06 0xeec03083f516f2)) (q (w 0x1f643eb857b027a 0x215a10ac1170f86 0x11ea263c7ed1992 0x307a264c3f50206) (w 0x20bc38c88b10cca 0x10da270c13d1992 0x1f843f78705066e 0xfd451284c909c2))) (q (q (w 0x131c08183bb00c2 0x138a21bc117042a 0xf6c32285f11122 0x1cfa263c1030f7e) (w 0xb1c3e0828b05da 0x128e1fa81030946 0x128c3d581430fdd 0x85426383bb00c2)) (q (w 0x268a08bc117086e 0x1e8a0a1cafb1692 0x9a42ab4215876a 0x8540a184378a12) (w 0x144439781928287 0x9440a1822711ea 0xeec14a83870f52 0x50e08b813d0fae)))) (q (q (q (w 0x291a113c1170529 0x2a44e944a38536 0x1ecc47b89e48993 0x50c24689290992) (w 0x138611383bb00c2 0x192c180849505e1 0xbc644884c910b6 0x23dc390849513c9)) (q (w 0xbc603082f10f66 0x144422089f3051d 0x1840a1810305e2 0xbc608b82270776) (w 0xbc41e68afb10b1 0xeec27083b5086e 0x45c113813d070e 0x112428887e085e3))) (q (q (w 0x1eac3f689f30882 0x89c1dd806105e2 0x5aa0a1c1430206 0x68414e82278efe) (w 0x33fa14ec4d3077e 0x1c0a178c7cb18de 0x27438243018532 0x13c608b829c89c3)) (q (w 0x19d460281e70bc9 0x18ec435834f072e 0x14c407e85850ca6 0x27cc532868f0d12) (w 0x1f2c63782f10926 0x1f5c3b287cd00c2 0x10b425681ec83cf 0x14c6477811a8a13))))) (q (q (q (q (w 0x142410087030532 0x1ea432b80a903ce 0x45c3e187d70fb2 0x45e27880610286) (w 0x52642b81490f81 0x153628989f30f81 0x1efc1628cf31121 0x231c67f455f8206)) (q (w 0x40c47b87b30926 0x15d605481ce8ae7 0x15342af857305da 0xd643f0455f8206) (w 0x157c3d587ef0fda 0x157e100871886b3 0xbb405482990a12 0x215c14b87c110b6))) (q (q (w 0x161619887208ae7 0x8045c24591816a 0x73c176841701ce 0x164444880a90c1a) (w 0x1c122c8c1030ae6 0x2e7c39282010236 0x1834307890b11d2 0x1eac3f787ed1122)) (q (w 0x1840a183590b22 0x45e1dd811709e2 0x16ba0a1c49f0529 0x92427c8aef10da) (w 0xa562bd85550a9e 0x21ac57789d70b5d 0x172c36986cf0ca6 0x15ec1a182950a46)))) (q (q (q (w 0xeec0308bb1052b 0x2b121acc7c9103e 0xa54227870b1162 0x207c1dd806106b2) (w 0x20841c080950f92 0x45c3ef8143053a 0x24fc1e382048287 0x1dcc4098bb1180a)) (q (w 0x1c2a102c81f05da 0xcfc10282010532 0x192c35c84a7072e 0x19d431c88db116e) (w 0x139c1dd806105f6 0x1f7c40f82ed0a7a 0x1f240a187b10516 0x10dc6144205822e))) (q (q (w 0x18417d82151692 0x4f40f983870776 0x50c3d887df0f92 0xffa10ac205022e) (w 0x3ec00882e30cce 0x1845e08a211766 0x216c46d88ef0776 0x8544108c4d0c96)) (q (w 0x50c3d882ed040a 0x1dcc3e487df103e 0xf6455b40fb822e 0x2fd401b81178a56) (w 0xe04208814711ea 0x50e07d813d0dde 0x81604482010e05 0xc7446284991749))))))))) (q (q (q (q (q (q (q (q (w 0x13e436a893b0d72 0x82429682750aa6 0x39417282fd000e 0x14f4220844d088a) (w 0x21433b80af0af6 0xfd41df814703a6 0x13d40e8800507f6 0x3741a18bd901ba)) (q (w 0x8561008c5e800f 0x50c1028103000e 0x324002814702a6 0x3ec208813d0dde) (w 0x23d423d87e0800f 0x141fd83f5028e 0xe240f441438fda 0xa1c2f985b30b5e))) (q (q (w 0x15c33f86b90d92 0x124c2248ba50d3e 0xfec1fa849d0fc2 0x15ec3f18769000a) (w 0x1c142468a6883d3 0x1fbc0f482010996 0xc1c3e187ed0286 0x141fd8147000e)) (q (w 0x3ec20882cf0192 0x2d2457d8550800f 0x51c47a8bf5006e 0x1e003829c8287) (w 0xdc5a48afb1615 0x7a60a388f517ea 0x794102c02918e9 0x51c47a808917b2)))) (q (q (q (w 0x1c028813d0192 0x3ec0ad800507f6 0x7941a182c884eb 0x4f40448bd901ba) (w 0xa1e0ad800507f6 0x1c0c14ec48d15e5 0xa1c45884cb0176 0xfec0a3815304ea)) (q (w 0x4f437780c9000a 0x2ee07d800700a2 0xc1c3e182050fd9 0x1c02880c90176) (w 0x1e07d800507f6 0x1dec3bf829b0265 0x6845be808502d6 0x13d405dc3bf09a6))) (q (q (w 0x4ce1528143028e 0x4ca0a1c8b118bd 0x1bbc003814302b6 0x3ec09e8147000a) (w 0x4cc0f480ba8267 0x1c152814309ea 0x3ec0a380050dde 0xeec6374007827a)) (q (w 0x1c57287d28177 0x184636878281f7 0x138a099c1030776 0x2b9409941438892) (w 0x206a07dc0fb000e 0x3ee00380fb15ca 0x3ec572810b0165 0x2fb42b640fb800e))))) (q (q (q (q (w 0x42e07d80070f76 0x1f5c32b80c30f95 0x163443341338176 0x178c04086af0c26) (w 0xba427e41e98516 0x78419f833d03d2 0xa2c08184e704ba 0x34dc168822283d3)) (q (w 0x20b403083f5051a 0x139c1dd87bf0516 0x88e07d810b0266 0xeec03088f70f05) (w 0x1eca13ac10305da 0x1841fe828d0186 0x40c11182750776 0x3ec09e810b0266))) (q (q (w 0x9d62c984e28447 0x207c40d88130f62 0x88e07d80070446 0x1f5c3c2883d03d1) (w 0xe844f741e98f7e 0x7a437b81bb042e 0x131c081828b0b8a 0x10ea0f4c7d70f7e)) (q (w 0xeec03083f50152 0x9741cb864b11de 0x10b42468a54850f 0xfd405484710d66) (w 0xa1c37183bb00c2 0x88c08587a90cae 0x231463a428781f6 0x184553829b8c96)))) (q (q (q (w 0x2d412e83bb0e42 0x40c0f482ed10aa 0x97414d85688593 0x40c05a86e10e42) (w 0xb241dd806118ce 0x6ec3e0429b8206 0x19dc23882c71272 0xa6c1dd806107ea)) (q (w 0x42c0f482870206 0x2e62085c22301f6 0x192c1dd88db1782 0x1ec440d825d072e) (w 0x61c46c870a83d3 0xeec03082fb0ad6 0x1ec417681e90dd6 0x88c08587c9103e))) (q (q (w 0x20a2085c00701f6 0x88e0ad81e995ca 0x88c02880290915 0x2f6461c81e507ea) (w 0xfec003813d0112 0xa6085800502b6 0x19dc22083b5057d 0xfd43d784690206)) (q (w 0x55c1fd8147027a 0x42c0028153029a 0x22c438541578052 0x54c01481571072) (w 0x11f2014c13d0216 0x224439f860d0b5a 0xa2c1dd8061051a 0xc1c3ef827f0f56)))))) (q (q (q (q (q (w 0x814028410b8f86 0x42c00283fb01f6 0xc1c3e187ed0fd2 0xa600380290fbe) (w 0x2b9437480170165 0x1f4a059c029000e 0x6dc05980070266 0x136463640fb8052)) (q (w 0x2a7421e840b0356 0x5c41487bb17da 0x6dc0598007109e 0x3ec081802909a6) (w 0x4ce05884d88217 0x26b419f85eb0509 0x1c5437b83710922 0x55e4168785107a))) (q (q (w 0x2140bf894101d5 0xd0c1a081490a3a 0x3ae20b82e516fa 0x2140bf80730aed) (w 0xc44193851d0502 0x1840ab890101d6 0xba417384170266 0x40c003813d05ca)) (q (w 0x183432081b7105a 0x219c42d86850c96 0x1efc21e83bf0d26 0x134c08580fb0166) (w 0x1dfc0d641498052 0x27bc0df82811576 0x1efc21e814911ce 0x40c01480b309a6)))) (q (q (q (w 0x2c3c1b8414981f6 0x1a3c01c8653059a 0x1d843da86e1135a 0x24fc44c88868073) (w 0x1c820abc54904ae 0x3ac0ab895d155a 0x5dc04b80a70072 0x16403088f7051e)) (q (w 0xbdc3da87630266 0xbb420b88fd05ea 0x40c05981b705ca 0xefc0a4810b01f6) (w 0x23dc06140398052 0x21ac1f640a78f66 0x6fc3078281161a 0x10f447388910e7e))) (q (q (w 0x18408184d3014e 0x42c0a483bb0072 0x2cc01481b701f6 0x6dc13a88128073) (w 0xe43d8881f1036 0xe601480070166 0x5da053c00708b6 0x1f841dd80610892)) (q (w 0x1f7c01481b7087a 0x29c3d587ed0f86 0x98c0fb40398072 0x24042698b0d1576) (w 0x1c0db81e8814f 0x2ce01c815b0052 0x134c58b84a310b1 0x95c141857c81d7))))) (q (q (q (q (w 0x2b2444e86cb0652 0x192c07580dd0686 0x2ecc31a88db0c82 0x29c0e981bf039a) (w 0x23f429b8095077e 0x30e441481e51046 0x6dc27a808917b2 0x4f41528147000e)) (q (w 0x2cc028815b0052 0x2ce01c800507f6 0xed4438881d0455 0x29c0e680eb048a) (w 0x14dc0b78095010a 0x6dc26984f50fc2 0xa409e82a5028e 0x1405980070fd2))) (q (q (w 0x14ac2eb40078072 0x1c5c10087368053 0x8c55182668073 0x192c07f88db011e) (w 0x23e145839503c2 0x1222053c3bf0eed 0x2ce3e4842d0b46 0x135455b821f12b1)) (q (w 0xeac4c740eb800e 0x25cc51d848d0052 0x7f4081832b0c8a 0xa2c26a852b12b2) (w 0xcac0e1857c8053 0x3ee46d88851136 0x42e075800718ad 0x40c1a288150bc5)))) (q (q (q (w 0x320c20181ac8267 0x5261de83b3087e 0x25c1ce87130762 0x16e408182ed13de) (w 0x11040a441578516 0x18404b81570186 0xa2c17684c113de 0x40c4228381026e)) (q (w 0x42c63c8c690b72 0x178a061c0eb000e 0x244465e40eb868a 0x221446288fb0d96) (w 0x42e1a1864b0c9a 0x40c1c0811d07b5 0x2543eb881f0b42 0x47600388490a72))) (q (q (w 0x1a244358a4d0b61 0x17241be8523097e 0x19ec22984510a7a 0xf9412f41498926) (w 0x12fc2d884ff060a 0x1b4436788b710d6 0x14e429e82490292 0x526249867b08a2)) (q (w 0x23ec45b837d097d 0x5241cb864d0ca2 0xd2c1a7845108a6 0xe0432b89330cf6) (w 0x1d943e6853d0926 0x1f4429c80950af6 0x47400387d90f92 0x77c2be41498186))))))) (q (q (q (q (q (q (w 0x18ec2f9889b16c2 0xe9c19f833d0516 0x55c33f8a3a82af 0xe5c07d864a82ef) (w 0x94437c40fb85da 0x114c11981a904b2 0x124424783050b6a 0x3ec0ab81770d86)) (q (w 0xbb41d3833d067e 0x2541c087c10516 0x311c42087890a72 0x47400388211096) (w 0x248207dc1490186 0x9341de806104d6 0x247417b862482af 0x24cc3da802d0416))) (q (q (w 0x147c211863f0216 0xd0c2bd81030926 0x192c27685b6805b 0x1ec41768c4d03e2) (w 0x5de1a1857b1032 0x5dc016c94f0059 0x47400380fb02ae 0x1eca07dc1490186)) (q (w 0x794211811d8702 0x1f2c061882f105a 0x3ec4138539012a 0x27dc2dc40fb800e) (w 0x1c1de824c8293 0x55c01685b882af 0xd0c0a4844900c2 0x338c0038c790af6)))) (q (q (q (w 0x30c07d800718ae 0x2540f8811c805b 0x33dc2bd84fb0686 0x20b44138829105e) (w 0x1c07d802d0f96 0x1e04165402d8186 0x215c061c007005a 0x1c4207dc00718f2)) (q (w 0x2e6208ec7310402 0xe043e041498742 0x1f6446d814902af 0xecc3ca41498402) (w 0xa6467380610882 0x80438c82f90292 0xe9c0ab41498a7a 0x524256873901de))) (q (q (w 0x1f644258539012a 0xb407d80070186 0x5265fe87308187 0xe0438984af0f75) (w 0x211462b88950402 0x5de643813682af 0x5fe62b8103073a 0x55c29a81490e21)) (q (w 0x5da0a4cc570682 0x40c0bf8149074e 0x30c6718c570b72 0x30e07d802d000e) (w 0x25438b87ad101d 0x2214537881e81f7 0x193447d864b118a 0x1f5c07d80c28293))))) (q (q (q (q (w 0x3ee00388490a72 0x173c36986090085 0x148c39784c5091a 0x52455382490aaa) (w 0x22c439b86f701de 0x1f5c1a180fb0402 0x182021c02d0186 0x17244cf848d1066)) (q (w 0x193432788fb10d6 0x18452d800c81f7 0x23ec2e4848d1066 0x16c436186bb0c26) (w 0xe5c124855709f2 0x1c0c421852301f6 0x362bd85c517aa 0xfd403080bd08cd))) (q (q (w 0x195c3e48b7907de 0x2f610087230af6 0x210c07dc5231261 0x3410084ad017a) (w 0x15ec01685c5027a 0x85a006c0c30086 0x152a05ec2f90c16 0xd0c2bd80bd12fa)) (q (w 0x5264f88294817b 0x23ec2e68157891a 0xd0c2bd8aef0c9a 0x10ac384851682ef) (w 0x7642598b2f012e 0x148c2e586d30c26 0x15540a485570882 0xd0c2bd85c5052a)))) (q (q (q (w 0x2f40bb824905ca 0x1c01680c3001a 0x55c49941498086 0x2f4100814902af) (w 0x10c2bd800d0686 0x36061802d000e 0x14a2021c46300c1 0xe0409b40bd8efa)) (q (w 0x5264228c7905da 0x1a0408180ef0949 0xf2c18e8179041e 0x221443585b10a7e) (w 0x192c32784db07c2 0x2bb449989310826 0x315c1a181490a96 0x30c0068c790af6))) (q (q (w 0x36003802d096a 0x2adc3ef802919c1 0x1fbc3e1800709aa 0x1c0068d15001a) (w 0xb600683068053 0x30e306890b13c5 0x3be1d28441087d 0xc720a4c8690d09)) (q (w 0x12f41ee8177878a 0x25c0778149097e 0xfbc1f980c30282 0xa2c4aa8057068e) (w 0x9ac03083810f56 0x14d42bd87c30926 0x1f7c3f38539012a 0x343f68029005a)))))) (q (q (q (q (q (w 0xecc254402d800e 0xfd403080c39066 0x23ec53785610e4a 0x1f0c320890b0d52) (w 0x182077c7ed0af6 0x5261f783f508ce 0x25c0a489e90915 0x15ec077860d0282)) (q (w 0x1f8418387ed0052 0x28ea077c00d005a 0x16bc22084c5091a 0x1834307890b10d6) (w 0x33c2d741798af6 0x80443587050b62 0xcdc24587250cf2 0x5e40a080970292))) (q (q (w 0x15ec3e180ef09d2 0xc1c3f387ed0052 0x34003802d0fc2 0x226a006c00d0fbe) (w 0x47441340298386 0x33e22f8916805b 0x25c04d80610e06 0x192c42d81411442)) (q (w 0xaa077c7a9136e 0x1f343818c310232 0x6b208cc7d70eca 0x4761d98781086a) (w 0x52629584c31151 0x20ca0bcc3650129 0x1b2c4168281070a 0x219c30686410942)))) (q (q (q (w 0x20b20bfc1030686 0x1f1c3e741ab8f4a 0xef41d981ab1066 0x1f5c40f817f012e) (w 0x2c44ec8ac68357 0x80418040b1880e 0xbbc23b82d4839b 0x18c01485e283bf)) (q (w 0x3f40ef80a50142 0x26941ca40298202 0x137426d85ca80c7 0x2ffc13489a28143) (w 0xe04077842d06c6 0x315c3eb800d12f6 0x1c3e88539012a 0xef40588766814b))) (q (q (w 0x3be45b8cff0882 0xe4c48e834f0051 0x1c0a014c6510c72 0x1d943e6802b01de) (w 0x14e404a83810f52 0x1f5c06187cb0fa2 0x80408d87028057 0x22dc015806105e2)) (q (w 0x10b420c80290cde 0x1ea43b287cd0f92 0x1f4429c80950702 0x77a014c0ed0fae) (w 0x183c1a780650c6e 0x5040f689ef100e 0x1c8c37383928057 0x33a032c7d9095a))))) (q (q (q (q (w 0x124c01580ef812e 0x1f5c3b287cd0232 0xac06187ca8057 0x288442d81cc8057) (w 0x194015806103ce 0xe0432b80290f52 0x315c3e88539012a 0x3405287d90fae)) (q (w 0x472014c7c9000e 0x84c4ee802b812e 0x40c3c2883d1712 0x20fa052c82d103e) (w 0x147408cc36303ea 0x84c449411b814a 0x20b408d8b8900c2 0x40c3df8785107a))) (q (q (w 0x994030411b903e 0xb2c3df80a50236 0x2b843c081190e6e 0x31e429c80950702) (w 0x263a052c84910ae 0x14ac413824d076e 0x321c1c080950a72 0xf3c295898e8233)) (q (w 0x46415a8c87098a 0x2a9c02384be8233 0x1254073864d0d0e 0xd8c0fa8c088237) (w 0x1ec408d851d023b 0xbb447e88551406 0xa408c825112f6 0x30a20e6c007001a)))) (q (q (q (w 0x10b41b18bff04d2 0x46c39041df8206 0xac0a0411b8dc2 0x216c32589ae8057) (w 0xa40e681df0056 0x46a015c97b001a 0xbb447e87b1023a 0x26da08ec52b06ca)) (q (w 0x4741cf87b3176a 0xa408c852b03be 0x184003897b001a 0x46409e83870056) (w 0xf540d6402b800e 0x14ac46682cb1152 0x34003802b023b 0x225429a89188057))) (q (q (w 0xa045598916839b 0xe4c3258885064e 0x7341b6891683bf 0xbb408181df0676) (w 0x164c03a41cd826e 0x31a40e6806104ee 0x4dc00680a5027a 0x1d60148103000e)) (q (w 0x17742ed872901e1 0x3c615a81df0676 0x183c19d886b0c59 0x1840548a2103da) (w 0xbb403a82b501e2 0xac2dc81370206 0x3401480a50232 0x27542c4402b800e)))))))) (q (q (q (q (q (w 0x162c12485eb0d6a 0x216c435864b072e 0x50203ac2ed0c1e 0x1d2077cc4701de) (w 0x192c1c9833d067e 0x94437c80ef10b6 0x1f0417687891082 0x214429c80950702)) (q (w 0x18203ac84b0a6a 0x20bc21c80750a9a 0x1f041768821188e 0x212c29c80950702) (w 0xe8428440ef814a 0x15cc03080c300ea 0xe043e082ed01de 0x14d429c8851012a))) (q (q (w 0xa4052802b1096 0x23ca015c007001a 0x1efc04b864d019e 0x1c0d5817f0942) (w 0x34014802b0686 0x13243df4075903e 0x25403a80610702 0x207c41682c50a72)) (q (w 0xac2e280071092 0x82c12f40758052 0x12fc2d680470c7e 0x19343438aef19fe) (w 0x1ed43b084930942 0xbb417a8a030f62 0x12fa052c34305ee 0x114c228834d0422)))) (q (q (q (w 0xec27682e31466 0x192c46d885b05ae 0x23ec0508651116e 0x3be1a18aed0c9a) (w 0x3c604b80cf1799 0x25412886eb01de 0x12843d887731032 0x14f40528aed0c9a)) (q (w 0x3be1a1813d0172 0x128407780f103d9 0xd0c0528aed0c9a 0x29629e813d0172) (w 0x332c04b80cf08a9 0x7943d988fd039e 0x1d41c080a51026 0xac05c80950686))) (q (q (w 0x3409e80070052 0x3134250864c814b 0x1ec424989e481df 0xd7a078c44905da) (w 0x3c40b987b11782 0x23f42ba40f18892 0xe0407888130f66 0xac05c809500ea)) (q (w 0x18409e80070052 0xcc439b4075814a 0x40c66587170402 0x2961a1881f0f7e) (w 0xb84078c51b131d 0x30c41983b30966 0xbb410085848187 0x5a43904119842e))))) (q (q (q (q (w 0x193423680a90402 0x4f408c8aed039e 0x192c298870a8233 0x1ec417d8c4d0402) (w 0x29406180610232 0x2542e2800d0702 0x1c014802b0172 0x4da03ac075027a)) (q (w 0xd0c634838101de 0xa401580b9012a 0x1d463c85b9027a 0x182052c00d000e) (w 0x25c05483a1019e 0xe0409b82ed039e 0x1d42dc8c79014a 0x1c09e80b9012a))) (q (q (w 0xa60158029001a 0xa400381490fdd 0x1d624989d28057 0x25c04d80cf0e09) (w 0xd4c03040a580ea 0x2541c087ab014a 0x1f9c3e184930a72 0x11044f940a58fbe)) (q (w 0x242c244848d098a 0x1843d588910c1a 0x14e404a80c30702 0xac2e280a50fc2) (w 0x1c3f387ed0f86 0x3401483070fbe 0x3601480071a2a 0x9bc02a8d3d1801)))) (q (q (q (w 0x225c29c8c69012a 0x1c09e808309ea 0x340ad8005028e 0x211c4588bc28053) (w 0x200c389402b827a 0x1bba052c14702a2 0x294077c13d1162 0xac29a8539012a)) (q (w 0x54c003813d0052 0x4443774029801a 0xa43f38d150a72 0x3609e8007001a) (w 0x6b2014c9271019 0x96c1cb402b8b32 0x28b40d640a585d2 0x311410c8bfe8233))) (q (w 0x1194516416992b2 0x15e407d8b3c82ff 0x28bc0da834305ca 0x3ee14787c1177e) (w 0x1d7a099c3470265 0x1ab8b1e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1349331213576586159108472994733549093354938390),(2,1761313),(3,1117019714067316767),(4,80274013601808),(5,71281879755114352782148243267682295833),(6,136352328269855),(7,5111781306086415294320222111416352),(10,69521204585161303841251476),(11,1080944732324888602),(13,16711606407),(15,14362787926),(16,1135043455338201202),(17,1823976541990764550),(18,106112536551457),(19,6509830169),(20,1121528813870317682),(21,139104933028040),(22,1035883995830911000),(23,1414163272303001611),(24,1121530463137849560),(25,9187564043225643098265),(27,9335137991967364071457),(28,1117016410699300888),(33,1013429225653477462),(37,1139547609352282265),(38,1117019715275235442),(39,1581159),(40,12214255649),(41,1121520014421336178),(43,309521584070553929409513275418),(45,1139547609687883890),(46,247603725516224686323537100806),(47,106113476214814),(48,14362820694),(49,8194885791725961331990504667365408),(50,41874576550429597195917940351878561818),(51,3772978850558844670281758849253512),(52,626470504780315178158366466163),(53,9664471073),(54,34759975013187610776780826),(55,8523341620242357043314),(57,35893496844314223907341769931154948241),(58,37782510941167465194053654),(59,1010262439826583786834803482646),(61,75264192533143952200892568),(62,9335174030106943537182),(63,139104597450940),(64,503638508511097501600358499547805483597858),(65,8486511185786645037089),(67,9335137989766394790032),(68,8265006138415519318049),(69,1121520566324584562),(70,131952066846832),(71,86062534449152447851824828839845156601116689093091346),(74,1425454),(76,76473708761158930228445299),(80,208915598712892),(82,11806425149669825126432),(83,127008626589792),(86,716158662683549841),(88,65289927066291484702695538),(89,12766155807588591550495),(90,123707273224246),(92,69519064361954161272938528),(93,9150625515231645474874),(94,72539681738484405737193512),(95,1040449722094084210),(96,338961118836917881099014718340706852880402),(97,623996742093014360709777539186),(98,1080987615492989040),(99,6715326496793754263686),(100,105559156334623),(101,26599578012706241077526550),(102,1823983689890258962),(103,118207768871026),(104,1139532211961094177),(105,37783175050993312446734368),(107,132506252083360),(108,11437526309087280939033),(109,1040431580085157911),(110,9298167925029865488417),(111,8855446067260836151329),(112,1121514519010885746),(113,131954348638238),(115,229254349152282),(116,4868238853331764740568018046943263),(117,2028387053007461865898507810070534),(119,1013415479542554655),(120,1117025214175928520),(122,3624255521),(124,309514329630138468605683499040),(125,41875732783973080379444531103772622880),(130,14942272559708702466054),(131,1008911880251736097),(132,34712057819312087065533747433459632737751801389090),(133,6510963002542203947807878729392159),(135,2332702436106670095721047907311638),(136,16174424110),(137,9335047882586253582369),(138,20463409355569207762530388957178331443090296086550),(139,5132063720829256202814043997839475),(140,9298280541962477666419),(141,30243101316561056892063108151147495450),(142,1139543212312764530),(143,475423383278327734429534240801),(144,8519206292509740666384859980562462),(145,123709823656089),(146,139104395952316),(147,132503030603822),(148,1139547607271678066),(149,1139547609419415733),(150,100059182383134),(151,5111627768575031486932458081091606),(153,2535452246974826100249069097279494),(155,131956831862838),(156,9150670558377765404786),(157,106690950460167170545598472),(159,1040427731794460695),(161,1040433776624935001),(164,139104865886438),(165,37782510941170765541007391),(167,8539508526081454214167449569779734),(168,864778000075456545),(171,328069588784766946546676218885891290497056),(174,72543851076488917170790424),(175,9335047902377999753249),(176,1843360),(177,9135466939254122107373613117001444179679960571926),(178,1040437077709955105),(179,131956496253042),(180,1139543212044009646),(181,1892564),(183,1040437076837539873),(185,309514329630174497402702463008),(187,33853944740284237334806572),(188,132506990026798),(190,9150598470542459920441),(191,9298280541962410467443),(193,69823841314429697782112278),(194,940931148534666677368243314720),(197,2535585955985303265378411156332566),(200,1008911880117485601),(205,203417369329699),(206,126456319918127),(207,9187564043223227007144),(208,1117025208538022002),(209,12013682822),(210,3894683212606102822827313479278617),(212,14905419600110310195234),(213,1121513417552896114),(214,1736904),(215,12147900550),(219,15503990898),(220,129757540262060),(221,139103321661585),(222,23757373539),(229,5050916748231932676825507436077208),(231,309512515282083774287235506198),(232,8892371075658583056529),(233,8265006123021551845409),(234,126458870366255),(235,5111721873477114556779671809425430),(236,10552375365456609140758),(237,299610809168213914324107051039),(240,284745856294081232413839851546),(241,71946777714161043026866710741162213408),(242,1008908577555079195),(245,71947000857815462659191851700164231190),(246,19647258430245742634549270),(249,139104395567159),(250,16980517033),(252,8301755495981364944926),(253,136905372786861),(256,15100780697),(259,1008889883777048600),(262,1121520015696437393),(263,1414190210337841178),(266,1117016417008615581),(267,1116998272919207993),(269,37361029557394780168056576227783341733437218488351),(270,64987621918987124745617555),(272,767611684168065468537604784168),(274,139104932921528),(275,127008761069682),(276,66796509210442440751923222),(278,76473265746556739791331473),(280,6369444173129812637842476311650351),(281,1824012830304206920),(286,1414162721943183386),(288,34760233285634434651275295),(289,9187564043223361241202),(291,76473450412155310601125918),(295,8892344074953620176926),(297,72844864969728566370246689),(298,4868238853331764740569667314384927),(304,8264938578374802260001),(307,93695994163116321102151711),(309,37783396492990288990232608),(310,27505276271257128777539606),(312,23021416385294900060815467984345680526790976036896),(316,5030631850959625915637973905571870),(317,3200501320853966764643850474150350518963355670),(322,15052993577442018517068),(324,255045873415242229076319330314),(326,284753715345052498620269723679),(327,14564114486),(328,136904298438801),(329,284754017687187867269845041178),(330,596724882332046277840820723744),(331,708177871660881757607999832095),(334,547206071613342436389951037471),(335,102816350781554),(336,837769598330101906),(337,8855274924974552252467),(338,105563720744993),(339,16711950496),(341,71946777681972486200700469567958466566),(342,1837523629186318408),(343,8707872112472136327198),(344,10670751777),(345,114859759342597481028821024),(346,139103657795805),(347,63140865398124028221031242144504447048),(348,1121530462801936498),(349,856722515978014329132726796319),(353,11437229051170372370439),(354,1135043460572577885),(358,1751918947952836614),(365,4543720312064052978145457143537686),(366,1121514519010951282),(367,111829918476949987696984103),(376,7140022266452615480466820164960288),(377,6490997545790706125250589843005472),(383,1121498024323154010),(385,139104932995265),(387,864793387331739675),(389,614085967227491268728290771002),(390,9298280541963483578455),(393,1121528811319795827),(396,15100797081),(397,139103322218696),(398,4132561611054912176172),(399,3449203),(401,30908242676918713102727459530913218592),(406,8486511185786510819361),(408,72842392727663139342254109),(409,8302030238648714027038),(411,37783396492986989851140125),(412,1013431425616298014),(420,118209178173464),(425,2454411750218125035474440857845791),(426,1121528813869981841),(429,1139535512979595432),(433,1139543209023873138),(439,1540350377290588247),(452,114859537981668596111482906),(453,9187564044325758935197),(454,12618009843415447429145),(455,37783396492984790827851801),(461,16926990841650492131721241),(462,299616248301339463385859964953),(463,596758430023459518457370312736),(464,1013393482733314071),(465,299616248522718419313334919194),(467,299616248522722925113529073690),(468,14315123814493904920648),(470,7121289988699447361689),(471,623991298864090029919002026016),(472,14564384921),(481,75262495293066586417733690),(484,1139543212379570333),(486,139101644169373),(489,284755831075917288663650066470),(491,2535600816705977789725482202652727),(495,27381252195),(499,76171514199737919440044079),(509,14362001441),(512,118211795902578),(514,117112149532786),(517,1728663),(519,139103322177736),(525,6862900449929494741025),(526,1139544860908757149),(530,777502512605957499097087991832),(531,6490995069910590485377454237941792),(534,102265050619931),(535,594267438519785069531676008473),(536,1121528813869973618),(542,8523233494260357783575),(556,8486511167094544711713),(557,131954281734208),(560,75264635363109005894017224),(565,1670871199909281824),(566,963870386419859479),(567,106115086336030),(568,3210102794233623863322),(569,41210611604507597074156980532410581022),(572,23112760260770107966189926922060026077131206770720),(575,9150598488137263218840),(576,819754099772031030),(577,1080969474289303585),(579,139104396042467),(591,76473708761180371510812787),(592,1032479775902164654429017956383),(595,11806461178467179749408),(598,1135012671697158205),(600,8357145113593232685493246939848736),(603,517287690242628605853346771535619414253600),(604,34759975013187609233186838),(605,34760196396652087829258272),(616,1139547610426032242),(617,15504007282),(618,15436898419),(619,203424013377637),(620,127008022642802),(623,1013430876934185105),(624,7084234319280879165463),(625,15503671382),(626,16980582641),(629,8560329681782390980722),(631,8783303496237146274366720655712288),(634,1008911880251703329),(640,12618090910408166268950),(641,15053047625036465766440),(644,5111642645316112821856286844117014),(648,139103724904664),(649,9298276029016866521177),(650,623997044287575771271648575603),(652,1117024664621220008),(655,309520072249192106574746091552),(658,1139547058120007795),(665,138554573168812),(669,215511796072494),(673,132506319167534),(674,711654509541597217),(675,132506990256174),(677,309521584070535900715809177632),(680,1008905284121591904),(684,1008892084880891931),(685,68312241745947839861768306),(686,127004197142558),(687,1135030811692597272),(690,13651113095329869389874),(695,8301899611169641209886),(696,134155586650226),(703,16108011567),(707,13724918087124272185396),(709,11806208971389213605905),(711,136905641074802),(722,138553498763357),(723,284753715345052498620337020950),(732,16108011610),(744,15503638614),(752,13651153631026661179442),(753,14315123789751604543522),(757,15089887040847405711394),(760,3514655),(761,3547451),(762,4612172457770786373692),(766,3449113),(769,614090801749844775826272550943),(770,126453501255711),(776,1121530462063755417),(778,6862900447730471485473),(779,711652310518546465),(780,14794739135668052885538),(781,132506990256273),(782,3187043),(783,1134993974026280990),(784,12618392688418651570263),(788,9335174029561080512725),(791,3579439765654531617179110517549393493321203744),(793,56221765596247945306693654),(795,3449143),(797,3547447),(800,3416379),(803,1711498158918041660),(809,3547457),(810,3219811),(811,9150449853955188408377),(815,86871217586206),(817,14020088512500852293692),(822,284755528881373903497283764246),(823,3514711),(825,126453636186214),(826,11437373169657520209951),(827,409875950441480218),(829,36574286124867380446691360),(830,126458870882400),(833,1139534415279685789),(837,1302631),(838,131951194325104),(840,16108011713),(844,8855446079355061403737),(847,1860049874130239575),(848,11585118278274758623261),(849,8486511197880870289497),(850,1085494518957547689),(852,3416435),(857,414381199336292374),(859,11806208973589243494429),(862,132506654875817),(867,131951999467550),(869,94905288935630121780789279),(878,37781108803955435071840278),(879,1121528812863496361),(883,1445724205969809434),(884,1080966172666748955),(886,136905372278830),(890,574471885158684338592804446295),(895,1139547610090487922),(903,15101255830),(910,29318849468124207614500886),(911,1135030262003638302),(915,4868238853331764700034520345468950),(918,16711950553),(919,15101272217),(922,8855256894083166822423),(927,26296202859679909463449626),(936,16711885015),(939,34759975013185410209931293),(942,14020088509750865256508),(945,100065357119542),(947,102264380375098),(949,105562915258432),(950,86441553801710807428620317),(951,1080950781652107311),(954,9798991962),(955,123155101302880),(957,124259646742642),(959,124259109585010),(960,16980517081),(961,517963990832963610),(966,16711884953),(968,5821678020403071053908916688052250),(970,123709555277981),(971,57128644878783260614418486),(972,309514329630174497402702397472),(974,309514329630138468605683433504),(976,37782916774043986778521632),(977,139103053611165),(979,4464548965583463874585),(982,37783174906860529969782809),(990,8458391237142673787398800298926106),(1002,1121528812863496373),(1005,284745856257174233466464870422),(1006,97318390079534),(1013,1139547609016713330),(1021,98967590625448),(1024,309519768837001462063827255318),(1027,27808651527870649867649046),(1032,1581169),(1035,1121528813870047385),(1045,1008911879848075288),(1055,1116991675178483832),(1057,72846488039983529633185824),(1065,711652313672458273),(1068,963869287847886962),(1069,3383583),(1070,37783101264017565484982304),(1072,9150621011629736509529),(1073,921139219441970303187357958226),(1075,10551947470165694996502),(1077,3449209),(1079,136905372786915),(1085,1035930175721955355),(1087,4464580488031405129753),(1088,1540284404713578521),(1089,517964540790104086),(1090,3383611),(1096,86441553801713007995387935),(1099,1008911880251637793),(1101,11437526296992653131814),(1102,11806479192865622130736),(1103,837771247731761298),(1104,139104596893867),(1110,123708548317337),(1111,1139547609688113266),(1112,15100747921),(1115,3514721),(1116,8560329705972183736494),(1119,29319845686869884500394006),(1120,16175079584),(1121,309521584070549411513952895005),(1122,3383643),(1124,2842939),(1125,2580767),(1127,138548264091772),(1129,136904768495769),(1130,136905372631216),(1131,29319845722916825407553568),(1133,3383607),(1135,2629943),(1136,1445686270402805782),(1137,136905372278929),(1138,3210102794234831880214),(1140,3449175),(1143,3383639),(1144,136905372786913),(1146,139104395993248),(1147,9150593984536427307062),(1149,3416445),(1150,9150593972441799458873),(1152,15503925362),(1154,18136064257745605194104854),(1157,3416411),(1161,9335169523761758806131),(1162,1035891143059628115),(1163,1761492),(1167,117269494144196338226946082),(1169,118211795427475),(1172,139103724904669),(1173,15100256345),(1174,3383667),(1175,3039553),(1176,37783211994006760236449824),(1177,37783211921949166198521888),(1178,132506319282349),(1179,15101075609),(1184,626446022704158281875865084041),(1187,9298275992726473170974),(1188,3088755),(1190,1116976274834137143),(1191,37782289463144991374442527),(1196,139104396001450),(1197,1666466560019808306),(1199,864774697379110967),(1200,34758831188952601950732314),(1201,139104597450972),(1202,7084369466306188484638),(1204,86869069389854),(1206,139104060407989),(1207,11585073225236054728730),(1209,3514715),(1210,132506990731465),(1215,1139547609419391129),(1222,11806208971389616259097),(1224,123617277192009961460531234),(1225,864778000343892001),(1228,12765583798204147130397),(1230,5050894460773731803735194545209366),(1233,837768498281513018),(1240,136905573990569),(1242,819734300642893855),(1243,96723400707105666021908512),(1244,9298239943588489093232),(1245,284753715345052498618726211606),(1246,1292586425544015904),(1251,134155922456690),(1253,1121520016703504534),(1256,136905372786864),(1257,3394610769566388969494),(1261,3247018787734728949782),(1265,1558314197057232922),(1267,29319845736440270149648410),(1271,16926990841650492131721238),(1278,1117015863091470423),(1280,15101296673),(1281,837769589873172507),(1282,9335156015712394027224),(1283,309517654397557380915957006361),(1287,1121523315305160857),(1288,188026622509143),(1290,810742502202261534),(1291,131951999377438),(1293,29319845736435870962507807),(1294,65289927304997659861041304),(1296,10551929453568162258970),(1299,1855549574715605080),(1302,9298280541962477576307),(1303,1121530463808970968),(1305,36573843362462369485094944),(1306,121510330515570),(1307,1139547610761625714),(1309,1558296054712459295),(1312,1072108970797933207916078432278),(1316,42041297796418856933272514776873041942),(1320,3763581666092763922438),(1322,123709823361169),(1323,8486367051903113371681),(1324,72846488039968136470396960),(1325,7896044219949998620695),(1327,1022612221130992629449635618845),(1328,1139543212379463849),(1330,36574286124867380379582496),(1332,299616249518986732073845473305),(1337,118761685434451),(1340,9335169523759611019379),(1341,12654984380961251581974),(1343,131956831666206),(1344,19647073926779507122053142),(1345,849303339624973870246088081440),(1348,792356585258722879859044245536),(1349,139104395952309),(1352,9039926976461186752594),(1359,1017931175476478066),(1360,11806353092076122865689),(1362,131956630470770),(1364,1080949679992332315),(1365,16175169737),(1368,132506721984657),(1370,111829918476942290041921591),(1371,76473708761177622731669619),(1372,139104932995288),(1374,309521584070576447957808676896),(1375,11437499272096421175334),(1384,139104932995303),(1385,8560329705972183711912),(1386,777520038599202472565867233302),(1387,1121515068766748853),(1398,11806479192865622130720),(1399,11806479192865622065184),(1400,9187564043226314375342),(1403,1085494517279613073),(1406,139102986281117),(1407,1121523315976298665),(1408,123709554942105),(1410,9187293788211378331784),(1413,864790096045736000),(1414,127558852329586),(1418,616566985867709920896671506464),(1419,139103388950701),(1424,136904768684089),(1425,916150588301731650907580809246),(1427,227055057428562),(1431,138553297805468),(1432,8892141388779454971934),(1435,8892141388778314014750),(1440,1139547610761617589),(1441,131951998918686),(1449,12953460790),(1450,131953609588783),(1454,1139531665427103925),(1457,123709823377553),(1459,126456790499358),(1463,37783396492986988307603485),(1464,1135039062660710570),(1467,1103500670391722134),(1468,37783211917454912755327005),(1469,131953878057007),(1470,127003996086386),(1471,309521584070549423607439925273),(1472,124806650757288),(1473,1121515066619011186),(1475,9150548930945954291766),(1479,103367622207080622914215958),(1480,126453636186159),(1481,1544798451580813362),(1483,126454441320478),(1484,11437499272096421175318),(1485,3039519),(1491,37782326473739374294351901),(1493,1035926881885814886),(1494,837756401773658159),(1496,1117015858930720855),(1497,11437373169657520111647),(1499,11806208974138932191257),(1500,94911671369464737698267180),(1502,916113412467674390415538610231),(1503,1121528813870317752),(1504,963870381855465495),(1505,8486213926217247629345),(1506,856729468851143229779579912251),(1509,215421213946507966182341214239),(1515,837769598262911122),(1516,9150593972440189042721),(1517,1085462628690796689),(1518,9150449851754554531870),(1521,235851418918994),(1522,240186664156269352916145717279),(1525,9150296712869919252510),(1528,76472675473257231524511897),(1530,132506654679185),(1533,1121530462734844057),(1535,16980517040),(1538,113643491624268673533354039),(1541,8855401009271242760281),(1542,65289853400915678606860438),(1543,1080962878159519856),(1544,111829881506892948957519927),(1547,1139535513248047272),(1551,1499182),(1552,86742604520875811462660118),(1556,98967590600794),(1558,1139543212379611305),(1559,1116994970222583835),(1562,5829855727767865974814),(1564,1008911880251195425),(1568,869298643206905946),(1571,1135009369000501275),(1572,86445058939785592957034518),(1573,9150670527583990063197),(1574,96718677800160054364004384),(1575,7896044216647773003834),(1577,11585046203638290464813),(1578,1134992876326314011),(1579,131956831895610),(1582,113643639274792352479641625),(1585,1035913683047768091),(1588,131956832206944),(1590,9150666047630171045977),(1591,9150593984536695742522),(1593,86871888060443),(1597,138554572423302),(1611,138553901154351),(1613,126456722620463),(1614,69521130663051179376935046),(1615,1302574),(1623,1581102),(1625,190230343409746),(1626,1013430876934234265),(1627,123708548587673),(1630,12765561280206010277919),(1631,27808651527885493341773846),(1632,4543735157975533664551676160458777),(1633,864778000343957537),(1636,55312968343251016309014559),(1640,1085466478122246234),(1641,9187564044322738634842),(1647,15200680130468276559932),(1649,138554573111420),(1654,777474102996887604790609461278),(1655,96723215973969593341706272),(1659,131956428505135),(1663,12987070831177367224352),(1664,37782289436108549129478166),(1666,96768433111086),(1667,1531950),(1668,1139547609688113333),(1672,132506251927705),(1674,131956831944768),(1675,138553901154417),(1676,9335137963375833579550),(1679,16108011679),(1681,284753715308032908034016804895),(1682,27506272499027047348428829),(1683,7084369463005371957271),(1686,131952066560054),(1687,1139534415279677597),(1690,2398324453952576544793),(1691,34760233285631685872205855),(1697,9150296712868308394014),(1701,36574286205931623916429337),(1706,12765664862997775343647),(1709,9298194926832661831741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d628386a509d5 0x158c410857b103d 0xdd440887ba839b 0x1ba463680ca83bf) (w 0x2a425a80950a6e 0x16944de41e780c2 0x1c2a0f4c4b503b2 0x40c3b988150002)) (q (w 0x606580a9185e 0xeec0ef837703cd 0x1ec450187828197 0x18425a837511ee) (w 0x18e4337862083bf 0x2a409e823f05b2 0x312c5c041e78516 0x32fc0f98ab7185a))) (q (q (w 0x2ec422483f504e2 0xdd41bb809503ce 0x77c05484b5027a 0x2d720f3c0610196) (w 0x123435e89a3076a 0x4bc336836703e6 0x79c3e480bb0616 0xdd403081df0152)) (q (w 0xeec06584b5027a 0xfbc026813883bf 0x1f0424989e70aaa 0x32c269816916a6) (w 0x1ec425a88f703be 0x1361bb83751406 0xe6444f8b7d0269 0x1c4037413586ea)))) (q (q (q (w 0x4d407240718816 0x1dec3bf81810122 0x7a400080e589a6 0x1dfc03881690152) (w 0x32c48083b5035a 0x61ba81df09a6 0x11244fe80e5001d 0x1dfc14080710002)) (q (w 0x134c0b483b5035a 0x12d409e83751202 0x1341bb81df0196 0x1c43bf400180c2) (w 0x1c0c0d6800f81ca 0x134c4808115076a 0xc2c05d87c90fae 0x1ea40548375096a))) (q (q (w 0x4f41ba80610002 0x48a000c3bb03be 0xeec3898061053a 0x206c3e9884f073a) (w 0xdd441487bb0dd2 0x13604a85370002 0x12340c78a690e01 0xeec26284cd00c2)) (q (w 0x1efc3d987b11406 0x582065c375051e 0x1b7439580e58312 0x45614588211026) (w 0x25bc55a85c7105d 0x123432086a9098a 0x224465f84410c1a 0x45408183f5051a))))) (q (q (q (q (w 0x2e6c62441158152 0x2ffc2bc827d0ac6 0x2adc2678c170bb2 0x2a408a852b185a) (w 0x134065828b012a 0x2eb208ac4e30002 0x1f641c787031162 0x2a2a09ac7c907ea)) (q (w 0x14ac4d189750636 0x1af4030813503e6 0x4543eb87cb0776 0x409e804d0196) (w 0x59c414404d812a 0x1eca065c0950a6e 0xa0456a4115836e 0x183c3bf86410c6e))) (q (q (w 0x219c1da81ad0c1a 0x10f440981e50f96 0x13408a84d3036e 0xddc0008375012a) (w 0x32fc3de88508003 0x22441fa818b0c1a 0x206c3e984e30152 0x14dc41487bb0dd2)) (q (w 0x1361ba8377012a 0xfd4146892b197d 0x1f4c1dd80610152 0x25429b87bb1036) (w 0x1361bb804d06ea 0x1ecc3d8818b0f81 0xcac0998324826b 0x7140e088210b06)))) (q (q (q (w 0x30442b181970476 0x18dc09a828b04ce 0x183430786410d52 0x184469846d1892) (w 0x2ac4181813d06ea 0x313c236812e8267 0x18409988d30f96 0x25456984cf0776)) (q (w 0x4f41ba837711e2 0x13418985050606 0xfdc65f404d8002 0x10f424980c18182) (w 0x2144374881b00c2 0x1bfc1dd87bb0fa6 0x2a940b380cb0a6e 0x40268375012a))) (q (q (w 0xdd4121413386ee 0x4099804d06ee 0x2a411f88e48003 0x4ce31d8266809b) (w 0xa8c40d83f50099 0x14400283fb0a6e 0x13604a83750002 0xfd409ac49b174d)) (q (w 0x4e640d873310a2 0x8f2026c3770099 0x99a0b0c6350c82 0x185a0b3c161047e) (w 0x7946148c41075a 0x6060a3813d0206 0xa2c002816707f5 0x10b20b3c37500a2)))))) (q (q (q (q (q (w 0x155429681670302 0x13404a8bf504fa 0x7940b341818002 0x60404a800100d6) (w 0xcc637416786ee 0x15ec51340338882 0x1f243eb87d90d3e 0x2ac44e88bff09f2)) (q (w 0x564371827d0066 0x4f40b387cb0c2a 0x134000800507f6 0x59e0a388c08067) (w 0xce019804d0002 0x3e2698375001d 0x1bc44f82bd00e5 0x5c4808a9f0542))) (q (q (w 0x55401287130dd2 0x25455280cb0a6e 0x140a3813d06ea 0x5e1bb80330002) (w 0x185a012c4d30369 0x40c0f2842d001e 0x940d68901027a 0xdd400b80330002)) (q (w 0x58411f82d8809b 0x6b43bf8281009a 0x141fd80510152 0x401284d3012a) (w 0xddc1ba8033002e 0x2404007816a802f 0x1f2c20d86150066 0x600b8001027a)))) (q (q (q (w 0x60008033036d 0x1a42007c09b00e9 0x14e443d40178002 0x2ddc3084025812a) (w 0x1c443a881ad062a 0x26c04b817f0a72 0x13540b480a900c2 0x5c1bb8001012a)) (q (w 0xec453980568067 0x1c4442588490926 0x18401985391032 0x25404b80a90136) (w 0x5c26a81690516 0xce0008377004a 0x940198c210281 0x41bb80950516))) (q (q (w 0x18406783488067 0x13604b80a90136 0x961bb80010049 0x1f5436f82731755) (w 0x15e16e88d50ea2 0x13429c80751031 0x40198377012a 0x1cc0a4884a80e7)) (q (w 0xddc04a853900ae 0x15e01980170002 0xdd418189e307cd 0x1ce0a0860d1216) (w 0x1cc442583670249 0xd4c24684950926 0x18440c80731092 0x134012853900ae))))) (q (q (q (q (w 0x25400b80010066 0x14e43dc402586ee 0xddc04a80250067 0x209a012c00106ea) (w 0x4012804d809e 0xf4400e83c0804b 0x1bc413e8ab100aa 0x14e4002814708b2)) (q (w 0x4f40ac8377012a 0x13401280170002 0x13c3e840258002 0x96012804d8002) (w 0x274a027c04f0f71 0x340464b4057891a 0x1cc402b84c50f02 0xddc04a85391032))) (q (q (w 0x24dc02683a101ca 0x13c00b80250002 0x92000c00106ea 0x600b800102ce) (w 0x5e1d080a90085 0x960558a511821 0x10e3e482f10fb1 0x2d9a026c00101c5)) (q (w 0x14ac0dc404f8002 0xabc22484ba80af 0x30b41dd8c1700c2 0x1d2c3a6805709aa) (w 0x418187590a56 0x402681f300be 0xeec135806080af 0x30d2039c0010e96)))) (q (q (q (w 0x141403084bb11a6 0x2d9c03987590776 0x4071875b0e96 0x1d3402b871f00be) (w 0x318c24440578002 0x15a02fc8190fa2 0x41ba846f06f2 0xa2c60881cc80af)) (q (w 0x1361bc804c80e7 0x15ec55f82df0b61 0x13ec43f40e38516 0x13e1bc804e81cb) (w 0xe1a092c2030129 0x8bc569413d845e 0x5661178af082ab 0x2ada0b0cb310129))) (q (q (w 0x8bc0b44181845e 0x63e520809482d3 0x2520dacaff0129 0x2c5c04a41b995ee) (w 0x21e11780868383 0x22e204cc22f0131 0xd5404a41c5845e 0x77e1178430839b)) (q (w 0x252034c22f00d1 0x8bc27541e784c2 0x7c6129809483d3 0x25209fc13f0129) (w 0x8bc06541f794c2 0x45e11781168197 0xfea04ac0fb0129 0x251c55a40fb800a))))))) (q (q (q (q (q (q (w 0x81628781ac8407 0x1a401b896d1429 0x149440887550a56 0x13c2ae8caf00ae) (w 0x25242d740698002 0x1d5455884f91646 0x1d6c4a3853700d6 0x3ec3ac844900d2)) (q (w 0xa2c3a68caf00ae 0x4027855d0e86 0x142c01585c080d3 0x1d542828ab08423) (w 0x15c034853700d6 0x43a68caf009e 0x3044269405786f2 0x42374069899e))) (q (q (w 0x241202bc05706ea 0x281403f4213837e 0x30b450a83610f02 0x15c00081f30292) (w 0x22b437e4219809a 0x7c2658d4b0672 0x41ba83bb0e96 0x2dbc3a5421f80ae)) (q (w 0x13c10f81890e36 0x15c10c875b128e 0x62600087590e86 0x40c4855d009d) (w 0x23c4027418986f2 0x11bc02b804d0312 0x29fa000c3750002 0x6a2026c001001a)))) (q (q (q (w 0x70c19f804f820a 0xc9419582a90392 0x236c4428161157e 0x225c4db864b17fe) (w 0x1d3c39d81790e96 0x7f4145852b0e8a 0x1d0c26a81810a42 0x345ee87530eb2)) (q (w 0x13429582cf0002 0xd8c59b855480af 0x1d143a68545112e 0x5845ff41058a56) (w 0x1254073416186c6 0x14e40b0871b18e6 0x1d2c08289b70c9a 0x43a2874d0e86))) (q (q (w 0x1d4c3ac804d00ae 0x3ea026c001001a 0x1d2c38f893307ae 0x15e4a3875b0686) (w 0x2f7402687450e86 0x40068759059e 0x68407680b081cf 0xf7418e871b041e)) (q (w 0x23ec2e78a5f077a 0x114c2bc8749110a 0x192c326844108a2 0x3e40b9893308e6) (w 0x1d2c3aa8bdd15da 0xd0c3ac87a70dfa 0xc72058c7450e9a 0x14e4088410587ba))))) (q (q (q (q (w 0x1d4c38f80b1112e 0x343aa87430eb6 0x13429a80e70002 0x400682cf0ea6) (w 0x2c60008d14809b 0x132073cd1f0099 0x464d4161993e 0x524073417982c2)) (q (w 0x626345804c8303 0x15ec071875d1031 0x218405b80ce8353 0x2de00f881919fe) (w 0x2dc22481731031 0x21ac45b85390352 0x194446d892d11f6 0xd0c325864d0c9e))) (q (q (w 0x58464b819d189a 0xbb40c0804d059e 0x13b451940b782f2 0x2dc33e40d981b2) (w 0x3c43bf40b7809a 0x6400e81ad00ce 0x2e4424983d7076e 0x14e419680ad1032)) (q (w 0x325c0ce834300d6 0x81c07d81470302 0x2dc0bc8c9f02da 0x4167804d01ce) (w 0x212200cc04d0cfa 0x131200cc0190312 0x14ac08e82b51226 0xce2026c753142e)))) (q (q (q (w 0x80439784c5165e 0x1bf45f580d880cf 0x38c061801f00ce 0x1d5446d892d10d6) (w 0x313429a864b0c9e 0x64026875b0686 0x2f743a287530e86 0x1361678001001a)) (q (w 0x19e0a386830549 0x35c100812710a5 0x1d145cb8755054a 0x3400c804d028e) (w 0x343a985390002 0x2de64f804d8002 0xad42bf8b63010d 0x13400c8001016e))) (q (q (w 0x12343238a58810f 0x5d426684cb0882 0x206424d805e8187 0x231447d80c30e62) (w 0xd0c626864b0c9a 0x1f443f3884b05da 0x21c68f80b70a72 0x13602680190002)) (q (w 0x13202fc57f016d 0x6600c805f02ce 0x40068c9f0eb1 0x6442485390032) (w 0x41838a208033 0x1d443148916809b 0x21e43d873e80bf 0x206448a827b0281)))))) (q (q (q (q (q (w 0x17c00f80a910f6 0x1c9a05bc2cf0032 0x2a405b853501d2 0x6402f801f18ae) (w 0xb7448b40b7859e 0x35e00c80b70187 0x7b4246833b00b5 0xfbc2dc887b197e)) (q (w 0x6404382810fd6 0x1c42043c0a918ae 0x21c17282eb0252 0x1ba40f640878032) (w 0x30202dc05b0676 0x16c24685b90dd2 0xb3c00f80a918ae 0x4a4389405b8032))) (q (q (w 0x14d402d82e505d6 0x2dc06b801f010e 0x2c400c82cf14fe 0x20c29a848280b7) (w 0x327c000805b010f 0x4026874480b7 0x2de000813c809b 0x1d0a02dc57f00b5)) (q (w 0x65c07540c1993e 0x461338a210022 0x16e444881030f21 0x315c02d82b514fe) (w 0x17c64f82cf003e 0x1cb4033405f8032 0x64000805f193e 0xad4457405f80b6)))) (q (q (q (w 0x16c00c805f0e5a 0x1b2c2dc405b8afe 0x212c576864b110a 0x468a828b00b6) (w 0xd0c12a405f94fe 0x16c02f853510a2 0x29fc0008d1518ae 0x124c42e81e080bf)) (q (w 0xd0c29a85b910f6 0x3a468b80011a2a 0x31a468a8a7f00be 0x327c62b805b0002) (w 0x1e842a0879c80bf 0x212c1a1849310ba 0x15fc02f40678a6a 0x17c000808680bf))) (q (q (w 0x212a02fc57f193e 0x3a432085350d96 0x16c0a089ef0c1a 0x21e2dc81030516) (w 0x272c23084210a29 0x2a400b801f0766 0xb3c53f8087012e 0x2c400c805f00b6)) (q (w 0xa9a00bcc9f18ae 0xa9c02f4087828e 0x5e00b81470032 0x5a02fc175054d) (w 0x33c00f40178afe 0x1c4c03a8a21012e 0x40c250842f0c1a 0x338c1a185b900ce))))) (q (q (q (q (w 0x315c0588c690d8e 0x19e00b82cf00b6 0x25c054870f003d 0x61405e40b1859e) (w 0x17ac35a85870b96 0x2bbc24c84970416 0x23ec32584890142 0xba417381991216)) (q (w 0x73c136860d10b6 0x16e408180b110ce 0x34543638ce30686 0x642d5800118ae) (w 0x5e033801700b6 0x5a02dc2eb02e5 0x29fa00bc57f193e 0x31a468a815b1a3e))) (q (q (w 0x5c04380170002 0xb0409840178032 0x248c0ca80350b82 0x1d9c088859d0126) (w 0x42a181ad1346 0x248c1de8766806b 0xd3c01d805c80cf 0x23ec5db858b0566)) (q (w 0x1a1c08080fd0ca6 0x124c25f88bf0d1e 0x31c01a403b8136 0x100c21f82eb0a12) (w 0x26c37683bd0ece 0x1d440d680670e06 0x1d0c00087c3059e 0x6427287d10a72)))) (q (q (q (w 0x1354272817f002e 0x5201ac019002e 0x151a00ac1ad0122 0x19e4d1805d8a5a) (w 0x28b400a86ed061e 0xfd42208c4f05b6 0x7c05487c903ae 0x1f443a18539006a)) (q (w 0x5c27282cf0f96 0xef446740158032 0xbac1cd40359246 0xd462387190123) (w 0xd600087ef0eb6 0x286a049c3bd0ed5 0xd0c08181e1008e 0x1dd43bb865f0926))) (q (q (w 0x248c04983bd0012 0x1f7c00787048013 0x192c258400f8fc2 0x109438588850926) (w 0xa2c00787ad0e1a 0xc744428c52801f 0x192c1f483e5008f 0xbac55080f9140e)) (q (w 0x1d2c36d86fd0686 0x3c3a2874d0c3e 0xa2c29e81110012 0x13940bf81ad081a) (w 0x5fc0d680350ea2 0x5414584e50002 0x11c2004c019002e 0x1d6c4108c4707ea)))))))) (q (q (q (q (q (q (q (w 0x1f840c587de801f 0x224446586ca806b 0x148429185f48127 0x1d1405480348143) (w 0x170c2ce8cd28163 0x464385878d0b82 0xb94049870b0f1a 0xa2c05487ad1002)) (q (w 0x192c36484b6817b 0x31e3228885116e 0xc94067c1fd0141 0x1c7c3a583f5018e) (w 0xd0c2a180bd0e9a 0x2400f800f0162 0x135427282cf0002 0x541458019002e))) (q (q (w 0x14e41d787e68013 0x400a800901af 0x2600c801709ca 0x1c0c627809f03ad) (w 0x563e582cf003e 0x2206cc44b0cd9 0x16040bb4009993e 0x147c46b87a107ba)) (q (w 0xc9411a81ff0f3a 0xa2c1a18493018e 0x1f9c413884b1032 0x139400485390fa2) (w 0x6400b853d0002 0x31e51d88208013 0x1e340d582050b85 0x17ac14289da81c7)))) (q (q (q (w 0x1cfc0f68283067e 0x38c38c40e78152 0x124407382e505d6 0x242c325858b018e) (w 0x1be4623860d10b6 0x1e244178821052e 0x1f643f788410eb6 0x7c00c80170002)) (q (w 0xc5c03340c7859e 0x5c3c68b8301c6 0x12409d40678032 0xbac01d8cff0646) (w 0x2a40338703189e 0x1f0c3a187c90dc6 0x43b287cd0f96 0x2eca01dc2cf003e))) (q (q (w 0x82446d86750512 0x7b4614864b01fe 0x38c172831715da 0xd0c40a878d1706) (w 0x11406a40498152 0x2edc0b1864f0bfa 0x124385895f0896 0x206437583430152)) (q (w 0x1d2c3b988151026 0xc7415b40458fbe 0xfa41f2838919fe 0x190447d868507e2) (w 0x216c0548cbf117e 0x1d1418386e50c1a 0x16ac00087e3009a 0x5c061801f0a7a))))) (q (q (q (q (w 0x12624982cf0032 0xc5c026c05d10b1 0x1763c68b8301c6 0x1bf4175844b02e5) (w 0x12402e846d00ea 0x30c0888c9f003e 0x12600c8017059e 0x330417280e30e19)) (q (w 0x1d340f280a9039e 0xec02280490fc2 0x464f8111018e 0x24061801f09ca) (w 0xee1678019002e 0x82447d81050b9d 0x21643268443078a 0xc5c57680f902e6))) (q (q (w 0x1e345c180e305ca 0x11624983430a7a 0x11438886a300b5 0x1f443f388271032) (w 0x7c01d83e70a72 0x400480c309ca 0x2600c8017059e 0x44401dcc9f112d)) (q (w 0x12629c8082808b 0x74582405b8002 0x2f6c0568bab0ce6 0x238c3f3832d040e) (w 0x51c0358539004e 0x5c00c804500b6 0x1140ea80090002 0x2600080170012)))) (q (q (q (w 0x191405485f103b1 0x31cc597896f049e 0x1f0c03287c8803b 0x272a013c42d0002) (w 0x744f7801f012e 0x170417280270516 0x12b42168429083e 0x28b41278795035a)) (q (w 0x1cb426284e5059e 0x5c00482a7028e 0x7664f80010032 0x9e0c9838b00f5) (w 0x44401380530099 0x131400e8c9f0186 0x4376872d054e 0x5c0048019059e))) (q (q (w 0x14e405c87e6803b 0x406b819c804f 0x7400c801709ca 0x13623a8b00808b) (w 0x784175823712c1 0x14e43f38c630e22 0x17c256819d009a 0x7400084e5008a)) (q (w 0x6400b8009010e 0xc44f85c0808b 0x12cc1e0858f146a 0x4f4262805f165e) (w 0x114061872d09ca 0xb3c0008009003a 0x1fa001c019002e 0x27c40040098676)))))) (q (q (q (q (q (w 0x237c33a401785d6 0x2a436e40198726 0x1d342248278803b 0x1c00f8c9f0eb2) (w 0xeec00082cf0006 0xeec00140458006 0x2fac2368a48809b 0x1d6400f84ab0402)) (q (w 0x80c4978c4c80a7 0x1d2c1fa80530eb6 0x14e3ac82cf003e 0x16e63983a30e35) (w 0x25943a1874500a6 0x400180070eb2 0x327c167804d008a 0x14e53d8b8e808b))) (q (q (w 0x15202bc0570eb1 0x3b45f88941023e 0x15c1da87a30cee 0x11240b7874b07ea) (w 0x225c27a81070e9a 0x259402280fb028e 0x1d143a182cf0eb2 0x1560008003000e)) (q (w 0xd0c1eb831f0241 0x1963ac875b0406 0x1d2c03284ab1401 0xb3c3ac896501f6) (w 0x1d0c02a82a50e8a 0x1140008003000e 0x1cbc6974045993e 0x6ec0898cb480ab)))) (q (q (q (w 0xda450a40658e5e 0x15c0f981f70792 0x1d14167875912ca 0x16e3a2875900b6) (w 0x19e0f98037048d 0x1d3402d81f100ae 0x1d14167875912ca 0x12ac0fb824680b7)) (q (w 0xf84023406b83e6 0x24cc325841308ae 0x31341a1854b1262 0x1bf4035875b128e) (w 0xa2c3ac853d0402 0x8840d38bb8808f 0x4c01186230c4e 0x3cc46d88851136))) (q (q (w 0x1f6c1d3864b01ee 0x11c38d83410d6e 0xa2c39d875909ce 0x214c0dc847e8027) (w 0x264a011c005028e 0x51c011820103f2 0x1d0c3a2805b0026 0x1c167875912ca)) (q (w 0x4e02280010006 0x14a011c62f0a95 0x1162af8821013e 0x349c22785a70fbd) (w 0x4a023c2cf0e0a 0x14e5bd8013993e 0x4c02dc5370fd1 0x2c9c325406b8002))))) (q (q (q (q (w 0x6f411b83d280f7 0xe5c19e891f0c3a 0x139c1fa807b094e 0x31b440d807b85da) (w 0x1df441a804d003e 0xc00982cf0a6e 0x213a041c06b00a6 0x4c041809f8a6e)) (q (w 0x2a0c5c7881a8107 0x15422087130e6a 0x1cd2056c4ab1a5e 0x2b439987db0632) (w 0x2b629b82ed059e 0x2b44288023084d 0xbb429b83bb003e 0x1c0098b43059e))) (q (q (w 0x14c14580010006 0x4c04f806b0106 0x15602a80648047 0x2d0c032c16519ed) (w 0x400180070026 0x34426540838046 0x227202ac14700aa 0x194c31d85f30462)) (q (w 0x159440d40ad8686 0x21444dc80ad0d5e 0x14c145853700aa 0x4c5a182ed0106) (w 0x3ec0008003000e 0x4c04f806b0046 0x7d45458b0a8047 0x1f7c25d848d03e6)))) (q (q (q (w 0x14e00181430002 0x14c3f7826b0fbd 0xb3c3f083bb003e 0x400187ed0046) (w 0xc6410b804680a7 0xeec00f87ed059e 0xb3c3e1874500a6 0x11e0008003000e)) (q (w 0x5a41dd84790f91 0x124c3e440538002 0x14c3ec857b0cf6 0x1f5c32b87cb0176) (w 0x2419240538002 0x226c2b1823b0af2 0x192c46d8885125a 0x2f12004c28b136e))) (q (q (w 0x1ab4329897305e6 0x207c1fa8c110d5e 0x133c00483bb003e 0x8c029804702d2) (w 0x15616780030026 0x2104289807b1041 0x1ae167801f0f12 0x2b421986af0bc1)) (q (w 0x7c035854b1002 0xc16782ed0776 0x92035c0130516 0x28c3578885005e) (w 0x2bb440080ad0c96 0x1e82012c3430516 0x8cc2f5891f0a4e 0xbe34a86970c3a))))))) (q (q (q (q (q (q (w 0x2bbc03dc109097d 0x24b432988b70d92 0x6f403986af0d5a 0x9417482e7005e) (w 0xb1425d8443088e 0x215c1dd801f103e 0x1ac3c2883d105a 0x139c167805300aa)) (q (w 0x4c02380230006 0x23d40bd8098805f 0xe3c18c870280a7 0x1f241fa80530fb2) (w 0xb3c3a183bb003e 0x4c0008003000e 0x2202ac023005e 0xe9a004c169099e))) (q (q (w 0x402284ad18aa 0xd0c0ab404585da 0xeec00f80450af6 0xb3c17680550012) (w 0x11c01180130006 0x4d401c4009805e 0x207c42b83f5002e 0xa2c1dd8053003e)) (q (w 0xbc00487d70eb2 0xc00382cf008e 0x2601180130002 0x404481650f95) (w 0xe605582c2805f 0x1163a281650fc1 0x11e44b8bf500cd 0xcac19d83c90ab1)))) (q (q (q (w 0xf4c11b823b0722 0x17cc47e88130516 0x204c03486af0ca6 0x133c022804702ca) (w 0xbc07d801302d2 0x400380230012 0x204a023c2cf0006 0x20bc05686af177a)) (q (w 0x3ec176805702ca 0x4c0178047008a 0x400180070012 0x1d640b2882c8027) (w 0x400180070026 0x1a7c35c40138012 0x4a022c5b3005f 0x8c00481471182))) (q (q (w 0x1c64f855c8013 0x4e00480030002 0x134c26c80bf0ab5 0x6cc28c81e88047) (w 0x2a7c20482a10756 0x134c29b808d00de 0x4003855d0046 0x2400984d302d2)) (q (w 0x2f5a009c2cf0006 0x271c2b8815500f2 0x29942da857909f2 0x3032023c44909a6) (w 0xa04350872502e2 0x85c508816b0efe 0x23bc435804705ca 0x1a3c34286890be6))))) (q (q (q (q (w 0x1f7c224849319fe 0x134c3e187e10fde 0x327c0118901003e 0x15600080070aba) (w 0x124c344886b008d 0x1f2c3ec87c90086 0x157464f8023003e 0xa82021c001000e)) (q (w 0x5544e381b3080a 0x30142d984f90af2 0x8c00f844905da 0xb3c00080070aba) (w 0x2400184d30efe 0xe5c11b82d2808f 0x11c36186530c76 0x327c269877f0502))) (q (q (w 0xc00480070aba 0xc0b582ed0002 0xc9411d82d2808f 0x192c14088db110a) (w 0x5ac1a18c4d0efe 0xbb40218047105e 0x157464f84d300aa 0xc0048001000e)) (q (w 0x82021c013059e 0x15e41df89c7080a 0xe52010c3431266 0x192c34286c900f6) (w 0xc9c0ff804e808f 0x236c4428039064a 0x11c2238cfe8073 0xba417380390d0a)))) (q (q (q (w 0x10343bf82810042 0x20b442b834302d6 0x1f5c3f68785107a 0x134c021881f058a) (w 0x4c64f8023003e 0x2400080070aba 0xc0db82cf0006 0x13e458640138012)) (q (w 0x2df40a24021837e 0x1dfc03880a7028e 0x1574269816502d6 0x240098001000e) (w 0x240db82cf0006 0x12c38240078006 0x1cfc4f7801f0136 0xa2c00382cf060e))) (q (q (w 0x1c12004c0010f86 0xeec3c6801f034a 0x24172812b0882 0x40da81c11616) (w 0x260018007059e 0xeec009c241003d 0xa2c00484cf0fbe 0xc09e87c30e8a)) (q (w 0x25fa004c2cf0002 0x348c61440238f1a 0x8c00340439346 0x313c0d287028097) (w 0x202027c01f0002 0x192c40a8773014a 0x236c19f81030d52 0x2e6400c873f0c6a)))))) (q (q (q (q (q (w 0xaa4025804f0516 0x7c05487270086 0x16ac27382cf009a 0xc00381b50b8a) (w 0x112c2d340438382 0x8c00f86fd08da 0x1d0c50a874b0776 0x7040da80090086)) (q (w 0x40038003027a 0x12e46144043859e 0xa3402740559346 0x4ac025844112be) (w 0x13400f80a900aa 0x1c0da82cf0002 0x15617281c10006 0x15450a80230df9))) (q (q (w 0x6d40e0804305d6 0x40038003027a 0xc2021c009059e 0x1d441dc81ad0b32) (w 0x15600180070063 0x6419d851b0bb1 0x19e011804e80af 0xa3439587a30839)) (q (w 0x4ac2df84410a16 0xa2c38e805705ca 0x7c054859b00ce 0xc004804300aa) (w 0x2bf2033c2cf000e 0x2cc1fa806b9966 0x256c02b406f8f92 0x19fc357806f0516)))) (q (q (q (w 0x7c05484cf031e 0x240218055024a 0x15e1678001027a 0x218c28084150ac1) (w 0x19e435888e9063e 0x1f24037861907ea 0x8242e287650f9a 0x1e3410885c280df)) (q (w 0x1c425c895e80e3 0xb9417482e700de 0x2a426785ab00ae 0x240218055003e) (w 0xb3c00080070006 0x13c18b807080af 0x13e1678003000e 0xcfc19e86a90101))) (q (q (w 0x6431a88150ee6 0x13c1458b990306 0x2a42e285ab09ce 0x7741678055003e) (w 0x2e4a037c003000e 0x110402786210516 0xb942df85c30af2 0x15c5c0850d00de)) (q (w 0xc02a801f00ce 0x133c00482cf000e 0xdbc507404f8086 0xdac157848480ab) (w 0x8c02a8b810a5e 0x25cc676838d0dfa 0x1abc35685f30cde 0xc400f806907ea))))) (q (q (q (q (w 0x13c3a1874b0516 0x1c00180090086 0x12c2a84009859e 0xc00381b50382) (w 0x1f840f280910e1a 0xc63e5828b0002 0xc4267804d0025 0x1f2c3a6828b1026)) (q (w 0xb3c000813d0012 0x26001800715a2 0x892009c00100b5 0xc628684f703de) (w 0x1c4c6058735021d 0x1f4c607881b0046 0xc00380310a6e 0x4e167801f0026))) (q (q (w 0x1484285802b1141 0x4c0d8852f02aa 0x2464f82cf0776 0x283a009c0070006) (w 0x1c4c0118b810f1a 0x3044356866f071a 0x14dc3e9881b07ea 0x327c026801f099e)) (q (w 0x2400980070006 0x1ac399402b859e 0x304435689731332 0x14dc3e9881b07ea) (w 0x133c026801f0056 0x2464f82cf0026 0x2b440048c9f19ee 0x4f2004c003000e)))) (q (q (q (w 0x56c50a401382ca 0x70427a80231616 0x4a015cc9f036a 0xac0018001059e) (w 0x2400180070002 0x14bc092822c8057 0x1ab433780551702 0x8c08f8c3900d2)) (q (w 0x22444b84f5020e 0xc0038001193e 0x1072021c00901f6 0x166c011819101a2) (w 0xac00980428047 0x2400182cf0002 0x154429b81c08027 0xc00380230062))) (q (q (w 0x4c41480010012 0x327c69b874c8047 0x133c40983f50a6e 0x1f2c414828b0046) (w 0x2b4400480fb0026 0x1312004c003000e 0x1c00489290e5a 0x26441ca40098006)) (q (w 0x110c1f18549055a 0x29425d84bf088e 0x59404440138926 0x231432986850026) (w 0x124c1fa84850cfe 0x1f4c3e587d90f92 0x43b287cd0f86 0x1fba011c0090006))))))))) (q (q (q (q (q (q (q (q (w 0x311c036402b8162 0x4a018c75b1042 0x4e3aa874b0e76 0x288437482570021) (w 0x44009874c8023 0x135c5768aef05d2 0x22dc31b831f0c96 0x191432188850be2)) (q (w 0xac0188343064a 0x8c14580090002 0xaa464f82cf003e 0x2dc40da81fd0ff6) (w 0x460018009000e 0x4e3ad82411041 0x1dc1fc885d011d 0x19c4357821b0ace))) (q (q (w 0x640f582e705d2 0x20543a587731782 0xa2c167801f1036 0x217423540318686) (w 0x24c24980690eaa 0xb3c00f84e70062 0x10e1a184cf0516 0x10c3a680931025)) (q (w 0xb3c00f802b0026 0x327c021c4cf0516 0xc00480010022 0x46167801f0046) (w 0xd0c24288c90649 0x1b408187450e3e 0x2f8a025c3f50516 0x1a469b86ad0e3e)))) (q (q (q (w 0x12c0fe8521099e 0xa2c61c80dd07ea 0x40118011193e 0xb3c00f80030012) (w 0x12e64f80888023 0x14cc00183bb0021 0x86c1ef40118012 0x208440987730062)) (q (w 0xb3c00f881b102a 0x206c4a787548063 0x13e29b87e910a2 0xb9c1748039008d) (w 0x12ec2218025088e 0x174424983430516 0x20d43f488511036 0x33dc5bd85370efa))) (q (q (w 0xc27382cf0002 0x14dc06f40258012 0x9403280010073 0x44012c0030002) (w 0x2efc50783c28023 0xeec00480150f1a 0x5600180070022 0x2f402bc71f1629)) (q (w 0x14ec32a81bd0026 0x2427380010056 0x1c1dd801f0a7a 0xa2c16780030022) (w 0x73401d8c9f002a 0x1c00880030002 0xee2498b14802b 0x2efc507830f033d))))) (q (q (q (q (w 0x124c06c40658f1a 0x1f843ef87051a4e 0x155c43781c480cf 0xb3c00880150a0a) (w 0xaa008c0070006 0x1f0c026801f193e 0x5600482cf0002 0xb3c1dd8023003d)) (q (w 0x111c1d440238006 0xa34054861d100e 0x1d6c1fa81bd0206 0xa2c42088210026) (w 0x6417380308027 0xb3c00f828b0126 0xfd405040198686 0xd0c00c874b0e3e))) (q (q (w 0x4409284e70026 0x5402182cf003e 0xc004804d0046 0x643a640138002) (w 0xc2738013105e 0x13401180150012 0x1c0fd8025193e 0x4ca009c0110006)) (q (w 0x32f4682867f037e 0x124c1fa81e70e8a 0x1f843f787df193e 0x3ec00480010f86) (w 0x5600881250026 0xf4a00cc0010095 0x28426784f31642 0xd0c3c68d05037e)))) (q (q (q (w 0x3740f3871f07ea 0x56c09280fb1872 0x8e64f816d1056 0x2a40f282131a09) (w 0x49407d81e70e9a 0x20bc1a18c9f0032 0x5400c828b0046 0x2400380030002)) (q (w 0x92009c0130022 0xc003801303f6 0x2de439140118022 0x1c0c5fd82010af2) (w 0x1f0c00382e505d6 0x23bc21d40138002 0x1b8c12e83970c96 0x2a40098509041a))) (q (q (w 0x1f6400087c3076a 0x7c3e483f50012 0xc00380110776 0x4e3e980c1059e) (w 0x1d141fa830708e1 0xeec00f80010fbe 0x3a00ac2cf0006 0xc1dd801f0012)) (q (w 0x804395400f859e 0x66049801d0e16 0xfd410081350e35 0x5c00c874b0dfa) (w 0xeec00f8015001e 0xa2c16780030022 0x2dec007cc9f0026 0x24000804e8027)))))) (q (q (q (q (q (w 0x4e200ac013001e 0xa2c00a805f0a6e 0x7c004800f0026 0xc00380110776) (w 0x1c0088087059e 0x44003800311e2 0x3e04581ac8013 0x134c1da83bf18f6)) (q (w 0x24003801189a2 0x2142009c2cf0006 0x240401440158a6e 0x1c0048013002f) (w 0x344a340038006 0xf3458540078002 0x4e4c885028013 0x340018c1f0e81))) (q (q (w 0x4da00ccc9f0002 0x8a200ecc1f0006 0x8e1878d09027e 0x7043ee84f31a09) (w 0x26c40118481024a 0x6b42cc85c10b7a 0x1202012c741076a 0x36c4748afd00aa)) (q (w 0x286c3198679091a 0x1ea400087ab1aaa 0x7c3d883f50e82 0x1b841f580030776) (w 0x7c1fa80250236 0x1ec43dd87b31406 0x1eac3d487410776 0x6400e828f0002)))) (q (q (q (w 0x8c09540258006 0x7c1fa8a03004a 0x1d0414783bb0f62 0x8e001801d0032) (w 0x124c42e810b15dd 0x1ec401187c10686 0x1ea43dd87b30e82 0x307c00180010f56)) (q (w 0x6400e8011193e 0x4600180f5183e 0x4400e828f0a21 0x231427740198006) (w 0x1f0415d849b0cfe 0x6dc3d8828f0032 0x43d58741001a 0x18405a87210f52))) (q (q (w 0xc008801d0776 0xc07a8c1f193e 0x10fc20187628023 0x1ec403a8097077a) (w 0x33c1494019851e 0x1ec450183f50926 0x1f041a1801900c2 0x6b426a87ab0f52)) (q (w 0xc272828f145a 0x1d040088001001a 0x1d200cc0030f66 0x30c3d8805d08da) (w 0x1f043d487b30032 0x43a0800d09ca 0x1ec200cc0030022 0x1f043d487ab0662))))) (q (q (q (q (w 0x1d04006872109ca 0x6405a80110002 0x25200ccc9f0006 0x43d5801109ca) (w 0x4600c80030f52 0x4008800d0259 0x2b5c0d640118006 0x4200cc17f0ea2)) (q (w 0x4600180f5183e 0x14e43a9401d8afe 0x34012c0110047 0xc01940298002) (w 0xa4015c3830022 0x1d5424381688053 0x3401480110a6e 0x127c3a040318002))) (q (q (w 0x34014855d0006 0x344438d40438002 0x1d6c14a833717d6 0x1843a583f50086) (w 0x157429b87550776 0xa43ac87430e8a 0x12e000800d0022 0x1d6c1a1861f1579)) (q (w 0x12c3a680310286 0x1d0c3ac80290aba 0xc6000800d0e8a 0x45a025c5370021) (w 0xde0008107006e 0x1c1a1869f19bd 0x50c3a580370eb6 0x13d444b874d03a2)))) (q (q (q (w 0x1d6400187410022 0xc407d87450e86 0x12c3aa80290aba 0x198a003c001001a) (w 0x12341a1869f0d92 0x132c3ad84410e96 0x1d540038043099a 0x1d64014855d0096)) (q (w 0x400687450e86 0x1e01880fb028e 0x36001804b0f75 0x34018c383000d) (w 0x15844978a88801b 0x133c2bc8bf50676 0x5a44b181170792 0x12543e0848d0e42))) (q (q (w 0x1ec406984bb07ea 0x1eac00883bb00c2 0x1efc01481430002 0x78c34740378006) (w 0x1e6467f824b046a 0x5a43d887c10686 0x1eac008803709a6 0x50c3da87a90002)) (q (w 0x1ecc00187bf0052 0x36018800d0006 0x5f43e08b870a95 0x1eec26680531602) (w 0x1c008828f0a6e 0xeec3d480010f56 0x4540018029001a 0x3425a80290006))))))) (q (q (q (q (q (q (w 0x1efa006c0070706 0x1c001800d0706 0x1c0188050800f 0x2dc00840078006) (w 0xa602587d2801b 0x34018c00108b5 0x10e1848070806f 0x1a64389809d1375)) (q (w 0x12c3aa881b0086 0x341dd80610052 0x206a021c01d000e 0x12c41488510296) (w 0xa401b80430022 0x2a7a014c0111686 0xed400783bb0346 0x6c00e802909a6))) (q (q (w 0x1a32007c007001a 0x3400d804b018a 0x740db800f000e 0x21464e400f801e) (w 0x1400d81d3015e 0x6e27a8309020e 0xc4008815b19ed 0x445a1800f001a)) (q (w 0x3e003800f010e 0x4200ec19d0021 0x1c00784e5192e 0x44000801d004e) (w 0x296c627812e803b 0xd2013c0610f96 0x182014c7ef09c2 0xc600383bb061a)))) (q (q (q (w 0x334417f83b50395 0xf4375855703f6 0x9c01480311992 0xeec0308505102e) (w 0x3c008801d09ca 0x77c0008007001a 0x3c003801d0022 0x1d6a012c025004f)) (q (w 0x943a284e500ae 0x1c00080270e86 0x23c400e4025801e 0x760078025000e) (w 0x6c012c1fb00c9 0x3c006800109ea 0x74043801d000e 0x12c696400d800e))) (q (q (w 0x1a007c00d0006 0xec3d8401b89ca 0x4400d80330f82 0x1ea400087ab000e) (w 0x3c00187b30006 0x32000c00d0706 0x23c400740118056 0xac400380010022)) (q (w 0xc84000c003001a 0x1e1ab80008007 0x2006c29f0001 0xd74000400f821a) (w 0x6e1bd80008023 0x200ecd070001 0xdcc000402786fe 0xae19780008053))))) (q (q (q (q (w 0x2018c3350001 0x2d0400040358f2e 0xee1ad8000806f 0xaaa000c9350001) (w 0x3c0d740038006 0x140a38214801f 0x330c1488150800b 0x1eac3b687de8087)) (q (w 0x1362bf801c8097 0x2564295802b14f1 0x1bc2015c04d09aa 0x2eac027c03d11c6) (w 0x134272802a80a7 0x16cc1e580128057 0x192c35c84a70b62 0x874339401385da))) (q (q (w 0x25c38883bd122e 0xb5c69a8281003e 0x8e402ac89b1766 0x77400988db047e) (w 0x1f9c5d5857b05da 0x1de441888491096 0xac29e801d0a72 0xa402684d50002)) (q (w 0x74019801d0046 0x15e29c801c8057 0xac000801d00a6 0x7401184d5009a) (w 0x5340a9802c8057 0xa4029c7e714ae 0x72015c02b00ae 0x7a015c02b0046)))) (q (q (q (w 0x124c44140198032 0x1bc440c88b1104e 0xc3c00c80a9007a 0x212c00e8d350e22) (w 0x1d4c015801d047e 0x66014804d0fce 0x6600c82390039 0xac00c852b006d)) (q (w 0x8fc02a4019809a 0x192c46d801d0ea6 0x6442482ed072e 0x7411c80290fce) (w 0x74019801d0a72 0xae29c80528033 0xa400e8023003a 0x245423840198032))) (q (q (w 0x3343738062806f 0x3c02c87311ab6 0xdc00f83bd0ce6 0x20c43bc82a91032) (w 0x7401487e71096 0x4a007c01901da 0x230c01640138af6 0x50411c89e30136)) (q (w 0x4c42d88c51032 0x2eac0ee804f1092 0x20c442587e7001e 0x429e80290ef2) (w 0x64076801d09aa 0x74011801d0a72 0x742bf801d0066 0x10a455581ac801f)))))) (q (q (q (q (q (w 0x14ac01885dd0bb2 0x742bf84d512b2 0x2faa007c00f0032 0x1d3404c8a591162) (w 0x741dd8749073e 0x2f7429580290e8a 0xa40f9807d1a32 0x4e00e8b43001e)) (q (w 0xa400cc05b0039 0x20a2018c4e5005b 0x1c40dd82e517ca 0x8fc11c8d350e26) (w 0x139401885370ede 0x3c00e83bb003e 0xeec00740318026 0x13629b8602806f))) (q (q (w 0x1c143f081bb0131 0x1fb400e844f0892 0x25d40048724809f 0x183c372804b17ea) (w 0x14ac027814f007a 0xa400e802d03e6 0x7c0548031001e 0x72004c013006e)) (q (w 0x240188013009a 0xb5c46f8cee805b 0x12e4a6823f0472 0x6b4003859f00fd) (w 0x1bdc5fa8975107e 0x23844db40078a56 0xf411f800705da 0x2a4004802d03e6)))) (q (q (q (w 0x4c0188037003e 0x2d52003c00f003a 0x1c147801d1572 0x123401a85dc8013) (w 0x7c3d988f70976 0xb629b801c8027 0x14ac4ba840f0025 0xeec3d8802d0f76)) (q (w 0x3c003828f0012 0x2600a801c800f 0xd3c21d88ef008d 0xb9c22384430bc6) (w 0x124c5f284bb05d2 0x3f414882cd1052 0x74020803f1552 0xfd4054877d106a))) (q (q (w 0x137c41440139036 0x4c403848d0926 0x7c054881b07ea 0x180c38983bb0f1a) (w 0x8e43f4876f1a6a 0x2400e8537047e 0x26014800f000e 0x1c2a009c02500cd)) (q (w 0x1bd425d4015804a 0x1c3436b849311c6 0x4267899c805b 0xfd401680650f1a) (w 0xc340098d35002a 0x7c05488f10a0a 0x20bc0ed88568003 0x9ac3f640138fde))))) (q (q (q (q (w 0x207a00ac7df0fc2 0x2f2a016c81303b6 0xfd435982c505da 0x2a40098015005a) (w 0x34940c387248027 0x563ef86e507ea 0x80437587570db1 0x230400a804b031a)) (q (w 0x7c05480010026 0xf411f8239006e 0x3c0038009003a 0x2d0c00e40018052) (w 0x28ba009c0010013 0x110400ac1591522 0x1c7c13584bb0eb2 0x1c3ad801d0e9a))) (q (q (w 0x1d241fa8013001e 0xb6000874b006e 0x210c29183511261 0xc63ac874517ba) (w 0xc465b83330245 0x352c37e82010e36 0xb447889470eb2 0x4c3a580370e92)) (q (w 0x400780070eb6 0x45aa801c8003 0xfd400a87be8027 0x1ecc3d8849304d6) (w 0xeec00f87c1003a 0x22c44da4015851e 0x1c843d88b7f0e02 0x5447880b50f7e)))) (q (q (q (w 0xeec00f87c1003a 0x1c00087410026 0x72000c01b001e 0x1e01480010072) (w 0x14dc3f4815302b9 0xa40038001003a 0x3e00883c8800f 0x15840de80cd0d29)) (q (w 0x10ec33586a90336 0x16400780dd0af6 0x7402880a903a6 0x945ec83bf09ce) (w 0x3241fa810709ea 0x6c00080fb000e 0x1e00e80010056 0x3bc04380051985))) (q (q (w 0x160148001000e 0x251c02240078012 0x11245ee874b001e 0x41c27a80250eb2) (w 0x1d3400080fb000e 0x74011801b000a 0x350c62e4007800a 0x1d6c01787590dfa)) (q (w 0x5445f58a5502be 0x15bc15382010e96 0x3ec0a38745000e 0x9c01480050002) (w 0x16d2002c1b70003 0x18ec35c82d70042 0x112c440867111de 0x42698226800f)))))))) (q (q (q (q (w 0x241df800c8013 0x71c07240098002 0x1eac3f487e70fda 0x19444c6400f8e0a) (w 0x1a6440d82eb0016 0x32c38988350efa 0x6dc00c8b550a6e 0x6c1dd801d0aba)) (q (w 0x400b400b8002 0x72005c00b0023 0x2872009c00b1936 0x245c20080e108ba) (w 0x2a0200ac0010036 0x1c4400bc239047e 0x6c236801d0a72 0x2c00980150066))) (q (q (w 0x1f82005c01b003a 0xeec00f8007036e 0x26c00587ed042e 0x1c14000801b0f56) (w 0x1e00e8c9b0e8a 0x1ee4388809b002d 0x24003801d0a72 0x25a400e40078036)) (q (w 0x1e003800b8002 0x16003800509e9 0x7400288c1001d 0x10c00d80fb028e) (w 0x2f0a007c00709ea 0x1c00e80050a72 0x160148027001e 0x134c15c858f02d5)))) (q (q (q (w 0x1e00e857f0002 0x1c00e804d0031 0x742bf80010aba 0x7d401d40078036) (w 0x14ac00086ff146e 0x3c0048148801f 0x34070400f800e 0x3600083bd122e)) (q (w 0x14b430d80570de1 0xc5c187803d10b2 0x1400e800d01c6 0x25a400080070022) (w 0x682006c001003a 0x141de89171246 0x1e00680070002 0x1a3c020823f0005))) (q (w 0x2064425844919fe 0x2a402b8849104e 0x7c0198001003a 0x3c00e8009000e) (w 0xe00d800b001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,123158188507168),(2,152),(4,231),(14,46),(19,159),(20,193),(36,8486511185786644586529),(219,15503990898),(256,15100780697),(338,105563720744993),(770,126453501255711),(1112,15100747921),(1204,86869069389854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x1400e88b10c09 0x25a40018001036e 0x122000c001003a 0xe000801d0012) (w 0xa9400182010009 0x1480270002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h95 h97 h103 h104 h117
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have u102 := (R u117 (R u103 (R u101 Z1881 101) 103) 117)
  have u109 := (R u117 (R u103 (R u101 Z1892 101) 103) 117)
  have u69 := (R u117 (R u103 (R u101 Z1894 101) 103) 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4114 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1046 u53 53),Z2093,Z3439⟩,⟨(R Z483 u2 2),Z1235,Z2274,Z3745⟩,⟨Z633,Z1426,Z2664,Z3923⟩,⟨Z815,(R u127 (R u95 Z1597 95) 127),Z2971,Z4011⟩⟩,⟨⟨⟨Z184,(R Z4132 u109 109),Z184,Z184⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3498⟩,⟨Z524,Z1282,Z2344,Z3820⟩,⟨Z702,Z1447,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),Z1643,Z3012,Z4030⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4151,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u95 Z1157 95),Z2223,Z3591⟩,⟨Z554,(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3863⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,(R u55 Z2862 55),Z3964⟩,⟨Z922,(R u99 (R Z1796 u97 97) 99),(R (R Z3120 u123 123) u128 128),Z4049⟩⟩,⟨⟨(R u1 Z420 1),Z1210,Z2255,Z3641⟩,⟨Z612,(R u95 Z1379 95),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨Z790,Z1539,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z3318,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4118,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1076,(R (R Z2112 u97 97) u109 109),Z3458⟩,⟨Z489,Z1247,(R (R (R Z2300 u37 37) u47 47) u61 61),Z3760⟩,⟨Z643,Z1430,Z2680,Z3929⟩,⟨Z819,Z1606,Z2990,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4137,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3546⟩,⟨Z531,Z1288,Z2368,Z3835⟩,⟨Z706,(R (R Z1471 u31 31) u61 61),(R Z2776 u53 53),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z3017,Z4034⟩⟩,⟨⟨⟨Z372,Z4156,Z372,Z372⟩,Z1182,Z2229,Z3613⟩,⟨Z564,(R u82 Z1332 82),(R (R Z2484 u111 111) u128 128),Z3873⟩,⟨Z778,Z1510,(R u55 Z2869 55),Z3970⟩,⟨Z937,(R u34 Z1812 34),(R (R Z3198 u61 61) u64 64),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z437 65),Z1215,Z2259,Z3716⟩,⟨Z616,Z1399,(R u55 Z2595 55),Z3907⟩,⟨Z794,Z1545,Z2946,Z3987⟩,⟨(R u18 Z985 18),Z2029,Z3327,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3465⟩,⟨Z498,Z1259,Z2331,Z3765⟩,⟨(R (R Z669 u69 69) u109 109),Z1437,Z2691,Z3934⟩,⟨Z823,(R (R Z1628 u31 31) u64 64),Z2995,Z4019⟩⟩,⟨⟨⟨Z247,Z4141,Z247,Z247⟩,Z1130,Z2170,Z3561⟩,⟨Z542,(R u18 Z1302 18),(R (R Z2377 u102 102) u109 109),Z3847⟩,⟨Z718,(R u95 Z1476 95),Z2794,Z3955⟩,⟨(R u82 Z906 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102),(R (R Z3093 u59 59) u64 64),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4164,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1191,Z2235,Z3618⟩,⟨Z584,(R Z1362 u31 31),(R Z2511 u53 53),Z3878⟩,⟨Z782,Z1516,(R (R Z2907 u119 119) u128 128),Z3974⟩,⟨Z952,(R u99 (R u98 Z1828 98) 99),Z3220,Z4059⟩⟩,⟨⟨(R u65 Z446 65),Z1222,Z2266,Z3724⟩,⟨Z622,Z1404,(R u99 Z2623 99),Z3912⟩,⟨Z804,Z1551,(R (R Z2960 u123 123) u125 125),Z3996⟩,⟨(R u82 Z1000 82),Z2065,Z3337,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4127 u109 109),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u82 Z1103 82),(R u34 Z2135 34),Z3491⟩,⟨Z513,Z1268,Z2337,Z3794⟩,⟨Z690,Z1441,Z2699,Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1633 95),Z3003,Z4025⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4147,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u55 (R u7 Z1139 7) 55),(R (R (R Z2195 u35 35) u47 47) u59 59),Z3578⟩,⟨Z546,(R u82 Z1316 82),Z2453,Z3858⟩,⟨Z722,(R Z1498 u125 125),(R u63 (R u55 Z2824 55) 63),Z3960⟩,⟨(R u82 Z912 82),(R u99 Z1780 99),Z3112,Z4044⟩⟩,⟨⟨Z406,Z1199,Z2247,Z3633⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z786,Z1534,(R (R Z2911 u104 104) u128 128),Z3979⟩,⟨Z966,(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z452 65),Z1226,Z2270,Z3737⟩,⟨Z628,Z1413,Z2647,Z3917⟩,⟨Z810,(R u127 (R u95 Z1589 95) 127),Z2965,Z4005⟩,⟨(R u82 Z1012 82),Z2080,Z3417,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1053 117),Z2094,Z3445⟩,⟨(R Z484 u2 2),Z1236,Z2275,Z3756⟩,⟨Z634,Z1427,Z2670,Z3924⟩,⟨Z816,(R u127 (R u95 Z1598 95) 127),Z2972,Z4012⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,(R u82 Z1114 82),(R u98 Z2154 98),Z3505⟩,⟨Z528,Z1283,Z2345,Z3823⟩,⟨Z703,Z1453,Z2753,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1658 u128 128),Z3013,Z4031⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4152,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u95 Z1160 95),Z2224,Z3593⟩,⟨Z556,(R u82 Z1328 82),Z2474,Z3864⟩,⟨(R u95 Z756 95),Z1504,(R u55 Z2863 55),Z3965⟩,⟨Z926,Z1799,(R (R Z3122 u123 123) u128 128),Z4050⟩⟩,⟨⟨(R u1 Z423 1),Z1211,Z2256,Z3690⟩,⟨Z613,(R Z1391 u123 123),(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨Z791,Z1540,(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 Z981 18),Z2025,Z3321,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1077 18),(R (R Z2116 u97 97) u109 109),Z3460⟩,⟨Z491,Z1248,(R (R (R Z2302 u37 37) u47 47) u61 61),Z3762⟩,⟨Z645,Z1432,Z2681,(R Z3930 u109 109)⟩,⟨Z820,Z1617,Z2991,Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4138,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1121 82),(R u98 Z2161 98),Z3553⟩,⟨Z532,(R u18 Z1290 18),Z2371,Z3837⟩,⟨Z713,(R (R Z1473 u31 31) u61 61),(R u117 Z2781 117),(R Z3951 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z3071,Z4035⟩⟩,⟨⟨⟨Z391,Z4157,Z391,Z391⟩,Z1184,Z2230,Z3614⟩,⟨Z565,(R u82 Z1334 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3874⟩,⟨Z779,Z1513,(R Z2885 u64 64),(R Z3971 u109 109)⟩,⟨Z940,(R u34 Z1813 34),(R (R Z3199 u61 61) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z440 65),Z1216,Z2261,Z3718⟩,⟨Z617,Z1400,Z2598,(R Z3908 u109 109)⟩,⟨Z795,Z1546,Z2947,Z3988⟩,⟨(R u18 Z986 18),Z2031,Z3328,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4124 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u34 Z2128 34),Z3467⟩,⟨Z504,Z1260,Z2332,Z3767⟩,⟨(R (R Z670 u69 69) u109 109),Z1438,Z2692,Z3936⟩,⟨Z824,(R (R Z1629 u31 31) u64 64),Z2997,Z4020⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,(R u7 Z1132 7),Z2174,Z3572⟩,⟨Z543,(R u18 Z1303 18),(R (R Z2380 u102 102) u109 109),Z3848⟩,⟨Z719,Z1478,(R Z2805 u102 102),Z3957⟩,⟨(R u82 Z907 82),(R u103 (R u99 Z1777 99) 103),(R (R Z3094 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z4165,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1192,Z2240,Z3619⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),(R u117 Z2525 117),Z3879⟩,⟨Z783,Z1528,(R (R Z2908 u104 104) u119 119),Z3975⟩,⟨Z961,(R u99 (R u98 Z1829 98) 99),Z3221,Z4061⟩⟩,⟨⟨(R u65 Z447 65),Z1223,Z2267,Z3730⟩,⟨Z624,Z1406,Z2624,Z3914⟩,⟨Z805,(R u127 (R u95 Z1583 95) 127),(R (R Z2961 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨(R u82 Z1007 82),Z2070,Z3339,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4129 u109 109),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u82 Z1107 82),(R u34 Z2137 34),Z3493⟩,⟨Z518,Z1271,Z2339,Z3800⟩,⟨Z694,Z1442,(R u117 (R u101 Z2732 101) 117),Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1637 95),Z3004,Z4026⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4148,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u55 Z1142 55),(R (R (R Z2196 u35 35) u47 47) u59 59),Z3579⟩,⟨Z547,(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3859⟩,⟨Z723,Z1500,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3961⟩,⟨(R u82 Z914 82),(R u103 (R u99 Z1789 99) 103),Z3113,Z4046⟩⟩,⟨⟨(R u1 Z408 1),Z1200,Z2250,Z3635⟩,⟨Z599,(R u95 Z1368 95),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨Z787,Z1535,Z2912,Z3980⟩,⟨Z967,(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),Z4065⟩⟩,⟨⟨Z455,Z1227,Z2271,Z3738⟩,⟨Z630,Z1415,Z2652,Z3918⟩,⟨Z812,(R u127 (R u95 Z1592 95) 127),Z2966,Z4006⟩,⟨Z1021,Z2086,Z3432,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1058 117),Z2100,Z3452⟩,⟨Z486,Z1239,(R (R (R Z2297 u37 37) u47 47) u61 61),Z3758⟩,⟨Z637,Z1428,Z2678,Z3925⟩,⟨Z817,(R u127 (R u95 Z1599 95) 127),Z2978,Z4013⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4134,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),(R u98 Z2157 98),Z3521⟩,⟨Z529,Z1286,Z2351,Z3829⟩,⟨Z704,(R (R Z1469 u31 31) u61 61),Z2767,Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z3015,Z4032⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4154,(R u7 Z360 7),(R u7 Z360 7)⟩,(R u95 Z1166 95),Z2226,Z3595⟩,⟨Z558,(R u82 Z1329 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3866⟩,⟨(R (R Z772 u71 71) u111 111),Z1507,(R u55 Z2865 55),Z3966⟩,⟨Z934,(R u34 Z1810 34),Z3177,Z4051⟩⟩,⟨⟨(R u1 Z426 1),Z1212,Z2257,Z3697⟩,⟨Z614,Z1394,(R u98 (R u82 Z2587 82) 98),Z3903⟩,⟨Z792,Z1541,(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u18 Z982 18),Z2026,Z3324,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2117,Z3462⟩,⟨Z492,Z1251,Z2329,Z3763⟩,⟨Z650,Z1433,Z2682,Z3931⟩,⟨Z821,Z1620,Z2992,Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4139,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1126,(R u98 Z2163 98),Z3559⟩,⟨Z539,(R u18 Z1293 18),Z2374,Z3840⟩,⟨Z714,(R u95 Z1474 95),(R u117 Z2783 117),Z3952⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z3087,Z4036⟩⟩,⟨⟨⟨Z396,Z4162,Z396,Z396⟩,Z1187,Z2231,Z3615⟩,⟨Z571,Z1337,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3875⟩,⟨Z780,Z1514,Z2898,Z3972⟩,⟨Z950,(R u34 Z1815 34),(R (R Z3200 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z441 65),Z1217,Z2262,Z3719⟩,⟨Z618,Z1401,(R u55 Z2601 55),Z3909⟩,⟨Z796,Z1547,Z2948,Z3991⟩,⟨(R u82 Z997 82),(R Z2034 u39 39),Z3333,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4125 u109 109),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u18 Z1089 18),(R u34 Z2131 34),Z3488⟩,⟨(R Z510 u66 66),Z1265,Z2333,Z3773⟩,⟨Z671,Z1439,Z2696,Z3937⟩,⟨Z828,(R (R Z1630 u31 31) u64 64),Z2998,Z4023⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4145,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,(R u55 Z1133 55),(R (R (R Z2191 u35 35) u47 47) u59 59),Z3574⟩,⟨Z544,(R u18 Z1305 18),Z2435,Z3849⟩,⟨Z720,Z1481,(R u63 (R u55 Z2811 55) 63),Z3958⟩,⟨(R u82 Z909 82),(R u103 (R u99 Z1778 99) 103),(R (R Z3096 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z4166,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,Z1196,Z2242,Z3620⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),(R Z2538 u97 97),Z3881⟩,⟨Z784,Z1532,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3977⟩,⟨Z963,(R u98 Z1839 98),Z3222,Z4062⟩⟩,⟨⟨(R u65 Z449 65),Z1224,Z2268,Z3733⟩,⟨Z625,Z1407,(R u99 Z2630 99),Z3915⟩,⟨Z807,(R u127 (R u95 Z1586 95) 127),(R Z2963 u125 125),(R Z3998 u109 109)⟩,⟨(R u82 Z1009 82),Z2076,Z3341,Z4085⟩⟩⟩,⟨⟨⟨⟨Z172,(R Z4130 u109 109),Z172,Z172⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3495⟩,⟨Z519,Z1277,Z2341,Z3813⟩,⟨Z695,Z1443,(R u117 Z2733 117),Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1638 95),Z3007,Z4027⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4149,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u55 (R u7 Z1145 7) 55),(R u99 Z2211 99),Z3582⟩,⟨Z548,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z724,Z1501,Z2859,Z3962⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 (R u99 Z1790 99) 103),(R (R Z3118 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z411 1),Z1202,Z2252,Z3637⟩,⟨Z605,Z1370,(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨Z788,Z1536,Z2921,Z3981⟩,⟨Z970,(R u34 Z1917 34),(R (R Z3227 u125 125) u128 128),Z4068⟩⟩,⟨⟨Z460,Z1228,Z2272,Z3739⟩,⟨Z631,Z1423,Z2655,Z3919⟩,⟨Z813,(R u127 (R u95 Z1594 95) 127),Z2968,Z4009⟩,⟨Z1023,Z2088,Z3434,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2106,Z3456⟩,⟨Z488,Z1242,(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨Z638,Z1429,Z2679,Z3926⟩,⟨Z818,(R u95 Z1600 95),Z2989,Z4014⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4135,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),(R u98 Z2158 98),Z3524⟩,⟨Z530,Z1287,Z2367,Z3833⟩,⟨Z705,(R (R Z1470 u31 31) u61 61),Z2773,Z3947⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),Z3016,Z4033⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4155,(R u7 Z363 7),(R u7 Z363 7)⟩,(R (R Z1178 u71 71) u119 119),Z2228,Z3596⟩,⟨Z559,(R u82 Z1331 82),(R (R Z2483 u104 104) u111 111),Z3868⟩,⟨Z777,Z1509,(R u55 Z2866 55),Z3967⟩,⟨Z935,(R u34 Z1811 34),Z3196,Z4054⟩⟩,⟨⟨(R u65 Z434 65),Z1214,Z2258,Z3706⟩,⟨Z615,Z1395,Z2594,Z3904⟩,⟨Z793,Z1542,(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u18 Z983 18),Z2028,Z3325,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4122,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1083 18),(R u34 Z2119 34),Z3463⟩,⟨Z497,Z1256,Z2330,Z3764⟩,⟨Z656,Z1436,Z2690,Z3933⟩,⟨Z822,(R Z1627 u31 31),Z2994,Z4018⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2166,Z3560⟩,⟨Z541,(R u18 Z1297 18),(R (R Z2376 u102 102) u109 109),Z3841⟩,⟨Z715,(R u95 Z1475 95),(R u117 Z2788 117),Z3954⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R (R Z3092 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4163,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1190,Z2233,Z3616⟩,⟨Z575,Z1341,Z2488,Z3876⟩,⟨Z781,Z1515,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3973⟩,⟨Z951,(R u99 (R u98 Z1827 98) 99),(R (R Z3201 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z443 65),Z1218,Z2265,Z3722⟩,⟨Z621,Z1403,(R u55 Z2607 55),Z3911⟩,⟨Z797,Z1548,(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨(R u82 Z998 82),Z2064,Z3335,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z4126 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),(R u34 Z2132 34),Z3489⟩,⟨Z512,Z1267,Z2335,Z3774⟩,⟨Z678,Z1440,Z2697,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1631 u31 31) u64 64),Z3001,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4146,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,(R u55 Z1136 55),(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨Z545,(R u18 Z1306 18),Z2448,Z3854⟩,⟨Z721,(R u95 Z1484 95),(R u63 (R u55 Z2815 55) 63),Z3959⟩,⟨(R u82 Z910 82),(R u103 (R u99 Z1779 99) 103),Z3111,Z4043⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4167,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1197,Z2243,Z3632⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z785,Z1533,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3978⟩,⟨Z964,(R u98 Z1840 98),(R (R Z3224 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z450 65),Z1225,Z2269,Z3735⟩,⟨Z626,Z1412,(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨Z808,(R u127 (R u95 Z1588 95) 127),(R (R Z2964 u123 123) u125 125),Z4000⟩,⟨(R u82 Z1011 82),Z2077,Z3412,Z4091⟩⟩⟩,⟨⟨⟨⟨Z175,(R Z4131 u109 109),Z175,Z175⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3496⟩,⟨Z522,Z1280,Z2343,Z3816⟩,⟨Z701,Z1445,(R u117 (R u101 Z2736 101) 117),Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),(R u95 Z1640 95),Z3010,Z4028⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4150,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u55 (R u7 Z1148 7) 55),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z551,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z725,Z1502,(R u55 Z2860 55),Z3963⟩,⟨Z917,(R u103 (R u99 Z1791 99) 103),(R (R Z3119 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z414 1),Z1205,Z2253,Z3639⟩,⟨Z611,(R u95 Z1372 95),(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨Z789,Z1538,Z2922,Z3982⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),Z3317,(R Z4069 u109 109)⟩⟩,⟨⟨Z472,Z1229,Z2273,Z3741⟩,⟨Z632,Z1424,Z2656,Z3922⟩,⟨Z814,(R u127 (R u95 Z1595 95) 127),Z2969,Z4010⟩,⟨Z1025,Z2089,Z3437,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
