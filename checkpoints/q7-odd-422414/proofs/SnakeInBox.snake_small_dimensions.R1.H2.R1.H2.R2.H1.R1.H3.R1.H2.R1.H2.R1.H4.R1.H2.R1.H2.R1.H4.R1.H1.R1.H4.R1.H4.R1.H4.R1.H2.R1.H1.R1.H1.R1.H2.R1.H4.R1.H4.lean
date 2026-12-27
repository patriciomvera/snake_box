import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360619 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677679662) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 5167996941) (lf 3293443)) (node (node (lf 17043571204107) (lf 1015875) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622097) (lf 119311441649815) (lf 3522881)) (node (lf 47832447000599) (lf 101717107957911) (lf 123160135106764) (lf 3309941)) (node (lf 157232243359766) (lf 35738222010417) (lf 68727060930605) (lf 105563585773596))) (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 13557612686) (lf 3375385)) (node (node (lf 11745222791) (lf 933978) (lf 11745222791) (lf 11745222791)) (lf 132504104607919) (lf 66526963769429) (lf 3244369)) (node (lf 118207768879239) (lf 66524279136281) (lf 1876195) (lf 3539325)) (node (lf 10537345169) (lf 1728707) (lf 925801) (lf 10603675678))) (node (node (node (lf 40133852274697) (lf 16107044922) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 117661972979906) (lf 3227941)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 136903762043033) (lf 3375457)) (node (lf 84628054252196339615170568) (lf 136901614297241) (lf 128108608413863) (lf 9664503824)) (node (lf 319523) (lf 12027736542807803314182) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 16443416787) (lf 3408183)) (node (lf 10182981059645284720658) (lf 12416622771) (lf 1810525) (lf 3342697)) (node (lf 50029859659787) (lf 1548349) (lf 136905372803273) (lf 117657945423896)) (node (lf 1482925) (lf 7047159881) (lf 1693419987324829752) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 126455514972206) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 7315628109) (lf 3482023)) (node (node (lf 25840603750407) (lf 14362124374) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446957) (lf 118761685926038) (lf 3227973)) (node (lf 30238650327047) (lf 101167352135846) (lf 1843297) (lf 3408249)) (node (lf 10671546511) (lf 175926222979120) (lf 16175177901) (lf 10469720092))) (node (node (node (lf 4764917767) (lf 12214747190) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 6510157841) (lf 3375389)) (node (node (lf 26939175854093) (lf 15369764960) (lf 26939175854093) (lf 26939175854093)) (lf 106114751733905) (lf 53332287234073) (lf 3408215)) (node (lf 118209782145171) (lf 66524816023593) (lf 1892455) (lf 86871082516496)) (node (lf 15100780689) (lf 1646787) (lf 16175169768) (lf 117658348077086))) (node (node (node (lf 900812294652502150) (lf 12885450816) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 1744981) (lf 3309863)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 92487031319405306755432466) (lf 136904298930377) (lf 3514795)) (node (lf 12416393353) (lf 106115288604825) (lf 127558852591782) (lf 136349106503696)) (node (lf 1368227) (lf 15503909063) (lf 68727597867093) (lf 12885426211))) (node (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (lf 3154468879) (lf 16443482325) (lf 3211577)) (node (lf 117108257235091) (lf 12685090997) (lf 53332555816989) (lf 3342701)) (node (lf 87421711769747) (lf 68723839311931) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 1368103) (lf 13490512009) (lf 136905573990584) (lf 933923)))) (node (node (node (node (lf 1335435) (lf 11677958190) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 13758980237) (lf 3391755)) (node (node (lf 9731956871) (lf 14362230870) (lf 9731956871) (lf 9731956871)) (lf 91882494582086001678942224) (lf 53332287348821) (lf 3162439)) (node (lf 84023517546404981246148614) (lf 1515577) (lf 15101296856) (lf 3539321)) (node (lf 12953313437) (lf 106115490054320) (lf 925799) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 548922) (lf 13355786375) (lf 13355786375)) (lf 11745468587) (lf 1728595) (lf 3359007)) (node (node (lf 9731956873) (lf 136354475212896) (lf 9731956873) (lf 9731956873)) (lf 7084346957107568115856) (lf 123709622509781) (lf 3211609)) (node (lf 118209782145159) (lf 106115288719541) (lf 7047274535) (lf 100065222246416)) (node (lf 15101075609) (lf 1745097) (lf 64329148424243) (lf 15369224222))) (node (node (node (lf 5033271307) (lf 123158187999296) (lf 5033271307) (lf 5033271307)) (lf 11879686285) (lf 5704933397) (lf 3457327)) (node (node (lf 10403111059) (lf 16107061360) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 8265118743802991411352) (lf 3228003)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 66527500755017) (lf 10200834072)) (node (lf 368681) (lf 8486466154191170060422) (lf 136905641074869) (lf 1597603))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 97318524477583) (lf 48934106587159) (lf 3473723)) (node (lf 117110136316053) (lf 9002857885867424759956) (lf 68725718605853) (lf 3285391)) (node (lf 1286173) (lf 68723570860061) (lf 1941675) (lf 136349643374616)) (node (lf 56628540137479) (lf 1663051) (lf 1711436585663037500) (lf 1015843)))) (node (node (node (node (lf 873787397950750854) (lf 13087719478) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524455) (lf 1654982) (lf 3178773)) (node (node (lf 10671480971) (lf 827482) (lf 10671480971) (lf 10671480971)) (lf 106114751783081) (lf 53332287348761) (lf 3195211)) (node (lf 87421443301511) (lf 35737953558553) (lf 827491) (lf 3391869)) (node (lf 15100797081) (lf 680003) (lf 1974385) (lf 10603487262))) (node (node (node (lf 11208417415) (lf 15033172026) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 63227757748243) (lf 3490079)) (node (node (lf 1543675923) (lf 16107044965) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 136904298930391) (lf 3490139)) (node (lf 1253401) (lf 106115288719513) (lf 6912794663) (lf 13087408144)) (node (lf 1008911880251736208) (lf 1876181) (lf 1666395641519685682) (lf 136350046027806))) (node (node (node (lf 2885902347) (lf 131954281152576) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 6241820693) (lf 3277107)) (node (node (lf 14161240211) (lf 1015922) (lf 14161240211) (lf 14161240211)) (lf 3825639445) (lf 1558296054712647754) (lf 3359079)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 132506789404873) (lf 10201022488)) (node (lf 1482915) (lf 7047028807) (lf 66528305946681) (lf 1335386))) (node (node (node (lf 112709673787531) (lf 933955) (lf 112709673787531) (lf 112709673787531)) (lf 96218677297294) (lf 1540279456911376406) (lf 3375425)) (node (lf 17044108140551) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3391859)) (node (lf 10478164998020038606860) (lf 106115557138589) (lf 15235375275) (lf 10940022812)) (node (lf 100616656707719) (lf 1679437) (lf 3187075) (lf 105564793733166))))) (node (node (node (node (node (lf 155659) (lf 123156980039726) (lf 155659) (lf 155659)) (lf 127005875298439) (lf 761933) (lf 3326211)) (node (node (lf 17043571204103) (lf 1597564) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446959) (lf 118211661586583) (lf 3547567)) (node (lf 30238650327059) (lf 101717107859607) (lf 123160135106716) (lf 3342709)) (node (lf 157232243359758) (lf 1441187618913452080) (lf 68726792233005) (lf 10469531676))) (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 7584096333) (lf 3424537)) (node (node (lf 11745353871) (lf 16643981402) (lf 11745353871) (lf 11745353871)) (lf 132503030849681) (lf 53332287332377) (lf 3293521)) (node (lf 118209782161559) (lf 35737953542169) (lf 1908965) (lf 3383707)) (node (lf 12953297049) (lf 1859779) (lf 7584161841) (lf 105563719991326))) (node (node (node (lf 40134926082057) (lf 933946) (lf 40134926082057) (lf 40134926082057)) (lf 3288702989) (lf 963886882651390098) (lf 3260709)) (node (node (lf 3422740499) (lf 16644874360) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 136904298930389) (lf 3408225)) (node (lf 10330573028832560988168) (lf 106115288703129) (lf 127558852821190) (lf 126453501706256)) (node (lf 352291) (lf 14430052551) (lf 66528306159669) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 14362894422) (lf 10403045515) (lf 10403045515)) (lf 3288719399) (lf 14295916693) (lf 3424567)) (node (lf 10182981059645553156114) (lf 12685058227) (lf 53332555817045) (lf 3178861)) (node (lf 50031738740763) (lf 35738222026805) (lf 136905372803241) (lf 10201284632)) (node (lf 1876141) (lf 7047028745) (lf 136904835801273) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 7315496973) (lf 3514795)) (node (node (lf 9961448974183116652550) (lf 15369683030) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 35737416572945) (lf 118761685827734) (lf 3260741)) (node (lf 47830836371463) (lf 101167352135830) (lf 6510321753) (lf 3424633)) (node (lf 87421510402190) (lf 12953559225) (lf 15906480301) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 7584096273) (lf 3391773)) (node (node (lf 3288473613) (lf 126458870415456) (lf 3288473613) (lf 3288473613)) (lf 132504104607913) (lf 66526963769369) (lf 3424599)) (node (lf 100615985488007) (lf 66524816023577) (lf 7047274595) (lf 9663963152)) (node (lf 15101075613) (lf 1679555) (lf 132506990739632) (lf 10603937822))) (node (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 5973385299) (lf 3244331)) (node (node (lf 5570453523) (lf 15435972710) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 123709622395033) (lf 3539297)) (node (lf 14564139161) (lf 136902151184553) (lf 127008761233574) (lf 9664692240)) (node (lf 1400995) (lf 14430036103) (lf 68727597867061) (lf 12886237248))) (node (node (node (lf 13624369291) (lf 15033983072) (lf 13624369291) (lf 13624369291)) (lf 3154436111) (lf 14832803989) (lf 3359035)) (node (lf 99516339626131) (lf 16443187381) (lf 68725718605909) (lf 3162479)) (node (lf 87421711769739) (lf 68723570860085) (lf 1941731) (lf 126454038577176)) (node (lf 30239724216359) (lf 15638143177) (lf 136904768684216) (lf 1335410)))) (node (node (node (node (lf 1597579) (lf 12214288438) (lf 1597579) (lf 1597579)) (lf 3288670217) (lf 15906611405) (lf 3244301)) (node (node (lf 10671497359) (lf 136353804124246) (lf 10671497359) (lf 10671497359)) (lf 106114751783085) (lf 48934106603545) (lf 3211591)) (node (lf 87421443301523) (lf 35737953558581) (lf 1859683) (lf 3187075)) (node (lf 15100797085) (lf 1597507) (lf 925743) (lf 10469916700))) (node (node (node (lf 10134610055) (lf 1597498) (lf 10134610055) (lf 10134610055)) (lf 11611234443) (lf 63227757764691) (lf 3408159)) (node (node (lf 11879456911) (lf 15033401440) (lf 11879456911) (lf 11879456911)) (lf 8855301943827497320616) (lf 136903762043093) (lf 3359067)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 57731273252903) (lf 9664151568)) (node (lf 15101075601) (lf 1876169) (lf 63228563054643) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 12885729344) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 6241853525) (lf 3211569)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 9150593986187708924056) (lf 3260771)) (node (lf 50029859676187) (lf 9150418326558640242840) (lf 66527500754985) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 1646665) (lf 136355885383860) (lf 14362001443))) (node (node (node (lf 42333143965709) (lf 15436636262) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688294) (lf 1540279456911474758) (lf 3506491)) (node (lf 1237015) (lf 1499191) (lf 68725987057749) (lf 3342703)) (node (lf 51129237069845) (lf 68723839311925) (lf 15906463915) (lf 10201563160)) (node (lf 88859811084653856798556166) (lf 1486229663507824650) (lf 1711436585662906428) (lf 1335420)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 13557612686) (lf 3227925)) (node (node (lf 11745222795) (lf 1876058) (lf 11745222795) (lf 11745222795)) (lf 97318524493969) (lf 66526426882121) (lf 3244363)) (node (lf 100615985504407) (lf 66524816023607) (lf 860261) (lf 3416479)) (node (lf 12953313425) (lf 811075) (lf 7584194665) (lf 10940039198))) (node (node (node (lf 13355901063) (lf 827450) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 63228026183699) (lf 3522847)) (node (node (lf 1812111379) (lf 16108003440) (lf 1812111379) (lf 1812111379)) (lf 32439284441139) (lf 123709622509721) (lf 3539291)) (node (lf 31337759301653) (lf 136902151184567) (lf 13208337187768711561254) (lf 117657408552976)) (node (lf 1008911880251703440) (lf 1026937276964864194) (lf 1666395090623021106) (lf 10604216350))) (node (node (node (lf 5033385995) (lf 12885835840) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 7852433429) (lf 3309875)) (node (node (lf 14161436819) (lf 16644014200) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 1558296054712647706) (lf 3178857)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 132506789404841) (lf 105563317338136)) (node (lf 1417385) (lf 729161) (lf 1693419988130267224) (lf 15033172003))) (node (node (node (lf 918828891648401546) (lf 1597554) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 1540278906820018198) (lf 3408193)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 105181121531399715324264476) (lf 3424627)) (node (lf 14832345243) (lf 106115557073053) (lf 1663147) (lf 95667980976156)) (node (lf 127005875314855) (lf 630859) (lf 3195139) (lf 11677491246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 893005) (lf 3350935)) (node (node (lf 25840603766799) (lf 14362034262) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 118761685926086) (lf 3178821)) (node (lf 47830836371475) (lf 100617327796375) (lf 123160135041180) (lf 3252619)) (node (lf 157232243326990) (lf 175926223011896) (lf 13429734148748914294828) (lf 13087506460))) (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 6510190609) (lf 3490073)) (node (node (lf 6420178585566483398790) (lf 1015898) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132504104607917) (lf 66526426865689) (lf 3162451)) (node (lf 100615985488019) (lf 66524816023605) (lf 1941733) (lf 83572547584016)) (node (lf 15100780697) (lf 630857) (lf 925745) (lf 10603749406))) (node (node (node (lf 756688309946753158) (lf 16643981370) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 116562394103954) (lf 3309861)) (node (node (lf 5570224147) (lf 1015909) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 123709622493337) (lf 3440993)) (node (lf 10330573028832560971784) (lf 136902151184565) (lf 127558852821158) (lf 131951059927056)) (node (lf 417827) (lf 15503794375) (lf 68727329415253) (lf 475171))) (node (node (node (lf 11476787339) (lf 737347) (lf 11476787339) (lf 11476787339)) (lf 3288719375) (lf 14832836821) (lf 3506487)) (node (lf 86321931657363) (lf 12148170901) (lf 53332555817037) (lf 3244397)) (node (lf 50031738707987) (lf 35738222026797) (lf 8855486620552901755048) (lf 123155503644696)) (node (lf 1876149) (lf 14564270279) (lf 136905574121688) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 11677876270) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 14832738507) (lf 3547567)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 118211594469526) (lf 3293509)) (node (lf 47832447049751) (lf 101167352037526) (lf 193520556802136) (lf 3449251)) (node (lf 10671595673) (lf 12953559217) (lf 132507057627309) (lf 15369207836))) (node (node (node (lf 9597689991) (lf 12214829110) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 1513271053890715720) (lf 3490077)) (node (node (lf 3288473609) (lf 131956428636256) (lf 3288473609) (lf 3288473609)) (lf 132503030800529) (lf 66526426767385) (lf 3490135)) (node (lf 118208171532423) (lf 66524279021593) (lf 57731273482279) (lf 10939924496)) (node (lf 12953264273) (lf 1745091) (lf 16175169712) (lf 123155906297886))) (node (node (node (lf 1006739467) (lf 117660629778496) (lf 1006739467) (lf 1006739467)) (lf 15906218155) (lf 6241820755) (lf 3309867)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 819754100241744018) (lf 136904298930329) (lf 3162467)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 1908841) (lf 85772107743256)) (node (lf 1466531) (lf 15503777927) (lf 112434528969722038816768052) (lf 1597475))) (node (node (node (lf 13624500363) (lf 1876035) (lf 13624500363) (lf 13624500363)) (lf 11142049619144025096206) (lf 9003002018649834406036) (lf 3391803)) (node (lf 99516339658901) (lf 12685058197) (lf 68725718605901) (lf 3211631)) (node (lf 85772310036618) (lf 33539064438813) (lf 15906660555) (lf 131951596797976)) (node (lf 56628540153895) (lf 15638012041) (lf 68727329235005) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 15906480269) (lf 3244303)) (node (node (lf 11745239183) (lf 14362312790) (lf 11745239183) (lf 11745239183)) (lf 97318524526737) (lf 53332287348809) (lf 3342663)) (node (lf 100615582834835) (lf 66524279136309) (lf 13060754226330580041762) (lf 3219847)) (node (lf 10671562897) (lf 581699) (lf 843823) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 14362001466) (lf 11208351879) (lf 11208351879)) (lf 11745452171) (lf 63228026200147) (lf 3440927)) (node (node (lf 792713258540826760) (lf 15435874405) (lf 792713258540826760) (lf 792713258540826760)) (lf 8855234388183685070992) (lf 119311441764505) (lf 3391835)) (node (lf 7895918115861830975622) (lf 136901614297269) (lf 6913024071) (lf 105562780467216)) (node (lf 864778000343957648) (lf 1745101) (lf 1666395641519816786) (lf 131951999451166))) (node (node (node (lf 2885804043) (lf 15369502784) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 7852466261) (lf 3162419)) (node (node (lf 14161207443) (lf 16107143280) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 51133398278171) (lf 3309923)) (node (lf 32437539397651) (lf 9150449853405299277976) (lf 108807456308923179341512744) (lf 95667712540696)) (node (lf 1384611) (lf 598087) (lf 134705476960436) (lf 14362632278))) (node (node (node (lf 9887797121270329483274) (lf 16107044931) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768688270) (lf 12617969311018801217558) (lf 3522875)) (node (lf 17044108140563) (lf 31339772796951) (lf 68725987057741) (lf 3482023)) (node (lf 51131384569877) (lf 68723839311917) (lf 1859787) (lf 86871887822876)) (node (lf 100617059377319) (lf 1679563) (lf 1711436585126035516) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 12214550582) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 1654926) (lf 3277077)) (node (node (lf 96217938911367) (lf 15435874394) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 48934106505241) (lf 3342667)) (node (lf 118208171548823) (lf 31339772715033) (lf 893029) (lf 3441021)) (node (lf 15100797073) (lf 1630403) (lf 925805) (lf 95668115193886))) (node (node (node (lf 13356032135) (lf 1876026) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 102157552558725185994768402) (lf 3178789)) (node (node (lf 3422724115) (lf 933989) (lf 3422724115) (lf 3422724115)) (lf 32439284424723) (lf 136903762043081) (lf 3244381)) (node (lf 48932092846103) (lf 101717107875993) (lf 128108608643271) (lf 9664413712)) (node (lf 1008911880117485712) (lf 1630279) (lf 2007157) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 136352327729216) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 14564368595) (lf 3326259)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 1558296054712582170) (lf 3211625)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 136904835915977) (lf 10201096216)) (node (lf 1482921) (lf 860233) (lf 1693419988130267192) (lf 15033720928))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622125) (lf 119311441748167) (lf 3440961)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 123709890928797) (lf 3506547)) (node (lf 8117414155484147122316) (lf 103915929829532) (lf 129757540335786) (lf 100066027552796)) (node (lf 100617059360903) (lf 6241755211) (lf 3227907) (lf 13087653934))))) (node (node (node (node (node (lf 1138823) (lf 15369355310) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 630797) (lf 3449251)) (node (node (lf 25840603750411) (lf 123159664394326) (lf 25840603750411) (lf 25840603750411)) (lf 35737416605713) (lf 972895731106496662) (lf 3195205)) (node (lf 47832446984211) (lf 828762948696850582) (lf 121510263619740) (lf 3375481)) (node (lf 1288046537603203086) (lf 175926223011888) (lf 16175177933) (lf 117658213859356))) (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 7584096329) (lf 3522841)) (node (node (lf 1187857) (lf 15033213024) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 66526963769417) (lf 3359063)) (node (lf 118208171532435) (lf 35737953443865) (lf 2007269) (lf 85771570872336)) (node (lf 12953297041) (lf 11953940565911115726914) (lf 132507057856689) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 1015866) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 117661905731730) (lf 3326245)) (node (node (lf 3422773267) (lf 1876092) (lf 3422773267) (lf 3422773267)) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3490145)) (node (lf 14563877015) (lf 136901614280857) (lf 1044962122311188646) (lf 9664610320)) (node (lf 811043) (lf 127008023060679) (lf 68727329415221) (lf 1335354))) (node (node (node (lf 13624270987) (lf 1597530) (lf 13624270987) (lf 13624270987)) (lf 3154468903) (lf 16443449557) (lf 3522871)) (node (lf 99516071190675) (lf 16443154611) (lf 68725987057755) (lf 3309933)) (node (lf 50031738707979) (lf 35738222026781) (lf 9150634525732254580904) (lf 10201374744)) (node (lf 1026919682631073954) (lf 15638012103) (lf 136905574121656) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 15906480331) (lf 3383707)) (node (node (lf 9731956875) (lf 131955757547606) (lf 9731956875) (lf 9731956875)) (lf 62126769446929) (lf 1777753) (lf 3342661)) (node (lf 47832446984199) (lf 100617260679318) (lf 15101305049) (lf 3506553)) (node (lf 10671595665) (lf 12953526449) (lf 1080994217999302828) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 12885426234) (lf 11208302727) (lf 11208302727)) (lf 10994466657705893576714) (lf 1513271052548505616) (lf 3522845)) (node (node (lf 10035244958226898321416) (lf 15033319520) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3539287)) (node (lf 118209782210711) (lf 94300641405253634983526424) (lf 7047274567) (lf 95667175669776)) (node (lf 15100747921) (lf 1679561) (lf 16175136944) (lf 10604027934))) (node (node (node (lf 2885787659) (lf 12885639232) (lf 2885787659) (lf 2885787659)) (lf 12685025453) (lf 7852433491) (lf 3326251)) (node (node (lf 12013707411) (lf 15436054630) (lf 12013707411) (lf 12013707411)) (lf 98968060313746) (lf 136903761928345) (lf 3195235)) (node (lf 1269787) (lf 136901614182553) (lf 66528037642343) (lf 86871619387416)) (node (lf 1859747) (lf 127008023044231) (lf 112434676557187076642734132) (lf 1335363))) (node (node (node (lf 15944059559947) (lf 1876163) (lf 15944059559947) (lf 15944059559947)) (lf 97318524510351) (lf 1761367) (lf 3440955)) (node (lf 117108525703317) (lf 16443220149) (lf 51133398229021) (lf 3244399)) (node (lf 86871821664394) (lf 68723570860077) (lf 1941707) (lf 10201481240)) (node (lf 30239724199943) (lf 1044953874296258696) (lf 1711436585663037532) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 1062970472097464460) (lf 3457297)) (node (node (lf 96217938911371) (lf 15033172058) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849709) (lf 66526963769431) (lf 3162443)) (node (lf 118207768879251) (lf 35737953558569) (lf 1035953273856082082) (lf 3375485)) (node (lf 12953313433) (lf 614467) (lf 201218144911406) (lf 10469998620))) (node (node (node (lf 13355835527) (lf 737338) (lf 13355835527) (lf 13355835527)) (lf 783720904639398026) (lf 63228026216531) (lf 3473695)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 123709622509769) (lf 3440987)) (node (lf 7896026202252887867526) (lf 106115288719529) (lf 6913024039) (lf 9664225296)) (node (lf 1008893188419813520) (lf 1876173) (lf 1666395641519816754) (lf 10604134430))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 5973385237) (lf 3227955)) (node (node (lf 12013756563) (lf 16643981426) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 51133398212635) (lf 3342691)) (node (lf 32437539397643) (lf 33539064487979) (lf 136905372803303) (lf 100065759117336)) (node (lf 1417379) (lf 5973286983) (lf 2039929) (lf 737315))) (node (node (node (lf 95117487743115) (lf 16107724912) (lf 95117487743115) (lf 95117487743115)) (lf 96768768655502) (lf 1540279456911474710) (lf 3350935)) (node (lf 30238247673875) (lf 31339772698647) (lf 68725987057693) (lf 3359091)) (node (lf 10478164998020038606868) (lf 68723839311901) (lf 1859755) (lf 10469269532)) (node (lf 127005338443943) (lf 1663115) (lf 3162371) (lf 11677417518)))) (node (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 1622158) (lf 3211543)) (node (node (lf 10671480967) (lf 16107044954) (lf 10671480967) (lf 10671480967)) (lf 106114751783057) (lf 66526426882073) (lf 3211601)) (node (lf 100615582834823) (lf 66524279136297) (lf 958565) (lf 3506557)) (node (lf 15101075615) (lf 1663171) (lf 7584194609) (lf 100066161770526))) (node (node (node (lf 22541666230281) (lf 15435874362) (lf 22541666230281) (lf 22541666230281)) (lf 7315234859) (lf 118211795902611) (lf 3195173)) (node (node (lf 5570207763) (lf 1876082) (lf 5570207763) (lf 5570207763)) (lf 63225878470707) (lf 119311441666201) (lf 3318163)) (node (lf 10330573028832560988180) (lf 136901614297257) (lf 128108608643239) (lf 123154966773776)) (node (lf 1335331) (lf 56630687883271) (lf 68727597867123) (lf 11678277678))) (node (node (node (lf 80396297311661228071944203) (lf 12885917760) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3288719403) (lf 14832804051) (lf 3359031)) (node (lf 1220629) (lf 7852236853) (lf 1558295504352788506) (lf 3309929)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 136904835915945) (lf 13087473688)) (node (lf 1876137) (lf 598025) (lf 1693419988130136120) (lf 1876003))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 119311441748119) (lf 3506497)) (node (lf 47830433718279) (lf 1396146124410372118) (lf 123709890863261) (lf 3539315)) (node (lf 1302559) (lf 1581121) (lf 1941613) (lf 10469457948)) (node (lf 127005875364007) (lf 7315497035) (lf 3260675) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa16142828f0ff1 0xa1439782830e69 0x202404a8742850b 0x202246ec5910b26) (w 0x202a46fc8c90b26 0x237e46f85910b2a 0x18c236cc7230db1 0x238e33c88e18e46)) (q (w 0x19420e48e58302 0x23a6255876a91cf 0xe1a475c7230cf1 0x12ac3b648ed91c6) (w 0x602477c8d3115a 0x25420e48f182c6 0x1a06306868091e7 0x23a646688e91155))) (q (q (w 0x18e41c4860b0cfd 0x23de386870a91eb 0x23ee2ee88f98cfa 0xcc20f48fd8712) (w 0x24060b1883891ff 0x1b1225fc4bf0775 0x241638589038e1a 0x20fa2a7c54f0bb5)) (q (w 0x1b02483c89d02c6 0x1c8c383490991c2 0x243603f841c9217 0x1d0a335c7230cd5) (w 0x1ca2487c8c90856 0x244e3da89118856 0x74c34686bf0c89 0x197a48bc3a7122b)))) (q (q (q (w 0xef420c490b9216 0x246e188830a9233 0x15a248ec3c90831 0x18c20e491f843a) (w 0x248e1fa841c9243 0x107a31dc60d0c75 0x10ac3a449258122 0x24a646988b1124f)) (q (w 0x1e42495c035083d 0x23c2496c89f09d2 0xd9c3c8492f821a 0x24ce1de841e9263) (w 0x24ca49ac093083d 0x3cc185493780fe 0x24ee090848a9273 0x195249ec1630305))) (q (q (w 0xb1c31e86558e26 0x4bc0c5493f83a6 0x250e18d82f89283 0x25161f385410acd) (w 0x1224a3c3690705 0x3ec0c24949805e 0xb3617082cc9297 0xd644a6c66b0cf1)) (q (w 0x6124a7c369070a 0x69442849518c6a 0x1c1430d49538346 0x1af438286888c37) (w 0x255e27c8955874e 0x17aa4acc1ff0a89 0x238c0c2495b8982 0x1c6c361495d870e))))) (q (q (q (q (w 0x1f5400c495f8e32 0x28c3fa496190c6 0x2596307871692c7 0x19fc363c6c90d8d) (w 0x25a6303866292cf 0x2594318496b85fa 0x1c6438d867a8c63 0x1aca4b7c38712db)) (q (w 0x25ce36089718e46 0x19b24bac60b0ce5 0x25de319866d8e36 0x624bac9750d71) (w 0x1c5a3ecc8670fb2 0x220c00c497992e2 0x1f2c00c497b8fe6 0x21ac00c47cb9096))) (q (q (w 0x1f1c00c47dd8fba 0x12d425f47c79066 0x18263048650897f 0x200a328c0990fb9) (w 0x1c8c32f497d8146 0x260647c85de92ff 0xbf44c1c97f0cf1 0x261e3058664930b)) (q (w 0x18d44c4c70d0d55 0x1a9a4c6c4791317 0x2646383898f8e46 0xbfa4c9c9690c69) (w 0x624cac639130e 0x224a3e1c8190f86 0x265e426881b0636 0x20aa4ccc1ff061d)))) (q (q (q (w 0x266e40f881b092e 0x18e238cc71b0e31 0x13042f4460b8c16 0x1a9e47586a68c73) (w 0x207c428831b1161 0x19a438a863e933b 0x28c13a466983a6 0x222c3ea81e6933f)) (q (w 0x268634283a68fab 0x1fce46387f303cd 0x268e2c985950aa9 0x18160e986050c8d) (w 0x191e1d382d91229 0xc3a48ac967070d 0x62a4d2c1c9039a 0xe8424649a7812e))) (q (q (w 0x28c0c549a9873a 0x26b615083909357 0xd6c4d7c66d0cc1 0x1c6c35a49b185fe) (w 0x23524dac6a91367 0x107a4dbc8cf0aae 0x10dc26d49b98792 0x223c2ab888c9377)) (q (w 0x7dc2ad8548937b 0x198c3868950937f 0x254618885e88cc7 0x107c20c80670149) (w 0x270e1ce83d09383 0x15224e2c98d0309 0x7fc13c49c783fe 0x10741e8806d1393)))))) (q (q (q (q (q (w 0x1e5a4e5c09b083e 0x1e3a4e6c36906ce 0x210a4e7c83f06ce 0x216a4e8c79306ce) (w 0x20424e9c84f086e 0x152a4eac77b06ee 0x9ca4ebc39d0746 0x276614b85ad049a)) (q (w 0xcba4edc8f50309 0x62197c8c10cd2 0x62334c7bf0ffa 0x16ba3dfc9a9134a) (w 0x162c2be49a5852e 0x16a22c5c3f50462 0x12222c6c3bb0b1a 0x12d625a89dd887e))) (q (q (w 0xb3a103c1c9040d 0xa6413b49df85ce 0x5443c749e183ea 0x179a4f1c83f0f66) (w 0x16ba4f2c5230a4e 0x125c40749e787d6 0x13c444b49e98ffe 0x107a4f5c78b1166)) (q (w 0x15342d749ed879a 0x27c6140838893df 0x19bc37dc70d0df5 0x1c8e39186f693e7) (w 0x15fc2d649f58cf2 0x27e62bf85aa93ef 0xac24fdc3cb083d 0x10ac39e49fd843e)))) (q (q (q (w 0x1062500c89f13ff 0xe12501c39d073e 0x281e2f98a0592da 0x282637c871b0cc1) (w 0x1c7237bc9650ded 0x181e38585f30c0e 0x1c22385c03b083d 0x25341ad49658e32)) (q (w 0x1c4c2fb4a0b870a 0x74c002863d141b 0x28462a685dc941f 0x177a509c5c10bbd) (w 0x16fc3dc4a158956 0x1be638d86f8942f 0x1eea50cc57f0b51 0x17dc0024a17942e))) (q (q (w 0x197c17d45f78bf2 0xa842d745f98c1e 0x286e01e841e8cbf 0xbfa50ec5bf0b71) (w 0x178250fc359135e 0x72c13c4a219216 0xc6c3b84a238392 0x25341ae4a258632)) (q (w 0xaac1be8390944f 0x28ae0ed81dd1453 0x17ca306c60d0ce9 0xc8450a46758b7e) (w 0x28b6051841c942b 0x145e0e785210a2d 0xe22517c66b0e2d 0x8a413c4a318636))))) (q (q (q (q (w 0x26bc17c4a3383d2 0x28de21587b4946b 0x16ea51cc31b0f45 0x10ac39d4a3b857e) (w 0x28fe1e18418947b 0x29061c2898305f5 0x9d24d7c9af06b1 0xe41044a43842e)) (q (w 0x291613a8279042e 0xe42523c2bf06b5 0x15642d44a49866e 0x292e21588d08ab3) (w 0x1a92526c27b0b5d 0x1a5a352c6850e26 0x28c3344a4f8e26 0x15342a34a51813e))) (q (q (w 0xfa41f3822694a7 0x29562d787b4844f 0xa1440582810e89 0x296615c830a94af) (w 0x62a52dc32110b9 0xeea52ec09f0072 0x123424483c30962 0x12dc1e1848a94bf)) (q (w 0x117422f851094c3 0x298e5308a5f0776 0x1e02532c3c90841 0xf42464a6786e2) (w 0x11941dd4a698072 0x29b60f082b694d7 0x16a42d682210acd 0x12c425b83ba94df)))) (q (q (q (w 0x29ce1e5848c94e3 0xd5253ac4c90775 0x117c1dd4a7783b6 0x17ac17585d494f3) (w 0x127c2ef4a7b8bca 0x159253fc5bf14fb 0x2a062f285e90446 0x1082541c23504f1)) (q (w 0x8641034a858146 0x62543c30f0616 0x17d23a9c75f0ea6 0x1a12307c60f0e2e) (w 0x28361d38005141a 0x2a2615d82bd141d 0x1e1a0eac1d50031 0xf42545c88502b2))) (q (q (w 0x24542864227844e 0x140c1da8504922b 0x141625f893a8a07 0x24ee2f282230bd1) (w 0x1432546c98b08ed 0x2a460c08a8f9212 0xc2a549c0fd0301 0x1c6c3194a958596)) (q (w 0xfc1968142952f 0x2a664bb835c807f 0xbea54dc4b90911 0xddc1c246638cc6) (w 0x26064c08384953b 0x183e26c860f0d65 0x11b6241848108d9 0x12254fc2ab0b55))))))) (q (q (q (q (q (q (w 0x16ba550c03107d2 0x2a5c35a4aa38aae 0x58c26e88f10d6b 0x1c4c34b83f2952f) (w 0xeea34bc3a70d0a 0x27ba552c4cb098a 0xe242f089ef84f6 0x130c53a4aa78656)) (q (w 0x2aa60a8818094eb 0x1372555c3c90919 0x290c13c4aad89ce 0x107c01a89c09487) (w 0x24860358920955f 0x136c4b9c9730a19 0x16d436486fc9563 0x19dc34e4ab38d72))) (q (q (w 0x2ad600283f30c06 0xbea4c3c9870d59 0x2ade0c089939326 0x1aae35589030a19) (w 0x612481c53905fd 0x60255cc4771316 0x156c2a2498d931a 0x3c40a64abb83f6)) (q (w 0x1a3e34783a681e3 0x62a55ec0990839 0x25b42fa4abf8132 0x2b0e1b483851583) (w 0x1ab2562c95f0bdd 0x11a428846ad8d92 0x199e3418666958f 0x2b26242803b0911)))) (q (q (q (w 0x2b2e20e80370831 0xd6a566c3410bd1 0xec2104acf86e2 0x2b4e247851095a3) (w 0xf4256ac0930f39 0x14321e8c4191596 0x12e45404ad7891e 0x2b6e25c851095b3)) (q (w 0xc241858039040d 0x2b7e086818095bb 0x1a12570c4130a21 0x1a161d386cd0e26) (w 0xc2a571c98908ed 0x8642f54ae581aa 0x1512573c55f0a8a 0x1a241d34ae983f6))) (q (q (w 0x2bae1e6854a8d13 0x247e2a1891f0a95 0xf42576c5570bc9 0x2bc61dd8aef87ea) (w 0xc2a579c21d0ac9 0x58c26e4af5823e 0x123409184d295ef 0x1a341d34af9890a)) (q (w 0x1a9635283a68d1b 0x1aca35cc6c90d71 0x43417d46b391d6 0x2bee53788de91d7) (w 0x178457ec8f90709 0x2c061b0839095ff 0x1212581c54d0bb5 0x28bc2f94b058792))))) (q (q (q (q (w 0x2c262ab85a8960f 0x17a2585c32b1301 0xe8c28b4b0d8676 0x86e10d89488a2f) (w 0x812167c1cd059d 0xe8422142058392 0x175629385d48887 0x8da222c3a10889)) (q (w 0xe8422042378396 0x111e1d084468883 0x2512104c1c90411 0x149c2e949458a46) (w 0x159629185648ba7 0x163a2b4c5230ad1 0x148c2b3458f8a4a 0xb360e682cc8acf))) (q (q (w 0x295a4a4c1cd13bd 0x26452849df86fe 0x8be0e1822e94a3 0xfca2aac51b0aa9) (w 0x147c2e743f3872e 0x173628f85cc8b9f 0xb1a164c1c50591 0x71416242c7838a)) (q (w 0x161628e8584858b 0x7ca21ec3990879 0xe541e041f38382 0x14560e385148783) (w 0x12d24d1c51b1345 0x25c54144b5822e 0x288e5118a4494af 0xcba49fc1c5127d)))) (q (q (q (w 0xe74113432f8fda 0x29161cb8ab4844f 0x297a4e5c0131395 0x26a45314a5f9352) (w 0x16360f1858c94c7 0x12300c6010009 0x17ec00246038c06 0x17f62fe80048bf7)) (q (w 0x17a002c5ff0009 0x18f40e9405f8c22 0x184631f81d28bff 0x74a31ec64103a5) (w 0x19140e9463f8c86 0x190634383a683a7 0x165a1d3c68b074d 0x1bb42cb46438dde))) (q (q (w 0x1a1e37985968c8b 0x18aa2cbc6eb0b2d 0x1c6c02f462b8e36 0x188e386862280bf) (w 0x189230bc6f50c2d 0x1b2431646258d92 0x189e34186268c5b 0x1b32317c6830c5d)) (q (w 0x1c4c34846838e26 0x165e38985968d17 0x1a62348c7150d9d 0x1c542fd46998e2a) (w 0x184638a86108bf7 0x1b42320c7150c81 0x1c1432b46c98e0a 0x17f638285fc8caf)))))) (q (q (q (q (q (w 0x1a2231ec7050c79 0x1bc436946898e0a 0x1637880048d9b 0xe9a31fc6f10c7d) (w 0x1afc35143a78de2 0x180635f86008d47 0x193a346c6bf0d19 0x19dc32e464f8cee)) (q (w 0x180e33b86028cbb 0x620e4c1c90031 0x73c00c41d983b2 0x6fe0df8018839f) (w 0x620e5c1cb0031 0x75c00c41cd839a 0x19de3e7801883af 0x6235fc79b0031))) (q (q (w 0x1fac00c46cf8fc6 0x1b4e3f380188da3 0x62375c7790031 0x1cb400c46ed8fde) (w 0x2e00581e68033 0x79a008c01103cd 0x1f440f34015802a 0x14641cd851483cf)) (q (w 0x1bbe10e89448a2b 0x6fa0e7c3a3039d 0xe4c33b41bf8f9a 0x79e43781e68cef) (w 0x1b3a35fc7a70d7d 0x21ec36846cf90e6 0x1b4e43b86d28da3 0x1bb2375c7850dd5)))) (q (q (q (w 0x1ce400c46ed90fe 0x1bc600389ca8033 0x2b3a2c6c39d0b19 0xc0416646f382b2) (w 0x4400581cc859b 0x1bd61b383848603 0x13fc26d81590ef5 0xcac54e470589c2)) (q (w 0x1c4e20985ac8e1b 0x245a38ac32b0711 0x2a1a38dc5510aa6 0xe1a396c00901aa) (w 0x1ad40c147398d02 0x196e300865a8ef3 0x1e6e2ef899108ed 0x10723e6c3750c09))) (q (q (w 0x25e426e47cf87e2 0xdc427881590bea 0x4ac09281ce8fa3 0x1f9e19583848fc7) (w 0x10c455547eb86d2 0x21be55785488fdf 0x110a48bcac1070d 0x180c36b494581aa)) (q (w 0x17d431881829397 0xe2447c85e09507 0x16a413d854d156b 0x2c3344acf8b5a) (w 0x5b2587c011002a 0x54c5494b118012 0x6c40d587550ef6 0x1aec13d87389627))))) (q (q (q (q (w 0x2c5626e857f0b5a 0x245a58bc2b91235 0x16a42d7857f04f6 0x127c57149178aae) (w 0xc445804ae38c6a 0x4a409886689603 0x2c6e10b83089633 0x2c762da86f70bdd)) (q (w 0x136a58fc57f0bdd 0x26d423b4b2192f2 0x10dc24f80fd09b6 0x1e6e080879a9647) (w 0x201c1a2834b161d 0x2c9e35a84da964b 0x1e743aa81531526 0x17d2594c19f0362))) (q (q (w 0x2c842f94b2b93ee 0x1fdc590c37102b2 0x203c2df8b2d886e 0x2c143ff4b2f901a) (w 0x119427088df165e 0x200427e877b08be 0x1ff440383bb1022 0x23c40c4879c9663)) (q (w 0x18ec2b787f7083a 0x29bc2bf85ef0e42 0x2cbc3ff8a5f01e6 0x13f43bd845f09c2) (w 0x203440785bf1002 0x1ff440383bb1022 0x2cb43ff4b2f9662 0x200427e877b09c2)))) (q (q (q (w 0x2044406880f0b7e 0x2c143fe88070776 0xeec22f8465165e 0x1fe2596c7fd100e) (w 0xafc3fa833b153a 0x1aec340860d0de6 0xc443fb815909b6 0x1c4e1841e965f)) (q (w 0x10dc5974b3180ce 0x1dec40884e10ffe 0x17a4406880109fa 0xeec2328469165a) (w 0x136a599c7fd100e 0x2cd62f986f30b62 0x2cde4038b051501 0xe3c59cc5890b59))) (q (q (w 0x16c42f94b3b964a 0x19ec33587190de6 0x2cec3fc83850cf2 0xc443fb8b2f06e2) (w 0x117c2708b33166e 0x200427e877b1022 0x11a459685e9101a 0x1ff440383bb08ca)) (q (w 0xafc55b4b2d8a22 0xddc4b785f2965f 0x1d524b7c5bf09e2 0x1c840d786810e1a) (w 0xddc4b785f3050a 0xa162df87f909e2 0x2c4c386c0fd15c5 0x1d540cf879d086e)))))))) (q (q (q (q (q (q (q (w 0x40423b4ae38362 0x24e615c89389627 0x177a3cdc3210f35 0x13c41bb86078c0e) (w 0x16f42da4b338b7e 0x1e7407e8476966f 0x1a343734b3b931e 0x1b742aa4b3d8b0a)) (q (w 0x272c28a46dd8c22 0x2cfe29a85b49397 0x19c3344b4188e6 0x2d161ff8a449687) (w 0x2cea590c4f11641 0x177c3bd87070326 0xcac21b85bf1666 0x200457187f91022))) (q (q (w 0x12c426287ff0eaa 0x201c1dd8b2d091e 0x12c6406880f0ffa 0xeec25884c31659) (w 0x1222258c7fd100e 0x16242d54ae38862 0x2cce2de85e8965b 0x56459a4b3b8622)) (q (w 0x13c426d4b3589e2 0x36c3964b4782a6 0x177409e85da8e5b 0x2d2e37d86b69693) (w 0x12325a6cab309b1 0x201c5874b4f806e 0x2d4608e8488961f 0x11125a9c5130b75)))) (q (q (q (w 0x2d56245848501aa 0x17bc2f982470b09 0x2d66372858496af 0x176c2f7854d1431) (w 0x2d6e28a85b69433 0x1fe25aec3e70b51 0xabc2d74b5f8712 0x16d4065843c96c3)) (q (w 0x257c28640cb8b6e 0x14325b1c5f3087b 0x2d5a5b2c38512ce 0x32a5b3c68d0dce) (w 0x19240f940cb8d4a 0x152c1f385448d4b 0x2dae1e7848a96d3 0x16a25b6c0d70615))) (q (q (w 0xf1c5aa4b1f963e 0x23dc50c43c78762 0x192c1174a198e32 0x4b42454b6f8c7a) (w 0x2dce19d839096e3 0x15142a1803d0409 0xc3417082ce96eb 0x4ac1018b77861e)) (q (w 0x19a6093866896f3 0x16a2564cac90912 0x12cc1dd4b7b8b0e 0x15742a14b7d897a) (w 0x2dae0988b6a96ff 0x131e26784c70775 0x2bb4267c46914f5 0x158453d4b818aae))))) (q (q (q (q (w 0xd342f54b838762 0x2e1e1b48384970b 0x2e2624585410619 0x16ba5c5c369070d) (w 0x16245878b8d843e 0xbbc2ea4b8f8b52 0x2cde28a8b369723 0x157c5c9c33f0bd5)) (q (w 0x2e5e12582b0972b 0x2e661d883b50961 0x2b6a5cdc4e10a21 0x7742ea4adb881a) (w 0xfc426f4b9d8aca 0x14fe29f830c973f 0x1e725d0c3691229 0x178c29f4ba382c6))) (q (q (w 0x2b9e5738b748a7f 0x60248bc369122d 0x1c5c58f4ba581f6 0xfd420c4b1f89ce) (w 0x24661f88918974f 0x15f41258065046d 0x145c46f85870b5a 0x2ea61fa891d083a)) (q (w 0x2df259ac3711669 0x2eae40387fd1752 0x13625d6c3f10831 0x263c4b884731232) (w 0x2ebc360850c975f 0x123c3ff8bb1886e 0x200c400880d1756 0x2ece2c383ba9757)))) (q (q (q (w 0xf425dac3c90a85 0x24725dbc41907ca 0xe941e04bb987ea 0x3043018a450d2a) (w 0x136426d802900b6 0x277234ac47708e6 0x1e745288bbb824e 0xf0c03f83bb127a)) (q (w 0x201c3fe8419083a 0x10c4564879c977b 0x2b2655684d902c6 0x25c45de83f107ee) (w 0x143436586c10c76 0x1e725dfcba90fee 0x1741af46698cd2 0x293c2d883f31783))) (q (q (w 0x136c1fd89a116ce 0x29425e1c163152e 0x3cc5e1879d024e 0x2e8a5e1c7fb100a) (w 0x10c421f84db14a2 0x1c641ed8bc30912 0x2ef4319866d1366 0xf0c1dd8449083a)) (q (w 0x16443fe88070832 0x29463fb891d1012 0x152c0198b190409 0xf242af848b083e) (w 0x2e8e2e885e89633 0x2c961528b25161e 0x1a045928b8b0ff1 0xeec13d8ac90d76)))))) (q (q (q (q (q (w 0x237c5c185630b5a 0x15d42b783f71632 0x1ff43fb8a5107e2 0x2ea4408880d100e) (w 0xa44308865294a3 0xf2c47f848a8523 0x20445288bbe8c23 0x2c145c788de8ca7)) (q (w 0x17ac53d85d108c2 0x194e40386530bca 0x200a47fc4610775 0xfca329cbab0ca6) (w 0xfec34b4a4f949e 0x136c24a849100b6 0x1b044b88baf09b2 0x294621b87fb100a))) (q (q (w 0x2c72564c4990a19 0x167421386890b8a 0x1a6436486450a2a 0xfec02d83f30d36) (w 0x1fec40284d909b6 0xc441a68b5e80b7 0x16942f785bd0bd2 0x1a4459b46998b3a)) (q (w 0x14a4405864515da 0x1a0437d87170d32 0x16c35d86b712e2 0x10dc5288ac90eaa) (w 0x1ffc40688110a52 0x16e4018bab0ca6 0x10dc34cc97309b1 0xdd414586048d37)))) (q (q (q (w 0xd343fc83850712 0x1a7c2f4842f0622 0x1a3c32085bd0b8e 0x1ef43fd880516ce) (w 0x162415385ac8d3f 0x17a449d8347161e 0x101439785ef0b7a 0x12643aa869f084a)) (q (w 0x1a0438b869b092a 0xeec35d89710892 0xf441f883f509b2 0x201c3fe88111706) (w 0x164446f880d086e 0x194c02d87ff1012 0x2c4a02dc8031756 0x16c40046538932))) (q (q (w 0x18445a1841e80b7 0x53234dc3c9123a 0xc64e1803b0062 0x3cc01981850cd1) (w 0x25c426c8431091a 0x143436586c10c76 0x107c1f883f700fe 0x19a624783c9123a)) (q (w 0x11dc23980290781 0x176c2df88108053 0x10dc5d787070b42 0x123c33487ff0d3f) (w 0x203402d880f1006 0x1a6c06a848a8d93 0x1a7a34dcb050792 0x1b2434d87ff13d2))))) (q (q (q (q (w 0x203402d880f1006 0x1a5621b86948d3f 0x237c405869f1001 0x17bc1ff8b568d3f) (w 0x16d45a686fb0e3a 0x191437186910a2a 0x1b2640885bf0b2e 0x19a640086690d35)) (q (w 0x1b1234dcb03163d 0x1cbe28686c31432 0x204440685bf091e 0x10145b347bd901e) (w 0xf0c5aa48058bde 0x18ec5de48098762 0x15fc2b785ef0e42 0x1fdc4038ba914de))) (q (q (w 0x203c3de88110b7e 0x19a43de8809101a 0x1c1c34d46699002 0x263c3918b408d37) (w 0x204421b85bf0d36 0x27a421b85990d92 0x200434f86690ffe 0x203402d880f1006)) (q (w 0x19a61e2841880b7 0x2aaa34dca590b6d 0x2414286469f8252 0xa2414686048d93) (w 0x17bc4b285da8513 0x1ef62df859d0b42 0x2eba482c10d0309 0xb4c49f493b886e)))) (q (q (q (w 0x1a3438085cc85a7 0x259603f841e8e03 0x24de23c89370309 0xb7e16f84550e01) (w 0x17ba22ac3f70839 0x16a216fc5f505be 0x1c062ab891d081e 0x17d24b9c3af15dd)) (q (w 0x156c54f49e993f2 0x27e62068a788ab7 0x1b044c789710d29 0x1de426d46958a1a) (w 0x28661fd8a448ef3 0x2ed2528c59d0be9 0x139c4004a598aae 0x16e401805b1022))) (q (q (w 0x200e31d898f126d 0x24de1b482bf1481 0x1522520c20315d5 0x111253cc203079a) (w 0x3545824a9f88ba 0x247a564c3c90916 0x17aa575c54307d6 0x2dfa1a7c55f069e)) (q (w 0x85c1024aef878a 0x2c4e21b8476961f 0x1fda58cc43708e5 0x16a58ec0fd152e) (w 0x16fc4c04b1f8352 0xf941fa84b0964b 0x2cde02d841d083e 0x2d0607e84371571))))))) (q (q (q (q (q (q (w 0x2d043ff8ba914e1 0x123c3fe880700b6 0x200459b807f101a 0x6943ce8b378eaa) (w 0x2d0e02d85110326 0x2d5626c89b508f5 0xfc41e18b1d0ffd 0x16c258841d083e)) (q (w 0x11142434b1d8eaa 0xf0c4e080090066 0x136448c847a96bf 0x18cc31a89b31312) (w 0x1ffc07e8437030a 0x200402d8b9916be 0x2c74406807f0f3a 0x64c0d2879d0eaa))) (q (q (w 0x13fc25888010a1e 0x2c7c02d8b4309c2 0x12e41e48afa8963 0x237a3cec80700b6) (w 0x161c3ce49199772 0x12dc5388919174e 0x1e763fe880700b6 0x277c4918b3715a9)) (q (w 0x203c2d68a75099a 0x17d42df827b0afe 0x1c5c4ea85f3070e 0x2ca45d787f90cf2) (w 0x123c3ce87ff086e 0x13c43fe880700b6 0x12c43bd88111002 0x12c45d485068f3b)))) (q (q (q (w 0x16c5cc879d0a22 0x2bee4ba835c95ab 0x1fdc114870502b2 0x203c53d853d0afa) (w 0x1064570880b050a 0x141c20683af07a2 0x201c5cc879d0a22 0x2ca43fc89d50ffa)) (q (w 0x204440084f1086e 0x16c56a87ff0ef6 0x9ec4b742858962 0xa145c085ad101e) (w 0xf4421b8b290ff2 0x2b842068ad50ffe 0x1e742888507075e 0x16c5cc880109e2))) (q (q (w 0x12c43bd87fd100e 0x2bc202dc80d1022 0x198a142c5a90aae 0x104c2d444b181f6) (w 0x155c2a1453d8776 0x1e761a585ea8e0b 0x179c3fbc4670ba9 0x201e27b8b628ffb)) (q (w 0x202e1f582210ad1 0x7224eac15909b5 0x122a56ac03901aa 0x10ac40f4b1d8796) (w 0x2ca62158730963f 0x191a59bc4e71741 0x844121840708ae 0x122a121c17902ee))))) (q (q (q (q (w 0x13dc48a46478976 0x164c4b14b4386ee 0x2dfe195882a96bf 0x266c255811d0ead) (w 0x17d25c7c5091056 0x8a413a4b9986e2 0x2b065608b8a9743 0x2ea640f8b29104d)) (q (w 0x2d925d5c09b0839 0x180a5d7c4ab0656 0xe125dec15b02be 0x17ca5dfc32506e6) (w 0x2f0e1b9838505b6 0x2f1613e827f0bfd 0x2f1e1b48a271715 0x2f2627f84fd0775))) (q (q (w 0xc8c1c24bcb8a22 0x9fc0e94bcd86c6 0xfd44794bcf84fa 0x5400887c297a3) (w 0x16fc2da4bd39046 0x1fd404a8b2897ab 0x9c45874b298b26 0x2ca44134b0f806a)) (q (w 0x20942a48b0f0b5e 0x2ca61f283eb083e 0xfac20c856f0b51 0x2ca42c8882707ca) (w 0x3f419589da9653 0x258c150879f102a 0x151c41285950fea 0x16a413d8b0f0ada)))) (q (q (q (w 0x2f5e03f84190b5e 0x2d7c3cf8b411051 0x1fc40e8bd7104e 0x20ac3ab881b083e) (w 0x207c53a84cb096e 0xebc1f583e51652 0x132e24788231032 0x1cba594c371100d)) (q (w 0x2ac2397c5bf09ce 0x2c5e94b5f89d2 0x2f5e247872e97a7 0x2f662f7893b0e2d) (w 0x64c3cf89651681 0x206c5ec84f10efa 0x207c5528a710eae 0x161c41685bf17ae))) (q (q (w 0x123c41188190afe 0x1c5440a49659052 0x1df425d81ab0eae 0x1c5627384f1103e) (w 0xcb402180e30281 0xb1431e80f3166a 0x10d416a848d16ce 0x16d42db84310876)) (q (w 0x1a0c32a861b0a2a 0x1d5c5ab86e30dca 0x206453884bb07f2 0x20843e088171046) (w 0x17cc2f78247091e 0x1cbc40f40438b7e 0x1c8c38c87150086 0x1a04313860d12e2)))))) (q (q (q (q (q (w 0x176c38887070e12 0x29bc2a6827b0a52 0x25942df85a90b5a 0x132c24788230bae) (w 0x10e41688290b32 0x20ac0a0cba716f9 0x10e41188190086 0xb5641684e71761)) (q (w 0x186e5bd855712e5 0x206416a881f14ea 0x206c414848f1046 0x2c3c20f42d58086) (w 0x1c8c2da85130a96 0x29bc2a685db0e0e 0x25942df85a90b5a 0x206c21b82d51056))) (q (q (w 0x123c411882d0086 0xd72021c8290996 0x10c40e42d5829e 0x1b8e27386948087) (w 0x12cc261881b103e 0xfd42ba83bb123e 0x20a420c882d103a 0x10c4138591104a)) (q (w 0x1f0440b88231032 0x19d2021c4cb091e 0xa5c13a46e586d2 0x1cbe04d84208e2b) (w 0x9e24b2c45d0885 0x2eaa521ca430412 0x18ec49e4b0f87ee 0x1fac40a4b578d5e)))) (q (q (q (w 0x6ac3f5c82b0eae 0x1cc2262c4c3098a 0x1a5c3cf8429031e 0x13640b1816707f6) (w 0x131440f84e709b6 0x10dc41088170892 0x183459a877d0d02 0x1aa44d987190d5e)) (q (w 0x10c1de848f1632 0x1f0440b86e2898b 0x1e7a5b3c48f1036 0x107403f8193127a) (w 0xeec1fa8b67103e 0x1c6459a877d098a 0x1aa431d860d1366 0xf2440d8b190d5e))) (q (q (w 0x123c4118819104a 0x20b402183bd0996 0x10e40e88291026 0x25cc2c384b914dd) (w 0x29c4262881a96cf 0x208c40c8b670776 0x20a4409882d0996 0x16444138529103a)) (q (w 0x2f5c4154b678086 0xeec262881b16fa 0x204c26588231032 0x10c2c888271052) (w 0x20b440e8b67103e 0x15f413785ac898b 0x13141fa8587083a 0x165428b88270fea))))) (q (q (q (q (w 0x10e02185290b22 0x9e2262c0571489 0x3f44e244cb807a 0x27165bd8a748feb) (w 0x16b25b3c5710b59 0x28c20f4b7b8b0e 0x251622e89449757 0x2ec626f89b508e5)) (q (w 0x8225e9c82317a5 0x7dc1394bd7843a 0xd0c1a48bd297b3 0x2f760a9818297b7) (w 0x1792492c3cb1249 0xafc2db44cf899e 0x29ec5ce8a8097bf 0x1ca451b87ac94f7))) (q (q (w 0x121456a848a946f 0x2e7614b85ac9503 0x1d925f0ca27070d 0x26141c44be38632) (w 0x2a7e54f848a930b 0x7325f2c12d0fb9 0x155c32f4be781a6 0x2fa60ff830c8cbf)) (q (w 0x2fae0e581c904f1 0x2a161ce839f1509 0x6f25f6c0a313f5 0xc644c24bef8542) (w 0x152c10e8204930b 0x154c50742058a86 0x2fce1b3838697e3 0xf2c539845d0915)))) (q (q (q (w 0x28d651a835a97eb 0x8125fbc3c90a95 0xb3c1854bf98792 0x2ddc10381dd0432) (w 0x2ff617385e697f7 0x230a5ffc2bf0b71 0xafc17c4c0193ca 0x148c5da88b69807)) (q (w 0x11f420f4c058a42 0xe6c28c8a0e88fb 0x30261e48548980f 0x122a605c5a91175) (w 0x1d2606c3eb07ce 0x17ca03ac5fd0c26 0xd45bb46139676 0x2e2a607cbfb1677))) (q (q (w 0x4944b04c118502 0x3c09b4c138256 0x304c0c54c15800e 0xc240958be6982f) (w 0x65439f4c19861a 0x30762ab85449837 0x181e2df84ab0c0d 0x270a60fc09f13d9)) (q (w 0x2b1c2f44c2187ce 0x270a563c3bb14ea 0x1c45074c2387ca 0x15842d4407180de) (w 0x309e0868476984b 0x21043da81510f21 0x30ae27b850c9853 0x2162616c0fb13b5))))))))) (q (q (q (q (q (q (q (q (w 0x4343314c2f8b26 0x14440bd85069863 0x30ce300864c82f7 0x30d63a3829f10b5) (w 0x22fc008800b0da1 0xa64149800a986f 0x4400587c69873 0x7241394c3b907a)) (q (w 0x79c008800b0396 0x30fe21b8ab0987b 0x30f261dc0151875 0x4435f4c3d802a) (w 0x1ec400a87b10016 0x4400a87ca9883 0x762621c8550016 0x2c82622c097013a))) (q (q (w 0x312621b8c478b7e 0x177a625c14b16a1 0x10dc5904c4d8d92 0x87c10c8272989f) (w 0x314e22f844298a3 0x1e5a62ac23104f1 0x20e262bc4e709d2 0x316642087330856)) (q (w 0x211a62dc42b0e65 0x12ac3a64c5d89e2 0x12ac3b14c5f8f2a 0x30342b34c619146) (w 0x20e4274877e981b 0x319604e818a98c7 0xc3a633c12f0f7d 0x139c5584c6983fa)))) (q (q (q (w 0x31b621f83ba98d7 0x105a637c17d0379 0x13dc45245038a06 0x233a62bcc570f12) (w 0x16fc2e187f10e36 0x10ac3a34c718a36 0x234a63ac8d118e7 0x16fc3a34927924e)) (q (w 0x1aac5894c778e96 0x31e621587248d57 0x31ee1d783b10a0d 0x9da4f5cc5713d5) (w 0x2f9c63ec0330072 0xa7414b8c4098ff 0x320e28b857c9903 0x179c2f483eb15e5))) (q (q (w 0xec457985ea990b 0x321e64285d508ce 0x2e32644c5570b55 0xa742d74c8b8ac6) (w 0x2e365c685ea991b 0xc3404d80a117cd 0x1442647c2770612 0xfac2b44c9198f6)) (q (w 0x178e2f182231927 0x151264ac4e70f55 0x164c3da4c978abe 0x1e6e24f879a9933) (w 0x2d5264dc33b0611 0x127c3ac4b55886e 0x127c3ab4c9d908a 0x10dc4ea4c9f9056))))) (q (q (q (q (w 0x328e01e8a809943 0x17aa652c2550b59 0x127c3b24ca78676 0x12644584ca9892e) (w 0x1d82655cca90ee2 0x1d3a656c8870956 0x36c1674caf8956 0x32b44494cb185ce)) (q (w 0xb9c1844cb39956 0x32de3df8960996b 0x22ba37bc6f70be1 0x30f265cc76f0932) (w 0x9ca65dc5ad04aa 0x34c167406580ca 0x9da65ec30d0612 0x87413b406580ca))) (q (q (w 0x308420f42218442 0x123c2f58cb29843 0x148c26885e4997f 0x33061d985270772) (w 0x11a34ec64f0d39 0x18403e43e987d2 0xae42de82f09987 0x5dc1ad85f301be)) (q (w 0xdc4315866d0e32 0x2b561d08ad485e3 0x2bca4a2c47f1289 0x4bc6094af38a46) (w 0x2f6e19c8bda9827 0x27e2654cca91959 0x5418049f98742 0x1c5611887148603)))) (q (q (q (w 0x2e0a634c13118d1 0x250460b43b38766 0x71e0e38c069707 0x2de2282c00d0a09) (w 0xe5c34b4b798012 0x301e4f28c848d2f 0x31c238dc51b0e35 0x79c1804c178b82)) (q (w 0x31c625e88088603 0x22e2fe86150115 0x2d3a30ac83d1875 0x7f45bb4b4f8066) (w 0x13a40ac8c3e9877 0x2c460038b10990b 0x32b601e854117ad 0x2c32662c3310721))) (q (q (w 0x49454a4cc794ea 0x332e2bd82749993 0x32f41678009040d 0x16aa667c2e3199b) (w 0xc2a668c5230a4a 0xcc1864cd385c6 0x335e0ff8c0699ab 0x15a62a28b690ad1)) (q (w 0x1eaa5b4cbad09bd 0x332400a4cd9989e 0x13744bc867499b7 0x337e2df880699bb) (w 0x722488c1a71221 0x2faa670cc1903fa 0x179a671c1250256 0x26c35f4ce585de)))))) (q (q (q (q (q (w 0x2843854ce78142 0x179c173830a99d3 0x33b61b8867499d7 0x44677c01517d5) (w 0xa4c14c81e71872 0x4400a86ce99e3 0xcc414c82931872 0x1bb261cc8b710ae)) (q (w 0x33ce0058011002a 0x4945b64cf59186 0x28c6708ce31356 0x304c4d44b6d950a) (w 0x221a67bc00d12c2 0x22bc67cc8971626 0x33f62bf8c8299f7 0x33fe44885bf1129))) (q (q (w 0x1782680c4e710bd 0xd844d646c98d92 0x2d1c4bc85f29a07 0x1261f6804892f3) (w 0x1f2682c4b31619 0x25405a4415882a 0x16b42b984189a0f 0xaac5244227844e)) (q (w 0x3426091830a9493 0x29c2685c4370b69 0x13c459144ff89fe 0x22fc2df88c69a1b) (w 0x16fc61b4d0f9186 0x4400a86ed12f6 0x73a687cd0f0016 0x14840058011002a)))) (q (q (q (w 0x344e0ff85689a23 0x4468ac0150391 0x16fc4684d1783ce 0x13c44504d1991aa) (w 0x16fc4154d1b8f26 0x327e64f881a9a3b 0x2ede5db839d0831 0x9d2137c26f0839)) (q (w 0xec1864d1f8546 0x348e24081349a43 0x12344d483e514d5 0x127c5894a6b8912) (w 0x294e1de8a529a4b 0xc2a66ac03519a9 0x7fc1844d278252 0x34ae15585ae9a53))) (q (q (w 0x257e286895f0ce9 0x158c696c7fd194d 0x2f6614c8bd89a5f 0x17aa698c5910f65) (w 0x157c699c5e70fee 0xd2c2f34d358696 0x34e615f82fa9a6f 0x344269dc6f70b6d)) (q (w 0x34de2f38d37068a 0x19d269ec3f11459 0x1d4a69fc38712da 0x1d4a6a0c1250256) (w 0x2c3b48011002a 0x2c0e54d438ed2 0x2ac0bc4d45802a 0x351e16583088157))))) (q (q (q (q (w 0x24f46a4c1510f11 0x155c5ba4d4b8306 0x148c29285a89a9b 0x354637d86349a9f) (w 0x58c6a44d538b6e 0x1d84258881a9a93 0x43407d87609aab 0x5400587dc9aaf)) (q (w 0x346514d598022 0x58c3ba4ca3800e 0x54c3bf4d5b82b2 0x1e8407e88349abb) (w 0x3f440d4d5f8eb2 0x35626b0cd570eae 0x2c3674d599152 0x358e45b8011002a))) (q (q (w 0xbf261bc015186d 0xa0c1c34d65821a 0x35a618c83849acf 0xd641ad8059045d) (w 0x35b635a8b469ad7 0x25a41ae826705f9 0x35be31986350cda 0x131a6b8c5951155)) (q (w 0x2ffa6b9cb090b0e 0x13542f94bff886e 0x1be438c835b0b72 0x197438144d58cda) (w 0x173616b82c70b9a 0x149e29385230bc9 0x19761bb84f112f1 0x29da4bcc0651831)))) (q (q (q (w 0x2bec26e4a7783c2 0x35d6042818295f7 0x2e2c4264d7782c6 0xf9c2d7827b0356) (w 0x238449e4d798832 0x64c44286790f52 0x141c20e807f1af2 0x10641dd83e50a22)) (q (w 0x16126bcc88b10c6 0x109434646e78dce 0x1284503832503a6 0x13cc3464d7b894e) (w 0x1f361b987cc9afb 0x13ce27a84f30d1d 0x35f26bfc4e71109 0x47c1864d7d89ea))) (q (q (w 0x7ce01381f29b03 0x360e18f83150c09 0x2f7a6c2c3f115ed 0x27b25efc89119fe) (w 0x8d413a40918122 0x362604d89609b0f 0x362e05081fd04ed 0x27ce2db89f306b1)) (q (w 0x139c27a87230195 0x281c33c84a1094e 0x2cf2065c385164a 0x112c1fd83db048a) (w 0x1c5c26d850d0bea 0x19cc33586b90d8e 0x58c5e3835d15f6 0x17da57dc36909ce))))))) (q (q (q (q (q (q (w 0x16444464d8d82be 0x36462ab85e69b1f 0x325a6c9c4cd0bd1 0x18f45ac4c9783ee) (w 0x36562b9841c96b3 0x16ba6cbc1510f0d 0x2ab26ccc88f137a 0x366e1f8888502c6)) (q (w 0x218c1e883b11af1 0x36762c48b9c9af3 0x9d401a8bd70b5d 0x123c5cd4d9f84e6) (w 0x2c946d0ca071737 0x10726d1c89119fe 0x9ec13a8da58af6 0x19e449e838700fe))) (q (q (w 0xd6c339866b0c16 0x1ea41b4888502c6 0x213441a8891057e 0x53c4d54da79036) (w 0x19ac69c835b01e6 0x2a2a6d4c2bf12fe 0x34f45564dab831a 0x36ac1ad86730d72)) (q (w 0x36a433c4d3d910a 0x36a64488369070a 0x66444383691a79 0x21346d483190ec2) (w 0x369c40d8891057e 0x15c50c4d3d906a 0x23c250cc1030212 0x35826d3c4e7151e)))) (q (q (q (w 0x2e826d4c8f10346 0x18340c1835d00fe 0x28645564ba18c76 0x182c35c88f1127a) (w 0x28660b1835b0ce6 0xfec21a83db0d2d 0x2ab426d850d00ba 0x19b44d986c106be)) (q (w 0x1e1c6d4863311c2 0x22242738a1906e2 0x58c40d82bf0fa6 0x23c40d88d609b53) (w 0xd6c44386730c16 0x206c15f81631b52 0x7a450f4dab906a 0x287e13a82770452))) (q (q (w 0x22443d48dab1109 0x36a40d588869b57 0x36ac1b88787110a 0x34f441a88910f52) (w 0xd744bb81869b53 0x36b60b188849b57 0x36a4215819f110d 0xa7c39d82a1111e)) (q (w 0x4ec6014daf9a7a 0x53c316896902ee 0xd640c586730cde 0x287c11481e901e6) (w 0xdc4051827504ee 0x221c3c3876109ee 0xafc0cf8191032e 0x34f441a881b1122))))) (q (q (q (q (w 0x17da09dcdaf1b52 0x35c4d54a1f8212 0x841ed8a0c9a7b 0x101c026845b0172) (w 0x60c0c0850d0be6 0x1b1c38b817902ee 0x19cc335862d0c16 0xdc40a884f706b6)) (q (w 0xb8c17089ac9b53 0x36c61f685ae9b5f 0x17726d9c03517ad 0x27526dac707042a) (w 0x113c2e74db789d2 0x24f403f82748b9f 0x36ee36b85149b73 0x40c084804d0bed))) (q (q (w 0x1360a88aa90306 0x291a6dec5610b5d 0x300a6dfc6790cd6 0x28860f4854d1442) (w 0x26826e0c2bf1121 0x115c026840707b6 0x1b1c0bb81790a1a 0x1360a8862d0c16)) (q (w 0x2252203c3450fa9 0x35fc48b413b8276 0x164c2ca888f111a 0x2c242b58ae688af) (w 0x223c44689bd138a 0x218c44585930b2a 0x13d43424ae78ffe 0x281c25384a10a2a)))) (q (q (q (w 0x224467f8b250196 0x165444a888910c2 0x22541b488870ffe 0x21344498997106a) (w 0x115c3ff46858276 0x4ec41a88870d0a 0x368a342c84d112a 0x22544268893132e)) (q (w 0x27145c08510932f 0x223c4468997137a 0x218c44585930b2a 0x21341b486850ffe) (w 0x1a1641a88950276 0x13dc1ae804d0ce5 0x26bc17c404d82a2 0x26be40d8dc1132f))) (q (q (w 0x35846d3cda71109 0x28426e0c1a31966 0x144c337854511ee 0x33fc15f89f306b2) (w 0x223441a881b1122 0x224c09d87ff0b2a 0x370e25389a29423 0x20d44d781e91421)) (q (w 0x198426a8884935f 0x224467f82bf1806 0x26bc1338893112a 0x4ec3ff88351036) (w 0x68c0268786935f 0x221c3e9888910c2 0x2240818600809b 0x25a413682ff010e)))))) (q (q (q (q (q (w 0x19c433786d50c12 0xafc4f983590a2a 0x1f4c430889119fe 0x1ffc2ca88351036) (w 0x36aa043c8930276 0x21c13582f71b5a 0x26bc09d87ff106a 0x17ca043c81b0f52)) (q (w 0x1c8c2c2871709ea 0x33fc5ef82bf1a76 0x1b5c37485151122 0x26bc043822b1b06) (w 0x20d440d87d31112 0x16542c98895110e 0x21e449813b0ffe 0x2264438dc11129))) (q (q (w 0x1c1c2ef8dc30bb9 0x1b8428a8bdf0e46 0x1f4c44486050dae 0x22541b5836f0b2a) (w 0x2243c3426d99fe 0x1ea444a808706e2 0x272a043c8350d0a 0x61c5ef81030212)) (q (w 0x1994330860b0df2 0x1e1a17bc7d310c2 0x206c044804d06e2 0x36d4136404d912a) (w 0x97c601899712fe 0x224415f8cff04c6 0xc8402687608113 0x224c043825f0112)))) (q (q (q (w 0x1ea434288351036 0x13609d87ff110e 0x22543e98a191109 0x21e40d8891057e) (w 0x1be436b85bd16b5 0xc4431986051b22 0x1d846aa894b063a 0x2141b7836b0346)) (q (w 0x1cec6d487870ffe 0x224415f888716c2 0x1f4c44a881b111a 0x26f404388611112) (w 0x164c2ca888f009a 0x1a1409d87ff106a 0xbe2026c8870f52 0x3632043c31f03d6))) (q (q (w 0x9b62ff808982b6 0x14442d4848f1605 0x19d42f884e10afe 0x19bc33588f70e2e) (w 0x6ac3c3431d86b2 0xc5418f81c68c13 0x300c081810917be 0x19bc17b89b10df6)) (q (w 0x9a4133822d0456 0xdc40a8831d148e 0x22544498cff0c12 0x164c44785950f52) (w 0x2b9c44882bf0ffe 0x40c50f41c79036 0xbde1528b38845b 0x4ec41a81c70099))))) (q (q (q (q (w 0x32cc594404d8d0a 0x221c0c881970f0e 0x28544858d38838f 0x33fc0e343158642) (w 0x13441a88951126 0x139c2f941c78d0a 0x18260c88a8a863b 0x156c6c882a5080d)) (q (w 0x15fc2de888f111a 0x17d42f985930b2a 0x223a203c66b0e2e 0x15fc644455b8b26) (w 0x221427384070bea 0x165438b888f111a 0x1824523866b0b26 0x1e1a203c891110e))) (q (q (w 0x71c20383710322 0x4ec3ff881b106a 0x4ee342804d112a 0x17fc0e3c6830a29) (w 0x1340cf813a880f 0x173c2dd404d8d0a 0x1a0c38185150b6e 0x1ea209dc5ff0c0a)) (q (w 0xd346c945cf9ac2 0x1b5429585148c13 0x129c47b8d7d0bba 0x281c59280cb0cfa) (w 0xda450340cb870a 0xda406588908ce3 0x21844448835110e 0x32e449889519fe)))) (q (q (q (w 0x34fc390827b1741 0xda427381630cea 0x22444498835110a 0x97c69f4685910e) (w 0x164c1b484e715f6 0x218434287ff110a 0x224c41a88871112 0xa1c6bd46859122)) (q (w 0x65469f873b100e 0x21840c687871afe 0xda444387d31112 0x33fc34287a9106a) (w 0xcac19487611122 0x32e44a88930196 0x1f52342c2a30b59 0x12ba381c335067e))) (q (q (w 0x2b0a257c6410d62 0x31c16946b193ee 0x2912169c35d06b2 0x101402e80830186) (w 0x23c457b85f506b6 0x139c0b18afb127a 0x19ac4b88719110a 0x1cec33c867b11c2)) (q (w 0x218413d82a3070e 0xda444387d31112 0x206e2cc8835112a 0x1c846cd8cfd0be9) (w 0x2bec5d082290d76 0x218444284e702c6 0x14a41b488871112 0x20d444a881b1b32)))))))) (q (q (q (q (q (q (q (w 0x206e2cc87ff0196 0x28b236fcd7d0dbd 0x1c0c66d8ce107ee 0x218c4458297053a) (w 0x3382485c04d0196 0x1f5466d8c451b0e 0x2ce4381897903ea 0x32c431888b1216)) (q (w 0x1ffc40d87a9009a 0x221c14a8a3c9037 0x9cc0ff8d8e9217 0x32c38182311216) (w 0x206c447804d0ffe 0x242e07988f08e07 0x16444468be9110a 0x27224bcc04d106a))) (q (q (w 0x25e24cbc07f0452 0xe1c33c897991c2 0x26be41a889506d2 0x1c5c2cf8d7f0be9) (w 0x221c38189af12f2 0x1ffc41a889506d2 0x1e1a2cfc81b111e 0x10ac59a873b031e)) (q (w 0x19ec33589710e32 0xda418883850cf2 0x22544438891106a 0x28b41fb8b6c8e07) (w 0x1ea44428703009a 0x206c44787ff0b3e 0xc240328c7e8b3f 0x167a381c1ff17d2)))) (q (q (q (w 0x2254443883508ae 0x321a065c84d0196 0xd7222bcc0705ce 0x167e0b1893d132e) (w 0x23c440dc93906b5 0xe1c33c88e10cd6 0x4544b0497982c6 0x265e1118ae892c3)) (q (w 0x368c19581a50ec1 0x20d41b480cb135f 0xba418449b1909a 0x13c466e49bd85c6) (w 0x35e41f888851516 0x26c44b987871122 0x20d41b480cb10c6 0x223a4d8c895109a))) (q (q (w 0x224c44689b10b22 0xc3c52b8c129363 0x13542cf82b90f52 0x19ec02681ff106a) (w 0x135633c866b11c2 0xe1413d83110e05 0x22124f9c3691716 0x22544488cff09aa)) (q (w 0x218c4d889f31126 0x213441a889506d2 0x1e1a26ac7ff009a 0x25c438c8b35135e) (w 0xda433c867b0cd6 0x6bc3b049af9122 0x30441c2873b0656 0x32c4428369135e))))) (q (q (q (q (w 0x224c4268835112a 0x2f2c3c344d589aa 0x221453a8b350766 0x19ac4b8871912e6) (w 0x222c5c586790cf6 0x1d86448889510c6 0x25cc2d6856f1af1 0x1d8413d889510c6)) (q (w 0x20d442680cb09aa 0x271426785108ec3 0x222c3b084cf8aae 0x135626a80cb10c6) (w 0x1e1c3b0c1930f51 0x1c644428b350b3e 0x19ec470866b12e2 0x164444689f30cf2))) (q (q (w 0x218c44884d5111e 0x20d444a83690196 0x2c222cfc04d109a 0x6a439d48638b12) (w 0x2cd43c387611aee 0x1c644b8866b110a 0x19e447088910cf6 0x223c06582831716)) (q (w 0x22542cf87ff09aa 0x32f2065c835109a 0x19d4448428383ea 0x139c5478d7689ab) (w 0x13c12480748b3f 0x17d407a80f90816 0x1c64554817906ba 0x1b0c31d862f0c1a)))) (q (q (q (w 0x1d60a883710d96 0xcec2ab82a115b9 0x1ffe18d83848ec3 0x2872445c31b0ef9) (w 0x196c16449af886e 0x236c27388a28cb7 0x27ce1408a309363 0x14322dcc4370b71)) (q (w 0x28413c49f78bda 0x1a3420285f49423 0x9da50cc313179e 0x238c0c14a1f8142) (w 0xe541cc847a9463 0x28f613b805a872b 0x9ec03f81e904c2 0x714063865a84c3))) (q (q (w 0x2b9e139805a8cb7 0x532574c59500b5 0x264c56f4afb844a 0x4342fc4b03821a) (w 0x165444e45f98cf2 0x2e862ca88ce96b7 0x32225e7c08512b9 0x2f3a5efc255049e)) (q (w 0x125c2864bcf8502 0xfb61f68046980f 0x1d1c24b8153187d 0x304e3a487270e7a) (w 0x2a4261fc437168d 0x157c2a44a9182a6 0x337624c875a98ff 0x179c23283eb09a1)))))) (q (q (q (q (q (w 0x139c3554cfd8bd2 0x34fe14a82749a77 0x1d5a6aac5930ed9 0x1d6a5bfca2516fe) (w 0x1b2252dca2514b6 0x4043a746c989ce 0x9da6bcc46f1ac2 0x351214dc29b03ea)) (q (w 0x17a26a2c1e70022 0x17ec30f4d7b868e 0x1a4c1e04d7d8222 0x35fe1de8b188d27) (w 0x30da548c4e91521 0x158c2d44c37917e 0x1d2418d87309b07 0x36360e483089b0f))) (q (q (w 0x36663a584e70e79 0x5f264acc950f75 0xddc46a4d9b89c2 0x54c44f4da38f22) (w 0x99c1af4dad8f22 0xd7412f83869b6b 0x18cc470866d0cf2 0x25c438c8b349b83)) (q (w 0x32f26e2c66b1b87 0x9a45e34dc783f6 0x58c6e0893d04ca 0x146c2ed4dc986d2) (w 0x139c56b4dcb8a3e 0x37362ab85ea95af 0x373e442810d1039 0x37461d1839d0a85)))) (q (q (q (w 0x25aa6e9c7191009 0x6144ed863504c6 0x375627388d492d7 0x32f26ebc1631025) (w 0x7346c64dd9843a 0x20b46e4881c9b1b 0x341ce82049bb7 0x187c08842058746)) (q (w 0x377e2ca87b29bbb 0x17826f0c1150d7d 0x35ea6f1c31b092e 0x222c3ca4de58ba2) (w 0x2f4c18d8cf49117 0x2c00a86d299eb 0x10dc2dd4de78022 0x59c3004de9857e))) (q (q (w 0x16543fc416582ca 0x165442b4deb90ae 0x37be31d81869bdb 0x35fa6f8c4e90f01) (w 0x35cc2f54df3891e 0x16aa6b9c3410aae 0x92c6a24df584aa 0x37de0a881828497)) (q (w 0x37e6423893d0f75 0x37ee0ee81e10569 0x1b4a6cbcd971069 0x164c4564dfd8b26) (w 0x38062c988ba9bff 0x17cc05e84510b99 0x5dc3798b47166a 0x18ac33689b30e32))))) (q (q (q (q (w 0xdc40428bdd0c66 0x4400587d888a3 0x24443da4e03802a 0xe4415781b69223) (w 0x379e45d8de69c0b 0x381e45181631089 0x2112701c89b1c05 0x2a2c1ad4e098956)) (q (w 0x12ac46d4a8b906a 0x38243ac4e0b8ee6 0x383627b87949c13 0x383e3b984991129) (w 0x1ea2706ce0d11b5 0xc32708c73b1aea 0x12643b54e1388ae 0x385e4de8cbc9c2b))) (q (q (w 0x135644a84d51125 0xc2418582030269 0x17442684e1995ba 0x300660083009c37) (w 0x380a70ec93308f1 0x2aba70fc37b06f2 0x174418484d1078a 0x69c6968ca705ce)) (q (w 0x388619d8d910aae 0xfc1ee86df0aa9 0x18d447b86230bb6 0x366236fc085030a) (w 0x228c2df86df034e 0x165444e88a11c42 0x4e4237825b0b32 0x219428489eb01fa)))) (q (q (q (w 0x227a36fc4e71132 0x1b7e27386df0b26 0x34b41778e211c09 0x381619d8d910aae) (w 0x200e36588030d81 0x1d2c710c0851681 0x1b7c0d388d9114a 0x1424401850d13d6)) (q (w 0x23c236fc49901fa 0x232a401cb131316 0x233c3f088710dc6 0x34ec46846e3913a) (w 0x1b8a711c8d5113e 0xdec3c34e258b2a 0x20d41528da90722 0x22543e988611112))) (q (q (w 0xaa40db4e278faa 0x76c0ee837d0722 0x179c25e85648553 0x5f2714c33b161a) (w 0x38ae1bd839104a2 0x12326fccdf91149 0x37d41c84e2d8a82 0x69c1544df5854a)) (q (w 0x211c0b188a48553 0x38c61e48aae9c5f 0x1e1a719c08f083d 0x143439d8075034e) (w 0x20d465984e70b3e 0x221444a87d310c2 0x1cca03ac1390a12 0x604042873d02c6))))))) (q (q (q (q (q (q (w 0x4c40e74e35830a 0x150420c4e378252 0x1b041f8850d197e 0x23c427388e1152e) (w 0x142444a8835110a 0x38ee1bc8cc49c73 0xad60f082b5036e 0x1c0465383a316f9)) (q (w 0x247252cc55714b2 0x38fe0e48e3d873e 0x38fe71f83f71239 0x1b7c09c8e391a4e) (w 0xcec12d8add1936 0x38e60798c9b0072 0x69c39d859f1109 0x222441a8da90f0e))) (q (q (w 0x390644a87d310c2 0xad403c81a70a05 0x7645be85750ad6 0x27944eb854b1b22) (w 0x270203ccb0d0676 0x120403c8e29055e 0x142412d8e410262 0xb9c5b98b0d091e)) (q (w 0x34c18282cf05c6 0x1b7c09c8e390572 0x20d46598da680f3 0x2b72281c509112a) (w 0x4a412d83091c7e 0x3cc03c85030262 0x24726d3c1390dbe 0x38e65fb8e298aea)))) (q (q (q (w 0x16343f984e71c05 0x27041e1846d0ace 0x4fc28680df09c2 0x18d447086230d82) (w 0x1624537458d81e6 0x12ac40488c319e6 0x163471a4623891e 0x28fa2c6c0f304b6)) (q (w 0x2d842d685670ade 0x38e4311858d055e 0x38e446f458d8ba6 0xc4419883030b1a) (w 0x96c28181311b4e 0x1e407986df0272 0x11b45d98a6e8b1b 0x13844e0839d0786))) (q (q (w 0x1654474446d8a1a 0x38e447086c108da 0x142412d82af1c6a 0x732236c0f30272) (w 0x2cc20e839f07ee 0x140c098846d056a 0x1b7c09c850904b6 0xb9c0f2807901e6)) (q (w 0xc144de8cc505ca 0x1e62c680d3059e 0xb8c66785571a59 0xf455742e58676) (w 0xb2c6c88bfb08db 0xa94157830105ce 0x279412d82e516e6 0x140e19d830b061a))))) (q (q (q (q (w 0x123467e84690ba9 0x35c06780db1c56 0x34b460082cf0a82 0x115c2eb82b5036e) (w 0xcec186830b13ca 0x12cc222848c856b 0x2c342a0848f1c82 0xc3417382cb19d6)) (q (w 0x12ce19d830b0572 0x222441a8da90f0d 0x123444a87d310c2 0xb3c2a081a701b6) (w 0x115c15a84b31a5a 0x2794284825b0a06 0xcec18582b9061a 0xcec6758d2c856b))) (q (q (w 0x14246598e408967 0x2aac1e48a9e8a07 0xae416585030b1b 0x36c55545038616) (w 0x140c1678e270ba7 0x81a281c30b0572 0xad412d850308da 0x1e418681390dbe)) (q (w 0x36c377848c88db 0xc041678e271bea 0xabc1c88cd105c6 0x4e436f82b508da) (w 0x1e418582b9061a 0xee417b830088db 0x123424483e509a6 0x14245bb830f01b6)))) (q (q (q (w 0xad4236833100ea 0xee636f813900f2 0x245348bf50889 0x140e12d8e31040e) (w 0x8cc2c4838b04b1 0xabc668801100ee 0x8ce59c801480ef 0xcc410180770392)) (q (w 0x1de1578cd11352 0x81c2d685890015 0x140c1578cd100ee 0xad412d80750772) (w 0xcc409c86df00f2 0x38a4575407588da 0x156c1e48c050916 0x1b7c03c82b50a52))) (q (q (w 0x223a03bc0750272 0x1dc46f40799b1e 0x247a03ac07504b6 0xf246028aeb078e) (w 0x286c5fd40778a52 0x371a12ccb77181e 0x87469542b583ba 0xee60ee8337197a)) (q (w 0x96c15a88df00ea 0x237a03ac075066e 0x384c56e446d84b6 0x153a281c33b13ca) (w 0x1d24487874518ee 0x1b7e19b82b48c47 0x1f4e19b81dd1a5d 0x2a1a51fc3c90915)))))) (q (q (q (q (q (w 0x3452534c3010016 0x2bae00881e70016 0x36c6588d050889 0x303e63188369767) (w 0x377c52cca591c09 0x1ec409c850904b6 0x32c603a8c9900ea 0x2d6437083a51345)) (q (w 0xdbc1b5832d0c0a 0x17cc2f785db0bbe 0x1b0c362871911ee 0x1ebc3cc8c950a1a) (w 0x1edc50b84ab0f76 0x1d465887b90f42 0x1d603a8c990b32 0x1e42196c59f0ec5))) (q (q (w 0x21d43f288b91b52 0x1dca1d2c8d51082 0x51c3928759065a 0x12cc1778b73055e) (w 0x155c6c88ca71a5a 0x32c603a8d54865b 0x1c9a662cd971c21 0x1cdc3a0872b1b52)) (q (w 0xe94215874b0e66 0x38d4079830b0572 0x27ac28686cb0c76 0x32c40d685090346) (w 0x370a196c075065a 0x1b04361874d0c1a 0x1c9428681a70d96 0x1dbc3b184e70b3e)))) (q (q (q (w 0x20da1d2c7590ee6 0x60c6a5877f02a6 0x331460980850e57 0x38d4079830d1c62) (w 0x27ac28686cb0c76 0xcb4284825b0346 0xe940d68075074a 0x51c259432d80ea)) (q (w 0x2a521d2c557194e 0x155c6534737822a 0x35dc6e986328e83 0x10c45824a9589ce) (w 0x1c940d38c5f1642 0x16fc25084a7152a 0x1dbc3b887631966 0x1d9c3ae87590ee6))) (q (q (w 0x1c962cc848f0a12 0x1e54451815108a1 0x304e46d88450e92 0x222441a8cff1529) (w 0x1cec44a888510c2 0x48c718830c8e77 0x128425384970e76 0x6b40d189eb1826)) (q (w 0x142412d82f30e4a 0x123c3a0859900ea 0x2a566588725865a 0x32c66fd82ef16e5) (w 0x32c465e8541155d 0x123c2f48ca704b6 0x2a540d6832d0e4a 0x11c07882ce999f))))) (q (q (q (q (w 0x12241e380db088a 0x156c0918d0916d6 0xbcc4f58c13092e 0xad40d1848f0a12) (w 0x333c1968725152a 0x1daa078ca95035a 0xf1e03a832d8b2a 0xb9c586814704b1)) (q (w 0x2dcc1528c010e6e 0x175c3e98add05ca 0x27946438cbc85cb 0x140c0a38b0c8e4b) (w 0xb9439281dd1962 0xb96078825b078e 0xae46d481a70e99 0x1d643b982a915ba))) (q (q (w 0x14243b387510eba 0x1d412d82e5035a 0x167c44e42a981e2 0x165441f88cf0e86) (w 0xf406d8bfa85cb 0x34242458489061a 0x129c24b873b0246 0x304c172848f0942)) (q (w 0xbcc2cc81a313d6 0xaa41e3850904b6 0xf410342a981e2 0x96c15488de85cb) (w 0x333456e42a981e2 0xaa40d6832c878f 0x1d3a078c0f100ea 0xaa607880750346)))) (q (q (q (w 0x13040918b8912b5 0xe961d28c98865b 0x10941ae805d0d2d 0x2ab45908435094e) (w 0x1ca43d588071ab6 0x1c5c3068971035a 0x1ee450b86750e42 0x1dd427b8371074a)) (q (w 0x1d43a787b70552 0x3c43d087bb0f5e 0x3552078c0f11bbe 0xce419b8d4305ee) (w 0x1d603a80f10662 0x3c655488f10f11 0x1c66a816d1705 0xe960ed8a288553))) (q (q (w 0xf942ac856b0e09 0x12cc233812f09a2 0xf963a085571b22 0x13461cf83f71b19) (w 0x1e1c44a8b351109 0x1a52281c8351122 0x1f6436881bf0cee 0x1a520dfc4d1157a)) (q (w 0x380c61b87df10da 0x6fc17b8cc919b6 0x18344b887190a06 0x143436586c10d86) (w 0x1b7c5bc85291966 0x142403a83e513d6 0x117406d8444837f 0xc2c1e48aab0916)))))))))) (q (q (q (w 0x6440df82f7825e 0x4bc12c41bf80ea 0x1834712850287cb 0x1c6436089710d96) (w 0x14244f5850d0d86 0x2c3424783e509a3 0x2b7466481911292 0x1d412d87d3078e)) (q (w 0x32cc26843e5837e 0x332415444d18a12 0xc3423783c7040e 0x64451584d1025e) (w 0x6fc03a825b07ca 0x1db424c888e837f 0x1d6424c88348553 0x1d3424c8786878f))) (q (q (w 0x13460c8807487cb 0xc342598bb31c59 0x227a2acc12f0616 0x21d43f288d10d2a) (w 0x1c6428186df8b26 0x1b04361860d12e2 0x14244f5850d0d96 0x2a2c24c87628a07)) (q (w 0x62418582b90de6 0x17cc390860d083e 0x15041f283c706e2 0x17a42de8cb1197a) (w 0x140c2478e0f197e 0x6fc29480750ab2 0x134428489eb04b6 0xa07)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,103375185313602399407587400),(24,569517707961641409315949715604),(31,84629271881429188815798289),(33,14564114486),(36,1049431082355728518),(38,14362787926),(45,1425454),(47,126033247002113479417102347),(50,96768768655499),(56,16616688715103144019930474951534026758),(58,869295344000442415),(59,1117024664487215319),(60,131956832125014),(67,11437526291494759424041),(68,117570471193471488694116358),(69,163421989087055435124835434502),(72,15503335559),(85,85837127663791151585116177),(101,14362869846),(120,1288115259294605334),(157,503638508511097501600358499547805483597858),(160,9187505488733838819522),(178,122407096840672632358789126),(189,1013428677642911899),(223,72844901903756806614425647),(227,26106183779),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(249,10847144907794660253719),(258,127006680727726),(259,1035923583082487942),(260,1035927981128999046),(269,109962371203209),(272,128104850071694),(275,4888630231582444391027081122988166),(278,117570471175457090184601610),(279,1342097980676988938),(281,8892357563210903388307),(283,95669055742090),(289,3166841946426044125748030028604974470801891354),(293,1026919682966642856),(300,1035928531287326866),(304,3288653839),(310,16616688732437931716369072554770653190),(311,111062554108075),(321,828762948831142057),(322,616566986052641299475461636290),(324,123616834470152191827386402),(328,2271877479334687806636249575604240),(333,824254950418817166),(340,8855401009271242760281),(346,127005942538409),(354,11289668611578937106450),(355,11289920813158069854226),(356,11289920815357093109778),(358,101716839293074),(359,12081062034),(361,52174511276858908223245567086349860904),(362,1414215499172503594),(367,517249969341432039186687935647780430217282),(370,1035937327380496551),(376,8458230325794783856397525666996250),(379,1040449723772100767),(384,1026919683100868776),(394,299616552599018869327990562838),(398,14020088509750865256508),(406,9187518998431128805529),(407,614054529363309102598229131288),(423,1121523315305160857),(458,188022327369750),(466,8892199939423237120156),(467,14794739153262386675778),(473,136905372664009),(476,132504104657065),(480,1468229558448218118),(483,963853889651286074),(488,1035945575597015234),(498,7895909108658951888924),(500,896308694488260742),(502,1049431081818857606),(505,181424519471114),(515,30831298194872739230449698),(522,1067447680156934282),(542,209463475404888),(544,14363033811),(545,117661972979858),(546,14228807826),(547,14363025554),(552,170161123746613011926532778396934891323409),(554,1163403),(555,75264487744119317680513191),(566,16108011567),(574,119311441748110),(599,2434136767347830231678982132613144),(600,2066283061724846432270),(601,1121523863517585558),(602,118211795427475),(607,8412692696941886718105),(610,2804242887868810387462),(611,9187505488733100589209),(613,896312544523829383),(615,9187564043226448666818),(616,869295343933333551),(618,14020642506380766003260),(633,123315045737123898500644930),(639,68917073748281861346967709),(641,5050891977944875803717156117159983),(642,8412683683694915035271),(650,23757373539),(651,1884387),(659,16711983320),(670,72846340947973834312057026),(671,75264229494205337832972438),(679,13872496542763753201752),(682,13282160193960348811304),(685,131955757334575),(690,1080992019110232232),(691,1117020816129196200),(692,9150666051479267508390),(706,1639371844329504812),(709,124258572689581),(710,127008022642834),(711,131957301805228),(715,213862528630830),(719,309514329630174494103362068497),(732,13651113095329869389874),(742,36272091640008663909163026),(743,7896026205551489368087),(745,1040449723436286099),(746,16443408564),(753,131957033476281),(763,14351864145614343323654),(764,11843201539279130345503),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,309521584070576447955929595929),(772,1121530462734917785),(773,3514655),(774,3547451),(775,37782916774058281973399612),(776,14497276039),(777,114857140314784724117061689),(778,98967590600762),(779,3481873),(781,1121528812729376962),(785,931005871798895136199200669712),(786,3514649),(787,3547417),(789,3416349),(790,3514653),(791,3547421),(792,3121439),(796,1121530462063755417),(797,3547423),(798,14647165183078376472610),(799,14794739135668052885538),(800,14499591248083033849922),(801,217710819328046),(802,215511796072494),(803,1013428126947156118),(807,3350827),(808,8264857497636577525856),(809,12618009843415447429145),(810,3186995),(811,3252531),(813,282270278373146871828672757766),(814,37783211917454912755327005),(815,1121528813870129327),(817,2066283061724846407694),(819,3547447),(820,15503802569),(821,3383611),(822,3416379),(824,4612208486566060318776),(826,14020088512500852293692),(827,80273610948675),(832,3547457),(833,3187043),(834,132506990272657),(835,224307889094702),(836,14647165200672710262850),(837,3187015),(838,14942313105852063088706),(839,15052993570294320398402),(840,3219811),(841,1765467133854670854),(842,2332729673507802052770283804704802),(843,3689727158897085054986),(844,3579082731499056414794),(845,111832427540413526741770338),(846,2711851),(847,1040449725516931219),(849,3318097),(850,14905428604010761609222),(851,2810177),(853,34760196396652087829258262),(854,3514711),(856,72844274448695888856965176),(857,2842945),(858,2842911),(860,3514715),(863,711649014735487006),(867,3514721),(868,37783396443450693089165368),(870,3285347),(871,1035908187906162790),(872,80273610948722),(873,1080944184179867760),(876,3383655),(878,2271889873848535090615370251567138),(879,72539312749568534527008815),(881,1035883995898511447),(882,114852565094406981989965883),(883,1819515829424324652),(885,702641815480746012),(886,1116972981198831736),(887,136355079839911),(888,963880283702419595),(889,11585118278274758623261),(890,1441187618846343197),(891,1670904189016703036),(892,3416435),(893,3449203),(896,1121528813870309581),(897,8523269561548874842287),(901,10134601863),(902,10588976081698453446681),(905,132505983885488),(906,132502896615566),(908,3416445),(909,2454431560583041301546289728946210),(913,3383667),(914,9187559539074112348340),(917,157240632008718),(918,1035943925054292115),(919,111063963394187),(923,828762948898070675),(924,238048629981232),(928,9187564043225643098295),(937,684627416971264024),(944,616566985941803192001534238888),(956,3394610782210705539086),(973,4464634531228745654297),(974,1121523865061171369),(990,4612231017211802386520),(991,7932924192900087103622),(993,819735405792378934),(995,80273610948666),(997,864771402066083904),(998,123617277192009961460531234),(999,1163339),(1000,4612172457219889520669),(1002,963869287847886934),(1004,80273610948698),(1006,1008886590141939808),(1009,1022417731398590602),(1011,1441218405574606873),(1013,792356585627828945952193339446),(1015,127008022642771),(1017,98967590600828),(1018,3247018808625449869326),(1019,16443449524),(1022,1121523865128206516),(1023,1441218405574606903),(1025,34759975017706603835285526),(1026,7707625169460437396075983185444930),(1028,14497276105),(1029,1117024664621359281),(1037,94907466065759236446699543),(1073,136905372786861),(1079,8560329690578483921040),(1093,9150404801458388541468),(1134,126453434687504),(1135,16108011694),(1136,3383583),(1137,2629919),(1138,176473696845846),(1139,13557391499),(1140,9150621011629736509529),(1141,11437373169657520209951),(1142,157784281153584),(1143,9150666047626010296409),(1144,1288079525166702614),(1145,13557424273),(1146,157784281120816),(1147,3449209),(1148,3088705),(1149,1445722008624889912),(1150,4464634540573453647920),(1151,9039931532844889342146),(1152,1008859099196284955),(1153,11437445235497895346198),(1154,1288077325875011598),(1155,126450682552347),(1156,2892063),(1157,1288112512663248927),(1158,1654799),(1159,1080990364070625377),(1160,8855306436980622762014),(1161,1080950781651984414),(1162,3579082729848245289008),(1163,75264524642054433703206971),(1164,131955825418414),(1165,100617260548153),(1166,15503909066),(1167,74962256293719262832951494),(1168,1269899),(1169,1679502),(1170,14429593735),(1171,1117024658647875681),(1172,1117024664016781432),(1173,13288923271),(1174,1080949679992873053),(1175,10551947485560669921311),(1176,8855139778499468304443),(1177,1163335),(1178,13288857745),(1179,37783174906860530037088278),(1180,101167351095319),(1181,15237528569424879747159),(1182,1288079525166702606),(1183,282280554095039643588122443794),(1184,968374535870169230),(1185,11437526296992653131814),(1186,14564352151),(1187,11806479192865622130736),(1188,16443138194),(1189,1288059732078305294),(1190,2629947),(1191,4611978784842518511658),(1192,136905573990457),(1193,86321931223104),(1194,12876277769596593307714),(1195,2028478672963555933725056765018140),(1196,1044962122311065775),(1198,2398346971950243561486),(1199,37783396492990289057349692),(1200,64684283546847403920375894),(1201,819742552952848430),(1202,119311374639250),(1203,2892097),(1204,3449143),(1205,19647110851797799667941390),(1206,3121473),(1207,37783396492986988710199325),(1208,3383643),(1209,126458200170690),(1210,2842939),(1211,2580767),(1212,455617246170867498827846647839),(1213,80273610948732),(1214,1008893737302753326),(1215,3383607),(1216,4464634531777360658488),(1217,2629943),(1218,2398324453952576495638),(1219,2810167),(1220,3449175),(1221,2810143),(1222,3247018808625449877526),(1223,3383639),(1224,3088727),(1225,1292563883072307222),(1226,1292563332980850710),(1227,1040455771153162409),(1228,1040432131183337622),(1229,9150593984536427307062),(1230,9150593972441799458873),(1231,96768768688287),(1232,14315123807345938333762),(1233,1621353595046060072),(1234,132506721837229),(1235,788217356300238987),(1236,14430003350),(1237,96217939001494),(1238,1085473625686343855),(1239,111830250545370408986271794),(1240,136347495702621),(1241,3416411),(1242,2842967),(1243,1121524408642306150),(1244,15503909006),(1245,12765664863547799822362),(1246,103916131229862),(1247,1085494517078286505),(1248,891808394335355014),(1249,1035945575462789254),(1250,75264524646614667106132162),(1251,1044962120432017583),(1252,1040432130981970062),(1253,30831261152755906758393862),(1254,85766269542459),(1255,1035913683047817277),(1256,85769557909565),(1257,105558955417664),(1258,12765561280206010277917),(1259,15503745190),(1260,132502896615590),(1261,2398328957551734079502),(1262,972895731307430035),(1263,1080959577744744497),(1264,869295345141883022),(1265,1035914786183626779),(1266,16711983288),(1267,132505715417264),(1268,114856845238965178563526716),(1269,15033663581),(1270,15503310983),(1271,16174096433),(1272,1441187618644942865),(1273,11806461178466844139537),(1274,3039553),(1275,12987070842172886155325),(1276,1026942225236975816),(1277,14429569159),(1278,7084382987553988771984),(1279,79172421296218),(1280,131951059804250),(1281,195),(1282,209461327659064),(1283,4612208486566060326968),(1284,3039543),(1285,2398346977999235465242),(1286,2028448957264014187361744988487686),(1287,2028404384168011861222355525255174),(1288,96218677297287),(1289,13872496542212319518776),(1290,13872496542762679066649),(1291,1116979576859156510),(1292,284361177655804617240669902433188085618758873109618722),(1293,11208343687),(1294,13651153631026661179442),(1295,96768768655495),(1296,576930535424586147048366473271),(1297,8486322025257252348046),(1298,1116976274834137143),(1299,1445688469694529562),(1301,1085473625417785500),(1302,13557424287),(1303,3121467),(1304,176473696845838),(1305,96216797241383),(1306,18136064262251954405949466),(1307,1080987066475610142),(1308,7084261359569871495198),(1309,13651108582383788974135),(1310,96768164479022),(1311,127008090284182),(1312,127008761110663),(1313,8486322025257252274310),(1314,2804242887868810346502),(1315,11585073225236054728730),(1316,1085473625686335657),(1317,131949046538257),(1318,16175136817),(1319,213860112490506),(1320,1711436585461579836),(1321,1040455769877454919),(1322,1044931881177317406),(1323,96218408804491),(1324,41377110001517201783277527272093106328),(1325,1116998270905163831),(1326,91819892490375),(1327,8412728725739308417174),(1328,123709488177302),(1329,1026944424528674966),(1330,127008023068814),(1331,7084252354570109820987),(1332,569521333595312034896233693334),(1333,8412710711340798935190),(1334,8855301946026721869968),(1335,9150670557827942875336),(1336,8412728726839155589314),(1337,118211594076295),(1338,9187505493132019597506),(1339,1116998273120706712),(1340,127558852468871),(1341,75264487744119319828267208),(1342,13872496542762007986201),(1343,113643639274792352479641625),(1344,7969961822627082592394),(1345,37782916774041236120223758),(1346,13087662239),(1347,8486326530506415587462),(1348,16616688732438838669006218255830958086),(1350,1292581477406097430),(1351,157786428899416),(1352,3579078226246335963158),(1353,1288077324264357913),(1355,3394610777814538117142),(1356,1292566082363932698),(1357,1121520016703504534),(1358,1441220604597829661),(1359,968389931650171026),(1360,109412682498185),(1361,136905372786864),(1362,8412728726838417309849),(1363,113650834045416353091297305),(1364,1288061931101593622),(1365,127008023134358),(1366,12765709902292852490266),(1367,891808394939449488),(1368,3579082731499056414746),(1369,1562812850090295378),(1370,4464580488581832179760),(1371,2066283061724846440470),(1372,3247018815222519611406),(1373,1085494518957400233),(1375,87421510402187),(1376,37782916774043986845720624),(1377,4612172457769041354808),(1378,1589839395724034140),(1379,75264044999730357448753336),(1380,127008090284179),(1381,1654919),(1382,1121530462130856089),(1383,8892393559566422908984),(1384,111060809007239),(1385,15101296729),(1386,116009685147786),(1387,1585386374235431003),(1388,616567892894588977933727752392),(1389,1121520016703463627),(1390,8486331036855090659496),(1391,1288077325875011610),(1392,130307229155533),(1393,118761685434451),(1394,950360688727310483),(1395,96768433111086),(1396,1425511),(1397,1026919682631073959),(1398,1121530463808970968),(1399,136904701657289),(1400,8486529212283407106242),(1401,1080992019110232231),(1402,828762948696744071),(1403,12765561280205473407007),(1404,614085967264501865862003212471),(1405,70427898814747242390536340),(1406,207262304403512),(1407,4464580488581832212536),(1408,106114683740217),(1409,3209985700644520189978),(1410,127008090284242),(1411,1418702609883824188),(1412,136905372827879),(1413,4464634531777360658457),(1414,1121530462130938039),(1415,1433739),(1416,10470252679),(1417,12618090910408166268950),(1418,596720045558748568961329627162),(1419,100615380738099),(1420,12618090910408166268998),(1421,828762948696940713),(1422,118761685434503),(1423,1008906379672862737),(1424,4612208486017445355549),(1425,299616249518986732073845473305),(1426,37783396492985339442855992),(1427,1292583676697788442),(1428,4612208489316382892061),(1429,14020610960294868123708),(1430,132506721845421),(1431,34758794281953104282992662),(1432,1035945575664124043),(1433,136903694680181),(1434,940939013525403965817992208413),(1435,37782510941183410327478320),(1436,16174678189),(1437,824241204979949703),(1438,277331515718236839119298248748),(1439,13651113095330674655303),(1440,34759975017706601956188174),(1441,4612122915974116933661),(1442,4021727996733640753158),(1443,12765709898993713274909),(1444,13872496542763148582935),(1445,3039579),(1446,35063091961364546388115530),(1447,118211594018951),(1448,972895731106177177),(1449,1666456664415027250),(1450,34760011924705551143452694),(1451,1544784703926820878),(1452,277331515718200797126260490274),(1453,15435776047),(1454,132506990485703),(1455,3579078226249758515226),(1456,132506721984657),(1457,4612208489316651565116),(1458,3579082729848245289016),(1459,16174678187),(1460,1558354328828919834),(1462,828762948495466634),(1463,247603725590029681966163705866),(1464,972895730300870791),(1465,1121502422705299632),(1466,8560329705972183711912),(1467,100616455241874),(1468,127005875232903),(1469,16174915760),(1470,9187505488733838868674),(1471,1116992773347090489),(1472,9187564043226448634072),(1474,1121523865061171353),(1475,1441220604597854264),(1477,1441220604597854256),(1478,1121528813937426601),(1479,74960116147105199498666038),(1480,16443408573),(1481,1121523865061089449),(1482,1121523315305275561),(1483,7084346957107501006992),(1484,14020088505352482938909),(1485,15100256345),(1486,132506990272685),(1487,1558357077607989274),(1488,15436054575),(1489,1121515068766748853),(1490,1288059732078313497),(1491,1679558),(1492,1080987068086222902),(1493,13288988831),(1494,1622091),(1495,4464548965583463874585),(1496,27506309415048039130251290),(1498,127558852821207),(1499,126458401571018),(1500,15503909069),(1501,972895731307503763),(1502,123615100291544634567647238),(1503,1441220608355999797),(1504,11584893080700599877643),(1505,14020966716625669070901),(1506,117269494144196338226946082),(1507,4611978784841981575194),(1508,8412728729037172129949),(1509,8412728726288393060509),(1510,1441187618846318617),(1511,2398346971400487747601),(1512,13758750865),(1513,819754099772031030),(1514,13651153631026661310546),(1515,1049465169229701254),(1516,1040437628540108969),(1517,869296444452053046),(1518,1288079523287638030),(1519,1121528813870096557),(1520,2398346977998698528794),(1521,8264825944946160115767),(1522,67707778714526292569571424),(1523,873796744135131270),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,118209245339783),(1527,72846045570359781437407376),(1528,164714113796514690470278985388312387207174),(1529,1441187618846277661),(1530,118211795402887),(1531,127008761372838),(1532,8523413693779313803398),(1533,8486326528305781686406),(1534,1121523862913589427),(1535,111829918476942290041921591),(1536,6789212565475876470904),(1537,11437499272096421175334),(1538,15369691238),(1539,1585333595798208599),(1540,127558852731046),(1541,129757943210096),(1542,9150634525731381903510),(1543,123155772055610),(1544,11806479192865622056977),(1546,963870386017198219),(1547,569488992394374353920775962668),(1548,7158165463547197513866),(1549,1008893737973841936),(1550,1121528813870399654),(1551,15503450247),(1552,1049465171376980102),(1553,1035947225669755014),(1554,136905372827849),(1555,12617969311018801094687),(1556,1080950782457413659),(1557,1585335794821431325),(1558,19647110851798349423779854),(1559,131954280759343),(1560,3209985700644520189966),(1561,11031450212346624032774),(1562,797233348962942992),(1563,98967590600818),(1564,69520060747404500412448832),(1565,824254949143756935),(1566,8412526042313250930856),(1567,104576695600647841765384221),(1568,810742502202261534),(1569,864790096045736000),(1570,7158151948349799022735),(1571,37783396492986989851140125),(1572,37783396492986990186684445),(1573,968389381022015641),(1574,4464634536726975152184),(1575,37783212025546253091168285),(1576,101716571013289),(1577,121510397894802),(1578,96218878623886),(1579,10469777501),(1580,131956428898362),(1581,79172421296186),(1582,51133398073373),(1583,9150287705671201398812),(1584,1116976276981891161),(1585,1008892084679827514),(1586,788217356300238983),(1587,7932924197847889428614),(1588,968374537145409671),(1589,4612122917624928157722),(1590,68916704768357243050016915),(1591,4543804502870635753196970512089228),(1592,16711868617),(1593,79172488536161),(1594,131951059943521),(1595,79172958330896),(1596,684626315781611544),(1597,14832705692),(1598,96768768532615),(1599,1121523314097201318),(1600,8892141388779454971934),(1601,129757808771242),(1602,34760196392146838867107869),(1604,1121528814205984944),(1605,136905372410025),(1606,132506721837225),(1607,7158165463547868733606),(1608,123709555286172),(1609,1117024664621359272),(1610,86867928915998),(1611,1121523315976298665),(1612,131951998918686),(1613,1121502422369714342),(1614,1116976276444995642),(1615,9150548930945954291766),(1616,104576326562183576145059869),(1617,118761685573767),(1618,132503836164269),(1619,1121523865061171383),(1620,1008923974476701785),(1621,1117015863091470423),(1622,128106460790951),(1623,5829855740962542395422),(1624,616568195125877223662843969680),(1625,1117015867252736089),(1626,1103483076057931942),(1627,6752183951195412414550),(1628,1008889887065841751),(1629,72846193198358316763701416),(1630,101167352152230),(1632,1121522216330772632),(1633,918845935957803149),(1634,708166385832460667907842891807),(1635,616567892451844588970341572791),(1637,111612242813070),(1640,16175112368),(1641,851281496925184150),(1642,101167351849095),(1643,75264635363083714307678375),(1644,391226835626205710920311881757),(1646,7084234324780115484736),(1647,37783396492990288788684829),(1648,58639691477383589835980938),(1649,58639654547857848767987850),(1650,1121523863249158325),(1651,788216806007496734),(1652,11745288327),(1653,9187523484988258820246),(1654,114852565094406981989916701),(1655,4624869764775942602002249773301894),(1656,8412584591307564245134),(1658,74960116241692341310070841),(1659,7195054434899507363926),(1660,103371422682229364935557142),(1661,12618581870388051640342),(1664,864744461010952256),(1665,1085473625417834557),(1667,792729751416569992),(1668,968375087236792473),(1669,13651113095330339184727),(1670,2535600816705940878192147867844633),(1671,1116991675178483829),(1672,124806650757288),(1673,74962256293718160435437736),(1675,8412526040113757872262),(1676,131949516464240),(1677,85770296508509),(1678,9150404784419448447030),(1679,1085463728873414798),(1680,896317493198766215),(1681,65591568229887283272237190),(1682,103367622207080622914215958),(1683,968375087236792467),(1684,1040432681274720431),(1686,9187523489936128270516),(1688,126454441320478),(1689,136904768422068),(1690,1121523313761747113),(1691,9187577554575019221164),(1692,11437499272096421175318),(1693,37783175050993312446734358),(1694,806240551238287507),(1695,788225053955334286),(1696,6752224486891466080280),(1697,810742502202212376),(1698,1026919682631098536),(1699,828762948898177171),(1700,85765866643483),(1702,75264524642109965081100456),(1703,1974501),(1704,3039519),(1705,1292596872448065586),(1707,963853886832238615),(1708,1008905284121591904),(1709,711654509138894875),(1710,702611573541429275),(1711,963857191876902935),(1712,963870386016215063),(1713,1035926881885814886),(1714,11437373169657520111647),(1715,1441214007528095791),(1716,1441187618913443865),(1717,94911671369464737698267180),(1718,10588994098295986184221),(1719,710595718614070529746301829142),(1720,126458870366255),(1721,75264524642111065398108313),(1722,1288055334031802385),(1723,10551947470166701629457),(1724,6715326495140123959319),(1725,1121530462130839705),(1726,1744450650320982378149293051691014),(1727,12618469225971206258775),(1728,828762947891437703),(1729,136905372827817),(1730,12766061180315008196639),(1731,9150404794861318774800),(1732,7895994673756424421462),(1733,100617126535303),(1734,7158165463545855164550),(1736,1121530463808970936),(1737,1121530462734844057),(1738,15906201742),(1740,79171347521552),(1741,6936682921528617173085),(1742,16174669997),(1743,8892366571509669814442),(1744,68006689561807807870107704),(1745,1080949679992610877),(1746,1400974),(1748,2535548817783202240660741470543901),(1749,18136064199188363872485390),(1750,1080949679992332315),(1751,1085473625216540847),(1752,132504641470601),(1753,1049465169229701263),(1754,11584821018158558404634),(1755,12765583798204147130397),(1756,86444690144583331139248159),(1757,27381252195),(1758,136905372541104),(1759,11843327642267988451354),(1760,10588723865274370351130),(1762,126045754268443157000052765),(1764,4612095881731566329887),(1765,206716307021912),(1766,1121528813870317752),(1767,963870381855465495),(1768,15571148995),(1770,1080925489730396251),(1771,819705163584626715),(1772,1049439880529477801),(1773,6714907609245273153567),(1774,118477903405421912725274630),(1775,126454440779806),(1776,55314186107630342338822174),(1777,113643491624268673533354039),(1778,1121515068766724249),(1779,1080962878159519856),(1780,111829881506892948957519927),(1781,126456723521600),(1782,126456722620463),(1783,1950075682826665998),(1784,7084252339178893434944),(1785,12618550336945597931607),(1787,1288061931101593614),(1788,157240766988302),(1789,1080963428250927248),(1790,1080944184179867695),(1791,131956428505135),(1792,16108003375),(1793,98967590600794),(1795,136347495161883),(1796,1116976276981882938),(1797,1116976278793887833),(1798,1116978477548707933),(1799,963853891463290969),(1802,8486186877131357364311),(1803,103916198355110),(1804,4340891272430838562644104739750034),(1805,616568194535689516738900566168),(1806,1540309143792574486),(1807,869298643206905946),(1808,284753715345052492021589286929),(1809,8854941611871070511126),(1810,1035881246515453999),(1815,8321753115),(1817,13288743051),(1818,1288108661419532310),(1819,1022435325195247754),(1821,869295345544593565),(1822,15503909059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360619,get4 s2360619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d22acc6df0ab5 0x32cc2ac42f785ee 0x14a44f5850305ee 0xbde26881bf0a12) (w 0x249c47784ab18f1 0x96c17b88de89a3 0x346459441bf837e 0x164c46a88410f22)) (q (w 0x66c0df42f7924e 0x6fe03a819700ea 0x228a281c0991371 0x1e5446b8559966a) (w 0x343a2adc84511b6 0x17842ef854d165a 0x25c438c88f70ab6 0x1b0436186c50c1a))) (q (q (w 0x32cc4f5850d0d96 0xe3c19b83310a12 0xce419d80750322 0x8ca36fc1bf0622) (w 0x2ce4008423399a2 0x26a41198b770392 0xcc466886df025e 0x2de40df838f066e)) (q (w 0x32cc17b423380ea 0x123c51f47058a12 0x1c1409782f70e77 0xcec03a81910466) (w 0x29a2119c1bf0672 0x4bc66885ad0b12 0xcdc198825b0dbe 0x6fc1198075071e)))) (q (q (q (w 0x8cc26882f68467 0xce403a85090322 0x1d40cd81bf0676 0x126112804880eb) (w 0x339a0dfc2570829 0x46c6a042338146 0xbde1798d7884af 0x25ca20ac01319ed)) (q (w 0xcd467543ab8756 0x1b7e0ee8d3489a3 0x334a382c5630ec1 0x147459e475d85d2) (w 0x1f4e28e8b588ec3 0x34b20e2c1c51511 0x279422b47df8676 0x105600b841488af))) (q (q (w 0x1bac3768cdf12f5 0x10ac00c48078da2 0x4ac09281ca90db 0x188e2158622924f) (w 0x256e5a78037153d 0x25ce44e8591113d 0x1c9e39e84e90e4d 0x2d7a514c24d1a89)) (q (w 0xcdc6ec4a6982b2 0x22aa544cc0d03ba 0x8fc1ac4a8b8b22 0x1d40cf8d70952b) (w 0x20e46278896953f 0x221c0c88abd8f16 0x67c45988af0b7e 0x1d40cf88b100ea))))) (q (q (q (q (w 0x1d94710873e9653 0x2c843c581a3034e 0x221c41c8897086e 0x1d445988af0b7e) (w 0x32cc4a98abc965b 0x22c42df837f165a 0x221c3d688b3115e 0x234a4a9c0751652)) (q (w 0x33643d04abd8b26 0x2cb63dd8775142e 0x2143b98b411149 0x1daa59ccc770b7e) (w 0x2274467878f1a1a 0xef44374b3d93c6 0x26242ed84790a9a 0x96c71a863511ee))) (q (q (w 0x10dc590877290df 0x3f46af874d0ec6 0x2ce42ca8b3d10de 0x15d42a5486f965a) (w 0x232c557c419155e 0x2143fa83bd0b2a 0x21bc3db87470ede 0x313c3b147f584b6)) (q (w 0x1dbc3b985bf193a 0x1fd63fa849f0e9a 0x18cc278871909a9 0x20d4662888506e2) (w 0x1fd444a87a90f0e 0x26cc38c855a89ab 0x6142adc6330cda 0x1dc4449808501fa)))) (q (q (q (w 0x6c426a87b90e92 0x2ca44a981ab0366 0x22b43828c8889ab 0x164c15c857f1156) (w 0x179c3798b990b2a 0x25c42de860d0e2e 0x10dc4ea8b210d76 0x6443c5889713d6)) (q (w 0x20e445788b30676 0x35cc52c470580ea 0x16542c988ab115a 0xcec4f2825b0e0a) (w 0x221c26a807510d6 0x13c4228470580ea 0x278c41f889d08a3 0x1d0c3c787b3119e))) (q (q (w 0x1fd62ca85d705e6 0x1ed42ab89c50e81 0x21be19d89e50f4e 0x21043c88451113d) (w 0x114661488d50e8a 0x271417380171c31 0x36442ab87410fbe 0x1fd436f886f08a2)) (q (w 0x175c179825b0b26 0x6cc0d5833b13ca 0x1c140cf84d50362 0x135664e883488a3) (w 0x2342382cb35113d 0x5643cb47df8b26 0x20dc278877e8feb 0x22160428bdc90df)))))) (q (q (q (q (q (w 0x1edc3a388a10f26 0xe561ca886092a7 0x21863c781591139 0x2716228829900b5) (w 0x1eac3d68d3b0f75 0x33ec3118e2294b3 0x188e31a88f71312 0x188c0c28a590f6d)) (q (w 0x16e4295889c8c47 0x29662df85db0b6e 0x37e452c8c75115d 0x19bc30588f70df6) (w 0xc1c15c83590ce6 0x1e431180f31abe 0x2332311ccb306c2 0x188c52cc8d30b22))) (q (q (w 0xdf40d181a70322 0x9dc139807f0452 0x76c0ee805b03ea 0xdf2311c3370722) (w 0x77422886230356 0xcdc4e2839103b6 0x22b2311c337056a 0x164437149c59516)) (q (w 0x1e4467688408dc7 0x1c6437188d111aa 0x2a2e4f5850d0d86 0x1ed43b680fd1c45) (w 0x32cc54581910dc6 0x2ca64e286e380f2 0x2cb641a84971071 0x1e2545ca8b00f1)))) (q (q (q (w 0x1e2a03cca8b092e 0x225c41c8a8b9892 0x1e44598887115e 0x24a459481a300f3) (w 0x2ca2443c391053e 0x114402d88870672 0x26c0e7488794b2 0xe3c6888cd51a8e)) (q (w 0x15dc4e482730526 0x16c44381ff0ad2 0x20da443c62308a2 0x153c383898f1626) (w 0x20fc6af849f0b7e 0x20d442388431082 0x22322a7c8450eb2 0x164446587b3167a))) (q (q (w 0x26cc38c8704906b 0x1e4454986330cda 0x223c3b68c290f6a 0x153c41a88d111aa) (w 0x6c40d5854f94b2 0x4d2382c887033e 0x2fa41848cd501a6 0x15dc4e48273071e)) (q (w 0x1c1402d81ff1a26 0x114444381b1033e 0x1b8c6ac47058c46 0x1e40d1837906f6) (w 0x7fc70b407994b2 0x114402d80790dc7 0x1e6382838b0c46 0x188e0ff89d70e05))))) (q (q (q (q (w 0x6c40cf854f00b6 0xe2c1c680790356 0x16a03cc4510e0a 0x2540db454f935a) (w 0x33442c48c3c8e0b 0x26b415083310b5a 0x114403c8a4900b6 0x16c2b98a2c906b)) (q (w 0x114402d899f08a2 0x24a66ca8274910f 0x16b444381b7012a 0x20d4228805b071a) (w 0x3354113488780f2 0x30f40fa89e104e6 0x3344443837906f6 0x114402d86e3071a))) (q (q (w 0x89e03c88350716 0x454403c8070fb9 0x9dc032830719aa 0x1cdc403488786c2) (w 0x221c0fe89290136 0x16b412a837d06c2 0x1bac0a88daa900f 0x3cc08a86bf0f8e)) (q (w 0xc1c114807f19aa 0xd84139827700ca 0x24a66d88046910f 0x1bb24f0c09b0fb9) (w 0x36244f084970136 0x53408a857104ea 0x123c44381fd1252 0xdf46d782ed100e)))) (q (q (q (w 0x68c51585ad04aa 0x16c11381ad032e 0x114441a838b071a 0x279c648422780f2) (w 0x221e2d788078ace 0x20d41c586e31456 0x89c0d5805b0542 0x225203cc45100f2)) (q (w 0x1432113c8b3092e 0xeb457c438b89ce 0x206c5544451873a 0x20fc0cf87b313c6) (w 0x6b447446e38f1e 0x1b8c4558c2b121e 0x317c3c546e38f1e 0x9d4114835c9037))) (q (q (w 0x9be1378c82906b 0x225641f85911081 0x18ec30686c70dc5 0x13c42f987210e3e) (w 0x1e3c44e85bf06e2 0x1b8e44a85911196 0x8bc200869d07e5 0xd7426e8051047a)) (q (w 0x18bc306897102f2 0x5642f987210e2e 0xdc42ca889f09e2 0x1b8c68c88c90f22) (w 0x164446746e3912a 0x1b8c4f1c8d513c3 0xc0c52f88aa8dc7 0x13c413984310c0e))))))) (q (q (q (q (q (q (w 0xdc4118858b1642 0x358c3b5889d0b7e 0x232c45b883f0f1e 0x22b2524c5170622) (w 0x10c4303830314be 0x162c59084f104e6 0x30e452443038462 0xcdc19c833106fe)) (q (w 0xdc414983028c0f 0x1e443b68de7113e 0x234445d8d191082 0x1e446f86070b22) (w 0xcdc19c83310622 0xc0e4f185170dc6 0xe42141c1dd0505 0x1ef219cc37b0526))) (q (q (w 0x181e44e837b89ce 0x164446588ab11d2 0x29260d581a30dc7 0xc0a57cc5911ac5) (w 0x2045a24a499492 0x24f457b85ef0042 0x18ec4b8871911e2 0x1b2c36086c30876)) (q (w 0x139c0b1850d1562 0x23bc3a287b5113e 0x69c0c881a3115a 0x21043f288d10356) (w 0x278c1818a491a32 0x15d420c430394b2 0x29261e4807711df 0xd6a594c59300b5)))) (q (q (q (w 0x2cf61b88b3982a2 0xc0e03c8a490605 0x292619b82990e05 0x22ca5a7c48f15c5) (w 0x16a408c81100ea 0x18c433a4a9f953e 0x20fc1b884f11aee 0x1d0c3c787b3113a)) (q (w 0x6cc0d585951196 0x16c03a8a9f1ae2 0x203a318c05b1742 0x18c454fc8cd0b2a) (w 0x2d6603f89b88c63 0x16fc44b87ef1641 0x20e440888af0f16 0x18c403c812f033e))) (q (q (w 0x242a5afc05b00ea 0x10c43908aab0c76 0x225c4f58b210cea 0x22bc3c585bf06e2) (w 0x1d441c88110f5a 0xf24557481180b6 0x2dae2788cec955f 0x2d7c40881b3155d)) (q (w 0x2aba408c63100f2 0x1e440881a70322 0x156c0c148118c62 0x1ee45ac884502a2) (w 0x22c40d5819f0f2a 0x1e4408880f00ea 0xcdc1d2455b8c62 0x221439943a583ba))))) (q (q (q (q (w 0x16ba318c8370efe 0x203e150812f1512 0x36bc1988d090e09 0x16242b88c3d04ea) (w 0xe942d6880f19a2 0xc0c03c855b0542 0x156c15083a5110e 0xcdc14140798606)) (q (w 0x162471d8c3c866f 0xcdc2d68cd100f2 0x1e6181855b0542 0x1c0c1988a290b59) (w 0x7fc13989d71492 0x156c1508cd100f2 0x2c6c56e40798606 0xcc657c8de68607))) (q (q (w 0x234c44784971159 0x156e5968844866f 0x1c166ad8d490f55 0x1142318c6310f41) (w 0x192228c3a90742 0x164442c480f83ea 0x27345b2481190ae 0x1efc188816918ae)) (q (w 0x4bc0518b6d0316 0x1b4c2c886ce8f7f 0x164437188ce910b 0xda42738bae8dc7) (w 0x1b8c46a876d113e 0x1e428488951022 0x221e0918cb68dc7 0x164446786071195)))) (q (q (q (w 0x139c21e831c8c0f 0x34641b4889f087b 0x2254408860711aa 0x36c5bb460780f2) (w 0xccc00a4a29861e 0x36c1dd8d090b16 0xf0c45b8cb7096a 0x114428b8591161e)) (q (w 0x28a40fa848b0a12 0x1b8c091848f0912 0x1e430384970196 0x26ac3da4a4991be) (w 0x1b4c26d80d902c6 0xc7438b8b0f12e2 0x34641b4889f09ce 0x292442c88d51082))) (q (q (w 0x32c09184890862 0x237c303848f092e 0x1152303c6e300f2 0x13a4355408f811e) (w 0x29265428bea8dc7 0x37824b0c12312c1 0xfd420b4a898236 0x125c24480ca882f)) (q (w 0x25843a94aaf891e 0x113c34b496181a2 0x1d4a227c4dd09b6 0x24cc5d84753910e) (w 0x2372443c41d07e2 0x168455a48dd8856 0x4e41aa45a18b4a 0x1d4c6c681d503b2)))))) (q (q (q (q (q (w 0x213a228c46f08a2 0x4944d547539be2 0x20d630688349267 0x1784010805717e1) (w 0x23dc49e88f109ba 0xd941b1863b12e2 0x2ebc36586c10d8a 0x2ad619581630a1a)) (q (w 0xd7c26f85b30a75 0x107c11483f1077a 0x9ec1308275083a 0x18344b886d90712) (w 0x178438887070d02 0x204217426180fe 0x1a2434786a10c06 0x23c401082610aa2))) (q (q (w 0x13941958163127a 0xeea130cab509c6 0x12d400b84bf1012 0x14ee3038a58885f) (w 0x20022d9c7cf152d 0x1b447346078b2a 0x181e303889c80db 0x32c350c4971c49)) (q (w 0x37243d946d980b6 0x16c5fd88cf025e 0x1b642ca8857107e 0x2c3c007807900b6) (w 0x1f3e2ca883e8db3 0x1eda400c29d101d 0xda421e480f927a 0x2be646788e78b7e)))) (q (q (q (w 0x165442b883f1196 0x1cb45574b1b80b6 0x2c6c2ca86cf0252 0x16c36c86a10196) (w 0x239c4bd46a180f2 0x1cb63e587c70da2 0x23dc58c852f0bb5 0x143436086c5131e)) (q (w 0x210c42385bf09ce 0x16d2473c497107e 0x1b040b18723142e 0x2da258dc50d1562) (w 0x1fc49e86331366 0x2c6c64a8163110e 0x2c6e21b83bd0a6a 0x58c596c07f110d))) (q (q (w 0x14342738c951bf2 0x1abc4c7863b0d82 0x1cb44998b1b1632 0x1b6435088e7092e) (w 0x2d6603c80cb086e 0x125c5ac8af910ad 0x2be603c80cb11ce 0x2bdc2fa83ff0989)) (q (w 0x1c64478810b127a 0x1b0c3db863b12e2 0x143449986cb0d82 0x1fa446c84e706d2) (w 0x2dc4738af910b6 0x1a8406584970e5a 0x1a6a262c0790db2 0x176c2ef852b0622))))) (q (q (q (q (w 0x1b1439188f70d37 0x16fc2868af98d82 0x210c4238b5989ce 0x15c6be4b5f907e) (w 0x2bdc55a88f10042 0x217c3f888811bf2 0x24cc57c85bf142e 0x4a405b846f05e6)) (q (w 0x1b044b886cb0c76 0x143436288f71b96 0x215c37288ce95f3 0x1434361871915f2) (w 0x10ba372c12916be 0x98403f87731246 0x231405b85991bf2 0x98644087f1118e))) (q (q (w 0xcac1b28c170bc1 0x10bc2d8877306b6 0x231c1f883f509be 0xca42f04af99102) (w 0x170e2e18c170c0a 0x170c1b28287070d 0x2543a584290d1e 0x1fc44628af9083a)) (q (w 0x23dc33c869b1102 0x238433689b30df2 0x58c13086330c6a 0x233c42f8933192a) (w 0x1b9427184e509ce 0x170e094807916be 0x2ebc3b78b7b085d 0x2cdc1b484e704f6)))) (q (q (q (w 0x170c42d88bf11b2 0x14ec094807916be 0x142435086d908a2 0x18522e1c4c500f2) (w 0x1a6e7048333134a 0x1b9627385bf0ce1 0xccc217858b1885 0x1fca2c5c8550eb6)) (q (w 0x1b947058333134a 0x1e418884ab0b16 0x1c644f445178a2e 0xe1461b867b052e) (w 0x1dbc27383690666 0x1e428b885b11b2 0x1a6c18884ab0a76 0x28a469381f50dde))) (q (q (w 0x123c557848b01b6 0x131422881290b86 0x1a8436c850900f2 0x2c3c3ec44c58a76) (w 0x162e5ad805b0a2f 0x170e14e81f504e5 0xc0414e81f5191d 0x684023469b8596)) (q (w 0x11041d8845d029a 0x1a6c18380dd03ea 0x4545b189eb01ca 0x2c94188832b0ec6) (w 0x142445285bf06d2 0x20dc44d8867109e 0x367406584971142 0x14ec5ad805b0b16)))))))) (q (q (q (q (q (q (q (w 0xc2a023c4c500f2 0x219c59283110d36 0xda445081291136 0x3764278837114a) (w 0x2024217858714dd 0x367406e848f18c2 0x1e402386070a2e 0x11e262889b0a76)) (q (w 0x257a06ec5951195 0x36c57240e586d2 0x10be1408742860f 0x31aa262c72d0fb1) (w 0x24840234517886e 0x844122893e8b17 0x2efc54e86f31732 0x22f446c8793166e))) (q (q (w 0x1a04306871910b6 0x2ac436586c3086e 0x217a303cc570a1a 0x24fa28bc85b0a2e) (w 0xd6c1ae83290472 0x1b2c340860d070a 0x14344af851f0b96 0x2cdc1b484e7087a)) (q (w 0x11cc03f8b568d37 0x1eec21b8b1b110e 0x145c34d88cf11b2 0x53c473860702d2) (w 0x260228bc0cb016e 0x20dc2df83691236 0x181e42788a1114a 0x34406b82f30a2e)))) (q (q (q (w 0x11c03c858b098a 0x216c5ac885e8a2f 0x1a6c5af46a190ae 0xd9460b469b85e6) (w 0x1f9c2ef85e109ca 0x1dcc47b8679156a 0x984199863511c2 0x1eec18881f5002a)) (q (w 0x36743df830b061e 0x2364423859500b6 0x233c46387f11102 0x14ec350869b118a) (w 0x145c06b80b7029e 0x1e42c584c501a2 0x35c0688607008e 0x162c0238079098a))) (q (q (w 0x2abc06c845084c3 0x125c25580cb12c2 0x142403c858b04c2 0xdc44af4047808e) (w 0x114604a841e84c3 0x2c3c262c047153d 0x131228bc0470dda 0x2e7a262c5171266)) (q (w 0x1fc449841d086e 0x58c30586b9127a 0x84424c832e8b17 0x17d41c28ab1048a) (w 0xda42738b8b1786 0x1c7c46d87b902c6 0x10dc422858b0cfe 0x13143dc82f31126))))) (q (q (q (q (w 0x228c46b807910ba 0x2c5c1ad432f808e 0x162e33f8673070a 0x181e26d8b4f0a19) (w 0x139c2c586b90d8e 0x21140b188db06d2 0x13143dc832f0252 0x228c28b807910ba)) (q (w 0x64c0b6432f808e 0x145e5138bf2898b 0x245fa844514e5 0x1a6e004895a888b) (w 0x297a350c0a31491 0x1b66530801718da 0x1b961d0839d0909 0x3634187811b06a9))) (q (q (w 0x7640ea81c9039a 0x115604c84548ddf 0x2b2454081cf17ed 0x265c15a472d8792) (w 0x1efe50285f0856b 0x291a3f3c9f50b69 0xfd45384893829e 0x161c53848e7873e)) (q (w 0x247420c8a6f073a 0x12de28884b711ce 0x1cb217bc2f70b9d 0x173e308891d07ee) (w 0x307c0e481d50ad1 0x281a4adcc1f039e 0x281a4b0c3770b7e 0x17ac2f283110b7a)))) (q (q (q (w 0x27a61e58b70934b 0x7940ef835113c9 0x289e04c86d2940b 0x20524e5c39b1395) (w 0x1fd44524a4994b6 0xdc019848a8feb 0x296e0b184da806f 0x162a539c8f10d6a)) (q (w 0x3ec4724a818d72 0x16246204a9f9ad2 0x2ad62d785ad0ac6 0xa9e15682a71c05) (w 0x380a156c41314dd 0x158c5c944138ac6 0x2be61e98bc895cb 0x1d0a166c0d30599))) (q (q (w 0xa8c13b4b17851e 0x2d5e19285fe9637 0x18c2498c93110b1 0x211c3bf87a11ada) (w 0x7dc63f4631906e 0xf3c100854a96b3 0x2dac51786f28403 0xd6c5178674879f)) (q (w 0x31a409481ca945f 0xae45054b5b861e 0x7fc5f4830f0622 0x2d7e31d81809417) (w 0x16a5b1c9d900b5 0x158c3ce4b6584ea 0x2dae1a28ba296d3 0x158c1a587fd16d1)))))) (q (q (q (q (q (w 0xbdc3cf47fd83ba 0x64c3c042f79ac2 0x2dc6150805a96d3 0x11ea5bdc03d1a41) (w 0xdc441f498b9316 0xd41044b838f1e 0x2e264ba89d4806b 0xd2e1a583451879)) (q (w 0x2e4e1398db304e9 0x2e7e0c088f11ab9 0x2ec628887130a0d 0x1a6a484c9091295) (w 0x139c46c469b8066 0x128c254868e9767 0xd4617583508947 0x2f7649e88e3170d))) (q (q (w 0xc4413d870300b5 0x1c0e1c38d67070a 0x2fc619a8cb50bd1 0x28c60a88a3117e5) (w 0x27725fac2cb1a4d 0x2e2c46c49dd8252 0x4c458e4c0d9086 0x17a42b088fe963b)) (q (w 0x25463948ff8bd6 0x305e07a86029827 0x3642614c21f0505 0x4d261cc335196a) (w 0x2832627c007001e 0x2832064c44d0192 0x3222226c4590176 0x2ec0c044598b12)))) (q (q (q (w 0xc3205dc0f5027e 0x122c2f583e715e6 0x1b42506c4c10682 0xd0c61b4c5f82d2) (w 0x164c40643438692 0x31a65d5805a8693 0x16a636cca700f1 0x58c4504c73945a)) (q (w 0x31de1998c3698eb 0x213a63cc4e709b1 0x26c0e64c7f9626 0x1f2a648ca11190f) (w 0x11c42e4c9d8262 0x16fc4c88a7c994f 0x13c45b44cb59a4a 0x13625b4c4e710a2))) (q (q (w 0x152a354c6a91366 0xafc5814cb783fe 0x33164c38478997f 0x137a664c43709bd) (w 0x7743fb46b58d6a 0x440058cee8fef 0x6fa38ac7150023 0x6fe20e80b500c2)) (q (w 0x277a142cc250509 0x2102666c27b133e 0x255427d4ccf857e 0x9e402d4955893a) (w 0x33662ab8dd099a7 0x336e3ad81011029 0x337e123823f06b9 0x28d2524cb7f1491))))) (q (q (q (q (w 0x3443e54b7f857e 0x339e15f82fe81a3 0x24f2675c2870c09 0x20da676c1630d6a) (w 0x2dda078c0f1173e 0x26125cfc0090256 0x8c46a24cef81f6 0xfcc34e822e99e7)) (q (w 0x8ec02e83fd07e7 0xd7c1ad8a5b09be 0x1bfc37e860d0d72 0x34fa11dc1630b76) (w 0x23d40c1469d8462 0xba61748ce491eb 0x17aa562cac50715 0x9ca1a8c5e506a2))) (q (q (w 0x137201ac275006a 0x85436e45e589d2 0x9ec2a688fc842b 0x313236ec5ad0b52) (w 0x1b3432c48fd8642 0x124424a868e8d9b 0x19e43838aa699cb 0x15ce2b985ac954f)) (q (w 0x145a67bca710a21 0x5642f2451786ce 0x90416e8a0e8bcb 0x2ec09f8213003a) (w 0x2ee0c281430712 0xe14143828b16ad 0x10a44d04213870e 0x5240224241884a)))) (q (q (q (w 0x107c10c80b1005a 0xf142f583ef0a92 0x136a016c4c90aba 0x2ec1c2404595c6) (w 0x9e404682b68163 0x23941c2406580ca 0x4a409886d2811b 0x2c6421b86a88177)) (q (w 0x11e46e787aa8293 0xc6c41742199632 0x75415942dd908a 0x58c42042b383ae) (w 0x25dc59e43ef913e 0x1aa64c38d388a93 0x250461048e588f2 0xcd45b680071242))) (q (q (w 0x28c6d24ae38146 0x9e46568baa96af 0x28c2ab8ae316ae 0xfae1f5856496af) (w 0x159639285e703ba 0x22425d6cbad152d 0x235a67ec10d1372 0xaac61b4cff9546)) (q (w 0x7fc41442ab854a 0x1cee079873a9a0b 0x380a616c3191859 0x4d2684c33d0666) (w 0xc02686c4b91b26 0x25b418e4d0f852e 0x1044661496d870e 0x216c63f884c8823))))))) (q (q (q (q (q (q (w 0x330e15488ac98ff 0x345642c8da3070d 0x1eb2686cd0d0bd1 0x12044e14d21992a) (w 0x27941a08cc09a57 0x34b61508cd09983 0x211c3cb8df70f75 0x10dc2738a729a5f)) (q (w 0x34fe66c88769a6b 0x12646a0c10108f1 0x355665685ae9a97 0x28c5428b0f19c5) (w 0x31b4611841e99c7 0x1c0518ae31abb 0x358603c833b16da 0x348e0a38d23083d))) (q (q (w 0x31b453d8c711841 0xe40ff82711a46 0x2fa422b4d2380f2 0x1e419d830d0616) (w 0x335c17787249acf 0xcec31183911c2e 0x4bc6b04d6980f2 0x35766108d5c9ac3)) (q (w 0x35846ae8d271a45 0x335c13887250ba2 0x279401c830503fe 0x72a138c0790676) (w 0x9e420f803b00da 0xec0198c868077 0x2fc4173856513ae 0x9c464d8cbd01a6)))) (q (q (q (w 0x359c6b480790676 0xe741cf84208077 0x15962a0841e84e3 0x1c9603c833b0bce) (w 0x1c922b2c56518d9 0x2ca445684c30baa 0x1e402d80750aca 0x2b7410e8d328acb)) (q (w 0xc1403c833b0aca 0x1e46588724843b 0x164c0d988ac8acb 0x77410385650e4b) (w 0xe402d8075043a 0x6c448e8c4e843b 0x62405280671bfe 0x16c03a88df0072))) (q (q (w 0x1c9603a87248acb 0x87610e856500b6 0x1c2a2a4c5491551 0x15964a48d0d19aa) (w 0xcec5b98dfb1979 0x16c10e872500f2 0x1e419d85648e4b 0x385c392456581a6)) (q (w 0x87610e80790676 0x12cc2a082031381 0x874186830b08ae 0x6cc0cf80790676) (w 0xec02d80751bfe 0x87621b8a728077 0x2e7c0c48d2b083d 0x115c2b28d7088af))))) (q (q (q (q (w 0x364458685e70ac2 0x326c18680d31292 0xec03c80750676 0xb9c6c8825880eb) (w 0x96619d83050596 0x115409a84811381 0x4d619d81471b1a 0x494052856f0839)) (q (w 0x1d045848135001e 0xc2c18180391a7e 0xcec2cc82af04b2 0xbbc6c88adc826b) (w 0xcec09a8b7305c6 0xe45ef8d16826b 0x300201cc30b15ba 0x175c5b98039194a))) (q (q (w 0x2baa01cc33b13ca 0xcec4f28039054a 0x16c03a8079026a 0xb9449540398076) (w 0xee401c4075840e 0x16c418e40398076 0x1c641ad813594b6 0x58c319866d1366)) (q (w 0x1e212cc4e7127a 0x11440db42e38676 0x2b8c58681471a56 0xde40fe830b0ac2) (w 0x26f46d782e905de 0xa841718623135a 0x26b46688cbb00f2 0x1e61dc82a105c6)))) (q (q (q (w 0x33442c38cc7100d 0x30f417785ad0b5e 0x280c2d68255074a 0x26b431180790356) (w 0xe41508cd105c6 0x150457940398076 0x1e62b18c8c8077 0x27020a3c09f0315)) (q (w 0x7e403a42559c66 0xb966f786ae85c7 0x1cda173c11f1511 0x353c53742e98666) (w 0xc0e50183d085df 0x33646b943059662 0xe9637285ce8677 0x42156c3af0559))) (q (q (w 0x70c5b7401183ce 0x36e06d84888387 0x8520f3c3a111fd 0x1c12a42158a36) (w 0x3261cc80c884ab 0x29ea10cc46f0431 0x147c22743af8a4e 0x113e1c08a188773)) (q (w 0xab2023c5d7008d 0x34c06d42ad876e 0xede0918a0c81a7 0x21414088ed0305) (w 0x46608c8c6488af 0x3132240c99f00b5 0x28e43cf44b3892e 0xf0629983c08a83)))))) (q (q (q (q (q (w 0x1d8a299c1590f15 0x34c43da456181fa 0x1eac4d787b88acb 0xee1f3803a8e4b) (w 0x9fe13f8bc30c7d 0x20721f3c2210b5d 0x20b231fc76301f6 0x22cc46d8773142a)) (q (w 0x1d6419588448e6f 0x201e2558c4c8e83 0x1ee2476c2310069 0xb7440948ff8a82) (w 0x216418d88d285bb 0xc6c5c3492b904e 0x1ed41478728935f 0x82413b49bd8f46))) (q (q (w 0x1dfc1bb88469383 0x2a9c46a4a0d939a 0xa746874a198ee6 0x29be64882789473) (w 0x2b0253dc0a113f5 0x1a2c36d4a8986d2 0x2f9c11a8a6e8db7 0x2fa469481ff022a)) (q (w 0x2b0624c8d3a94df 0x1a5c32080010d25 0x137c589847b093a 0x13ac27689b31312) (w 0x23c453986330c6a 0x261c23d400182c6 0xae44cc498785fe 0xf46d2827895c7)))) (q (q (q (w 0x115406c80a3110a 0x2362579c8df1756 0xd741af8369057e 0x2cc668d88d8961b) (w 0x14f25b7c4c71709 0xe4026446588ca 0x161c6c140cb8196 0x19611a80648a7b)) (q (w 0x17d45e182450bfd 0x2dce1c383850422 0xd6402c82390385 0xc0e14b8586b6) (w 0xb6c28f82d3127e 0x1d3c19587b88007 0x90e1ed824285b7 0x16a49fc40912ad))) (q (q (w 0x1c4c2ca895784de 0x1ecc2888ae1081a 0x103425c83aa881b 0x10040288a44881b) (w 0x16ec0bc84dd0876 0x7c431686b90df6 0x28d4339866f0a6e 0xafc6ad83710de6)) (q (w 0x1eac2f483110f42 0xeec5e584690eea 0x13843dd87b70766 0x1e7c2068a750a22) (w 0x1ecc3cc87a70f62 0x10366408ab483e3 0xc0c20e8bf50465 0x19bc1fa8ac68cdf))))) (q (q (q (q (w 0x1e9c3d8840d066a 0x7c63d98ae903e2 0x10363d18a9d0ee9 0x11962ab84651701) (w 0x1ea4381893b0cf1 0x1eac270848f0972 0x1dd401c87a306ee 0x1ed43db87bb1792)) (q (w 0x19be3d887a708ca 0x103433c8dc50cf5 0x2fc43d08cbd0622 0x1dd42c9805b03fe) (w 0x19bc3da87b70072 0x1eec5e487ab08ca 0x1032232c7b10f4e 0x10363d1874f0656))) (q (q (w 0x1ca402d828112dd 0x1e8c09181af17d2 0x1b34162466f8072 0x136c2da80c70a2a) (w 0x1eac21b8725188e 0x19bc3d440c78f72 0x1eac1888325018e 0x1c8c4b882f30a52)) (q (w 0xddc3dc86750e2e 0x2952063c0390f46 0xe0c2a6827b0b46 0x103406382c58bba) (w 0x1c8438e868111ee 0x1e8c1bb8a170cea 0x1ee43dd87750072 0x2f2427084650f6e)))) (q (q (q (w 0x1102063c7b10f4e 0xe0e22f89f9123a 0x291a220c4b91609 0x356c4ea846592ea) (w 0x1ea421b87a106e2 0xf3a220c7750882 0x19be3d085a3857e 0x13841c184410f72)) (q (w 0x1e7c5e487750f56 0x1e9c3dd80c70f6e 0x10dc3cd40c78f62 0x11062c887b48707) (w 0x1eec3d5866f0f3d 0x1e9c3dc8bc90eea 0x532337c7b70f62 0x159c112880105ce))) (q (q (w 0x11ac4b7827b0b5e 0xab418883bb154a 0x1a0447b840d058a 0x1c8438e805b0f6a) (w 0xddc33a85950b22 0x285c33780390f46 0x1eec3d584e10f72 0x1ec43d38bc90eea)) (q (w 0xb1606387b30f6e 0x7c616280c703e1 0x1102162c3411b25 0x31e06387b303e2) (w 0x1dfa0f8c591162d 0x352441b81531ab6 0x1036593818085cf 0x127c5534441886e))))))))) (q (q (q (q (q (q (q (q (w 0x34e45808a468cdf 0x18d44b486330cda 0x1d8c18c884e8d9b 0x1ea66eb881c8e4b) (w 0x20063dc849f0e9d 0x144c15f89590ef9 0x271a49dc5b5143a 0x164c3c7805b0792)) (q (w 0xe43c049c78b22 0x27e6190832b0efa 0x10dc58989b513a9 0x27e64fc874c936b) (w 0x1eb251acdbd0775 0x290a52ac81f1606 0x12c2563c2791436 0xf7c2264ae180fe))) (q (q (w 0xf245d384be9603 0x2c1c1ae4b05947e 0x89611283ec960f 0x1cba1f6c3411b01) (w 0x1cb41e4872f87ee 0x2c9e2df8bfe962f 0x2e06365860d06b1 0x137a5efcb1b00b5)) (q (w 0x300621b8bf582c6 0x2842632c12b028d 0xe43e581fd0af6 0xe456587ca98db) (w 0xe46f54c6d98da 0xcc59d4c8193da 0xe43e58c6d1902 0x2234549876a9677)))) (q (q (q (w 0x2a4c3b74c6d8f66 0x2222640c7b71122 0x146444c88bd1a16 0xcc38548898a3e) (w 0x3154660800a8e17 0x9dc61480a103fa 0xc22005c0a103fa 0x7f4005833517fa)) (q (w 0x2fc452083ea97fb 0x284508841b0af2 0x7f419a8b7b03ba 0xfac58d81ba87d7) (w 0x338405081fd0072 0x24006800b066a 0x7f41f68bfd000e 0x7e410180750017))) (q (q (w 0x2a4c3b641f987da 0x29e21f5c7b507de 0xc445ee43ed8aae 0x1c71b84448837) (w 0x2c5944a419482 0x3f45464b299482 0x1ed43b683eb086e 0x2ca466188d1113e)) (q (w 0x32c1018b9f03f2 0x6d20fcc3ed1482 0x2f2c1f6c469058a 0x2441dd8a750a22) (w 0x148c5cf81f9174e 0x80c1e68a790aba 0x2bd20fcc039001a 0xd046c989490682))))) (q (q (q (q (w 0x238c47842038012 0x200a520cb87079b 0x226c45f80fd091e 0x20f43b487b10a4e) (w 0x13242618af094f3 0x2b945f887148987 0x16c46880a103fa 0x3446585950b22)) (q (w 0xfc456544c983f2 0x3426184c91992 0x7e431989b30196 0x13260048c3a8987) (w 0x31b40c080f315d2 0x130e0fc81630986 0x2844264857b15a1 0x2a4a508c0a103fa))) (q (q (w 0x2a363b987bb1c5e 0x7e43d984c31139 0x165410180cb14f2 0x7e43e78a1100b6) (w 0x2c72101ca1100b6 0x131463244c38972 0x130c00480070406 0xcfc03a8b768407)) (q (w 0x80c005800903f2 0xb8c18640758e16 0x2c0fc870b00ea 0x372444e40758406) (w 0x502171cba10f66 0x353c03a8b1d0796 0x27ec0054075801a 0x237c005c2030142)))) (q (q (q (w 0x2c2a03ac1f900ea 0x30fc3c041419952 0x7fc3c741f990b6 0x80e2c9859100b6) (w 0x15a2261c1dd14d9 0x1e3a111c5450446 0x13163c28591162e 0x19e423887231439)) (q (w 0x4ac3754569926e 0x47c26446eb824a 0x166c37b893a94db 0x164c3bd85bf0a9a) (w 0x131237bc5910f1e 0x1dec3c78a3f0242 0x1e1c49dc5930b22 0x1e54247881b092e))) (q (q (w 0x1e544f587bd0f16 0x24ee25d893a9037 0x15dc262880b04e5 0x1dec10189c71422) (w 0x1e3c2cc80770b26 0x1cec2ef42038b22 0x1c8c33387071a72 0x1dfc15f85b70dfe)) (q (w 0x27e428982030efa 0x16643ca893b00ee 0x1d32101c5910f1e 0x23aa262c9f914fe) (w 0x6c43ba87810636 0x199c38384c50332 0x1e22262c6ff0e46 0xafc2628787164e)))))) (q (q (q (q (q (w 0x1a0438144c58f0e 0x2e1a2dcc5b90dfe 0xae4694831111f6 0x1e1421b86f70b72) (w 0x1e3c2c9877b0b7e 0x1e2401c87810b22 0x1df401c8781141a 0x80c3c3877f098a)) (q (w 0x80e3ca85bf1036 0x131609681270dd9 0x2e1a2dcc0931371 0x344460e46f792ce) (w 0x158c5c6470395d6 0x1cee0b58abe8ac7 0x26e23bdc0fb11e1 0x385445547858146))) (q (q (w 0x202e24c86988f0f 0x4b40c581911621 0x1b2625586c89037 0x3134026848f1591) (w 0x1b243b785bf0966 0x62424648fb89ce 0x60404180889277 0x2f341364967830a)) (q (w 0x271e67e882884db 0x27604e80970da1 0x3ec5d283211325 0x1041fd842c9327) (w 0x71405786a300be 0x7ac131807103a6 0xaec1ab836d03de 0x264c6b782fd057a)))) (q (q (q (w 0x232c26788d70642 0x16544b4861711a2 0x18cc31a86370b26 0x254c6ad80fb010a) (w 0x6ac3b787b70f26 0x21e43f481b1033e 0x20a443d88bf117a 0x1d1c28488a10072)) (q (w 0x17e0d2876e8083 0x6cc40680411085 0x1dbc19088fa8083 0x1b4446b88d9035a) (w 0x2d840488aa30a9a 0x234446582af011e 0xe441485930b2a 0x104457880d00e3))) (q (q (w 0x167c46c40919142 0x2eb2057c8af1972 0x22441e481b39766 0x20a43b780fb015e) (w 0x22bc2ca88cb0072 0x2c1407981b2815f 0x6ce43d88bf0792 0x124416f8cdf0ec1)) (q (w 0xe2c60383fb092a 0x22f443c84e7155a 0x6cc44888d902c6 0x1c6436088cb015e) (w 0x164c2ca866d1366 0x1d1c6bb863311c2 0x210c40687b70122 0x24602088af1142))))) (q (q (q (q (w 0xa9415585d11a6d 0x35342b58c89050a 0x21ec45f86df0aae 0x1b6c2aa40af8072) (w 0x1b240f783d90782 0xc8401f8d4b05fa 0x199c31384970202 0x301c360898f0d96)) (q (w 0x65c3b7403f89ce 0x1d1c05788d7007e 0x165403888d11196 0x203423788d90b26) (w 0x22bc45080391052 0x206a01fc0910082 0x23bc5fc4041813e 0x165446583c90082))) (q (q (w 0x2034048803f1122 0x2b40a1403f8072 0x246396889080e3 0x123c65c8455183e) (w 0x1b1c3bd850d0f6e 0x19e433f88cb11c2 0x203443d83890b2a 0x1dbc18c88a10a12)) (q (w 0x2362056c03f10b6 0x2344056827b0d62 0x216c40683190b26 0x1dbc4508bb3007e) (w 0x2be1d28890815b 0x38a056c0ad1085 0x17240a181450172 0x187454e821507c6)))) (q (q (q (w 0x9fc19586c90bbe 0x2a8c46c88d71786 0x22f43f4827b04fa 0x14a42cc88a1101a) (w 0x1c6436586270d02 0x143436288f70d86 0x236205cc03f10b6 0x36442bf85bd0bde)) (q (w 0xc4419588d71612 0x1a0438c80b90712 0x216c28686cb0d86 0x3744508bb3007e) (w 0x2e640687df101a 0x2b742f480d31291 0x218c06e40d39b9a 0x158c0698335186e))) (q (q (w 0x224446b834911a2 0x2e42478cb90956 0x20a43b78509101a 0x1fdc15840ad815a) (w 0x218c05ccd911b9a 0xc4419588d71546 0x1654465803f10b6 0x27f405c40d3901a)) (q (w 0xfc06e8aa310c6 0xe9446540b9901a 0x123c24f88910b2a 0x268a06ec76f101a) (w 0xddc370879315f2 0x1fa427085f50f9a 0x203443d88bf117a 0x35020a2c03f10b6))))))) (q (q (q (q (q (q (w 0x2aec2a38829077a 0x51425b88910ad6 0x263c45f85951196 0x15fc33d87190cf2) (w 0x85c1058acf11b2 0x23dc2f0854d0b5e 0x216c3b789f10cfa 0x235c06e880d007e)) (q (w 0x16bc15880ad115e 0x1784567854d0b12 0x23dc05c88d701ba 0x1d1c40689f10cfa) (w 0x1dbc069803f10b6 0x210a05cc80d0fbe 0x203445088d91b92 0x1eda069c03f10b6))) (q (q (w 0x22bc05c80d3033a 0x6bc3a340ad815a 0xfc42d880d0502 0x28c442140b9815a) (w 0x216c0cc87b7010a 0x6943c980b9007e 0x2b440681af0e8e 0x2e61c588a0810b)) (q (w 0x37604288af092e 0x2b20a2c121147d 0x2b606987b7032a 0x216c0d9c3691085) (w 0x24210ac03f038b 0x115460f88d701ba 0x16f424788cb15da 0x25b41c5859511a2)))) (q (q (q (w 0x22bc43d88a10b26 0x19fc36380d30f6e 0x216c0428215070e 0x1d1c140880d007e) (w 0xfc42d880d015a 0x51458b403f91b2 0x21ec24784971122 0x2844f64085807e)) (q (w 0x9dc58d8bee8123 0x34e1c3885a815b 0x232a06ec32105f9 0x33f455441458b22) (w 0xd7441486730c16 0x9d413b822903fe 0x8560a88371007e 0x22441f389fb0411))) (q (q (w 0x234413b82f315be 0x182c10a88cb0b22 0x9d4114835d0ce6 0x23641b88151007e) (w 0x8563db87931086 0x246a10bc5730839 0x1b4461b83850596 0xe40fe81f510b6)) (q (w 0x2aa407982151052 0x8d4118860b0cf2 0x8a41ae86730cd6 0xdc401f827504ee) (w 0x23643c987b702a2 0x2cc46c241f59086 0x19e420e89711142 0x2344150885b070e))))) (q (q (q (q (w 0xdc401f88cb0b22 0x23643c987b704f6 0x27244e38aa8842b 0x2f1c33c822911c2) (w 0x5441b8803f070e 0x2cc4178427f84f6 0x20a467e8aa90c66 0xe4678838f071a)) (q (w 0x7d410a827f10b6 0x54446c803f117e 0x7d642187930f6e 0x85646c8b3114a1) (w 0x8bc2c2864f0dd1 0x8f4027807304ff 0x2cc4142c1790bea 0x96c04a8747042a))) (q (q (w 0x19b41ae87190c56 0x37dc1b881510c66 0x23643c9807f007e 0x7d642181f50f6e) (w 0x19ec31587190509 0x8a413a827b070e 0x18b4055421584b6 0x8541ae85170ce6)) (q (w 0x85a055c03f06e2 0xfc0518d1f0546 0x85e0ac88a0842b 0x2cc410a87470156) (w 0x28c46c88430f26 0x2ae468803f03ea 0x85613b8d55083d 0x2ac42d80390542)))) (q (q (q (w 0x23440fa803f0146 0x9ec15080d28157 0x22842ce87d081a7 0xfc051841d07e2) (w 0xfca142c8d90f26 0x137411e804f00e6 0x19b44d9817906ba 0x1c5c528404f8c56)) (q (w 0x2aa039c35d0cd6 0x2ae0fa8843050a 0x2e120fac49f1a81 0x1b2c143860d0006) (w 0x1d1c457850d122a 0x17643b781a1034a 0x22f419583290636 0xb1a11ec03f04b6))) (q (q (w 0x253c0ad80890212 0x337c11f865512ce 0x1d844d087470f6e 0x167420281a1031a) (w 0x2ebc286876f07b6 0x238445e88790fd2 0x19fc36386790cd6 0x1dec45041a1970e)) (q (w 0xaae63a8842850b 0x30c16386570c95 0x60c0c08055045e 0xaac1ae835b19be) (w 0x64c3b787b7050a 0x19ac0d088af034a 0x8f45c3867911c2 0xfc12d85c90b96)))))) (q (q (q (q (q (w 0x68605588d91086 0x337c11780c31865 0x1b4211ec35d06b6 0x17dc13a80b7046a) (w 0x19e41c38b7304f6 0x204041823d0cd6 0x1324305818300fe 0x21e43f480f30b16)) (q (w 0xfc421825b117a 0xa05bc8d90bea 0x337c1c283870516 0x2384336867906b6) (w 0x96c05b81810c66 0x17d42f98843007e 0x31d4001c82911b2 0x5ac62f40b79086))) (q (q (w 0x28c0058ce30316 0xfc41480b70f6e 0x17d40d088d70156 0x27da005c8d90be6) (w 0x6ac4578a150956 0xd2c1a188d70ede 0x1e4c01c89ad1052 0xd841b4837110b6)) (q (w 0x19b447b86c106ba 0x22fc319863511c2 0x6ac05540b7807e 0x28c0c187b68343) (w 0x283a142c03f00fe 0xa1c010808101ea 0x1d1c0c18181179a 0x6940d487b70ede)))) (q (q (q (w 0x21e43f480ab0326 0x19e41c28211117a 0xd74339866b0c16 0x68442d8bc706d2) (w 0xa1467e81808563 0xa845258c348577 0xac4457803f057b 0x69c3a342f186fe)) (q (w 0x1cc1b887930856 0x2282039c2b1115e 0xac4457807309ce 0x68c22c835280e7) (w 0x2dc0f081db0672 0xbc401c803f050a 0xd4a0d3c07311a2 0xce40d1824d1912))) (q (q (w 0x1eda126c03903c2 0x93405b82bb0322 0x69c13b827503ee 0xbc401c8829007e) (w 0x1ce055807311a2 0xfc0d3c1db11d9 0x2e943b741db8072 0x2dc0c881a30f6e)) (q (w 0xe441480ab03b6 0x234205bc07305e2 0x232c05b81db8b22 0x1694468407380e6) (w 0xfec12287d2816f 0x2ab42738bc30bea 0x166445083850422 0x1ae433c8717016e))))) (q (q (q (q (w 0xda41ae86730cd6 0x22bc039885b178e 0xfa039c7e90562 0x1cc46c40b781a6) (w 0x34e19588d680e7 0x1dba0fbc33314dd 0x2342042c4ab010a 0xd041854145828a)) (q (w 0xbc619e8c76849b 0xaf601f82bd10b5 0x1dbc41482f117d1 0xfc07980fd021a) (w 0x8a415888428667 0xd0e17089988563 0x128a1a4c36911b1 0x2e1c4214353982e))) (q (q (w 0x10ac228874686af 0x32b420f436d807e 0xaf44e8838686ef 0x22842f286bb0d02) (w 0x9ec01f8a2d07e2 0x1acc55642bd82e2 0x216a1c6c8d91716 0xfc4450838d0322)) (q (w 0x1e4c13d803f145a 0x2cdc46c438d857a 0x22843c9819110b6 0x210c1c6827b042e) (w 0x44c09388911972 0x53c01f89ab0a12 0x1e4a1e0c843071a 0xaf6421818d057a)))) (q (q (q (w 0x7a452b8ce90da1 0x1e4c0c8885b130a 0x1dbc67182171052 0x2740c580f3057a) (w 0x210c1c6814f0782 0x1c204ec03f04f6 0xbf465c86650c4a 0x49c4c283191122)) (q (w 0x31f467186d11052 0x7a43b7850901e6 0x267c11a80a304ee 0x1ca15ec03f013a) (w 0x267c4218229029e 0xaf442d438d807e 0x26ac0c781910e8e 0xaf604e803f071a))) (q (q (w 0xaf43c9821700e5 0xfc4cf82291086 0x634055409d813a 0x31d415d409d813a) (w 0x20a404e87b71086 0x22840b18072842f 0x9d411480728577 0xfc0b18c13007e)) (q (w 0x210c468809d0f6e 0x21467f42bd9142 0xaf446c88a10716 0x85e10b88e10d82) (w 0x8a404e82bb0f6d 0x85c0ff82731086 0x1c640014217807e 0x25414287470c66)))))))) (q (q (q (q (q (q (w 0x1cc1b4822904ea 0x228442184e702c6 0x1edc179803910b6 0xe01f88d9013a) (w 0x58c03982291b3d 0x2743db88431142 0x85c465859111a2 0x216a001c003007e)) (q (w 0xfc13d82a1181a 0x238433c82178006 0xa1604e87b70306 0xa8404e85090371) (w 0x6e6001803f0546 0x30c22985d90b99 0xd6c2fa85f105ea 0x1fa40d98843047a))) (q (q (w 0xa8442d825b10f2 0x1c6433580810106 0x19e447081810cf6 0xfc1518747042e) (w 0x2743db82850006 0xd241ad41b391b2 0x8bc32585fd0186 0x96c43c87e900e6)) (q (w 0x23840c0866b007e 0x532117c09d0f6e 0x290c01781b901da 0x1a1c163852905e6) (w 0x30c00286030cb2 0x8a41b2827906b6 0x1fa44218073045e 0xb442cc825b10f2)))) (q (q (q (w 0x1fc14b829d186e 0x1d1c14280810106 0x3cc335848f0546 0xe2433c88e10302) (w 0xfc150885b0366 0x2743db800304f6 0xfe40f38488800b 0x3204255835311ae)) (q (w 0x21e43f480050ede 0x20404188bf117a 0x123c1518747050a 0x19e4470818101e6) (w 0xa8442d81b30712 0x1edc001827b007e 0xcd446b4005813a 0x1edc07d84ab1052))) (q (q (w 0x12841204073813a 0xd1c41488d7045a 0x14039876f05e2 0xe2433c88e10302) (w 0x22f443c87e90366 0x30dc150885b04f6 0xa140408297053a 0xc01f82a30e8e)) (q (w 0x85a002c09d0f6e 0x236405c86cb0d02 0xccc4c64005800a 0xf243a38891052a) (w 0xfc1b6842b077a 0x232c001809d0f6e 0x1ce00288d10b22 0x1c8414a833316bd))))) (q (q (q (q (w 0xe9416f87471122 0x108c213842b0a16 0x1edc45e88790b3a 0x23642478003013a) (w 0x232c01f8073010a 0xe00288d10b22 0xc04e82ab0f6d 0x18d44c48e1c8007)) (q (w 0x2bc5dc8a70800b 0x22bc43d88bf1122 0x68445740738006 0xffc13f40858006) (w 0x2a2426e823f00ba 0x2765c5867912e2 0x236445083cd1715 0x3f40d5885b1086))) (q (q (w 0x1dbc03981930f6e 0xc45780ab034a 0x2a7c682827280e7 0x1edc0d2876f0562) (w 0x9ec46c83690326 0x216c421803f00e6 0xc45780ab0356 0x2ac0c987b718ea)) (q (w 0x1ce00188af1086 0x15c42d6857b04dd 0x232c2c888d1007e 0xddc13c40af80e6) (w 0x1fc051880e8173 0x228433c88e10172 0xfc2d685a9016e 0x232c2c888d105e6)))) (q (q (q (w 0x169c5c940b980e6 0x30b402f8b3081db 0x2a2403f80a30f6e 0xbcc07685af04f6) (w 0x234400188af007e 0x15fc03988cb0b22 0x23641b480af0172 0x2b1c421808510b6)) (q (w 0x1cc179803f015e 0x216039814480bf 0x12e4057c0730755 0x22bc43d88bf14ea) (w 0x69405540b98006 0xe442d8aa70ede 0x214247805f1052 0x2e446b8003115e))) (q (q (w 0x1edc0c980aa828b 0x1784297847901fa 0xcac1ab867d11ee 0x22440578aa50ede) (w 0x235c0a2898f096e 0x21ec45f80850172 0x1cc4658003115e 0x17c414803910b6)) (q (w 0x22bc287848f11b2 0xe40e240858006 0x2be46c805f1052 0x13f43b78a3501a5) (w 0xd5c43d88bf034a 0x2dc38988d910b6 0x17c4148039015e 0xc45780850a22)))))) (q (q (q (q (q (w 0x2c3a340ab8156 0x17d42bf85ad0546 0x2bc055867b0e32 0x22bc01f851109c2) (w 0x20a401c885b0006 0x76c04288d900be 0x342001c0731196 0x26c3e5400b80c6)) (q (w 0x366a01fc0391392 0x7e452d824f04a2 0x18cc19a89b3002a 0x58c65a818710ba) (w 0x274c001885f109e 0x17e188803910aa 0x213c63f816305c9 0x213402f875a80c7))) (q (q (w 0x4a408a80cd0f46 0x1fc005803f024a 0x7fc4e4827318a2 0x3cc6948039105e) (w 0x4427400b9332 0x21244e9800310be 0x3cc417852910a6 0x1e8c0ff8b5b109a)) (q (w 0x4543ad884b124e 0x266400582350f96 0x2459d40018072 0x3142000c001000e) (w 0x32f41aa89970aee 0x40ff80390596 0x313c59d400b8272 0x7fc0bf800b16ee)))) (q (q (q (w 0x1bba005c5d70272 0x2de452b8be71a7a 0x212c2eb800b0f46 0x2e01c800103fe) (w 0x28c3d180fd00c5 0xcfc6218c5500fe 0x20bc0ff82cb197a 0x2c42e884d0002)) (q (w 0x19459d403f8072 0xb3c0ee81e11872 0x7fc005885d007e 0x17a005c0390002) (w 0x1fc05187a301fa 0x33c1188c5504e6 0x32f41678c4301ae 0x127c42e8bf1172a))) (q (q (w 0x20bc0ff800b091e 0x2e01c884d0002 0x213c01fc4370475 0x272428980a30f46) (w 0x28e412583410446 0x7fc42a82cb197a 0xc00082b9105e 0x17e01c87f91852)) (q (w 0x212c02f81f7059d 0x1d6c536884d0002 0x17e01c87f90016 0x9cc170833d19e5) (w 0x2c3ad805f0c46 0x1fe400081ff10aa 0x178c06d400b8072 0xa5c65e82cf059a))))) (q (w 0x169c2be405f83c2 0xb2c0ec806500ce 0x2564100805f0602 0x7fc01c88551096) (w 0x17e4e48c290002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040432131183337536),(1,114),(2,1292611164287197206),(5,1040449173948203054),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(20,103375185313602399407587400),(22,136904701649097),(24,569517707961641409315949715604),(26,8486322025807343861928),(27,118761685377159),(28,1581239),(29,131957033328807),(31,284755831075917288663247339551),(32,118210453299335),(33,14564114486),(34,104580053358461655569883162),(35,1035928528602734689),(36,128103306305670),(38,14362787926),(39,8457992613195251348015912824553489),(45,1425454),(47,571996610391578121297206788160),(50,72542633514826559015665803),(54,1400971),(56,84628054252209533956046865),(58,16711606407),(59,1117024664487215319),(60,136905372328105),(67,11437526291494759424041),(68,117570471193471488694116358),(69,163421989087055435124835434502),(70,2398346976348290105366),(71,1187979),(72,15503581319),(78,20771459291823392190458139155810836506),(86,72846045561347634380341390),(88,29233222134314316329596799643072931737703702249482),(93,8855405529915917942896),(99,1013431425616298014),(100,2028471242300489109506482273075206),(101,1753174),(110,11437526291493953937430),(114,309521584070576447957808717883),(118,72846525437937515333279914),(120,157240632008726),(140,788217356300263559),(154,517286689366230118061172669833153459150879),(157,503638508511097501600358499547805483597858),(160,554661820739554943554306932761),(163,87421510402183),(164,34760011924706101771714630),(178,122407096840672632358789126),(189,1013428677642911899),(211,1035927981665935533),(223,8744549410244383588488),(225,30225064158939170161885194),(227,26106183779),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(248,1035907086716248113),(249,10847144907794660253719),(250,12618117929805699014681),(257,9150287690829002579996),(258,127006680727726),(259,1035923583082487942),(260,1035927981128999046),(265,960738189015586725194300145681),(266,1085467577567010958),(268,103369872903525593663594566),(269,109962371203209),(270,34760011924705550136500246),(272,128104850071694),(274,128102769434758),(275,1008923972597653593),(278,117570471175457090184601610),(281,96217066496030),(283,95669055742090),(285,284755831075894770665110487071),(288,14315123814493300736017),(289,386577386038335462755241217985166960730138),(293,1026919682966642856),(294,1121496924475826326),(298,108863329386635),(299,824246153117777944),(300,309519770017737200168606097422),(304,309521584070576447957808668701),(310,3568255355679117545971117879083974054243409926),(312,1597582),(321,101167352111273),(324,123616834470152191827386402),(328,2271877479334687806636249575604240),(333,824254950418817166),(339,1085466478122246234),(340,8855401009271242760281),(342,1117025214175879373),(345,594269858843580798572375916678),(346,127008761110697),(354,1121530462734835865),(356,11289920815357093109778),(358,12416606359),(359,12081062034),(361,52174511276858908223245567086349860904),(362,1414215499172503594),(365,9150296712868308394014),(366,1116998272918437945),(369,8486213898726973857839),(371,86871887831067),(372,100617461899411),(375,1117025214578606280),(379,963870386419859479),(384,1026919683100868776),(385,126458200146120),(386,126458200129675),(387,116010826260627),(394,299616552599018869327990562838),(398,14020088509750865256508),(406,9187518998431128805529),(407,9150620989089882620001),(408,1080990366487117992),(411,9150666047630171045977),(412,869295894897729693),(413,9187564043226448322713),(417,8523229028602338467990),(421,75264044855604722401665196),(423,1121523315305160857),(424,75264192533143952200892568),(445,37783396492999085485940824),(449,36574286205931623916429337),(453,1585335794821455960),(458,188030850195478),(466,15503917271),(467,14794739153262386675778),(471,9187559539076260069576),(473,136905372664009),(475,9187559539076192723097),(476,856689871660317657048476237834),(483,963853889651286074),(487,37783396492986988307562525),(488,1035945575597015234),(498,7895909108658951888924),(500,896308694488260742),(501,10552618560944052502615),(502,5050877131127955068161976721178768),(503,131948911779867),(515,30831298194872739230449698),(518,3394610782210705539094),(520,111611974221965),(521,9187564044322738634842),(522,107214665932886),(523,129757137707148),(525,55917431253058330896359438),(535,8486150848332190588975),(542,4612208489316584456252),(544,34760011924705548257411094),(545,117661972979858),(546,14429634695),(547,14363025554),(550,16617236399593237087901235419493253126),(551,34712057819312087065511462699363766470859855093794),(552,13288988817),(554,1302667),(555,2398346971400487780369),(556,1121528813869990061),(562,12802558334100885135386),(566,16108011567),(574,119311441748110),(576,96768433053742),(593,123314123386405014953541657),(599,2434136767347830231678982132613144),(600,2066283061724846432270),(601,4464634536726975143992),(602,118211795427475),(603,9150670553429560754391),(607,8412692696941886718105),(609,1080969475833340048),(610,9150553421901131235448),(611,9187505488733100589209),(612,100617059221639),(613,896312544523829383),(615,9187564043226448666818),(616,1121523862846480534),(618,1117010365533331514),(633,123315045737123898500644930),(639,68917073748281861346967709),(641,127008022716555),(642,8412683683694915035271),(650,23757373539),(659,16711983320),(665,8264843959346414444571),(669,9150666050926625734753),(670,136905372573865),(671,75264229494205337832972438),(672,7084369466306188484638),(676,4611951758295274070038),(679,1085473625686343726),(684,7708172398804647232075067671666717),(685,1117015867252219962),(688,684596627222290455),(689,136905372663977),(690,131956831666206),(691,1117020816129196200),(692,436943330768375441550184389349291197915186),(709,129361814882671981649944602),(710,127008022642834),(711,131957301805228),(715,213862528630830),(719,309514329630174494103362068497),(720,544997683224911928),(721,37783396492986988307603485),(729,5239289698130969485334),(732,127008022716561),(737,1085468127255675049),(743,127008090284226),(745,1040449723436286099),(746,16443408564),(754,12765583798203610259485),(763,14351864145614343323654),(764,11843201539279130345503),(765,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(770,15089887040847405711394),(771,871614367673079923924297015322),(772,1121530462734917785),(773,3514655),(774,3547451),(775,37782916774058281973399612),(776,14497276039),(777,114857140314784724117061689),(778,98967590600762),(781,1121528812729376962),(785,1040432681274704047),(786,3514649),(787,3547417),(789,3416349),(790,3514653),(791,3547421),(792,5829873768004428709935),(796,1121530462063755417),(797,3547423),(798,14647165183078376472610),(799,819738701105192983),(800,14499591248083033849922),(801,217710819328046),(802,215511796072494),(803,1013428126947156118),(808,8264857497636577525856),(809,12618009843415447429145),(810,3186995),(813,282270278373146871828672757766),(814,37783211917454912755327005),(815,1121528813870129327),(817,2066283061724846407694),(819,3547447),(820,15503802569),(821,3383611),(822,3416379),(823,15201202550773159305241),(824,4612208486566060318776),(826,14020088512500852293692),(827,80273610948675),(832,3547457),(833,3187043),(834,132506990272657),(836,14647165200672710262850),(837,3187015),(838,14942313105852063088706),(839,15052993570294320398402),(840,3219811),(841,1765467133854670854),(842,2332729673507802052770283804704802),(843,3689727158897085054986),(844,3579082731499056414794),(845,14429577351),(846,96218878451854),(847,1040449725516931219),(848,788217355763269766),(850,14905428604010761609222),(851,2810177),(852,12654984380961251581974),(853,34760196396652087829258262),(854,3514711),(858,1292583126337929242),(860,3514715),(863,711649014735487006),(867,3514721),(870,710635919714376543991970873366),(871,1035908187906162790),(873,1080944184179867760),(876,8412728725738905321619),(878,8892393559568301957176),(879,136904701386921),(881,34760196392146838866862102),(882,14497276099),(883,1819515829424324652),(885,6752224489090489335836),(886,1116972981198831736),(888,963880283702419595),(889,11585118278274758623261),(890,1441187618846343197),(891,1589839392301080632),(892,3416435),(893,3449203),(896,1121528813870309581),(897,75264524642111064458494120),(898,86871888060443),(901,1237127),(902,10588976081698453446681),(906,72846193220876314833387662),(908,3416445),(909,2454431560583041301546289728946210),(913,3383667),(914,864774697379110967),(915,702640713217318928),(917,157240632008718),(919,13288988811),(923,113648177637742084650664052),(924,238048629981232),(925,87421711728779),(928,1116976274834145337),(937,864776896872423488),(942,103916131229846),(944,33853944717761840547381292),(956,3394610782210705539086),(957,10551947470167238500377),(962,127008022847647),(963,8486511163792654278743),(973,4464634531228745654297),(974,1121523865061171369),(980,100059182260251),(990,4612231017211802386520),(991,4612208495362153349176),(993,819735405792378934),(995,80273610948666),(997,864771402066083904),(998,123617277192009961460531234),(999,15435513903),(1000,4612172457219889520669),(1001,33853944681719847509622818),(1002,963869287847886934),(1004,80273610948698),(1006,1008886590141939808),(1009,1022417731398590602),(1011,1445719259778662482),(1013,792356585627828945952193339446),(1015,127008022642771),(1017,98967590600828),(1018,85770228949019),(1022,136905372475561),(1023,1441218405574606903),(1024,9150296712869919252510),(1025,34759975017706603835285526),(1026,7707625169460437396075983185444930),(1027,4464634536726974890009),(1028,14497276105),(1029,29319845736439720394178585),(1032,131956831944768),(1050,130872714015405558066536474),(1072,1035913683047768091),(1073,136905372786861),(1078,5387097863744826253409),(1079,85770296336442),(1090,1080990364205138054),(1091,5239285192883954139162),(1092,24832032869),(1093,9150404801458388541468),(1097,11585253399457786454071),(1098,16108011578),(1134,126453434687585),(1135,16108011694),(1136,3383583),(1137,2629919),(1138,284752808613717738307371589654),(1139,1026944424662982859),(1140,9150621011629736509529),(1141,11437373169657520209951),(1144,1288079525166702614),(1145,13557424273),(1146,2398328957551734112270),(1147,3449209),(1148,3088705),(1150,36574286124867380446683161),(1151,9150449851754554531870),(1152,1008859099196284955),(1153,11437445235497895346198),(1154,1288077325875011598),(1155,126450682552347),(1156,1589800907112128526),(1157,1288112512663248927),(1158,1654799),(1159,1080990364070625377),(1160,8855306436980622762014),(1161,1080950781651984414),(1162,3579082729848245289008),(1163,75264524642054433703206971),(1164,131955825418414),(1166,15503909066),(1167,74962256293719262832951494),(1168,1269899),(1169,1679502),(1170,14429593735),(1172,8892123369431062618246),(1173,9150666030035837517881),(1174,1080949679992873053),(1175,10551947485560669921311),(1176,8855301932278463569979),(1177,824254949747802259),(1178,13288857745),(1179,37783174906860530037088278),(1180,101167351095319),(1181,968389381894430863),(1182,1288079525166702606),(1183,2211030263823540322784191168659484),(1184,968374535870169230),(1185,11437526296992653131814),(1186,14564352151),(1187,11806479192865622130736),(1189,1288059732078305294),(1190,2629947),(1192,136905573990457),(1194,168796671290074395025922142542957067337753),(1195,1062975969454071854),(1196,1044962122311065775),(1197,74962256293700566638542986),(1198,2398346971950243561486),(1199,37783396492990289057349692),(1200,37783396492987538466078749),(1201,819742552952848430),(1202,119311374639250),(1203,963203791195364248658964037649),(1204,3449143),(1205,19647110851797799667941390),(1206,37783211944481458322112560),(1207,37783396492986988710199325),(1208,3383643),(1209,16108011610),(1210,2842939),(1211,2580767),(1212,455617246170867498827846647839),(1213,80273610948732),(1214,1008893737302753326),(1215,3383607),(1216,4464634531777360658488),(1217,2629943),(1219,26297162157928486757777430),(1220,3449175),(1221,1292580927314640918),(1223,3383639),(1224,3088727),(1225,4464359791307088150553),(1226,1292563332980850710),(1229,9150593984536427307062),(1230,9150593972441799458873),(1231,96768768688287),(1232,14315123807345938333762),(1234,75264192533107112520720444),(1235,788217356300238987),(1236,14430003350),(1237,96217939001494),(1238,1085473625686343855),(1239,11806479223652350386231),(1240,136347495702621),(1241,3416411),(1242,284754017687192385712879280150),(1243,1121524408642306150),(1244,15503909006),(1245,12765664863547799822362),(1246,8855301933380122583070),(1247,1085494517078286505),(1248,69519950035413760782483590),(1249,1035945575462789254),(1250,131956832206944),(1252,1040432130981970062),(1253,3763581666092763922438),(1254,85766269542459),(1255,1035913683047817277),(1257,105558955417664),(1258,12765561280206010277917),(1259,15503745190),(1260,132502896615590),(1261,2398328957551734079502),(1262,972895731307700371),(1263,1080959577744744497),(1264,15436054641),(1265,16108011644),(1266,16711983288),(1267,132505715417264),(1268,118761685508231),(1269,15033663581),(1270,15503310983),(1271,16174096433),(1272,1441187618644942865),(1273,11806461178466844139537),(1274,3039553),(1277,14429569159),(1279,79172421296218),(1280,131951059804250),(1281,195),(1282,1121522214183026840),(1283,4612208486566060326968),(1284,3039543),(1285,571983612963129057768741756954),(1286,10469515325),(1288,12282355847),(1289,13872496542212319518776),(1290,13872496542762679066649),(1291,1116979576859156510),(1292,124524967789018094462763073),(1293,11208343687),(1294,13651153631026661179442),(1295,96768768655495),(1296,576930535424586147048366473271),(1297,8486322025257252348046),(1298,1116976274834137143),(1299,8855153307995283177584),(1300,116010759012502),(1301,1085473625417785500),(1302,13557424287),(1303,309521584070553912365539541018),(1304,2398342468350616248334),(1305,96216797241383),(1307,1080987066475610142),(1309,13651108582383788974135),(1310,96768164479022),(1311,127008090284182),(1312,37782289463144991978414102),(1313,8486322025257252274310),(1314,2804242887868810346502),(1315,11585073225236054728730),(1316,1116998272919207993),(1318,16175136817),(1319,213860112490506),(1320,1711436585461579836),(1321,1040455769877454919),(1322,554652149554246349471216975898),(1324,136355549855864),(1325,12765561280206010277919),(1326,91819892490375),(1327,8412728725739308417174),(1328,123709488177302),(1329,1026944424528674966),(1330,127008023068814),(1331,7084252354570109820987),(1332,3579078226249758760989),(1333,8412710711340798935190),(1334,100617059246215),(1335,69822624248208382640726150),(1336,8412728726839155589314),(1337,3394610782212584628246),(1338,9187505493132019597506),(1339,1116998273120706712),(1341,14429839495),(1342,13872496542762007986201),(1343,113643639274792352479641625),(1344,104881067035475740862144538),(1345,37782916774041236120223758),(1346,13087662239),(1347,8486326530506415587462),(1348,4612172457769041354800),(1349,4543646026293627706599692049244219),(1350,1288116365048119383),(1351,157786428899416),(1352,3579078226246335963158),(1353,1288077324264357913),(1354,11585046203638290464813),(1355,3394610777814538117142),(1356,1292566082363932698),(1357,1121520016703504534),(1358,1441220604597829661),(1360,109412682498185),(1361,136905372786864),(1362,8412728726838417309849),(1364,1288061931101593622),(1365,127008023134358),(1366,12765709902292852490266),(1367,7748497284557959864409),(1368,3579082731499056414746),(1369,1562812850090295378),(1370,9187564015185411948574),(1371,2066283061724846440470),(1372,3247018815222519611406),(1374,136355548954671),(1376,37783175050993312379117590),(1377,4612172457769041354808),(1378,37783211994024354570264664),(1382,1121530462130856089),(1383,8892393559566422908984),(1385,15101296729),(1386,116009685147786),(1387,1585386374235431003),(1388,616567892894588977933727752392),(1389,1121520016703463627),(1391,1288077325875011610),(1392,5276021036899989970969),(1393,1040432130981806131),(1394,1121528812863414441),(1395,96768433111086),(1396,1425511),(1397,1026919682631073959),(1398,1121530463808970968),(1399,136904701657289),(1401,1080990368567386267),(1403,12765561280205473407007),(1405,70427898814747242390536340),(1406,207262304403512),(1407,4464580488581832212536),(1408,16617236399591422518548664261655207942),(1409,3209985700644520189978),(1411,37783211921946417352228890),(1412,136905372827879),(1414,11584848044704661848090),(1415,1433739),(1416,10470252679),(1417,12618090910408166268950),(1418,596720045558748568961329627162),(1419,8523368657783845412998),(1420,12618090910408166268998),(1423,1008906379672862737),(1424,4612208486017445355549),(1425,299616249518986732073845473305),(1426,37783396492985339442855992),(1427,916113412467674390415538610231),(1429,14020610960294868123708),(1430,3357703786016605945871),(1431,34758794281953104282992662),(1433,136903694680181),(1434,940939013525403965817992208413),(1435,37782510941183410327478320),(1436,11584825526706189361181),(1437,100615112966208),(1438,11585118260681968443421),(1439,13651113095330674655303),(1440,34759975017706601956188174),(1441,4612122915974116933661),(1442,4021727996733640753158),(1443,12765709898993713274909),(1444,13872496542763148582935),(1445,3039579),(1446,35063091961364546388115530),(1447,118207567044691),(1448,972895731106177177),(1449,1666456664415027250),(1450,34760011924705551143452694),(1451,9187564044322805768351),(1452,1121523314097250473),(1454,132506990485703),(1456,132506721984657),(1457,132502762340398),(1458,96768432914478),(1459,16174678187),(1460,7084265865370938335296),(1461,1121515068766822581),(1462,828762948495466634),(1463,75264192587193745604616345),(1464,132504104607790),(1465,7870515857365382719099762832277538),(1466,8560329705972183711912),(1467,100616455241874),(1468,127005875232903),(1470,9187505488733838868674),(1471,34758831188952601950732314),(1472,1589803657770450986),(1473,1035913684591624253),(1474,6368924221690545833409223779008552),(1475,1441220604597854264),(1476,11621863147636018077725),(1477,1441220604597854256),(1479,74960116147105199498666038),(1480,16443408573),(1481,8597218666330316988586),(1483,7084346957107501006992),(1484,14020088505352482938909),(1485,15100256345),(1486,132506990272685),(1488,15436054575),(1489,1121515068766748853),(1491,1679558),(1492,1080987068086222902),(1493,13288988831),(1496,8892344072205646561436),(1498,127558852821207),(1499,126458401571018),(1501,972895731307503763),(1502,123615100291544634567647238),(1503,1441220608355999797),(1504,11584893080700599877643),(1505,14020966716625669070901),(1506,117269494144196338226946082),(1507,4611978784841981575194),(1508,8412728729037172129949),(1509,8412728726288393060509),(1510,1441187618846318617),(1511,2398346971400487747601),(1512,13758750865),(1513,819754099772031030),(1514,13651153631026661310546),(1515,1049465169229701254),(1516,1040437628540108969),(1517,869296444452053046),(1518,37782289463144991978414094),(1519,1085458779393343534),(1520,2398346977998698528794),(1521,8264825944946160115767),(1522,67707778714526292569571424),(1523,873796744135131270),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,118209245339783),(1529,1441187618846277661),(1530,12765556771658043711519),(1531,127008761372838),(1532,8523413693779313803398),(1533,8486326528305781686406),(1535,111829918476942290041921591),(1536,104576326557677776622018591),(1537,11437499272096421175334),(1538,15369691238),(1539,1585333595798208599),(1540,127558852731046),(1541,129757943210096),(1543,123155772055610),(1544,11806479192865622056977),(1546,963870386017198219),(1548,7158165463547197513866),(1549,1008893737973841936),(1552,1049465171376980102),(1553,1035947225669755014),(1554,136905372827849),(1555,12617969311018801094687),(1556,100617193644201),(1557,1585335794821431325),(1558,2398324453952106733582),(1559,131954280759343),(1560,3209985700644520189966),(1564,9187564043223428407462),(1566,8412526042313250930856),(1568,810742502202261534),(1569,864790096045736000),(1570,7158151948349799022735),(1571,37783396492986989851140125),(1572,37783396492986990186684445),(1573,968389381022015641),(1574,4464634536726975152184),(1577,121510397894802),(1578,96218878623886),(1579,10469777501),(1580,131956428898362),(1581,79172421296186),(1582,51133398073373),(1584,1116976276981891161),(1585,1008892084679827514),(1587,7932924197847889428614),(1588,13288857646),(1589,4612122917624928157722),(1591,4543804502870635753196970512089228),(1592,16711868617),(1593,13557293102),(1596,12765709902292852555850),(1597,14832705692),(1601,129757808771242),(1602,34760196392146838867107869),(1604,1121528814205984944),(1605,136905372410025),(1607,7158165463547868733606),(1609,1117024664621359272),(1610,86867928915998),(1611,1121523315976298665),(1612,131951998918686),(1614,64986847178252377344000064),(1615,9150548930945954291766),(1616,104576326562183576145059869),(1617,118761685573767),(1619,74961887183172657987985472),(1620,1008923974476701785),(1621,1117015863091470423),(1622,128106460790951),(1623,5829855740962542395422),(1625,1117015867252736089),(1626,309521584070549423609117614102),(1627,1040455772025577647),(1630,101167352152230),(1631,34759827313132582266462234),(1633,8855446079355061403737),(1634,1400667868462891030),(1636,12765664862997775466522),(1637,111612242813070),(1638,8855202854738076377137),(1639,1080927140004159539),(1641,93469629595694),(1642,101167351849095),(1644,136905372786883),(1645,7084369463005371957271),(1646,7084234324780115484736),(1647,1414190210337841178),(1649,100617059295383),(1650,123314123386405015691821122),(1651,11437499272096353927190),(1653,1012665177679242374300435759121),(1654,3357676757270472679438),(1655,2398324453952576544793),(1658,74960116241692341310070841),(1659,8412728728488423030978),(1660,103371422682229364935557142),(1661,12618581870388051640342),(1664,864744461010952256),(1665,1085473625417834557),(1667,792729751416569992),(1668,833266547921461338),(1673,74962256293718160435437736),(1674,11806997176648268120112),(1676,131949516464240),(1678,9150404784419448447030),(1679,1085463728873414798),(1680,123155906273310),(1682,103367622207080622914215958),(1683,968375087236792467),(1684,1040432681274720431),(1686,132506520658095),(1687,1288116365316554766),(1689,136904768422068),(1690,309519770017737215012013072406),(1692,11437499272096421175318),(1693,37783175050993312446734358),(1695,136904701403248),(1697,810742502202212376),(1698,1026919682631098536),(1699,828762948898177171),(1701,12618009843414642122777),(1703,1974501),(1704,3039519),(1705,1292596872448065586),(1707,963853886832238615),(1708,1008905284121591904),(1711,963857191876902935),(1713,1035926881885814886),(1714,11437373169657520111647),(1717,94911671369464737698267180),(1720,126458870366255),(1722,1288055334031802385),(1725,1121530462130839705),(1727,12618469225971206258775),(1730,12766061180315008196639),(1731,9150404794861318774800),(1733,100617126535303),(1734,7158165463545855164550),(1736,1121530463808970936),(1737,1121530462734844057),(1740,79171347521552),(1742,16174669997),(1744,68006689561807807870107704),(1745,1080949679992610877),(1748,2535548817783202240660741470543901),(1750,1080949679992332315),(1754,11584821018158558404634),(1755,12765583798204147130397),(1756,86444690144583331139248159),(1757,27381252195),(1758,136905372541104),(1759,11843327642267988451354),(1760,10588723865274370351130),(1764,4612095881731566329887),(1765,206716307021912),(1766,1121528813870317752),(1767,963870381855465495),(1770,1080925489730396251),(1773,6714907609245273153567),(1774,118477903405421912725274630),(1775,126454440779806),(1777,113643491624268673533354039),(1778,1121515068766724249),(1780,111829881506892948957519927),(1782,126456722620463),(1785,12618550336945597931607),(1787,1288061931101593614),(1788,157240766988302),(1790,1080944184179867695),(1791,131956428505135),(1792,16108003375),(1793,98967590600794),(1795,136347495161883),(1796,1116976276981882938),(1797,1116976278793887833),(1798,1116978477548707933),(1799,963853891463290969),(1805,616568194535689516738900566168),(1807,869298643206905946),(1815,8321753115),(1818,1288108661419532310),(1819,1022435325195247754),(1822,15503909059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360619 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c0c285bf1aa5 0x2f9c0328c3910ba 0x2ddc66a87a301e6 0xc0416582e1188a) (w 0xae40ff88551096 0x1fc01c80030002 0xb3c16685d280c7 0x144c03181e1197a)) (q (w 0x40ff89c900be 0x32745bb405f9852 0x17c11a824b0596 0x7fc01c88551852) (w 0x28a4555405f8002 0x17c31182cd00c7 0x1fe40ff80010016 0x4a43e540018072))) (q (q (w 0x2042005c0390262 0x17e2cc85930002 0x1db2032c2ad096d 0x24743b580650b22) (w 0x1d7c53884b907ea 0x56458a40658ed2 0x19e1b484f10fa2 0x6ac3ad8a490ce1)) (q (w 0x13843b185a30e9a 0x1d5c3b880650a22 0x1ce3ac87730006 0x1dcc03985bf0005) (w 0x159c52640738ee2 0x1a0414183871012 0x1654390831100b6 0xc2df8675140e)))) (q (q (q (w 0xda43b8876b00ca 0x1dcc03980390eb6 0x19428884e10eb2 0x2162ca875480e7) (w 0x25c438c8b350eb1 0x2a7433c867b0cd6 0x350c2ca8b628157 0x1d6c01c8b6b0412)) (q (w 0x11a42f483110156 0x158c28886110ed6 0x28b40da40ab80ca 0x107405980850542) (w 0x2ac1dd8bb115b6 0x2f243b1874d0006 0x1dac03985110766 0x1dcc032875f0ed2))) (q (q (w 0x1ce3af80650b9e 0x16a042c2b91a51 0x164c3b580ab962e 0x27b2057c75f0b22) (w 0x1644057876b006e 0xde039876d00ca 0x1961b48613170d 0x32aa039cd850839)) (q (w 0x2682057c48f06a2 0xd62059c4e309ca 0x2de15f8c0304ba 0x209a05cc5951049) (w 0x1432066c76d0202 0x33ea067c42b0e4e 0xda068c7650202 0x10c454d40d381f6))))) (q (q (q (q (w 0x516366818081b7 0x16b20d0c437130d 0x34c6ab41b3855e 0x6e603c805a81a7) (w 0x7160b1836906b5 0x84415f83131709 0x7761b4825883b7 0x1cd20f0ccaf0f71)) (q (w 0x8e41c341e79b0e 0x7e6498884083ef 0x8061a0832d076d 0x26aa10bc31b12c1) (w 0x319c3e14223824e 0x8f65c486f2845f 0x1c04b82351485 0x93e0b589a6812f))) (q (q (w 0x143413d88350d95 0x25fc69c425d922a 0x125c451426f8cf2 0x3ac0be427f912e) (w 0x5f61888d0281d7 0x1e52100c2010a75 0x61a142c8b11b6e 0x6c406942ab932a)) (q (w 0x2a4c21b870c855b 0x67c0cc8a48855f 0x19d449f85f08563 0x25c403942bb8b7e) (w 0x1fac5ee867900fe 0x20740c9879f1026 0x292440a84e1105a 0xaf6021851080e7)))) (q (q (q (w 0x1ce15e81ab00e5 0xaf64128591104d 0x204c13d857f1511 0x2f240398dbd184a) (w 0x2054416851109c2 0x206441181ab034a 0x1ca163c2bd0086 0x208c5e581a5005a)) (q (w 0xb1e16380431032 0x16a039c1a500e5 0x36fc37a42cd973a 0xb7e2998896859f) (w 0x1772170c1591145 0x1e52172c31b15fa 0x293c30c42e185c2 0x2fc21a831901c2))) (q (q (w 0x1bd4200805105b2 0x5e40bb89d509ba 0x19ac31686b90cf2 0x5641b3835b0ce6) (w 0x7cc17c4051857e 0x4843ee40bf85f6 0x33e458989fe81c3 0x49c5f241f38d5a)) (q (w 0x886110801085b3 0x1992178c5bf0f35 0x34e20f9cd3903e6 0xd1c30a42f58202) (w 0x300c5048de88603 0x21045348790865b 0xcf62328db68667 0x21043c8882703f2)))))) (q (q (q (q (q (w 0xd464fa83868693 0x1c0a1a9c6a713e1 0xa5c6e68aed05d6 0x1434068429d853a) (w 0x194a068c6ad0d8e 0x26c445842eb886e 0x5ac0b486a086af 0x2834533885e82d7)) (q (w 0xdde27889ba86db 0x1a041c6c71700c9 0x2c8435d89711a3a 0x302a1d5c4f106ee) (w 0xda446343b78b22 0x16c4ac88b68783 0x148c29085930b22 0xf3629285231816))) (q (q (w 0xede2928523076d 0x7940ef81e31ac6 0x16c6a78e0087b3 0xc444f28cf487cf) (w 0xfce0f181df03ca 0x100650284cd0a4d 0x14841db8545116d 0x12ec5a844278a46)) (q (w 0x300c4c187fe885b 0x208c001883d0782 0x78c0f28c4307e6 0x109c0f484011186) (w 0x300a1e0c1df079a 0x125c2d043cd92fe 0x4c426443f38636 0x4c609884448803)))) (q (q (q (w 0x1e343d8816b1355 0x261c11e80f3021a 0x139c60287d5086e 0x256441182bf1136) (w 0x7a401e83bd07ce 0x148c29085450a86 0x1fcc41e83c11152 0x14a40f281e303be)) (q (w 0x34b401ec00307b2 0x4340c887b082d7 0x10dc11e89870f1a 0x150c3ea81e9077a) (w 0x22dc2738bb50a8a 0x5ac45d85911136 0x1fcc291852107ce 0xafc0ef81e503c6))) (q (q (w 0xf401c88230006 0x4340d0416b907a 0x7a42a187d5077a 0xedc21388b7180a) (w 0x226c41e8003057e 0xe441185230a42 0x78c0ef8c41007a 0x22a401e819f03ca)) (q (w 0x354223403d82d6 0x11dc4c885e082d7 0x77e0b186b48343 0x78e2ca83f70d9d) (w 0x20e40efc1df11e1 0xec437841e5912e 0xf064ef8386876f 0x236a1ecc48302d5))))) (q (q (q (q (w 0x28344174227844e 0xa84665436d86da 0x22940ef884687cf 0x20740ef8812884f) (w 0xfc467687c6888f 0x120c21884190fb2 0xcc35f807f02d6 0x5ac241841f01aa)) (q (w 0xcc24182548067 0x120c019872f02d6 0x66409b403382d6 0x62420f446581aa) (w 0x1192266c0330906 0x119601984cd0e16 0x4bc06a8c530a21 0x3544b2803308ca))) (q (q (w 0x11960198465025e 0x1336019812f0195 0x2fac1dbc3b70885 0x4ac06a83a10146) (w 0xca27ec033025e 0x63c208450f88aa 0x107c20e8aa1016a 0xacc21580190126)) (q (w 0x1f740eb81d50da6 0x3541d084fd0a1e 0x4ac08d803908ca 0xc4418440b58066) (w 0x5d40c786ea83ab 0xe144f8813f0032 0x1a0431386c10a1a 0xef423a86af131e)))) (q (q (q (w 0x1a8402d843101e6 0x2f9c0ea84cd0932 0x2b5412b8b3b0742 0x75e06a80330256) (w 0x1f8c0eb854b03c5 0x4ac56a86a100b6 0x11d20ebc0d50066 0x24c1de801906a6)) (q (w 0x3cc0eb841d0832 0x1264350805b0862 0xe845f381d5099a 0x4ac56a82571676) (w 0x245a00cc0d50066 0xc1465983c70a16 0xef41d884751c1e 0x19e44c7841f0886))) (q (q (w 0x31ba0ebc0990862 0x110c629806108c6 0xd8404c8921083a 0x29c14081d7070e) (w 0x63c6cc40618072 0x263c360850d13d6 0xc145768cab08ea 0x110c1de83b108c2)) (q (w 0x10c4079841f128a 0x4bc08d846501aa 0x6404c80b5099a 0xedc02d41d78066) (w 0x46c23280f300c2 0x4bc00c80b5099a 0x1860eb80d50066 0xfc44278d011015))))))) (q (q (q (q (q (q (w 0x1d6c20e80390862 0xe400c809900c2 0x6626680330236 0x35400c83f70fb9) (w 0x107423280330256 0x35409580190ca2 0x4da00cc4650066 0x78c02d40618e16)) (q (w 0x11fc2418bab0b9e 0xcc06a83a1025a 0x6600c80d500c2 0xcc00c811d02d5) (w 0x641ec84188033 0x1c0d181328033 0xf45e540338072 0x2d601e83ba80c3))) (q (q (w 0x297a06ac03d097d 0xf45314137807a 0x75e01e850482d7 0x2b620f1c03d123d) (w 0xf453a4257807a 0xc1601e8aa48567 0x2df200ac03d0029 0xf42634309807a)) (q (w 0xe8601e8c3c86a7 0x35121dbc03d14d5 0xf419d43bb807a 0xf6601e86d88677) (w 0x239a208c03d096d 0xf427f4443807a 0x119601e8bc888c7 0x4223ac03d0e29)))) (q (q (q (w 0xf41a54011807a 0x92e01e824a8697 0x2dba23fc03d15d5 0xf42674483807a) (w 0x12fe01e8702896f 0x882263c03d19ed 0xf414e4221807a 0x37608080dc807b)) (q (w 0x100c09f8b010285 0x1e8c4de8386853b 0xe641cd8bd4899b 0xa840518214899f) (w 0x13fe03f821489fb 0x24742d6840f01a9 0xc241d2440f8b9e 0x20c2287c7010a0b))) (q (q (w 0xe6c51d4517970e 0xe5c5fa45218732 0x1ae443285238732 0x20c400185210dfa) (w 0x139c0c988688a4b 0x219437984d90f06 0x1bf430686b91102 0xe5c15f85210dfe)) (q (w 0x14943d280030732 0xe5c63c45219062 0x165443845258732 0x14be25c83a48a4f) (w 0x564299c1930f05 0xe5c29184df0f4a 0x2b5c03245458732 0x151e67687a480cb))))) (q (q (q (q (w 0x145a2a5c3671671 0x16fc340887d12a2 0x2d3435d848f0b7a 0x220427385250d32) (w 0xc1cc839b072e 0x205c43480391092 0x2fa228bc8650a42 0x153471b85e10622)) (q (w 0xe94604848f0e5e 0x14960ff8bf70792 0x1adc37d84cf1101 0x14ca291c0030a46) (w 0x148c3d28881188e 0x21f4001839910ca 0x145c4188393096e 0x110e221891c8a47))) (q (q (w 0x148c43a4533874a 0x1fec29387fb0b26 0x145e2a285168a47 0xc26786fd0d72) (w 0x21f4418888110ca 0x16ec0798ae2899f 0x1adc4c486fb072a 0xe6c65b83c90a2e)) (q (w 0xc29088170732 0x28c2a343958a46 0x1fc2918399072e 0xe542bb89c9072f) (w 0x21942918521102e 0x349c61043959062 0x15bc19a86770b52 0xe5c20e847507ee)))) (q (q (q (w 0x164415c887500f2 0x145c35b86fb0b76 0xe641cd839300ea 0x148440b84cf0a46) (w 0xc1ca88711062 0xfd405a439390ca 0x34ca1cac39d078a 0x2d21cbc55f067e)) (q (w 0x49c4bd43998ba2 0x27c4fd439b825a 0x145e0968146899f 0x1406280845f076d) (w 0x16b42d78b6701d9 0x1d8c1888ae08a43 0x8c40d1833904ea 0xe4436f8e1e8673))) (q (q (w 0x164444e83390696 0x5141f781630e0a 0x2a640c04339857e 0x2b12293c1630a47) (w 0x26bc420454589ce 0x235442c882711a6 0x2144635884e8a8f 0x35944dc804c8aab)) (q (w 0x9941c4867912fe 0x3522afc07f04d6 0x28fc1e48573974e 0x3ec086876d009a) (w 0x25ac413887701e6 0xdfc49588270abe 0x1e1c446455f88da 0x1ecc6d4878e8aef)))))) (q (q (q (q (q (w 0x22ac46788b50fc2 0x13dc13045858726 0x16266a38cbc84c3 0x23543da8da31505) (w 0x2f0c20587d28b4f 0x368c3f285a702f2 0x84431987190c56 0x34543c888d5153a)) (q (w 0x1ed40c188e10cf2 0x34542d3824506fe 0xdfc0c188e10cf2 0x180437342458f6a) (w 0x841ff80570492 0x13740bc85f5018a 0x18ac38c8181168e 0x19e433d88e112e2))) (q (q (w 0x2a1a062c39309e2 0x84416945a784b6 0x1a043068387070a 0xc6407d89368423) (w 0x9be13786f485a7 0x1e4445681590691 0x10dc0cb818d0332 0xd26420889f111e)) (q (w 0xa2e4c1131355 0x28fc46f43498692 0x63449645cb8226 0x27c433f86c70a1a) (w 0x12ec26088ad1256 0x6543a285cb091e 0x21641a485c900b6 0x7e448a4349832e)))) (q (q (q (w 0x24b442c848f0b93 0x172c51f82008b97 0x2352100c8ad0012 0xc21b8841047a) (w 0x172e44f824d0572 0x24b442c83370b91 0x80444785cb115a 0x65c42c89ab13be)) (q (w 0x24b43c881950226 0xd240cc88ad031a 0x1434363858a8403 0x2164420892d155e) (w 0xd26469803903f2 0xd242e4c1991159 0x35c0a78113049a 0x936100816901b2))) (q (q (w 0x8040b4892d0b91 0x172621b823c8693 0x210444f80510005 0x65c42c88270f22) (w 0x93410081690692 0x8061148ccc80a3 0xe22126c38b11a9 0xc64340862700e2)) (q (w 0x64458988590d5e 0x26ac49980f3104e 0x5a4028876d113e 0x16546ea869480e3) (w 0x1f943a2807100b6 0x144001888f0552 0x1c60c78393113e 0x1c603881931159))))) (q (q (q (q (w 0xaa64568cc30665 0x223c21b8051033a 0xd26038889f0006 0x227c44784370551) (w 0xddc46a42a980a2 0xf0433c89710b97 0x56401c88591356 0xe4092884103f2)) (q (w 0xd243c8888f113e 0x9ba1e0c00300e2 0x67c42c45cd8632 0x21042e6c8270b9a) (w 0x1443b683c1019a 0x1c41548791111e 0x4042e640cd8006 0x8041ae43c185e6))) (q (q (w 0x806340860d070e 0x7e410086bb0b95 0xf04413803910b2 0xaa4066814f1082) (w 0x223c03887910692 0xc028876d113e 0x248c051891880e3 0x932066c12707b2)) (q (w 0xc444f8867f0d8e 0x2aac51f8307091e 0x28c3a2805b11be 0x22b442c889f0126) (w 0xe40388127019a 0x6f45e883088403 0x5a446f853b0912 0x8040c589b901b2)))) (q (q (q (w 0x5c00480cd115a 0x1c401c812700a2 0xc640ac82ce819b 0x64c42c879103f2) (w 0x277a0c5c841033e 0x1e440b4818f1356 0x1c409386f50712 0x1db406688270632)) (q (w 0x10c45a9420180a2 0x93646f8aab17f2 0x53c0b481f9148d 0x19ac391824d1356) (w 0x2442c82010cf2 0xc15f8071024e 0x1222100c0cd104e 0x10c433986c715ae))) (q (q (w 0x24b446a823d0de6 0x22b410081910f22 0x1db444f82bf0316 0x1c4093800300a2) (w 0x14642080cd104e 0x3c05d892307b1 0x1443da893d00fe 0x162c305889f1082)) (q (w 0xe442c800f0176 0x210402887b507de 0x182c0d283ea80e3 0x1443da83ef0b16) (w 0xe442c884106d2 0x21041b48071111e 0x70a066c03910b2 0xc9c191867903ee)))))))) (q (q (q (q (q (q (q (w 0x77c3b688e100ba 0x4540c08527011a 0x223c21b80cd01e6 0x372400188b900e2) (w 0x1443da83ef06d2 0x227c01c88591082 0x11dc249895480e3 0x29cc0ef898907fa)) (q (w 0x10dc1f580fd0c6a 0x21043da889f1172 0x2352066c3930eda 0x1be45ff407180e2) (w 0x21041f78b2e8317 0x6ac42c83190403 0x209c0d280d30eda 0x1443da800300e2))) (q (q (w 0x18ec31380b080e3 0x2d0435780810d02 0x2102058c3931626 0x1e4444f88d5166a) (w 0x18cc38c89b30cda 0x1ed40388dad0302 0x36c469424d80a2 0x13c415f85a3047a)) (q (w 0x3cc44f88d51082 0x1c43c8810d111e 0x36e02887b5049a 0xf641fa890d0489) (w 0xe442c87b51b5a 0x227c46a84f100a2 0x209c00780bb0f22 0x234a05dc07101b6)))) (q (q (q (w 0x16f468c876d058a 0x10dc206865d01fa 0x235427880bb111e 0x1ed46d68791113e) (w 0x36c413803910b2 0x5e2038c05100e2 0x14e406e40a98152 0xe4c30040bb83ea)) (q (w 0x7d61c9868881b7 0x1a32122c393074d 0xe4c4d0424d8726 0xb161c9868e8553) (w 0x17da167c3930c81 0xe4c2fd43498726 0xf061c98694874f 0x1c6a1f5c3931779))) (q (q (w 0xe4c3b044778726 0x13ce1c984f28a73 0x8b22c5c3931b51 0xe4c044422d8726) (w 0x113e1c9844e8113 0x196a2e5c3931009 0xe4c0b245cd8726 0x128e1c984a282cb)) (q (w 0x12ba226c3930899 0xe4c67244af8726 0x9061c982408ba7 0x90a045c3930115) (w 0xe4c13642438726 0x177e1c9896684db 0xaea059c3930165 0xe4c14e42bb8726))))) (q (q (q (q (w 0xe4e4708182853b 0x17a2f1c09b0da5 0x5fc173405f8072 0xce007803285cf) (w 0xe92068c46f01a1 0x21622fbc3c90ae6 0x115c3dd45fb80be 0x2b7a22bc85f0e96)) (q (w 0x281a2fec10d1316 0xd24154460189ee 0xaa617d8a130582 0x1102160c1ff1871) (w 0x1e5c45289eb02a6 0xd141c4885e82a7 0x322c35787f30d02 0x22946c88b190622))) (q (q (w 0x218c247800308ce 0x2d41de8aa304f6 0x1fca1a2c883078a 0xd1457685630ba2) (w 0x218c44183c5016a 0x150c2b68418868b 0x23544db8b09068a 0x7143b143458a52)) (q (w 0x87c00844418ee6 0x1db2186c277061a 0xd243da80f7031a 0x7e41b185ff045a) (w 0xdfc3f288b91082 0xd6402c835a81ef 0x7e603f827880b3 0x8022a1cdbf070d)))) (q (q (q (w 0x32a100c31901f6 0xafc58185639372 0x70a301c3ef1082 0xda446a461380aa) (w 0x1b4a315c8410c2f 0x122405a804b087e 0x31c453d808b17a2 0x32c07981030982)) (q (w 0x60c56f81810042 0x18ac52386730c16 0xfbc42087e510ee 0x29c12d82010eda) (w 0x1d141bf82f31256 0x19ac33c8385050e 0x182c0c1826500b6 0x21042a18a470ce6))) (q (q (w 0x204116404b87de 0x12c2ff8291014f 0xe1413283170626 0x182c33c81830302) (w 0x291c2a186730cd6 0xfbc42087e51172 0x17d2025c8410c2e 0x1132081c36f19be)) (q (w 0x14341ef801d09ca 0x18943638143027e 0xbec55b80530cca 0xa72100c0fb0962) (w 0x252c286801d02c2 0x182c36381430302 0x2ac200ec0fb0c4a 0xb240b084e50b62)))))) (q (q (q (q (q (w 0x187432a8349048a 0x2f422d80e30c32 0x50c09f83e3003e 0xaa42e6401f85ae) (w 0x58401184e507ba 0x1b2c0c0894b0a1a 0x7c310862711c2 0x28542f082fd05ae)) (q (w 0x80400e870f0cca 0x26ea00ec4ab01f6 0x72a00fc35d12ea 0x3cc17f40bd9406) (w 0x50e667882681c7 0x16a0e5c0170179 0x367402d420197d2 0x91629685b6845b))) (q (q (w 0x2fa2132c0fb156d 0x28cc1af429d8686 0xafc4c942a99286 0x291c4a687fe8593) (w 0xc440f482f885af 0xd84114839104e6 0x19943398a4706be 0x23f43ac4273857e)) (q (w 0x90a17cc8451c12 0xcfc70142438c5a 0x58c41742fd866a 0xe9c6ee4343909e) (w 0x38608b80e086ff 0x16a1c8c0370ec9 0x168c10143dd950a 0x16c04a869c8407)))) (q (q (q (w 0x21c20385b687bf 0x136c5a58a1c810f 0x9e410f824a87c7 0x123c1d2421f84ee) (w 0xf0c00c848484ef 0x25402d401994c2 0xa8e151805a84f3 0x101e245847d0919)) (q (w 0x142c20f83bd11c9 0xf5401280c8887f 0x14c08688e5184e 0x19943568b031862) (w 0x11e2064c2bf11d6 0x13d427985d307aa 0x241401182fe889b 0x116e08688e112fe))) (q (q (w 0x328c5eb879d0411 0x199c17d447d8072 0x5cc0ba8a4685f7 0x1984312866d027e) (w 0x225a09fcd390cca 0x1e2442788a51686 0x5d614b805a82e7 0xc9c5c386f509f5)) (q (w 0x7d45e686050d7a 0x23841fe8679058a 0x3f40ef88f114e6 0x19e40fb8526890b) (w 0x23c424288e106ca 0x3f445387db10a2 0x354459341f78f5a 0x2d6402d4485925e))))) (q (q (q (q (w 0x17f429a823a8917 0x12c612686d4891b 0x72279c3691649 0x58c28d84470f8a) (w 0x1b8c15781a109ae 0x3220d0c4370d56 0x34e433280d10806 0x1f5c44c881d106e)) (q (w 0x1bdc1c540c98342 0x2c4c53f88a48343 0x20da223c6af0e22 0x2c6226bca8d196a) (w 0x10dc2df83c1167e 0x1b04391898f09ce 0x34ec42344f58716 0x386c6e644fb906e))) (q (q (w 0xa5c0d3450b9b22 0x146e27d8838852f 0xa4e01c8293034d 0x76a293c901112d) (w 0xe0669c81db8702 0x150c33c845b07d5 0xda415f82891716 0xad615a8d128513)) (q (w 0x58c46080b30819 0x125c24a810d086e 0x14b6065899b04fe 0x2e2a2e6c3f3113d) (w 0x1a04333860d0702 0x185e0868ce68703 0x13d421e83690f91 0x34d230cc4970b7e)))) (q (q (q (w 0x125c11387b9021a 0x16843da461d9336 0x18863d187b911fe 0x200a045c42b0115) (w 0xe9c3494625821a 0xb5c163877c8c4f 0x1032315c369188e 0x6b45d4463798c6)) (q (w 0x18de17386368c83 0x2fa214bc2971129 0x10ac0f3421f843e 0x192e6e588c08857) (w 0x87e0ff829d043d 0x291a327c36705ad 0x217441588db06d2 0x195e0798a0a8cab))) (q (q (w 0x21232cc2e701e2 0x19b452081c50622 0xb5a042c8f10c66 0x195c042465b86d2) (w 0x85a042c16306d2 0x6943c0421790de 0x31841958b248caf 0x2572338c8a30ec6)) (q (w 0x9ec079823503f2 0x188c5f48589039a 0x219c6848a6d1a52 0x5c432c41f983fe) (w 0x129447087190576 0x260433c867b095a 0x1d8c338832b170e 0x22942df836903f2))))))) (q (q (q (q (q (q (w 0x20dc44c81ff13b2 0x110c2e741719146 0xaee13b80ca83f3 0x2624221cd7f0831) (w 0x24f4676863507e2 0xc6c52a45cf886e 0x188e4cd8497057e 0x188c33bcb2d0b9d)) (q (w 0x1a1e21b816302fe 0x1f4a344c4970c49 0x1d0419480d507f2 0x10f41238c4d06e6) (w 0x123c41c854509ce 0x20cc2cc83a503f2 0xf0206ac8450f8a 0x20e42ad824789ce))) (q (q (w 0x32d21fcc0cb0f8a 0x6943ac87411abe 0x10dc32e877f07f2 0x14a40bf80d50196) (w 0x20bc42388450b7e 0x3724042805a81ab 0x1a3642e88db07f3 0x276471b829d0fe5)) (q (w 0x32dc4df872f010a 0x1a7a042c3c903fe 0x1a6c676897b0862 0x107c12a83f100fe) (w 0x21402d8dc9123a 0x2aaa042c3c902fe 0x1cd4218808f0016 0x214442f859f0aaa)))) (q (q (q (w 0x123c0b180850002 0x19da005c533074a 0x21621b8163092e 0x165c32c88e30425) (w 0x1d2c1b6845700b6 0x23143b981af034a 0x5fc1fc88b30fe2 0x84e0b185990a52)) (q (w 0x217c3ad8c470cad 0xabc042821310a2 0x58c00580cb086e 0x158a005c0d50d1a) (w 0x24f4497808580fe 0x20ac32a86730c16 0x15cc3b9421382c6 0x15cc3ad42559106))) (q (q (w 0xb2412a865b1096 0xa761d283c90086 0x20b415f831b1605 0x10dc0b186870c56) (w 0x2054242885e88af 0xa7422bc0cb08ae 0x2c06a81630426 0x3560e48bf68017)) (q (w 0x23214ec0fd0eb5 0xa242c2e706da 0x15cc338400b8016 0xe941e481f9112e) (w 0x23e42ed453390ce 0x16a413d854d1716 0x176a2aac5bf0b5a 0x1a0447b8b8b13de))))) (q (q (q (q (w 0x15fc2f887210e3a 0x15562df83690aaa 0x228c29980cb04fe 0x35d22b1c83706d2) (w 0x6bc173873d1b82 0x155424f8763034a 0x228c29980cb0ac6 0x5c402d883706d2)) (q (w 0x2c4278003114a 0x2ed42478a2082e3 0x373a299c3a517ee 0xda449b8b2504ee) (w 0x207418d8837114a 0x2c42788a302e2 0xe942ad400b8006 0x15e44e44171891e))) (q (q (w 0x9de47982b5012a 0x20cc1888a6f0e81 0x149421b80ca8ac7 0x19f439188f70b6a) (w 0x16fc2b183890cf2 0x144c3998847051e 0x16c50882b504ee 0x20dc42288410b26)) (q (w 0x242c10f45258016 0x23d433c807f11c2 0x23522b1c1630712 0xe94065459787f2) (w 0x16842cfc48f092e 0xe5622483948b53 0xc441958a6f0ee5 0x1a343a5828f0ac6)))) (q (q (q (w 0x7fc13b89d71422 0x165c1fc859300b6 0x17722cbc00b0a4a 0xae42cd8d290622) (w 0x1c6447b85b70be2 0x19e433d867d0e46 0xa3c1b485bf1716 0x9dc289873d114a)) (q (w 0x227c2c9805b056a 0x2c29285971146 0x190c145863c8a4b 0x25403f874511ea) (w 0x16c301836506c6 0x157c469892b05ae 0x21043f288b907de 0x14940058529104e))) (q (q (w 0x211416e85a08abf 0x29c478459782e2 0x4ec37f863b127a 0x23d2053c2bf0bfe) (w 0x29c18b8b03010a 0xa3c2a1836506c6 0x21615f81630a52 0x189411d81c70a59)) (q (w 0xafc45880cb086e 0x84c2cb40a79056 0x267209dc5250abe 0xaec2d041c78856) (w 0x1cc439f83f30577 0x32c0868b1e8857 0x1fc47088f11372 0xa3c1c488f50cf2)))))) (q (q (q (q (q (w 0x165c0b181c70856 0x10ae21b8886838f 0xc6c4dc80cb1336 0x188c2d0452d82c6) (w 0x25429689b90196 0x165c0b1813b038e 0x5fc2af859300b6 0xc6c15d413b8a4a)) (q (w 0x227c44b881d07e6 0x1494005813b1146 0x71e0698ab68277 0x189a109c2131089) (w 0x57423d802b0936 0x4346b28c2702c2 0x7e4065843715be 0x19e4470897f131e))) (q (q (w 0x20cc294828f0712 0x6a417342bb8f8a 0xef406584370bfa 0x1ccc04a841f1372) (w 0xb742c9805b0576 0x4ec2af82131026 0x41452242bb8a4a 0x13c4788cc909de)) (q (w 0x19e433d88e112e2 0x28c45f980830102 0x7e43be80cb06ce 0x20643e082c7051e) (w 0x58c109831b03ce 0xafc0e341e78b26 0x71e1d280430976 0x13c66484ef1489)))) (q (q (q (w 0x19e433d810512e2 0xe2404680830102 0x1df414783671462 0x58c3e082c70e62) (w 0x79c0e380cb197e 0x20b2041c1630b26 0xef421b85fd0c56 0x2544dc841f0196)) (q (w 0x58c041859300b6 0x14942af82130576 0x373c69c40838276 0xe2433c81f912fe) (w 0x207444f8867051e 0x373c49b88a4838f 0x71c39e80951372 0x207418d859300b6))) (q (q (w 0x20c41b88a3113e 0x20e00585250276 0x1d6c34485f70195 0x214402f88150592) (w 0x20bc1a1884f1096 0x18cc2ec818a8277 0x32c312892f1606 0x17c40a82bf03f2)) (q (w 0xd0c427884b0276 0x20c42e8859105e 0x2102005c0030016 0x2842f1405f8b2e) (w 0x4ee15a805a8107 0xe94021831b0a65 0x7fc2c48d8c8317 0x36c3528616838f))))) (q (q (q (q (w 0x19e40af897f08b6 0x57e15f83870a86 0x20dc1738c0f09b9 0xd7c0f6861283cf) (w 0x84e4bf866b1286 0x17fa15ac401008d 0x2260b180891132 0xaa64bf866b0551)) (q (w 0x35c00f8d270195 0xcbc114806902de 0xc4413d8d8b04ea 0x7e1b48b871716) (w 0x25c438c81350389 0xda433c867b0cd6 0xf6c1fd83b880d3 0x2bdc1c5831d00ae))) (q (q (w 0x19ac35c86c70e2e 0x1a400f86550ce6 0x26c40b1825900fe 0xda4005817f1146) (w 0x165402d884511b6 0x13d200fc00b119a 0x15e3e280cb0ab6 0x129c25085990b95)) (q (w 0xa4209ac4e7189a 0x17742a98477084a 0x166409a871d11ee 0x139c62684a10b2a) (w 0x19ec38c85ca826b 0x128425381350712 0x281c626837306ea 0x139c02b82b505ba)))) (q (q (q (w 0x16fc3e2883b0b32 0x20dc41f859500b6 0x7c0058847026b 0x32c113842a82df) (w 0x229402382b50142 0x83430940a19c5e 0x183449e8943161a 0xd8c15f863b0cce)) (q (w 0x181a106c2d706ca 0x9d610686bb0d96 0x23d41c482130cf1 0x24944e042138636) (w 0x82c145874b012a 0x1784253824d03a6 0x1c4427284e308ee 0x84c13d820d04ea))) (q (q (w 0x2adc1b1836501e6 0x20b415f831b05ae 0x165402d80a108ae 0x233c71788c50fe2) (w 0x5bc00f800b114a 0x47c264805a8143 0x186444e86710b2a 0xda402381310196)) (q (w 0x2efc19481c28417 0x281c41080550472 0x25b432d8b0700d2 0x16fc0b184e704b2) (w 0x14c41e6420d86d2 0xc6c4d782e50cf2 0xda42df889d103a 0x8366e4820c8427))))))))) (q (q (q (q (q (q (q (q (w 0x2c050820b0426 0x36e200fc16f003e 0x8a404e863b04f6 0x16fc33a8b070e42) (w 0x25e204ec05b06d2 0xba423f40a186d2 0x1f746478d9d0506 0x2c3c050827b1b16)) (q (w 0x21ac188832b0eca 0x149c02d865b103e 0x2c4558595112e 0x7c41c88b11166) (w 0x337c2a8853882df 0x1c6447b85f10bba 0x19e433d867d0cd6 0x13b4275816f170e))) (q (q (w 0x166444b8527013a 0x22cc1b488b10b7e 0x7c45585951072 0x10f44b9401f8016) (w 0x2c098804682df 0x82c10689728417 0xda40b784970196 0x278c0058a590b7e)) (q (w 0x271400f800b112a 0x60a00fc00b003e 0x3d413680db0102 0x17fc14885df01f2) (w 0x34c69c40f583a6 0x10741fa816a81f3 0x1fc06580f302df 0x37e454688f10417)))) (q (q (q (w 0x211c0bf88e1114a 0x64030420d834a 0x19bc50c80cb091e 0x16640d28773041a) (w 0xc140a6420d9106 0xfa407981d901ce 0x2aa43f983f507ee 0x23842e1841d083e)) (q (w 0x28c433c822900fe 0x28440a8838717c2 0x148a073c883035e 0x1bc0a681c301e6) (w 0x5440bb817901be 0xd7404081c281bf 0x18a4470866b1a5e 0xc1428884e101be))) (q (q (w 0x16bc2d682250b0e 0x1d2c073827b050e 0xcac1948773035e 0x23140bf8311064a) (w 0x211c3cb81511106 0x44206fc05b1422 0x6d430f8c010272 0xe9c68f83f1114a)) (q (w 0xb0c1148055083a 0x152c1ae807f0042 0x238433589711a5e 0x37c1c2808d0cf2) (w 0x1e5c0a882d7105a 0x16c6ce820d06da 0x211c46787f10b2a 0x7c46d800b02fe))))) (q (q (q (q (w 0x2cf2046c00b13c6 0x23843358aa91272 0x12404a81be81bf 0x9ec2d785ad036a) (w 0x1e5406f86791716 0x137a024ca1102fe 0x17c40e185b100ba 0x26cc38c8b8506ba)) (q (w 0x18cc07a40df8cda 0x1d2414380df0cf6 0x9ec2d681a90afe 0x12445181630142) (w 0x16641888323064e 0x20ac1b487ed1182 0x12602d877105a6 0x19e44b8866b0ab1))) (q (q (w 0x82a06fc67b0e32 0x58c5ee8a411526 0x2e1c33c88e11146 0x211404687710092) (w 0x2c4668595003e 0x18bc0548df68093 0x13842fa87210c76 0x15fc2c383050a22)) (q (w 0x37c5f9827b0b5a 0x6bc3ca874902a2 0x21141b48049034a 0x12600f808d10fe) (w 0x29f427084110195 0x19f438c88f70bde 0x357c26b40a98cf6 0x17bc27084110196)))) (q (q (q (w 0x1c44384863b0e32 0x9ec2d7854d0bba 0x1b742bf80a90712 0x2a62df87410eb2) (w 0x32c2c38123026d 0x9ec21884370b5a 0xb7441b896f0cba 0x37e0d2877f0b7e)) (q (w 0x1b74073c57f0f7d 0x2a40d2836d01be 0x1242df801f02fe 0x138404e40a9811a) (w 0x123c3b1851102c6 0xcac3b585950aaa 0x3684279409d8b32 0x2761b485bf013a))) (q (q (w 0x138406fcad30aa9 0x19ec38c85f301eb 0x4461b485bf1716 0x3cc2358afb0acd) (w 0x18ec078850718f6 0x15fc2c385f10e42 0x16b406f85af091e 0xc441b485bf0aaa)) (q (w 0x2a404e811104f6 0x124005801f011a 0x3d607a8a068223 0xda404e81a50222) (w 0x2c02485bf0152 0x7c2024c08d003e 0x25cc3b580a1035e 0x2c3c44280710b22)))))) (q (q (q (q (q (w 0xc6c19582bd1422 0x27646f8a590622 0x1af40b1815109f1 0xf8429c81f519be) (w 0x19ac47b85dd0b36 0x19e433e851d0812 0x2e1c50387bf08a6 0x22541b4809d09e6)) (q (w 0x2340248a590b7e 0x7e005801f0a12 0x7c1a1404990be 0x42402a8b44811b) (w 0x60c1af8aad0bde 0x183435c87170302 0x1bfc37e87230c76 0xc7c0e1405589ce))) (q (q (w 0x2ab42ee809d80ba 0x19b44d988f706be 0x290a054c6330c6a 0x18341e5835f0452) (w 0x17bc2478721090e 0x172a084c4e70a8a 0x2ab2088c50d07b6 0x25c4601835f013a)) (q (w 0x1b2c36086670c1a 0xafc517836f06d6 0xf6c29c409d89ce 0x27428684050247) (w 0x60c079807f0212 0x14dc29580a90302 0x10ec21a80550b6e 0xf8c1b5836f0862)))) (q (q (q (w 0xad440a82bf145e 0x1f2427386190196 0x16442df882f10a6 0x213c42b859500b6) (w 0x7c42e8049011a 0x118c00c40558016 0x10dc065841108ca 0x1c6459a85b50f02)) (q (w 0x212c33689b30df2 0x6642e85bf105e 0x10dc06583b70821 0x2acc26f408d8862) (w 0x10741f883f5011a 0x6040c180f300fe 0x1242df80190c66 0x154428834310ba))) (q (q (w 0x6600f800b1022 0x2bdc08183ff0a71 0x13841e984a50bde 0x69428880610eb6) (w 0x2cd42ed8781091e 0x19b44d9871911ee 0x16fc42586330c6a 0x23dc5a4875a813b)) (q (w 0x137c3c086b7034a 0xfc41fa808d188e 0x60c079807f083a 0x64295809d0302) (w 0x217402485bf105e 0x21441a188570b22 0x7c005881100aa 0x1261148b068033))))) (q (q (q (q (w 0x6600f8019109d 0x16a00fca7b00b5 0x362c02d40558d0a 0x147c28e85f0811b) (w 0x19e40628392813b 0x1f141b6877f070a 0x2d3c1c540a9908e 0x23844d986c109b6)) (q (w 0xa062c4e70c66 0x16444e740198032 0x181422641099262 0x54627385b28273) (w 0x16a0bbc1a50ee5 0xa341c441bf88a2 0xfac16241d9862e 0x1a7414d801083eb))) (q (q (w 0x82e1d980b48023 0xa0a106c4bd0765 0x39c6444213867e 0xf41b483110b7a) (w 0x10c4168dcd15da 0x1b942608132807b 0x5e00680171352 0x14e029815b0115)) (q (w 0x352044c36f0111 0x934352408b839e 0x10cc1ea802b0806 0x2ae432584790a1a) (w 0x100c0fa835e8057 0x301c13381ef07aa 0x2624360861708f2 0x2384219866d12d2)))) (q (q (q (w 0x241455c86330c6a 0x35624b82bf021a 0x1b0430b820f0055 0x238447b89691312) (w 0x43448286630c6a 0x331417f402b857e 0x20b2012c023004a 0x266c073c81d09ea)) (q (w 0x142401c87c11056 0x227c34488d28267 0x140298ade82b7 0x189403f80250fae) (w 0x1615f810d0056 0x1413f8497014d 0x32c099815b0b26 0x1db2002c5090072))) (q (q (w 0xfbc46982c90ae6 0x1dc1d183c9074a 0x10c411d89fe804b 0x16c4dc8aab012a) (w 0x484045402b8b26 0x16fc4514053822e 0x23c4053c5b7114a 0x1994330860b0df2)) (q (w 0x324c60481e905fe 0x3cc48e857917b2 0x942c9805b0056 0x1dc0218513057e) (w 0x14a401c8005074a 0x9602b8846800b 0x5c4420837b108d 0x14240028845106e))))))) (q (q (q (q (q (q (w 0x3c44f58a8e800b 0x14001402b8a12 0x1ea421b8676800b 0xe4409899b103a) (w 0x32202bc0cb0a12 0x125c0d187630642 0x51470382e702c6 0x43428480390542)) (q (w 0x107c1de82188193 0x9ac17f86650d5a 0x226445180d500fe 0x4340bf86250fae) (w 0x187413f40d5857e 0xe4064805b01aa 0x1402b850902fe 0x5c427d40c98196))) (q (q (w 0x32c02b810d0192 0x15b40d940578a12 0x3c5fc80a50832 0xe44dc858d088a) (w 0x16fc18a400f8792 0x2964518763114a 0x26c4273832104a9 0x2940b18a97156e)) (q (w 0xcc48e805307e2 0x280c00780f30056 0xafc24783c902fe 0x1401c83a50086) (w 0x103c26940c980ae 0x279c55589a908ba 0x58c05240d5874a 0x3cc01581450346)))) (q (q (q (w 0x142406482a101aa 0xe94021848f000a 0x14a064c03900ae 0x139c01582f90066) (w 0x3c42380f30b7e 0x10c247800502fe 0x20cc01c8057074a 0xae0648837108a)) (q (w 0x68c3ac83210039 0x3540798a910efe 0x211441b802b0542 0x10c064883b0f8a) (w 0xe402b83a5091e 0x1600180050a12 0xb9a00ec26906bd 0x6c43b6402b8346))) (q (q (w 0xfbc42088d30592 0x1401c88ad104e 0x1d5a029c05b0b26 0x32c27081b11646) (w 0x20743d483a50a22 0xe4021882b103e 0x15240d5878880af 0xafc45288970193)) (q (w 0x2ffc2f688b28243 0x19b437c8511148e 0x29cc247863309c2 0x58c21b8625125e) (w 0x1402b810d0242 0x1e2c01980e08243 0x22cc16485a30eca 0x7e444b85271162))))) (q (q (q (q (w 0x280c09080cb001e 0x14029805702fe 0x6940d78630801f 0x10dc42382f10eb2) (w 0x20e40fc80cb106e 0x280c02b800f108a 0xc02d800502fe 0x10dc623882c801f)) (q (w 0xe9403980cb0efa 0x204c415881f103a 0x111a019c0390086 0x127c1908d390cce) (w 0x15243c481a50ec6 0x14e08682bf114a 0x12c202bc8a3112e 0x146428a83fd08a6))) (q (q (w 0x8ec0ef8a7307ae 0x58c21b86250bfa 0xafc086805700e7 0x1d940708aaa80af) (w 0x22c411d82c90862 0x144c0fc88970a4e 0xf2403b872f0746 0x14a415f80570196)) (q (w 0x14019800f04b6 0x1d64178884680af 0x7e406584370362 0x20cc42288371072) (w 0x15e002803300ae 0x381c293816300a5 0x225a029c10d028a 0xe4203bc86703f2)))) (q (q (q (w 0x3cc07d80d50c8e 0xf2403b8163028a 0x1401980530196 0x3e00780570542) (w 0xb9c15781f90195 0x20e40d881ab0eb2 0x3c4198845106e 0x78a002c003000a)) (q (w 0x3e1d183a9073a 0xce0868d3511a9 0xf24029cba70a09 0x227c42080330196) (w 0x164c69f88ad104e 0x190417b403380b6 0x20b41d280cb1a6a 0x5fc021881f103a))) (q (q (w 0x68c0a940578072 0x28043128d351c1e 0x12c428a4077821a 0xff422980d587ae) (w 0x79453985fd0476 0x149c45384370c4a 0xce414f8077112e 0x96c0bf80cb021a)) (q (w 0x5c0294077857e 0x5fc02b80770792 0x1401c80330a52 0xf1c0d186368067) (w 0x32c086851b086e 0x20e401c8813106e 0xe2c484875880a7 0x26e424784c100fe)))))) (q (q (q (q (q (w 0x20e44238053074a 0xe401988371026 0x2e6c5394033800a 0x32c08684370c4a) (w 0x209c44f884103f2 0xe402d85931a7e 0xbda029c033000a 0x2c8453985bd0c12)) (q (w 0x20b421b877d09e2 0x5fc01c881d058e 0x1cc06488a480af 0x14a402b82bf021a) (w 0x14bc065805304b6 0x1032029c0050066 0x434173877f18ba 0x20dc40981ab086e))) (q (q (w 0xcc29780cb00a6 0x20b2019c0050072 0x14e40f881d1a6a 0x171c1af808906b1) (w 0x99c0f781eb114a 0x185c6f485b70382 0x1be44b48053057e 0x38d431986350cda)) (q (w 0x32c30d848305ee 0x15e5b0817f0072 0x13ea039ccd90a1d 0x120c41c83c705ee) (w 0x1cc065861b00ae 0x12dc02d8b750a26 0x155c0bf80390cbe 0x1401987fd19b2)))) (q (q (q (w 0x13c411e40058006 0x235402bc4370067 0xb9a03bc89f0f22 0x740c340898356) (w 0x1994330860b0cda 0x3260d28788803b 0x38621084cb1485 0x486002816312e5)) (q (w 0x1dac07d88dd02a1 0x164446785850346 0x68c3b6413382fe 0x54e01c82bd01f6) (w 0x83c1b586050945 0xaac081850d0eda 0x1c64360811704b2 0x1fc04183fb0cda))) (q (q (w 0x2a5c31988e1018a 0x54c0c08151156e 0x2354273858b0f22 0x271409987e51172) (w 0x25cc01c82bd057e 0xff45e08696822f 0x77c539866d0a32 0x18cc24884950476)) (q (w 0x43456f8625086e 0x96c15f81170196 0x27144b98039057a 0x237c00180050242) (w 0xac31f4117800a 0x25604a82148057 0x387a015c0390055 0x2941a589ad00f2))))) (q (q (q (q (w 0xa4c15082e70346 0x45c0b180050056 0x13fc0c1402b8006 0xe403cc2730c16) (w 0xc01581170542 0xac01c87a88057 0x26b42308b90814b 0xa841a585e90912)) (q (w 0xdfa090c0390086 0x8404080c30956 0x10c40c183e31562 0x3cc2378489018a) (w 0x5f4626402189ce 0x8441640c392be 0x48441580430f82 0xd7a010c03901e6))) (q (q (w 0x1c6402e85cb0b62 0x18cc21a86970cda 0x29cc54b8429084a 0x20b401084e70302) (w 0x166440e80950e62 0x208414981170542 0x1401c80a50056 0x24a40178a1e8043)) (q (w 0x28ac1be82ed029a 0x6b44d681a30542 0xe407982f717b6 0x84065805302fe) (w 0xac14981170086 0x860018039000a 0xae02d8595120d 0x16543b581a30b09)))) (q (q (q (w 0x16c07d82bf02fe 0x36d2017c0050042 0x7431982ff0cda 0xafc015802f0302) (w 0xc002802100b6 0xe4010805b0172 0x86293801d800a 0xe440f82a100f1)) (q (w 0x2ba40108117003a 0xc002801d1156 0x860028894803b 0x16fc088402b803a) (w 0xf6c22584af108e 0x79c26d850d07f6 0x1b0441b82e7181e 0x18cc47089b30e32))) (q (q (w 0xc41c883b0e56 0x1d640d1810d0b32 0xac01c881301f6 0x16c15084ff003a) (w 0xac002883f0b2a 0x2112017c01d0072 0xd842df89ad0696 0x16b42bf85f50bde)) (q (w 0x1c6441b884709ce 0xa8400188390c66 0x165402d82970056 0xe4002801d107e) (w 0x1e427f818480f3 0x165402d82a1005e 0x7401c8005107e 0xaf4156801d8056)))))))) (q (q (q (q (q (q (w 0x72015c0050072 0x264c52c402f8362 0x296044801c80f3 0x12e419885d1075d) (w 0x1e414c8c7104ae 0x7401b80a5028a 0xa4c015802f057e 0x1a5a017c021000a)) (q (w 0xff402e845307ae 0x29cc2fe835f1112 0x10dc33686f903be 0x6044b986330c4a) (w 0xafc01780cb0112 0xac0028021003a 0x237c0028039057a 0x2ec3b64021800a))) (q (q (w 0x84001402b8b22 0xe415085208043 0x20fc01bcae9005f 0x2e4a02ec0050042) (w 0xdc42d78d1d0092 0x20b415082930242 0x1df4270859500b6 0x2940d584c7104a)) (q (w 0x5fc07982f701a6 0x6c402e80050072 0x12600e80211406 0xd8418882670a9d) (w 0x291c07c835f05fe 0x2cd44164079857e 0x207401c81ab0efa 0x26cc38c896900f2)))) (q (q (q (w 0x60431986350cda 0xe400e81b10092 0x76010805d014a 0x320c152806d046d) (w 0x161c1fa802f0b5a 0xc0108005003a 0x43c4e58de8800b 0x102c1248122803b)) (q (w 0x1c5c0bc850d1732 0x19ac21a862d0d8e 0x2184379823d0ce6 0x139c41f878f1706) (w 0x9843c44021913a 0xbe41b88a304fe 0x112024c49704c1 0x37a40534045829e))) (q (q (w 0x68c0f0405d857e 0x1b63dc82030f7a 0x141203cc9110f59 0x10dc065891317a2) (w 0x1b403c8775047a 0x16c3d987bb192a 0xafc3d585930b22 0x143d087ad0f6a)) (q (w 0x1d8c19082f480db 0xe9447440799146 0x17243b14089891e 0x315c1f284991c1e) (w 0x1e243bb83c0814b 0x171c10781c2814f 0x17cc2c08d3905fe 0x2e64080835900b2))))) (q (q (q (q (w 0xafc452876306e2 0x25c444480a71942 0x199433986fd0e3e 0x29406780d10d82) (w 0xafc48789b90196 0x164402d80a318b6 0x1a5a05dcc570b26 0x2e64205806f0952)) (q (w 0x1c5c0bc85e51856 0x19ac31686b90d8e 0x56437984350ce6 0x235444f8371047a) (w 0x50c3b687450f22 0x315c05d88411172 0x6440cd81970072 0x25f44dc406f80da))) (q (q (w 0x10dc4e285930196 0x225c45989eb047a 0x20e4456878b057e 0x280c036819100de) (w 0x3484061406d8006 0x1eec3dc8a1703c2 0x26b41bc8ab480df 0xa840d1806f0696)) (q (w 0x165402d829300da 0x1eaa037c0050f66 0x2ee3dd87750b46 0xd6433587171655) (w 0xd3451580350452 0x13dc1b880bb0f72 0xafc0378775036e 0xa8404a87bb0f42)))) (q (q (q (w 0x1ecc2ca806d00b6 0xd60018039000a 0x7841908d211899 0x1d3c3db87b9142e) (w 0x30e24c83c080df 0x1cc3d58c950196 0x1b40d1874f00de 0xd43db85290f32)) (q (w 0x2ec3dc406f800a 0x143d0806f0f6e 0x1eac2e480ca8177 0x1dd427b80bb00e6) (w 0xd43db82bf00de 0x1b400287a10f76 0x165427e805a806b 0x65c036803911d2))) (q (q (w 0x13dc2df82f880df 0x2ee423877f108a 0xc842f085311805 0x199c3b988cf11b6) (w 0x31636288f70d96 0x9cc05e814f0445 0x16c1508097133e 0x1b1c06280210b2a)) (q (w 0x2ec15f85990072 0x315c28640bd8082 0x14d458c40bd817a 0x263c017802100ba) (w 0x34436080c50dfa 0x2f40658c570a1a 0xafc036859900de 0xd40cb81910176)))))) (w 0x2f8006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1581087),(5,136354945564703),(7,136355549864131),(8,824257699600539790),(10,98967590600851),(11,1121514517802959006),(12,16644571167),(14,503637012764459445047401273813714778341386),(15,14429511726),(16,569499570790443890955443249202),(18,614085967227198497914777985082),(20,103375185313602399407587400),(21,846844687477342010843352195127),(22,136904701649097),(23,9150621011632487931959),(24,569517707961641409315949715604),(25,4612095891077415190557),(26,1008912430007066679),(27,132506587766887),(28,1581239),(29,131957033328807),(30,616566985867966671705164177462),(31,284755831075917288663247339551),(32,118210453299335),(33,14564114486),(34,104580053358464408241274971),(35,1035928528602734689),(36,37783396492990288721567773),(37,8854955130914746064927),(38,14362787926),(39,8457992613195251348015912824553489),(40,131952066846832),(41,554652147967785811342252040214),(42,132506990026798),(43,37783175023969513712795677),(44,1414163272303001611),(45,1425454),(46,111834788417381597654245431),(47,614090803558130168036122435642),(48,1013428676837523613),(49,1040449723704852630),(50,63145470000320874737957369572219166779),(51,72842392727668087547453469),(52,6510963002542203947807878729392159),(54,131956429299767),(56,1080987615492989040),(57,136905372786903),(58,16711606407),(59,72541305079004283500191794),(60,767597783366080039295002304567),(65,1080960127635415152),(66,21101812698521865846850246340923616754468221345809),(67,33800682143498843958449921802457903283449052364834),(68,9150593985084169961561),(69,8523364142636124422278),(70,100617126207534),(71,1187979),(72,15503581319),(74,1085467577567010961),(75,1035927981598695563),(78,208915598712892),(80,455617247425363192179186860063),(82,4340821938417138842761440099000370),(83,386272052637925257141344198684),(84,3894608915046658309440538178478106),(85,8523368657783845077038),(86,72846045561347634380341390),(87,574471885158684338592804446295),(88,1282428976984032725543442498211747406125645841),(89,14315123814493904920648),(90,116561924391106),(91,6369444173129812637842476311650351),(92,126456051449903),(93,74959156884868378000834615),(95,767611684168065468537604784168),(97,284757040223120367769742491673),(98,7160304677867368204818896537477175),(99,1013431425616298014),(100,123705326518300),(101,1753174),(102,4868169539872571537775933281460252),(104,129665558979611727667847223),(106,30831298194893082880213063),(109,1823976541990764550),(110,11437526309087280939033),(111,596755109130037024306250653755),(112,8486412101098426155150),(113,1396198901304148006),(114,309521584070576447957808717883),(115,450646748549109797097218424866),(117,66497856869814173953056908),(118,72846525437937515333279914),(120,157240632008726),(122,40047557224702996404623561875719151672),(123,39879111664373728429390281215785910278),(129,114859537981668596111482906),(132,72544035543928551600791611),(136,7708187196958503680853887154880596),(140,788217356300263559),(145,4132561613804228149292),(152,14429905031),(154,337600155644452840356874458150438728900666),(155,1013428127752880278),(156,465527049163759106171934264840357689966614),(157,9150666051479267631150),(159,2332707387865794179039422354497558),(160,554661820739554943554306932761),(163,87421510402183),(164,34760011924706101771714630),(168,42921478719236958683652118),(175,10505680474750054669412210551738910717909752078354),(178,14942272559708702466054),(181,123709488201878),(183,123709487759502),(184,1117019716214005818),(185,8265006121918281744432),(186,132503030833198),(187,123705595232280),(189,1013428677642911899),(197,571996610391573586907226447931),(208,37782510941183410327478328),(211,1035927981665935533),(220,136905372278830),(223,13288742958),(226,94905288935630121780789279),(227,69822624248208382640603270),(228,873790146729820294),(229,107213860454534),(230,873796743799586950),(233,14905419600110310195234),(234,100617260679225),(235,968386083359498375),(236,1441214007528054825),(237,6368961371981203983421693099384878),(238,309519770017737202917385166862),(248,1035907086716248113),(249,304928560530999853053061426525211799773206),(251,304924905437918130614912567673850075504665),(252,127008694264002),(256,1040432681274490926),(258,127006680727726),(259,1035923583082487942),(260,1035927981128999046),(261,9187564034979037544642),(262,136905372655817),(264,8782565638935674197615565276020778),(265,136901480013993),(266,1085467577567010958),(267,386275075653531618463116091421),(269,109962371203209),(270,34760011924705550136500246),(271,1040432130981806222),(272,1049437680969285774),(274,128102769434758),(275,1117015867252506713),(278,16174653486),(279,7932816104309470052406),(281,96217066496030),(285,284755831075894770665110487071),(286,37782326473739374294351901),(288,1747451637511389201),(289,71281879742734346893371465377461280794),(290,111829918476949987696984103),(291,309519770202231679547842682914),(293,98967926169768),(294,1824012830304206920),(295,788217356501565579),(300,309519770017737200168606097422),(302,3549773284930045095105665733976090),(304,37783396492990288788676637),(306,2066283061724846440473),(311,34759015656393339046174742),(312,1597582),(315,9150666051476381884561),(316,9731956782),(322,856729468851143229779579912251),(324,4560672553392917500983468777805583707694972959),(329,126456790638765),(334,7084234319280879165463),(337,132503030603822),(339,1085466478122246234),(340,8377068488243220769338017951662106),(344,1117016414861123641),(345,1121520016837673154),(346,8486470648443337384033),(350,131956831862838),(352,9187564043223428407471),(354,1837523629186318408),(355,123707273224246),(358,132506990256174),(359,1769969634775760968),(361,37783174906860529969782809),(362,1414215499172503594),(363,36574249087246450819522586),(364,8265109706363072757856),(365,9150296712868308394014),(366,1116998272918437945),(367,1008892084880891931),(368,1116978477548396571),(369,8486213898726973857839),(371,10469236763),(372,100617461899411),(373,103367400765086945107173401),(375,1117025214578606280),(376,37783396492984790827851801),(379,963870386419859479),(380,74959009148776305798889527),(381,1950089428668399638),(382,1121498024323154010),(384,9187311809207695777850),(385,126458200146120),(387,116010826260627),(388,1121515618656944322),(390,55314997863460324112515214),(398,14020088509750865256508),(406,284755831075917288663650066470),(409,72541305065485238549545042),(411,9150666047630171045977),(413,1121528813870047385),(414,2332717292293651395036583345496090),(417,105557411487771),(418,9187518992379787739223),(420,1751918947952836614),(421,9187347845152077373612),(423,1121523315305160857),(424,203963769520176),(425,1121515617918664857),(427,136354475212893),(438,12886179901),(443,104576695600647841765367834),(448,8782592878151301594139630334492694),(449,36574286205931623916429337),(453,1585335794821455960),(454,1020159315624173911803374870587),(458,127007217737813),(459,1121523313090658473),(460,9187582042779671871669),(461,968361341193633916),(464,810744701695393960),(466,15503917271),(469,2408728227775945879062373678455595340235251738),(471,9187559539076260069576),(473,136905372664009),(477,98967590625448),(480,284757040223120367769810034722),(483,963853889651286074),(487,37783396492986988307562525),(488,1035945575597015234),(492,1013428127349784723),(494,13087531054),(495,11611021358),(499,1085479123579953294),(502,5050877131127955068161976721178768),(505,4464621025927757307959),(508,69822218154075798098108447),(515,118210788769934),(518,3394610782210705539094),(521,9187564044322738634842),(522,107214665932886),(523,129757137707148),(525,55917431253058330896359438),(531,558491438736990230),(533,5239393280924345622554),(534,1013428127752511641),(535,8486150848332190588975),(542,4612208489316584456252),(543,2880386919247455449561810877210646),(544,94906284942713212645924888),(545,12618482736770088370263),(551,4237311745521495003114192187113910479922520098),(554,1302667),(556,1121528813869990061),(566,16108011567),(570,8892204440823505682574),(571,299613227610234533879222730786),(574,9187514495383337705639),(576,96768433053742),(578,7084252321584223870998),(581,1121523314097201198),(582,156547004439992124269309886307612993249306),(601,4464634536726975143992),(602,118211795427475),(603,1121528813870391490),(607,9187564043223227007144),(609,1080969475833340048),(610,9150553421901131235448),(614,96722920871103714099167262),(615,14429708423),(616,1121523862846480534),(618,1117010365533331514),(633,37783396492985339442847800),(634,309521584070576447408053084194),(637,4243188034501402378262),(640,1008927826995937430),(641,127008022716555),(642,1121523315238338754),(645,5050916748231932676825507436077208),(650,23757373539),(651,118208171556999),(653,8264659307363377299478),(663,136904701649111),(668,4132561611054912176172),(669,9150666050926625734753),(670,136905372573865),(671,75264229494205337832972438),(672,7084369466306188484638),(673,34759015660898587941142554),(675,11807033231835982643312),(676,4611951758295274070038),(682,72842392862798617900490811),(684,7708172398804647232075067671666717),(688,684596627222290455),(689,4685689757391776525440284788916255),(690,131956831666206),(692,436943330768375441550184389349291197915186),(699,8486511197880870289497),(710,127008022642834),(711,131957301805228),(719,127001713975385),(720,544997683224911928),(721,37783396492986988307603485),(723,8486326530504804843567),(724,8522940759737641738296),(732,127008022716561),(742,72540013725842235911053367),(743,34759975017706603835285518),(745,15052993577442018517068),(746,16443408564),(764,11843201539279130345503),(765,131954281734208),(766,3210102802481504575514),(768,37783211944467164335374365),(770,15089887040847405711394),(773,3514655),(774,3547451),(775,37782916774058281973399612),(776,14497276039),(778,98967590600762),(780,475406758482079015850253934651),(781,1121528812729376962),(784,74962256118053584033742878),(786,34759975017706603835482143),(787,30830265051093924579459078),(795,67705601692442881123672086),(796,1121530462063755417),(802,215511796072494),(807,36574249087245900795060250),(808,8264857497636577525856),(809,12618009843415447429145),(810,777501305156404365060546715674),(813,37783396492972694656442394),(814,37783211917454912755327005),(815,1121528813870129327),(819,3547447),(820,15503802569),(821,3383611),(823,15201202550773159305241),(824,614064203278897957975494238268),(826,14020088512500852293692),(832,3547457),(833,3187043),(837,3187015),(840,3219811),(843,3689727158897085054986),(844,3579082731499056414794),(848,788217355763269766),(852,12654984380961251581974),(853,34760196396652087829258262),(863,711649014735487006),(867,3514721),(871,1035908187906162790),(879,136904701386921),(886,1116972981198831736),(889,11585118278274758623261),(890,1441187618846343197),(898,86871888060443),(901,1237127),(908,3416445),(913,3383667),(914,864774697379110967),(923,113648177637742084650664052),(924,238048629981232),(925,87421711728779),(928,1116976274834145337),(937,864776896872423488),(942,103916131229846),(956,3394610782210705539086),(957,10551947470167238500377),(962,127008022847647),(980,100059182260251),(991,4612208495362153349176),(995,80273610948666),(997,864771402066083904),(998,123617277192009961460531234),(999,15435513903),(1000,4612172457219889520669),(1004,80273610948698),(1006,1008886590141939808),(1011,1445719259778662482),(1015,127008022642771),(1018,85770228949019),(1022,136905372475561),(1023,1441218405574606903),(1024,9150296712869919252510),(1027,4464634536726974890009),(1032,131956831944768),(1072,1035913683047768091),(1073,136905372786861),(1078,5387097863744826253409),(1079,85770296336442),(1090,1080990364205138054),(1093,9150404801458388541468),(1097,11585253399457786454071),(1098,16108011578),(1136,3383583),(1140,9150621011629736509529),(1145,13557424273),(1147,3449209),(1151,9150449851754554531870),(1153,11437445235497895346198),(1155,126450682552347),(1161,1080950781651984414),(1162,3579082729848245289008),(1163,75264524642054433703206971),(1166,15503909066),(1169,1679502),(1175,10551947485560669921311),(1178,13288857745),(1179,37783174906860530037088278),(1181,968389381894430863),(1182,1288079525166702606),(1184,968374535870169230),(1185,11437526296992653131814),(1187,11806479192865622130736),(1195,1062975969454071854),(1197,74962256293700566638542986),(1198,2398346971950243561486),(1199,37783396492990289057349692),(1201,819742552952848430),(1206,37783211944481458322112560),(1208,3383643),(1209,16108011610),(1211,2580767),(1213,80273610948732),(1214,1008893737302753326),(1215,3383607),(1216,4464634531777360658488),(1220,3449175),(1223,3383639),(1231,96768768688287),(1234,75264192533107112520720444),(1237,96217939001494),(1239,11806479223652350386231),(1240,136347495702621),(1242,284754017687192385712879280150),(1244,15503909006),(1249,1035945575462789254),(1250,131956832206944),(1252,1040432130981970062),(1254,85766269542459),(1257,105558955417664),(1259,15503745190),(1261,2398328957551734079502),(1262,972895731307700371),(1264,15436054641),(1265,16108011644),(1268,118761685508231),(1269,15033663581),(1273,11806461178466844139537),(1274,3039553),(1281,195),(1283,4612208486566060326968),(1286,10469515325),(1288,12282355847),(1291,1116979576859156510),(1293,11208343687),(1294,13651153631026661179442),(1297,8486322025257252348046),(1298,1116976274834137143),(1299,8855153307995283177584),(1300,116010759012502),(1301,1085473625417785500),(1307,1080987066475610142),(1310,96768164479022),(1313,8486322025257252274310),(1315,11585073225236054728730),(1316,1116998272919207993),(1320,1711436585461579836),(1321,1040455769877454919),(1324,136355549855864),(1325,12765561280206010277919),(1326,91819892490375),(1330,127008023068814),(1332,3579078226249758760989),(1335,69822624248208382640726150),(1339,1116998273120706712),(1344,104881067035475740862144538),(1348,4612172457769041354800),(1349,4543646026293627706599692049244219),(1354,11585046203638290464813),(1357,1121520016703504534),(1365,127008023134358),(1368,3579082731499056414746),(1371,2066283061724846440470),(1374,136355548954671),(1376,37783175050993312379117590),(1377,4612172457769041354808),(1382,1121530462130856089),(1383,8892393559566422908984),(1394,1121528812863414441),(1395,96768433111086),(1399,136904701657289),(1401,1080990368567386267),(1407,4464580488581832212536),(1415,1433739),(1416,10470252679),(1426,37783396492985339442855992),(1433,136903694680181),(1434,940939013525403965817992208413),(1435,37782510941183410327478320),(1437,100615112966208),(1440,34759975017706601956188174),(1450,34760011924705551143452694),(1451,9187564044322805768351),(1454,132506990485703),(1458,96768432914478),(1460,7084265865370938335296),(1462,828762948495466634),(1464,132504104607790),(1465,7870515857365382719099762832277538),(1466,8560329705972183711912),(1468,127005875232903),(1471,34758831188952601950732314),(1472,1589803657770450986),(1475,1441220604597854264),(1477,1441220604597854256),(1479,74960116147105199498666038),(1481,8597218666330316988586),(1483,7084346957107501006992),(1488,15436054575),(1489,1121515068766748853),(1491,1679558),(1499,126458401571018),(1501,972895731307503763),(1506,117269494144196338226946082),(1507,4611978784841981575194),(1510,1441187618846318617),(1511,2398346971400487747601),(1512,13758750865),(1513,819754099772031030),(1518,37782289463144991978414094),(1519,1085458779393343534),(1521,8264825944946160115767),(1525,7158124910807975280774),(1526,118209245339783),(1531,127008761372838),(1532,8523413693779313803398),(1533,8486326528305781686406),(1535,111829918476942290041921591),(1536,104576326557677776622018591),(1537,11437499272096421175334),(1539,1585333595798208599),(1540,127558852731046),(1544,11806479192865622056977),(1546,963870386017198219),(1548,7158165463547197513866),(1549,1008893737973841936),(1552,1049465171376980102),(1553,1035947225669755014),(1554,136905372827849),(1558,2398324453952106733582),(1559,131954280759343),(1568,810742502202261534),(1571,37783396492986989851140125),(1572,37783396492986990186684445),(1573,968389381022015641),(1574,4464634536726975152184),(1578,96218878623886),(1579,10469777501),(1580,131956428898362),(1588,13288857646),(1592,16711868617),(1593,13557293102),(1597,14832705692),(1601,129757808771242),(1602,34760196392146838867107869),(1604,1121528814205984944),(1610,86867928915998),(1611,1121523315976298665),(1612,131951998918686),(1615,9150548930945954291766),(1619,74961887183172657987985472),(1620,1008923974476701785),(1621,1117015863091470423),(1622,128106460790951),(1625,1117015867252736089),(1636,12765664862997775466522),(1637,111612242813070),(1641,93469629595694),(1644,136905372786883),(1645,7084369463005371957271),(1646,7084234324780115484736),(1649,100617059295383),(1653,1012665177679242374300435759121),(1655,2398324453952576544793),(1667,792729751416569992),(1676,131949516464240),(1680,123155906273310),(1682,103367622207080622914215958),(1689,136904768422068),(1690,309519770017737215012013072406),(1692,11437499272096421175318),(1701,12618009843414642122777),(1708,1008905284121591904),(1711,963857191876902935),(1717,94911671369464737698267180),(1720,126458870366255),(1725,1121530462130839705),(1737,1121530462734844057),(1740,79171347521552),(1757,27381252195),(1764,4612095881731566329887),(1766,1121528813870317752),(1767,963870381855465495),(1773,6714907609245273153567),(1775,126454440779806),(1777,113643491624268673533354039),(1778,1121515068766724249),(1780,111829881506892948957519927),(1782,126456722620463),(1785,12618550336945597931607),(1788,157240766988302),(1790,1080944184179867695),(1791,131956428505135),(1793,98967590600794),(1797,1116976278793887833),(1798,1116978477548707933),(1815,8321753115),(1822,15503909059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360619 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be3a68b350ec5 0x32a05ec23f0a71 0x28c05640a5814a 0x1654067c05b015b) (w 0x65c1e3883f08fa 0x233a069c48f0322 0x2b402d85950042 0x6440cb859908fa)) (q (w 0x123c06982bf014a 0xd40c8819700da 0xafc01040a5805e 0x16c2ca88cf107e) (w 0x1ff40208209015a 0x65c03685990072 0xbe01780350322 0x34e3ac810109f5))) (q (q (w 0x3e63b982eb1149 0x1bc08089031a95 0x263c4b880f90042 0x1b0433286730e3e) (w 0xafc62b850d01a2 0x29401780cb01a6 0x6440cb806d0b32 0x24ea010c003006a)) (q (w 0x15d42dd8a650862 0x1c8c3c28bf90a26 0x10462b850d0d82 0x65c01c83c90112) (w 0xbe00185290322 0x3443328c8500f1 0xbc0658cb3014e 0x14a40cb80bb057e)))) (q (q (q (w 0x6440108c570006 0x142c25f402f806a 0x19a4644838f054a 0x1cc5ba85750ad6) (w 0xbc2ab865f0dbe 0x1b401081970072 0xa844cf4021806a 0xd60448cb2805f)) (q (w 0x20e4020c5a3112d 0x22c400188b30f16 0x8245888a5c80df 0xa4c056834b1456) (w 0x1bc2ca805b0542 0x64445581970072 0x1772037c0050f5a 0xafc2df8c03048a))) (q (q (w 0x20e402088b080f3 0x1cc06540418006 0x225c4f5823d086e 0xc15f88b30082) (w 0x20e40c8878b00de 0x1403680210f5a 0x21142ac88da8043 0x1dd42d180028083)) (q (w 0x1e8401087ab0356 0x67c00287b90f76 0xdc3d9406d8042 0x16a01bc19f000a) (w 0x8c402d406f846a 0x2960fe805a8113 0x16a053c1ff00b5 0x28c02d409b8136))))) (q (q (q (q (w 0x2b614a805a8147 0x16a05dc25b040d 0x23cc02d40d19446 0x45e5e8805a81a7) (w 0x2fea090ca4300b5 0x2fb402d413384b6 0x5165f5805a8287 0x16a0a9cc5500b5)) (q (w 0x8cc02d415b8742 0x5f64d5805a82f3 0x16a0bfcb6d00b5 0x272402d41839a0e) (w 0x66e587805a830f 0x16a0d1cccb00b5 0x96c5cb41ad992e 0x6c623a805a835f))) (q (q (w 0x16a0d9cb9300b5 0x46402d41b796ae 0x70e671805a8233 0x16a0e7ca6f00b5) (w 0x3b402d40918122 0x77e10a805a81db 0x16a0f0c22100b5 0x97402d41e387ce)) (q (w 0x79e3c2805a83cb 0x16a04bc09700b5 0x93c02d41eb8d42 0x69e0d3805a83eb) (w 0x16a0fec2c100b5 0x284402d41ff861a 0x81612d82048407 0x16a04ac09500b5)))) (q (q (q (w 0x4402d40838106 0x81e109805a8023 0x16a017c02f00b5 0x71c02d420f843e) (w 0x386070805a838f 0x16a109c27700b5 0xf402d4215856a 0x866154805a807b)) (q (w 0x72a02dc56300b5 0x2ffa006c00d0026 0x37a40014013942e 0x32b42d541cb8a26) (w 0x2dc40f184210ae2 0x16544b180cf005e 0x64401c8825057a 0x30c026402f832e))) (q (q (w 0xbc2948003074a 0x65c3ab87c10086 0x1df440f881d09d2 0xe4002879f0322) (w 0xe9402640218042 0x1eea017c48f0932 0x13421b87750066 0x1ecc0fc87ab0356)) (q (w 0x1ed40018591057e 0x8400280390f42 0xda061c021033e 0x84061806d096e) (w 0x67c3cf40379406 0xdc01c8021000a 0x1400c8564800b 0xde0b281d28043)))))) (q (q (q (q (q (w 0x1eec1b48d21140d 0x1e8c3d08039942e 0x1400c82f311fe 0x2042061c00300db) (w 0xac02640cf800a 0x145c08c897f131e 0xb5c1c2814f0cf2 0x28f20b2c31b05e6)) (q (w 0x19e41c4827b1436 0x59c0f680f68323 0x25fc10c89431a72 0x6c0b283650322) (w 0xc6c2c88051110a 0x6e23680a3057e 0x6340a7810905ad 0x134474811d02fa))) (q (q (w 0x6c46483f30b42 0x11b44e28973012e 0x30c1798005112a 0x53c0be401b8636) (w 0x146f640f781e6 0xc00d80ce823b 0x2924403401b94b2 0x168c3c0818d0eb6)) (q (w 0xc27382f30b7e 0x217c42880c3109e 0x11da0b2c005105e 0x1d2c2e085e1084a) (w 0x6340c787371c16 0xdb41b283630e0e 0x5f40a782d70432 0xc6c17980050736)))) (q (q (q (w 0x211c15f87f10146 0x9bc07b82d682cf 0x3de18d8797139a 0x314080843f180d) (w 0x89c07b818d0ee6 0xc6c1798167009a 0xc46788470146 0xbcc061809702ca)) (q (w 0xc0028134818b 0x4d606281650036 0x16fc03c831d1139 0x1c8c38c88f70006) (w 0x19e433d867d12fe 0x4d40b3c9af06d2 0x3160b2831b018a 0x3145d081670f9d))) (q (q (w 0xb52062c1650636 0xb64090817d0452 0x13c60d41358286 0x6343c589eb05be) (w 0x2bfa0b3c8971072 0x1d9465480dd0a62 0x25f409a804d02ce 0x25fc3358595012e)) (q (w 0x26bc1b486790cf6 0x31441c88ab1166 0x30c17981650636 0xc0a78654818b) (w 0xe1433c866b02fa 0x131442e88db06d2 0x90c33940dd812e 0x1e5470686550a86))))) (q (q (q (q (w 0xc0be818d029e 0x236c1b488c10fda 0x3745128097098a 0x30c42288b1009a) (w 0x14062885d05e6 0x53c70681e4826b 0x4d4051817d031a 0x13426280dd144a)) (q (w 0x25c46d884506d2 0x30c062885d1162 0x40a06ec00505e6 0x10140c6853905c2) (w 0x17d41ed84911956 0x1b1c45183570716 0x19ec33f866b0e32 0xda445883850cf2))) (q (q (w 0x33ac2e9410391b6 0x13c33d84251716 0x6543a488a305c2 0x22c40c687951c1a) (w 0x236c1b488c10fda 0x383417081e4826b 0xc4c09a80a3031a 0x3740818a25062e)) (q (w 0x22c400d85990186 0x217446d884506d2 0x23342ca8005018a 0x1e4001401b818a) (w 0x19f44bf872311ee 0x1e843dd89af0cf2 0x6447f87a30f66 0x13a061c2f3000a)))) (q (q (q (w 0x1d0c3c7886109e2 0x4b40b7404f919e 0xac028804d110a 0x6640ce804f0b22) (w 0x19ec4bf898f12e6 0x64c50687ff0cf2 0x225440880970146 0xae179800508da)) (q (w 0x1f442bf8b5d05dd 0x64c42783f10f02 0x217c051841d18d2 0xa027c005105e) (w 0x64c506886f0cea 0x9ec1c4867b0e32 0xbcc42380a303be 0x3dc00140c58636))) (q (q (w 0x196c03c886081bb 0x1c8c4bf831b0006 0x1ffc33e88f70cf2 0x3140c98a0d01ba) (w 0x6c061802b009e 0x20fc430865a8057 0xc002859510ae 0xac2ca88cf0326)) (q (w 0x2964015c0c30036 0x228c0338794809f 0x31cc0c983f100f3 0x211400d88db10ba) (w 0xac00280190f72 0xac4668595009e 0xae43085428037 0x241c027c5a50a85))))))) (q (q (q (q (q (q (w 0x1440883690b22 0x20442b2804b13c2 0x2a22025c895000a 0x139c061c5a50b3a) (w 0x5f2062c591119e 0x19e4079866b1126 0x3761b48b87126e 0x1db40c6816d0231)) (q (w 0x14444280dd0632 0x20444b980c511aa 0x22540258097138a 0x31623682f3000a) (w 0xebc09383b507b1 0x12e44f48c7103d6 0x49e0cc87588207 0x7c4015412d8632))) (q (q (w 0xcc3c8402b8b22 0x10dc0ce802b11aa 0x1340c9897306da 0x6c06280050206) (w 0x12c1798097019e 0xc2368895057e 0x12e1e581d68057 0x382062c4b50f8e)) (q (w 0x33e1fb809b00de 0x8240dd827917bd 0x2d406281b90c22 0x1441982f30612) (w 0xfd44ab85ac818b 0x33c06240e18b0e 0x165407082f3041a 0x31600d802b107e)))) (q (q (q (w 0x6fc1a482410e65 0xfc45aa8031077e 0x1f1405a80ef0606 0xc641f88331076) (w 0x6e41a3822d0c29 0xecc0b0815d0062 0xf1c2488637081a 0x146c2738437091e)) (q (w 0x314026810d106e 0x211c3d0859501c2 0xac1798839107e 0x12c4bd40318036) (w 0xc6413240c5896a 0x1eec0628e2f0ee6 0x1f2a062c00510be 0x19e41c6401f803e))) (q (q (w 0x11043b1866b09ce 0x2a52077c2d30eca 0x962081c5390cd6 0x1f643ee836900fe) (w 0x12c00f81450d7e 0x2ccc088401f896a 0x2adc38c86c10622 0x1dec07d863311c2)) (q (w 0x213c1a1875b09ce 0x3bc002885310a2 0x1014081404b857e 0x68456186790952) (w 0x1d3c1b48319070a 0x1e8c3d68c950f56 0x1124062801f0096 0x5c1068309016a))))) (q (q (q (q (w 0xc415f8599000a 0x33c00d802b01c2 0x10dc246401785e6 0x1eec46788a51c5e) (w 0x34d4427404b857e 0x25dc0e240c590a2 0x43406240ef925e 0x174420940fb8f46)) (q (w 0x1d8c1a985e90bd6 0x5d40d34111875a 0xd4c088820a826b 0x3bc3b188670223) (w 0x43416989370622 0x1c5c0324165857e 0x19cc33586c70cf2 0x10a421280bc80cb))) (q (q (w 0x15413d87291512 0x8a42cc80ed0366 0xd4c17b86aa80ab 0x15205ec04d091e) (w 0xecc4d280b50892 0x1eac0328359017a 0x5943d387ad1a42 0x12c07d8369026a)) (q (w 0x140708017009a 0xafc00d802b05e6 0xb8c42b40178062 0xc400b804b8b2a) (w 0x270c6344017800a 0x44c0f540319622 0x634018817d0232 0xf1c080851a8063)))) (q (q (q (w 0x20e4179804d0eb2 0xc6408082fa80ab 0x2f607c87730d5e 0xdb43cb87f50679) (w 0x229421b80bd031a 0xafc002885f1166 0x336c24c86aa81db 0x3e63c0818d0eb6)) (q (w 0x1e2c06e818d17c5 0x2eec05a411390a2 0x50c106830903d6 0x3b4423411987ba) (w 0xd4c1d9803081db 0xc608c83dd00aa 0xc4418c81110e49 0x4461ee884f01ba))) (q (q (w 0x53c11480d102f9 0x1941b48a4706b2 0x28c17984e701f2 0x44c15f84370066) (w 0xafc08884370066 0x46402680ed0062 0x1404b80e1026a 0x5c00d802b05e6)) (q (w 0x10142e28122802f 0x8ac4b689151512 0x139c032835904be 0x233c44e82bf06d2) (w 0x165441f88571156 0xac2cc8005002e 0x25200bc0030036 0x43410e40318546)))))) (q (q (q (q (q (w 0x3c2032c7a3109e 0x31c339810d0c16 0x2563828c7b148e 0x1441780a9106d) (w 0x3cc54d409785ce 0xafc04a8ab7009a 0x117c2f48311012e 0x2d41b682e708d2)) (q (w 0xbcc1d980c700c2 0x38415985110b32 0x6c01580171406 0x2c440a34095800a) (w 0x4644e140978e16 0x64c6348c7b012e 0x144417980cf012a 0x6c50180e10566))) (q (q (w 0x6e001802b002e 0xae002804b0f9d 0x98c5bf404b8036 0x21843b585430632) (w 0x1f3c0cc859510ae 0x14025819306da 0x5e00180170036 0x6e18c8101126d)) (q (w 0x1522025c5f90709 0x17c4174095821a 0x125c310405f800a 0x1882054c7b90f5a) (w 0x3461d2848f03ce 0x6345248cdb087d 0x213c24b83c10ea6 0xbcc3e4885d10a2)))) (q (q (q (w 0x173445140f18146 0x46660a81f48227 0x5a40be80f303e5 0x4640f5818f00a2) (w 0x1340c68a491966 0x225a048c09105e6 0xd9c02741138226 0x167c19b879505c2)) (q (w 0x29a41f98794809f 0x44c21b804f0666 0x193a027c2f3009a 0x13c458878b05be) (w 0x13405480f10122 0x5c005805f0a52 0xbcc068800505e6 0x13e00280170016))) (q (q (w 0x13c00b800f03f1 0x4c4fa89ae80bf 0xbcc02687ab0f76 0x2c3d087a30f72) (w 0x4e02f8005002e 0x2463bf8217108d 0x2114009804f0326 0x26d2054c005105e)) (q (w 0x1e0424f884f027e 0x64c158875b19b6 0xbcc026885d0332 0x3c63548d2481a3) (w 0x37446d80dd01ed 0xcc46d40f78326 0x228c21b818d1116 0x34407b8a250636))))) (q (q (q (q (w 0x1400980a9057e 0xbcc02f804d009e 0x1ee42a080388027 0x1ac639403985e6) (w 0xe601c87a2809f 0x114c25684090205 0x13cc3df8a070cf2 0x1eec50b89af06d2)) (q (w 0x1ee42cc81a50e9e 0x7446b5405f857e 0x36c324864d017e 0x19ac4a1802700d7) (w 0x19e40ab815512fe 0xd9c37a826f05ae 0x1ee4294805f0eea 0x1e8c01c82bf0f32))) (q (q (w 0xbcc3dc85410f42 0x4c00280170016 0x17e27388368073 0x2a641c818d05f2) (w 0x2a41b686010efd 0x20bc16e88470b7e 0x141798839108a 0x12cc273884e8153)) (q (w 0x79c42f804d0b7e 0x63452440bf85e6 0x2fe42e82f3017e 0x79c42f80490099) (w 0x217442880bf0f02 0x2a4002801705e6 0x63405e40498072 0xc6c15f849709e6)))) (q (q (q (w 0x3462b484f2817f 0x13405f88b3135e 0xc6c15f82f303ce 0x9c060806a817f) (w 0x300c69c80590382 0xb5c33c897f0cd6 0x2fc1b680278ffe 0x1400b85290636)) (q (w 0x12401c80a9057e 0x31a41ca82ce80d7 0x1094214864518e6 0x37451281950e92) (w 0x1ac46088b111b6 0x5c29480a90092 0x4e01c80130b32 0x24400981930071))) (q (q (w 0x1260028845105e 0x5dc452810101e1 0x217c2d1884e80d7 0xc6c01340918f02) (w 0x5c294836d0122 0x4c0248193057e 0x102013c0050072 0x19ec33589710e32)) (q (w 0x1e541b383850cf2 0x124013885d0326 0x10600280390026 0x10c421b842d0099) (w 0x10451288a30066 0x9c42e879511b6 0xbcc02482bf0326 0x4e0098039000a)))))))) (q (q (q (q (q (q (q (w 0x4c013c5931081 0x1461780128073 0x107c04c895a8083 0x2c64c80510792) (w 0x4c2c98005002e 0x378c0f48a528093 0x23dc4a184730396 0x19f44bf898f0e46)) (q (w 0x98c19640918cf2 0xd8c5e286830a2a 0x10dc04887ff0712 0x24618d82bf0a52) (w 0x1240268337113e 0x164c3f288b9115a 0xe400b801305e6 0x1260098abd0082))) (q (q (w 0x13446a80d10a8d 0xbcc18d859303f2 0xafc00280170026 0x2af402080490072) (w 0x2dc4a340398026 0xda434086670c1a 0x199c39180868083 0xdac1b786cb0d82)) (q (w 0x213c2df843d0716 0x214c3e4852910be 0x4c428859f057e 0x1400b885d105e) (w 0x1e040d2875a8093 0x16fc42783cf0706 0x1240fc804d10be 0xbcc417885d057e)))) (q (q (q (w 0x3132024c005002e 0x5c442385bf00be 0x1442282dd1072 0x16ec1cd87ee80bf) (w 0x27cc33c872308aa 0x21c49a874a810f 0x62c247851309e6 0xafc17983a50792)) (q (w 0x24445240878636 0x22cc3f888c5044e 0x2872048c2f3009a 0x24dc02084710dfe) (w 0x21c026809109e6 0xafc00b82f30636 0x2e02036c01300da 0x228c59b838b04be))) (q (q (w 0x21e1b483a5091e 0x1bfc33580590039 0x24dc0208679020e 0x761b482bf170e) (w 0x18145e285831511 0x1b5436b8683049a 0x1c5c2278b8a8083 0x17437f87230d02)) (q (w 0xc5c18980410a2a 0xf042488495003a 0x21c02688a306ae 0x1fb446088b111b6) (w 0xbcc02f82bf00da 0x4c02480170a52 0x211c17881268083 0x7e40268837086e))))) (q (q (q (q (w 0x5c00582f30f42 0xb5a005c041000a 0x14035836d0fea 0xda407a40598636) (w 0x7e402680590b7e 0x5c179831b0016 0x2e02080490072 0xcc3b881a50f29)) (q (w 0x228c46d84370036 0x211415f81f9009a 0xbcc02480410016 0x7bc17f400b802e) (w 0x8140054039821e 0xc00b82f30026 0x1c5c22783868017 0x8ac01b40138cf2))) (q (q (w 0x19ac01c835906b6 0x37cc1a7403992fe 0x15741cc40418916 0xb143e683868093) (w 0x125424884230b4a 0x1a0427381d90782 0x10dc26c86bb00b3 0x20e4423883709ce)) (q (w 0x1f1441d882f1082 0x17600b8529000a 0x229202fc0fb10bd 0x57a01fc7bb007e) (w 0x1bfc2dd84390b4a 0x373c0258381062e 0x227c44c87ab0fae 0xda415f82f3009a)))) (q (q (q (w 0x1ed42d2835080d7 0x14a403580ef0396 0x144c15f82f3009a 0x13402f803f06d2) (w 0x1b628982bf05e6 0x10340b084230d2d 0x1242f44087821a 0x10430a83470bd6)) (q (w 0x10dc329875906a6 0x20e441b8505009a 0x5c00582f31066 0x12671e85048083) (w 0xe8c1cf800d0af9 0x10402c86ae801b 0x210441c8847106e 0x143e2883b105e))) (q (q (w 0x2c024804d0a52 0x109a020c2f3002e 0x1eec452810d086e 0x380c1a98de480b3) (w 0x167430740918ec6 0x10dc07787b51a42 0x1641b4801b0122 0x34005800500be)) (q (w 0x5ca04cc2bf0b1e 0xef401d80af0292 0x63c0ca841f13d6 0x334c240827b056e) (w 0x2bbc05a80990146 0xfc42ba857b035a 0x2c024804d001a 0x1400b858f05e6)))))) (q (q (q (q (q (w 0x6c048403b8082 0xd4c6bd4091914a 0x2a605e88b28133 0x2a400d80ef0e9d) (w 0xeec2e880910132 0x6b4577857d016a 0x163c006806d00be 0xafc1798049009a)) (q (w 0x104002800b18e6 0x5a006c0170076 0xa246dd403b923a 0x226445287d700d6) (w 0x106179804d113e 0x231446a80850e95 0xb4402080ef0fe2 0x17c0d682b702b6))) (q (q (w 0x28dc01d804d00da 0x5c29482f3000a 0xafc1fa800b0bae 0x1ae006811718b2) (w 0x3e2036c3f518e5 0x1aa048c85116d2 0x1ed2006c00d00da 0x216446a889f1b92)) (q (w 0x14013806b8b26 0xc5c01c801280db 0x124400e84950626 0x139c1b482bf0782) (w 0x26e404f8a268027 0x235444f8013009a 0x1f9445c885900a2 0x37fc03680270b26)))) (q (q (q (w 0x5c29482f3000a 0xc02006c00d003b 0x1541a98dcd069e 0x3466c80730c36) (w 0x245a01cc0170016 0xfc0b280559a42 0x17c32286910a2a 0x186c2cc8529000a)) (q (w 0x2c039804d19b2 0xafc1798017001a 0x2740ed40998072 0x24406e83691716) (w 0x1c8c340860d0e2e 0x1a4428a8de90dfe 0x44421b80330c8a 0xe415f809901da))) (q (q (w 0x186c2cc8529000a 0x2c039804d19b2 0x2461798017001a 0x12fa04cc4e7122d) (w 0xd4c6e6834f068e 0x2a442f409d99b2 0x1d6c66d8ac0813f 0x4a054c851109e)) (q (w 0x1d8c3b287670ea2 0x27404f80a90036 0x186c01c804d057e 0x14a4179800500e6) (w 0x5c005800d19b2 0xfd401d400d8122 0x212c00580170a0a 0xcc07c4013800a))))) (q (q (q (q (w 0x4c026805f086e 0x217c42782bf09ce 0xbcc002882f10a2 0x125424880868027) (w 0x13421b83c100ba 0x45c24080490f42 0x20dc62c84e7015a 0x20ec4208839108e)) (q (w 0x5c29482f30f8a 0xe600680890016 0x5c1e48ba70091 0x1254059403b8016) (w 0x18940868683081a 0x1eec21b851502c6 0xafc46288a5007e 0x12c1898040807f))) (q (q (w 0xbcc02682bf01de 0xf7c489404186d2 0x34294803f0082 0xe400982f3009a) (w 0x1eb201fc0170076 0x14a401f88b30082 0xec01c8013002e 0x25fc071817c807f)) (q (w 0x2e2c2a18679029e 0x334c1b4827b03d2 0xfc05180ed0902 0xe415f803b009a) (w 0x3417980890026 0x5c0058863003a 0x19743bf400d801a 0x1d646c981a50b7a)))) (q (q (q (w 0x20bc00583110632 0x5743134013800a 0x23844c7818108f6 0xe2401180810cf2) (w 0x2c4677849d185a 0x6943998759051e 0x43400984850352 0x20bc41d87c50a52)) (q (w 0x20dc21b8847000a 0x2c006852f009a 0x20ba009c2f3002e 0x294200ec005025a) (w 0x741c2867b0e32 0x1e840c9836d10de 0x20bc42088470026 0x17f2009c00d000a))) (q (q (w 0x8ec27584ed01aa 0x19421b86250686 0x214c42f884f0f46 0x14bc0268529000a) (w 0xbcc00b800b001a 0x34c3a5401d857e 0x16404283f10047 0x231446a88a50f76)) (q (w 0x14bc02685d70fe2 0xbcc00b800b001a 0x1d8a01cc013003a 0xee07780950192) (w 0x10dc0d280330ee9 0x6c01d87ab0e9e 0x14bc026801d0072 0xbcc00b800b001a))))))) (q (q (q (q (q (q (w 0x1e0200ec013057e 0x217c42789d30066 0xa3c0d180228067 0x23543fa854304f6) (w 0x1d8c02b874c8047 0xcc011801b0332 0x74051819306da 0x1340028013057e)) (q (w 0x5c005800d0a5e 0x14035401b85e6 0x1da00ec0130036 0xafc00e81930b26) (w 0x14bc026801b0026 0xbcc00b800b001a 0x6e66c84b68027 0x3400580170026))) (q (q (w 0x6450b400b8006 0xda4266400d800a 0x13dc06140138f76 0x21445888ca6802f) (w 0x14ec4e2401d800a 0x2c15e40239622 0x54c26181fe8067 0x5a40f580a5011a)) (q (w 0x5f40518005031e 0x70c0be80230073 0x642b2819b0066 0x7d401c4023800a) (w 0x80408f81ce8073 0x16a401dc31105b6 0x1ee43d387a30f5a 0x64005879f0f6a)))) (q (q (q (w 0x207201fc023000a 0xe94026882d0c32 0x204c40f882b0086 0x83a020c00b000a) (w 0x28c02080498386 0x8e0018023007e 0xc2c04482cb0775 0x9ec18880f316ca)) (q (w 0x1fc5c58b8702a2 0xda4273825900d2 0x20444f18973110a 0x1d40028565112a) (w 0xcc011819b040e 0x440de403f938a 0x66c0bf8341066a 0x28c01981c30072))) (q (q (w 0xc0118005007e 0x20c43687dc8023 0x2e2a01cc09b04f2 0x20b427385a500d2) (w 0x209c40f879f103a 0x2c00288151026 0x92c19a81c6807f 0x81c0c38a3d00de)) (q (w 0x357a025c0a713ae 0xa3c4ed80f300c6 0x15e42087a10e66 0x22c60481290a7d) (w 0x275c03a80ab17ee 0x16c2b04059814e 0x224573827b13b6 0x40538039002a))))) (q (q (q (q (w 0x1640658a3700fe 0xc441a0833500ae 0x1fc13c809b038e 0x81c00080750096) (w 0x4401f80a713ae 0x6343ab40158046 0x5c1e0877d005e 0x14a440e882d09ce)) (q (w 0x204c413881f0f82 0x32c0058005102a 0x5e008801503ce 0x28c00b80750095) (w 0xc0118011002a 0x31c44ee83ae8023 0x25c460040158972 0xe242b289730cf2))) (q (q (w 0x30842f583111022 0xfd40d182b304f6 0x54065841d07e2 0x141388145112a) (w 0x84008819b0406 0x106c05040158066 0x20444b989e303e2 0x22140388279000a)) (q (w 0x66c00a807f112a 0x159400880330406 0x248c09b40158006 0x7c439c86ba802f) (w 0x7ac1f880711992 0x5c065819b083a 0x20444b9810915e6 0x64c1018005112a)))) (q (q (q (w 0x53c008819d0146 0x5401981c302fa 0x7545ee40158006 0x10dc0ac83aa802f) (w 0xc021881d105a 0x205400a81f90196 0x1df440c8813000a 0x860058011058e)) (q (w 0x1eac00984370fcd 0x343d082130a26 0x1400c80030276 0x440fc80cb0002) (w 0x5401080a713ae 0x61449e85608027 0x1d2c14780cc8047 0xbe37a8b870712))) (q (q (w 0xce05389d700c1 0x94c01984170565 0x2243ba8ae704a2 0x31c3d58c41166a) (w 0x25c438c8df90046 0x19e433d88e10cd6 0xd0419a8057005e 0x9e404d81c70622)) (q (w 0xc025820700fe 0x42848013005a 0x440fc80cb0406 0x5401080a713ae) (w 0x4e05180488023 0x4601080150022 0x7943ab813d170d 0x544273801f00d2)))))) (q (q (q (q (q (w 0x83440e87a9016a 0x1e7c00c882d06d2 0x205440988190022 0x56005881f000a) (w 0xd244b8871716e5 0x42c0408a5b00d2 0x96421b84e7020a 0x54065881d00a6)) (q (w 0xc439888210f82 0x1e7c070882d06d2 0x1440a88130022 0x56067800b103e) (w 0x5403f82591039 0x204c3cf882d06d2 0x2c40f8005102a 0xfc41e840158006))) (q (q (w 0xd1c2e880670c72 0x2f4c40e8c7b0a0e 0x20b44098815026a 0x6d43be85110372) (w 0xc407088190566 0x44002879f0032 0x560058015058e 0x2e3c4b8804502f9)) (q (w 0x19d44af804d0e2e 0xda4021882b0c32 0x2c00288151026 0x6dc0f0401f89ce) (w 0x44273801f134a 0x204c1b480430146 0x7e0058005102a 0x107404b857b0241)))) (q (q (q (w 0x4d400f881f058e 0x28c001882d103a 0x56008800b002a 0x1440a803d0021) (w 0x7e00a800b1026 0xe940cc8c9f0aa9 0xc41680430082 0x7c00c882b0f3e)) (q (w 0x1440a8011002a 0x1eaa00ac00b1026 0x32c24b87bb09ea 0x1e643dc8015042a) (w 0x31ea00fc0050032 0x31c50382db034a 0x341b480df09c2 0x1e8400f87ad0f76))) (q (q (w 0x1400c87b90f46 0x2e8c05a401f8022 0x1a62010c20d0612 0x1f1c1f882e9078e) (w 0x32c0cd841d086e 0x1d40d883350042 0x139c419820701c2 0x544238011106e)) (q (w 0xc244ee80b4805b 0xba430a402f841a 0x15bc34c82cd078e 0x211c41b84e707e2) (w 0x2edc1d983d08063 0xbc06584370062 0x20dc016809b0f8e 0x38403a88331072))))) (q (q (q (q (w 0x54008801f040e 0x17ac23380b4805b 0x15bc6108c250bce 0x6c419a8021083a) (w 0x86070807504e2 0x7244bd80170fb1 0xbc0bc87cb039a 0x5e04d807f00ea)) (q (w 0x220c3d381dd10cd 0x1400b40319096 0x53200bc0150022 0x34cc2ea822501d2) (w 0xd4c56682e9022a 0xa1c09c40338682 0x25745e6850d0516 0x12644c486790d82))) (q (q (w 0x1d8c31a88e101fa 0x22941b480330046 0x226442787d90e7a 0xcc3b940238fae) (w 0x1de424c84e712f6 0x8c0b184370b9e 0xc8c01b402380ea 0x2ac4145828701fe)) (q (w 0x126459b86ab0342 0x5e421b80330e9e 0x1eec3d58d210e52 0x8c3d187990f5e) (w 0x1401880170196 0x9e403f80e100ea 0x7c10380210136 0x8e0168011002a)))) (q (q (q (w 0x2d0424e849303ed 0xcc0658765086e 0x1eb43ee8897002e 0x14016802310d6) (w 0x9e403f80e100ea 0x7c10380210136 0x2d200bc011002a 0xecc288806107da)) (q (w 0x9e400b8a030566 0x7c07082070042 0x5e00a8011000a 0x6f403e82a30305) (w 0x5a4187821b14ee 0x5fc0f580d7096a 0x101c1e180b502fa 0x4c41ee80a30386))) (q (q (w 0x7e0e1817d009e 0x211441c8025106d 0x22cc54588968047 0x1e446d40259162) (w 0xfc400e8025008e 0x440f5841d02d2 0x70c0be804f0146 0x5400b80230196)) (q (w 0x2f1c21588a4803b 0x9ec0c682291966 0x2345888b3b19a6 0x8c00e8009014a) (w 0x13c0a780a30196 0x5400b81c302fa 0x312c2698488803b 0x5fc1e180d9076a))))))))) (q (q (q (q (q (q (w 0x4c4203822f003e 0x440058005003a 0x70c0be804f0146 0x5ea00ec015002e) (w 0x5ac61189c30762 0x80c20e8c6907ea 0x540e1817d003a 0x8200ec0170146)) (q (w 0x5c051801d040e 0x5e00180150022 0x123c27085111a41 0x1eec1b484f3140e) (w 0x1ee43d0800d0076 0x6405389d70002 0x4c00a8017000a 0x1162000c017002a))) (q (q (w 0x7f410384bf02ea 0x5400b80110002 0x3623680018006 0x25042d380d70265) (w 0x377c0004011825e 0x5600280190027 0x5e000800b0171 0x1daa00ec11d0001)) (q (w 0x13840cc8a070656 0x233c1b485bf01be 0x233402388ab0006 0x340008595107e) (w 0x7e00e8015002e 0x2c42010c7cf0001 0x10bc59b402d8326 0x25c44e88cf031e)))) (q (q (q (w 0x165446688ab092e 0x2cec06580010042 0xb40048007099e 0x7c00b812b028e) (w 0x32540724007802a 0x1eb42cf87b70f76 0x1c3dc87a10f46 0x1dd2004c0050032)) (q (w 0x15546238801034a 0x32c3d584370f76 0x164c3da87a703f2 0x1ee43d087a30f6e) (w 0x1400c8001000e 0x164c00040098012 0x17ea00ac00b104e 0x39c0654019800a))) (q (q (w 0x167c3e08043074a 0x7e005882b000e 0x9f412f82110d95 0x20b41b48b370716) (w 0x2054000801f103a 0x167c4108813000a 0x207c005882b000e 0xc1c2c6401f8016)) (q (w 0x31340978aab0622 0x213c27a84e70196 0x143e4885f0b7e 0x86003859f0012) (w 0xd5403d875d01d5 0x52c28081bd14ee 0xc1c06c81fb174e 0x140c2dc858d1452))))) (q (q (q (q (w 0xf241d2812f1556 0xb60048007000a 0x19e4345898f0051 0xcac1c484290482) (w 0x6346cc87730502 0x10dc27189eb031e 0x1fc446288a50782 0x32c00485290002)) (q (w 0x84003859f005a 0x6343c44029803e 0xda413086190ce2 0x8c06580050052) (w 0x1c2cf8009005a 0x1d92010c01f0042 0xda42df818d0282 0x8442880251166))) (q (q (w 0xb401180cb000a 0x2a02010c01f0012 0x46c0c6828505c2 0x10dc1b483c1006a) (w 0x1fb445888db1362 0x8c01088a310ba 0x14a4002802d0196 0xc003801f0012)) (q (w 0x20b464f84f2803f 0x205400481990562 0x7c0fc8813000a 0xc0058819000e) (w 0x8e0cc876c8043 0xda4195849f1301 0x164c46a8d190046 0x7e406580270032)))) (q (q (q (w 0x1c00f8001001e 0x1352007c0210012 0x2c9200cc0090332 0x20bc42380190e82) (w 0x1e0200cc01f000a 0x213c42f89d3188e 0x1d8c624874c8043 0x110c45240238ee6)) (q (w 0x2b3c2aa898f0ade 0x8c195849f0cde 0x64c1b680190042 0x280c0fc80cb0332) (w 0x7c0048005001e 0xdda007c003000e 0x64c3ca82e11502 0x228c22a86ed024a))) (q (q (w 0x32c1b4800316f2 0x211400f81f911b6 0x1c43f800510ba 0x24005800f1056) (w 0x20546ed8000800f 0x1e7c0058813000a 0x1b400040098016 0x660158000801f)) (q (w 0x20e46af83c709f5 0xa74062401f8196 0x16641a2402190be 0x1c03980cb0047) (w 0x1fc1e2841e804b 0xa9c17e895d0a16 0x1cf42d7886304f6 0xda43b180fd179e)))))) (q (q (q (q (q (w 0x7c010802507f2 0x32c2ab833b0c36 0x4501801900e6 0x140038009001e) (w 0x4e00980098006 0x4c3d180550f75 0x1c00280090f42 0x12dc00c4009801e)) (q (w 0x3c00480071406 0x1d422a8dfc8013 0x1c00480150002 0x3c2c98050801f) (w 0x2072007c0090002 0x405c882d0132 0x204c0028815000e 0x3c005881f0016))) (q (q (w 0x140398dec8017 0x4e003800f0002 0x215c1e0833b19b9 0x139c00980cb0b2a) (w 0x143e4885f109e 0x3c00580030002 0x6bc6414013800e 0xfd42c3853d0b5a)) (q (w 0x440998093005e 0x11bc039812f082a 0x2403a8001000a 0x6540194011800e) (w 0x186c27383c10aee 0x21cc3f086cf113a 0x422a8ba10b2a 0xc00880cb00ea)))) (q (q (q (w 0x1c007800b0012 0x20dc1e38246802b 0x6606587c5108e 0x380a00fc4550fb1) (w 0x494268839710c6 0x640118099003e 0x155c66c833b0c36 0x1d400980150a52)) (q (w 0x2400180110196 0x4e003800f0016 0x2cd4079873b0f15 0x263c4b8871908f6) (w 0x304433c867b0cd6 0x23c210873f077a 0x10dc32887dd07ee 0xe5c4318d58802b))) (q (q (w 0x155c00a812509a2 0x214445988971ae2 0x4406580131072 0x3c00080050006) (w 0x1c00580750012 0x1e3c379889c8007 0x165415c866b119e 0x1f3c1c285a70cf2)) (q (w 0x306420f83110312 0x2b941d980bb1386 0x441b6861b0566 0x64c000800508aa) (w 0x24501801d00ea 0xc0068007002e 0x400d80028003 0xf000e))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h95 h103 h117 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360619 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4024 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u34 Z1912 34),Z3325⟩,⟨⟨Z302,(R Z4101 u126 126),Z302,Z302⟩,Z1190,Z2205,Z3619⟩,⟨Z522,Z1370,(R (R Z2376 u109 109) u126 126),Z3848⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1617,Z2768,Z3946⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3432⟩,⟨⟨(R u103 Z345 103),(R (R Z4130 u109 109) u121 121),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1217,Z2235,Z3691⟩,⟨Z547,Z1404,(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1694 65) 98),(R u55 (R u40 Z2865 40) 55),(R Z3965 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4061 u93 93),Z159,Z159⟩,(R u18 Z1087 18),(R (R Z2111 u109 109) u121 121),Z3491⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,Z2259,Z3758⟩,⟨Z589,Z1430,Z2630,Z3910⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1769 u39 39),Z2968,Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,(R u98 Z2151 98),Z3574⟩,⟨(R Z483 u2 2),(R u82 Z1316 82),Z2329,Z3800⟩,⟨Z633,Z1500,Z2690,Z3929⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R Z3096 u59 59) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u34 Z1922 34),Z3335⟩,⟨⟨Z317,Z4116,Z317,Z317⟩,Z1197,(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),Z2435,Z3859⟩,⟨(R u80 Z755 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2783 117),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u40 Z2029 40),Z3451⟩,⟨⟨Z356,Z4134,Z356,Z356⟩,Z1225,Z2241,Z3718⟩,⟨Z554,Z1412,Z2594,Z3897⟩,⟨(R u80 Z818 80),(R u98 Z1730 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4065,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),Z2117,Z3505⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1260,Z2266,Z3763⟩,⟨(R u80 Z608 80),Z1437,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1789 103),Z2977,Z3987⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4085,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u55 Z1145 55),(R u98 Z2160 98),Z3582⟩,⟨Z489,(R u82 Z1325 82),Z2333,Z3817⟩,⟨Z645,Z1504,Z2699,Z3933⟩,⟨Z917,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4033 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z3363⟩,⟨⟨(R u103 Z333 103),(R Z4121 u121 121),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1205,Z2224,Z3642⟩,⟨Z536,Z1394,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3864⟩,⟨(R u80 Z806 80),(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2811 55) 63),Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4051 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1053 117),Z2064,Z3460⟩,⟨⟨(R u80 Z384 80),Z4139,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1229,Z2250,Z3726⟩,⟨Z558,Z1421,(R u55 Z2601 55),Z3901⟩,⟨(R u80 Z822 80),(R u98 Z1736 98),Z2922,Z3974⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4070,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1114 82),(R u34 Z2126 34),Z3540⟩,⟨⟨(R u65 Z443 65),(R Z4162 u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2271,Z3769⟩,⟨Z621,Z1441,Z2655,Z3920⟩,⟨(R u18 Z890 18),Z1796,Z3007,Z3992⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1161,Z2174,Z3594⟩,⟨Z501,Z1337,Z2339,Z3823⟩,⟨Z671,Z1510,(R u125 (R u117 Z2735 117) 125),Z3938⟩,⟨Z937,Z1852,(R (R Z3199 u61 61) u64 64),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4037,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z998 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3412⟩,⟨⟨(R u103 Z341 103),(R Z4125 u109 109),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1213,Z2230,Z3663⟩,⟨Z543,Z1400,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨(R u80 Z810 80),(R u34 (R u1 Z1668 1) 34),Z2859,Z3961⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),Z2080,Z3465⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2255,Z3739⟩,⟨Z565,Z1426,(R u55 Z2613 55),Z3905⟩,⟨(R u80 Z827 80),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4075,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u34 Z2135 34),Z3559⟩,⟨⟨(R u65 Z450 65),(R (R Z4166 u121 121) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3784⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2679,(R Z3924 u93 93)⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z3087,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z277,(R Z4097 u121 121),Z277,Z277⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z517,(R (R Z1363 u31 31) u59 59),Z2351,Z3835⟩,⟨(R Z695 u16 16),Z1538,(R u117 Z2745 117),Z3942⟩,⟨Z951,Z1905,Z3318,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4025,(R u1 Z12 1),(R u1 Z12 1)⟩,Z963,(R u40 (R u34 Z1916 34) 40),Z3327⟩,⟨⟨Z305,(R Z4102 u126 126),Z305,Z305⟩,Z1191,Z2211,Z3620⟩,⟨Z524,Z1375,(R (R Z2378 u109 109) u126 126),Z3849⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2773,Z3947⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u40 Z2025 40),Z3434⟩,⟨⟨(R u103 Z346 103),(R Z4131 u109 109),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1218,Z2236,Z3694⟩,⟨Z548,Z1406,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1695 65) 98),(R u55 Z2866 55),Z3966⟩⟩,⟨⟨⟨Z161,(R (R Z4062 u93 93) u121 121),Z161,Z161⟩,(R u18 Z1088 18),(R Z2112 u109 109),Z3493⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,Z2261,Z3759⟩,⟨(R Z590 u16 16),Z1432,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1777 103),Z2969,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4082,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u55 Z1136 55),(R u98 Z2152 98),Z3575⟩,⟨(R Z484 u2 2),(R u82 Z1319 82),Z2330,Z3810⟩,⟨Z634,Z1501,Z2691,(R Z3930 u109 109)⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),Z3117,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u34 Z1924 34),Z3337⟩,⟨⟨(R Z323 u39 39),Z4117,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),(R u40 Z2446 40),Z3860⟩,⟨(R (R Z776 u95 95) u111 111),(R u80 Z1644 80),(R u117 Z2789 117),Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u40 Z2031 40),Z3452⟩,⟨⟨(R u40 Z369 40),Z4135,(R u40 Z369 40),(R u40 Z369 40)⟩,Z1226,Z2242,Z3719⟩,⟨Z555,Z1413,(R u55 Z2595 55),Z3898⟩,⟨(R u80 Z819 80),(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z194,Z4066,Z194,Z194⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3521⟩,⟨⟨(R u1 Z426 1),(R Z4155 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,Z2267,Z3764⟩,⟨(R u80 Z610 80),Z1438,(R (R Z2646 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1790 103),Z2978,Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4086,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u55 Z1148 55),(R u98 Z2161 98),Z3589⟩,⟨Z491,(R u82 Z1329 82),Z2335,Z3818⟩,⟨Z646,Z1507,(R u125 (R u117 Z2731 117) 125),Z3934⟩,⟨Z922,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4034 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z982 18),(R u98 Z1948 98),Z3375⟩,⟨⟨(R u103 Z335 103),Z4122,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1210,Z2227,Z3644⟩,⟨Z539,Z1395,Z2488,Z3866⟩,⟨(R u80 Z807 80),Z1659,(R u63 (R u55 Z2815 55) 63),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4052 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1059 117),Z2067,Z3462⟩,⟨⟨(R u80 Z387 80),(R Z4140 u126 126),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1230,Z2252,Z3733⟩,⟨Z559,Z1423,Z2604,(R Z3902 u93 93)⟩,⟨(R u80 Z823 80),(R u98 Z1737 98),Z2932,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4071,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3546⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),Z2275,Z3771⟩,⟨Z622,Z1444,Z2656,Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z3013 u121 121) u126 126),Z3995⟩⟩,⟨⟨⟨Z262,Z4092,Z262,Z262⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3595⟩,⟨Z512,Z1341,Z2341,Z3825⟩,⟨Z678,Z1513,(R u117 Z2736 117),(R Z3939 u126 126)⟩,⟨Z940,(R (R Z1875 u39 39) u53 53),(R (R Z3200 u61 61) u64 64),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u82 Z999 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3415⟩,⟨⟨(R u103 Z342 103),(R Z4126 u109 109),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1214,Z2231,Z3665⟩,⟨Z544,Z1401,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R u80 Z811 80),(R u34 (R u1 Z1669 1) 34),(R u55 Z2860 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4057 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z2083,Z3467⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1236,Z2256,Z3741⟩,⟨Z568,Z1427,(R Z2618 u59 59),Z3907⟩,⟨(R u80 Z828 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2938 u59 59) u61 61),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4076 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u34 Z2137 34),Z3560⟩,⟨⟨(R u65 Z452 65),(R Z4167 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3793⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2680,Z3925⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1810 34) 40),(R (R Z3092 u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4098 u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),Z2355,Z3837⟩,⟨(R u80 Z701 80),Z1540,(R u125 (R u117 Z2746 117) 125),Z3943⟩,⟨Z952,(R u40 (R u34 Z1906 34) 40),Z3319,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u40 (R u34 Z1917 34) 40),Z3328⟩,⟨⟨Z308,(R Z4114 u109 109),Z308,Z308⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z525,Z1381,(R (R Z2379 u109 109) u126 126),Z3854⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2776 u53 53),Z3948⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u40 Z2026 40),Z3437⟩,⟨⟨Z347,(R (R Z4132 u109 109) u126 126),Z347,Z347⟩,Z1223,Z2239,Z3697⟩,⟨Z550,Z1407,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R u80 Z816 80),(R u34 Z1719 34),(R u55 (R u40 Z2869 40) 55),Z3967⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4063 u93 93),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1089 18),(R (R Z2115 u109 109) u121 121),Z3495⟩,⟨⟨(R u1 Z421 1),(R Z4151 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2262,Z3760⟩,⟨(R Z591 u16 16),Z1433,(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1778 103),Z2971,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u55 Z1139 55),(R u98 Z2154 98),Z3578⟩,⟨Z486,(R u82 Z1322 82),Z2331,Z3813⟩,⟨Z637,Z1502,Z2696,Z3931⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),(R u98 Z1936 98),Z3339⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,Z1200,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u80 Z804 80),(R u80 Z1646 80),Z2795,Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4049 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u40 (R Z2032 u39 39) 40),Z3456⟩,⟨⟨(R u40 Z372 40),Z4137,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1227,Z2243,Z3722⟩,⟨Z556,Z1414,Z2598,Z3899⟩,⟨(R u80 Z820 80),(R u98 Z1732 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4068,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3524⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u93 93),Z2268,Z3765⟩,⟨Z615,Z1439,Z2647,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1791 103),Z2989,Z3990⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1150 u31 31),Z2166,Z3591⟩,⟨Z497,(R u82 Z1331 82),Z2337,Z3820⟩,⟨(R (R Z669 u93 93) u109 109),Z1508,(R u117 Z2732 117),Z3936⟩,⟨Z926,(R u98 Z1841 98),Z3196,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z3385⟩,⟨⟨(R u103 Z336 103),(R Z4123 u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1211,Z2228,Z3651⟩,⟨Z541,Z1398,(R Z2511 u53 53),Z3868⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2824 55) 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1065 117),Z2070,Z3463⟩,⟨⟨(R Z402 u104 104),Z4141,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1231,Z2253,Z3735⟩,⟨Z560,Z1424,(R u55 Z2606 55),Z3903⟩,⟨(R u80 Z824 80),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4072,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3553⟩,⟨⟨(R u65 Z447 65),(R Z4164 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),Z2283,Z3773⟩,⟨Z624,Z1446,Z2670,Z3922⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1800 34) 40),(R (R Z3016 u121 121) u126 126),Z3996⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4095,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R Z2192 u47 47),Z3596⟩,⟨Z513,Z1344,Z2343,Z3830⟩,⟨Z690,Z1515,(R u125 (R u117 Z2743 117) 125),Z3940⟩,⟨Z948,(R u117 (R u103 Z1881 103) 117),(R (R Z3201 u61 61) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4040 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3417⟩,⟨⟨Z343,(R Z4127 u109 109),Z343,Z343⟩,Z1215,Z2232,Z3670⟩,⟨Z545,Z1402,(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1689 65) 98),(R u55 (R u40 Z2862 40) 55),Z3963⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4058 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),Z2086,Z3488⟩,⟨⟨(R u1 Z414 1),(R Z4147 u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1247,Z2257,Z3745⟩,⟨Z575,Z1428,Z2623,(R Z3908 u109 109)⟩,⟨(R u80 Z829 80),Z1746,Z2965,Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4077,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R u98 Z2145 98),Z3561⟩,⟨Z455,(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2681,Z3926⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1811 34) 40),(R (R Z3093 u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1184,Z2198,Z3616⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),Z2368,Z3840⟩,⟨Z722,(R (R Z1551 u93 93) u126 126),(R (R u117 Z2749 117) u119 119),Z3944⟩,⟨Z960,(R u34 Z1910 34),Z3321,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u40 (R u34 Z1918 34) 40),Z3333⟩,⟨⟨Z314,Z4115,Z314,Z314⟩,Z1196,(R Z2218 u111 111),Z3633⟩,⟨Z528,(R Z1388 u95 95),(R (R Z2380 u109 109) u126 126),Z3858⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u117 Z2782 117),Z3950⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u40 Z2028 40),Z3439⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,Z1224,Z2240,Z3716⟩,⟨Z551,Z1411,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R u80 Z817 80),(R u34 (R Z1729 u2 2) 34),Z2898,Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4064 u93 93) u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),(R (R Z2116 u109 109) u121 121),Z3496⟩,⟨⟨(R u1 Z423 1),(R Z4152 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1259,Z2265,Z3762⟩,⟨(R u80 Z598 80),Z1436,(R Z2643 u119 119),(R Z3915 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2972,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u55 Z1142 55),(R u98 Z2157 98),Z3579⟩,⟨Z488,(R u82 Z1323 82),Z2332,Z3816⟩,⟨Z638,Z1503,Z2697,Z3932⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u98 Z1937 98),Z3341⟩,⟨⟨(R u103 Z330 103),Z4120,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1202,Z2223,Z3641⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R u80 Z2474 80),Z3863⟩,⟨(R u80 Z805 80),(R u80 Z1649 80),(R Z2805 u126 126),Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4050 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1046 u53 53),(R u40 (R Z2034 u39 39) 40),Z3458⟩,⟨⟨(R Z374 u16 16),(R Z4138 u121 121),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1228,Z2247,Z3724⟩,⟨Z557,Z1418,(R u55 Z2600 55),Z3900⟩,⟨(R u80 Z821 80),(R u98 Z1735 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4069 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3525⟩,⟨⟨(R u65 Z440 65),(R Z4157 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1286 u93 93) u121 121),Z2269,Z3767⟩,⟨Z618,Z1440,Z2652,Z3919⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,Z2991,Z3991⟩⟩,⟨⟨⟨Z249,Z4090,Z249,Z249⟩,Z1158,Z2170,Z3593⟩,⟨Z498,(R u82 Z1332 82),Z2338,Z3821⟩,⟨(R (R Z670 u93 93) u109 109),Z1509,(R u125 (R u117 Z2734 117) 125),(R Z3937 u121 121)⟩,⟨Z934,(R Z1850 u104 104),(R (R Z3198 u61 61) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z997 82),(R Z1955 u104 104),Z3395⟩,⟨⟨Z340,(R Z4124 u109 109),Z340,Z340⟩,Z1212,Z2229,Z3661⟩,⟨Z542,Z1399,(R Z2538 u121 121),Z3873⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1666 1) 34),(R u55 (R (R Z2829 u39 39) u53 53) 55),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4055 u93 93) u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u93 93),Z2076,Z3464⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1234,Z2254,Z3737⟩,⟨Z562,Z1425,(R u55 Z2607 55),Z3904⟩,⟨(R u80 Z825 80),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3557⟩,⟨⟨(R u65 Z449 65),(R Z4165 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2285,Z3774⟩,⟨Z626,Z1452,Z2678,Z3923⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z3071,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z276,Z4096,Z276,Z276⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z515,Z1349,Z2345,Z3833⟩,⟨(R Z694 u16 16),Z1516,(R u125 (R u117 Z2744 117) 125),Z3941⟩,⟨Z950,(R u117 (R u103 Z1894 103) 117),Z3317,(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3424⟩,⟨⟨(R u103 Z344 103),(R Z4129 u109 109),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1216,Z2233,Z3690⟩,⟨Z546,Z1403,(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1692 65) 98),(R u55 Z2863 55),Z3964⟩⟩,⟨⟨⟨Z158,(R Z4059 u93 93),Z158,Z158⟩,(R u18 Z1083 18),Z2094,Z3489⟩,⟨⟨(R u1 Z415 1),(R Z4148 u121 121),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1248,Z2258,Z3756⟩,⟨(R Z588 u16 16),Z1429,Z2624,Z3909⟩,⟨Z830,Z1766,Z2966,Z3982⟩⟩,⟨⟨⟨Z218,(R Z4078 u126 126),Z218,Z218⟩,(R u55 Z1133 55),(R u98 Z2148 98),Z3572⟩,⟨Z459,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),Z2682,Z3927⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1812 34) 40),(R (R Z3094 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,Z1187,Z2200,Z3618⟩,⟨Z521,(R (R Z1367 u31 31) u59 59),Z2370,Z3841⟩,⟨Z724,Z1606,Z2753,(R Z3945 u93 93)⟩,⟨Z961,(R u34 Z1911 34),Z3323,Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
