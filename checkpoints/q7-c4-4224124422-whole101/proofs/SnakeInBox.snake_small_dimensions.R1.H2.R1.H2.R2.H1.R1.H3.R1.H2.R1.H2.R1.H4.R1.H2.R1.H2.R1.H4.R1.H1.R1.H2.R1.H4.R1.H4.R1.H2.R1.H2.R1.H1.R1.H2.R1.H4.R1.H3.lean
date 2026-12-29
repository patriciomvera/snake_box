import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2356530 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1974477) (lf 3522881) (lf 9518817198302440800262)) (node (lf 32437673631771) (lf 1117012018962530504) (lf 9664200720) (lf 32437673631771)) (node (lf 3288703019) (lf 108807456308923179341512744) (lf 15435874350) (lf 3288703019)) (node (lf 68723839311931) (lf 139104933028083) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 92919001325703) (lf 133604958691475) (lf 3391835) (lf 92919001325703)) (node (lf 1318945) (lf 1810525) (lf 128653061865496) (lf 1318945)) (node (lf 35737416622097) (lf 129758144315562) (lf 14630469696) (lf 35737416622097)) (node (lf 11953940565911115726914) (lf 1693419988130136120) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1204243) (lf 16443449557) (lf 3244397) (lf 1204243)) (node (lf 417827) (lf 23623073880) (lf 524318) (lf 417827)) (node (lf 12685090997) (lf 9298240007367613317292) (lf 133055269191766) (lf 12685090997)) (node (lf 1035945575462789254) (lf 139104597278908) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 47830836371475) (lf 1777753) (lf 3424633) (lf 47830836371475)) (node (lf 15503515783) (lf 1908965) (lf 1335360) (lf 15503515783)) (node (lf 12416622745) (lf 1666395641519816754) (lf 131957099724906) (lf 12416622745)) (node (lf 129207314784459) (lf 3227941) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 1204363) (lf 1974417) (lf 3293509) (lf 1204363)) (node (lf 120407060603027) (lf 1558296054712647754) (lf 126453501706256) (lf 120407060603027)) (node (lf 15906218155) (lf 136904835915977) (lf 16643981358) (lf 15906218155)) (node (lf 139100905971869) (lf 139104664576181) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10403029131) (lf 133605361344659) (lf 3318163) (lf 10403029131)) (node (lf 35736342749209) (lf 6241869853) (lf 10469457948) (lf 35736342749209)) (node (lf 97318323159184) (lf 110016382146554406048989228) (lf 16107044928) (lf 97318323159184)) (node (lf 1745101) (lf 136905574121688) (lf 1745101) (lf 1745101))) (node (node (lf 14161191059) (lf 1761367) (lf 3457393) (lf 14161191059)) (node (lf 1466531) (lf 193520221224992) (lf 1875998) (lf 1466531)) (node (lf 1515687) (lf 876647) (lf 128657491050586) (lf 1515687)) (node (lf 1646791) (lf 3187075) (lf 1646791) (lf 1646791))) (node (node (lf 10268893319) (lf 5973401625) (lf 3219847) (lf 10268893319)) (node (lf 89464347826477860678582280) (lf 7047274595) (lf 15436374118) (lf 89464347826477860678582280)) (node (lf 16711622809) (lf 133605898215603) (lf 136355548954736) (lf 16711622809)) (node (lf 129207314768011) (lf 3277107) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 1105927) (lf 1728595) (lf 3342667) (lf 1105927)) (node (lf 119857237680266) (lf 121510733439131) (lf 136349106503696) (lf 119857237680266)) (node (lf 15906349229) (lf 9150666052578913616040) (lf 14630469690) (lf 15906349229)) (node (lf 1441187618913452064) (lf 139104664330421) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 13624369291) (lf 1089990970954113170) (lf 3490145) (lf 13624369291)) (node (lf 4362346527) (lf 139103053766869) (lf 128653330300956) (lf 4362346527)) (node (lf 16308936883) (lf 139104127639757) (lf 14362001475) (lf 16308936883)) (node (lf 12027736542807803314182) (lf 2072701) (lf 12027736542807803314182) (lf 12027736542807803314182))) (node (node (lf 14161240211) (lf 1540278906820018198) (lf 3506547) (lf 14161240211)) (node (lf 1417385) (lf 1053968771944571042) (lf 16241279006) (lf 1417385)) (node (lf 1466519) (lf 1974385) (lf 15436914790) (lf 1466519)) (node (lf 1908937) (lf 3482023) (lf 1908937) (lf 1908937))) (node (node (lf 14429642887) (lf 8120901657) (lf 3441021) (lf 14429642887)) (node (lf 12416589993) (lf 128108608643239) (lf 16912769148) (lf 12416589993)) (node (lf 1414163272303001642) (lf 133605831098546) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1679563) (lf 3391803) (lf 1679563) (lf 1679563)))) (node (node (node (lf 13355901063) (lf 120410953392339) (lf 3408215) (lf 13355901063)) (node (lf 8117288054694580748428) (lf 990912328639266970) (lf 10200924184) (lf 8117288054694580748428)) (node (lf 385063) (lf 7181262891) (lf 16241279034) (lf 385063)) (node (lf 614467) (lf 9298276040562678857908) (lf 614467) (lf 614467))) (node (node (lf 2080514059) (lf 14832804051) (lf 3195235) (lf 2080514059)) (node (lf 4362346521) (lf 139103053717661) (lf 286750) (lf 4362346521)) (node (lf 7852171315) (lf 139104396091565) (lf 15369683030) (lf 7852171315)) (node (lf 15503909063) (lf 1711436585126035516) (lf 15503909063) (lf 15503909063))) (node (node (lf 1237015) (lf 118761685926086) (lf 3342709) (lf 1237015)) (node (lf 1876141) (lf 860261) (lf 1335342) (lf 1876141)) (node (lf 35737953542169) (lf 16175177961) (lf 131956831289446) (lf 35737953542169)) (node (lf 50032947060747) (lf 3408159) (lf 50032947060747) (lf 50032947060747))) (node (node (lf 7969714099905612644488) (lf 119311441666201) (lf 9663922192) (lf 7969714099905612644488)) (node (lf 1400875) (lf 127558852591782) (lf 14362001454) (lf 1400875)) (node (lf 1548349) (lf 68727597867061) (lf 1548349) (lf 1548349)) (node (lf 1941709) (lf 3375425) (lf 1941709) (lf 1941709))))) (node (node (node (node (lf 1138823) (lf 1679505) (lf 3547567) (lf 1138823)) (node (lf 50029859676187) (lf 977398781112287384) (lf 9664225296) (lf 50029859676187)) (node (lf 7315365933) (lf 136905372803303) (lf 15704342574) (lf 7315365933)) (node (lf 68723570860061) (lf 136905641320661) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 110511187435657) (lf 133605361377491) (lf 3440987) (lf 110511187435657)) (node (lf 18144022470673) (lf 6241869909) (lf 131951596797976) (lf 18144022470673)) (node (lf 35737416605713) (lf 129207784521898) (lf 1876032) (lf 35737416605713)) (node (lf 1679561) (lf 1693419987324829752) (lf 1679561) (lf 1679561))) (node (node (lf 1812127763) (lf 16443482325) (lf 3162479) (lf 1812127763)) (node (lf 811043) (lf 193520221224992) (lf 548894) (lf 811043)) (node (lf 16443187381) (lf 925803) (lf 136353804124246) (lf 16443187381)) (node (lf 1646665) (lf 139104060407996) (lf 1646665) (lf 1646665))) (node (node (lf 47830836371463) (lf 5973401685) (lf 3449251) (lf 47830836371463)) (node (lf 1035920284480454790) (lf 1941733) (lf 14362001443) (lf 1035920284480454790)) (node (lf 16711622837) (lf 1666395090623021106) (lf 136355146301546) (lf 16711622837)) (node (lf 15772377291) (lf 3309861) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 1335435) (lf 16174915729) (lf 3162439) (lf 1335435)) (node (lf 120407060603019) (lf 1558296054712647706) (lf 128652524994576) (lf 120407060603019)) (node (lf 12685025453) (lf 136904835915945) (lf 16912449582) (lf 12685025453)) (node (lf 139100905906333) (lf 134706483601589) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 11476770955) (lf 981902380739747986) (lf 3375457) (lf 11476770955)) (node (lf 2214846489) (lf 8389369941) (lf 10469507100) (lf 2214846489)) (node (lf 1466419) (lf 139104396091627) (lf 16241279040) (lf 1466419)) (node (lf 1876181) (lf 136905574121656) (lf 1876181) (lf 1876181))) (node (node (lf 10403111059) (lf 1540279456911474758) (lf 3359091) (lf 10403111059)) (node (lf 1859747) (lf 1859683) (lf 15435874334) (lf 1859747)) (node (lf 1515671) (lf 876591) (lf 131956025983066) (lf 1515671)) (node (lf 14564270279) (lf 3260675) (lf 14564270279) (lf 14564270279))) (node (node (lf 118207768879239) (lf 66526426882073) (lf 3375485) (lf 118207768879239)) (node (lf 11879653543) (lf 7047274567) (lf 16107044899) (lf 11879653543)) (node (lf 136901614280857) (lf 134156727894226) (lf 138554572243056) (lf 136901614280857)) (node (lf 1053962173263995018) (lf 3309875) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 4764917767) (lf 63228026216531) (lf 3162451) (lf 4764917767)) (node (lf 119857170497674) (lf 121510733373595) (lf 138548129792016) (lf 119857170497674)) (node (lf 3288719403) (lf 1925227) (lf 15435874362) (lf 3288719403)) (node (lf 1441187618913386528) (lf 9298276040563618513076) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 13624500363) (lf 1744981) (lf 3514795) (lf 13624500363)) (node (lf 35736342732817) (lf 121510733455517) (lf 131951865233436) (lf 35736342732817)) (node (lf 16308920467) (lf 139104127639725) (lf 16107044931) (lf 16308920467)) (node (lf 14430052551) (lf 1711436585663037532) (lf 14430052551) (lf 14430052551))) (node (node (lf 14161436819) (lf 119311441748167) (lf 3539315) (lf 14161436819)) (node (lf 1482921) (lf 1089997568963535010) (lf 16643981342) (lf 1482921)) (node (lf 1368215) (lf 7584194665) (lf 16107044965) (lf 1368215)) (node (lf 15638143177) (lf 3514795) (lf 15638143177) (lf 15638143177))) (node (node (lf 963853893275631750) (lf 136903762043093) (lf 3506557) (lf 963853893275631750)) (node (lf 11879653513) (lf 127008828350631) (lf 475182) (lf 11879653513)) (node (lf 1414163272303001626) (lf 2007157) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832738507) (lf 3506491) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13356032135) (lf 133605092925651) (lf 3424599) (lf 13356032135)) (node (lf 8117414157133615939732) (lf 120960977617050) (lf 10201022488) (lf 8117414157133615939732)) (node (lf 1450033) (lf 130307900334283) (lf 16643981370) (lf 1450033)) (node (lf 680003) (lf 2039929) (lf 680003) (lf 680003))) (node (node (lf 3154370577) (lf 16443416787) (lf 3309923) (lf 3154370577)) (node (lf 4362346513) (lf 139103053652125) (lf 1335326) (lf 4362346513)) (node (lf 4094107701) (lf 132507057627309) (lf 126458199326806) (lf 4094107701)) (node (lf 14430036103) (lf 139104664527069) (lf 14430036103) (lf 14430036103))) (node (node (lf 17044108140563) (lf 118761685926038) (lf 3252619) (lf 17044108140563)) (node (lf 1026919682631073954) (lf 893029) (lf 475171) (lf 1026919682631073954)) (node (lf 66524816023605) (lf 132506990739632) (lf 133056342933606) (lf 66524816023605)) (node (lf 12175328511995280900106) (lf 3440927) (lf 12175328511995280900106) (lf 12175328511995280900106))) (node (node (lf 7969822190145161576596) (lf 136903762043033) (lf 10939924496) (lf 7969822190145161576596)) (node (lf 58827831894059) (lf 127008761233574) (lf 14630469678) (lf 58827831894059)) (node (lf 35738222026805) (lf 112434528969722038816768052) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906611405) (lf 3408193) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1204359) (lf 1974473) (lf 3178821) (lf 1204359)) (node (lf 50031738724379) (lf 1117012018828214424) (lf 117657408552976) (lf 50031738724379)) (node (lf 11879686315) (lf 132506789404873) (lf 16107044910) (lf 11879686315)) (node (lf 68723839311925) (lf 136905641320629) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1138699) (lf 120410953375891) (lf 3473755) (lf 1138699)) (node (lf 35736342749213) (lf 6241869901) (lf 10469228572) (lf 35736342749213)) (node (lf 132503030833297) (lf 1941613) (lf 15435874368) (lf 132503030833297)) (node (lf 1745097) (lf 136905641238745) (lf 1745097) (lf 1745097))) (node (node (lf 3422773267) (lf 16443416725) (lf 3211631) (lf 3422773267)) (node (lf 1368227) (lf 23623073824) (lf 14362001438) (lf 1368227)) (node (lf 16443220149) (lf 925799) (lf 138552827412566) (lf 16443220149)) (node (lf 7047028807) (lf 1139544861982818492) (lf 7047028807) (lf 7047028807))) (node (node (lf 10268893331) (lf 5973401673) (lf 3506553) (lf 10268893331)) (node (lf 1384489) (lf 2007269) (lf 14362632278) (lf 1384489)) (node (lf 12416524441) (lf 134706483716307) (lf 138554169589866) (lf 12416524441)) (node (lf 14698504331) (lf 3408169) (lf 14698504331) (lf 14698504331)))) (node (node (node (lf 1335443) (lf 16174882961) (lf 3342663) (lf 1335443)) (node (lf 85772310036618) (lf 1558296054712582170) (lf 131951059927056) (lf 85772310036618)) (node (lf 15906250925) (lf 8855486620552901755048) (lf 524346) (lf 15906250925)) (node (lf 103915929829532) (lf 139104933028053) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 13624254603) (lf 1089988771796639890) (lf 3408225) (lf 13624254603)) (node (lf 35736342749201) (lf 8389369933) (lf 117658213859356) (lf 35736342749201)) (node (lf 11289668610479358230546) (lf 132507057873101) (lf 16643981376) (lf 11289668610479358230546)) (node (lf 125358554317000) (lf 136905573990584) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 14161207443) (lf 1540279456911474710) (lf 3391859) (lf 14161207443)) (node (lf 10773348927599370633250) (lf 106993846205060452603936802) (lf 15704342558) (lf 10773348927599370633250)) (node (lf 12416508055) (lf 843823) (lf 136354072559706) (lf 12416508055)) (node (lf 15638012103) (lf 3293443) (lf 15638012103) (lf 15638012103))) (node (node (lf 14429659287) (lf 8120901717) (lf 3391869) (lf 14429659287)) (node (lf 12416524455) (lf 6913024071) (lf 16107462768) (lf 12416524455)) (node (lf 136901614182553) (lf 134156727894194) (lf 136901614182553) (lf 136901614182553)) (node (lf 1679437) (lf 3326259) (lf 1679437) (lf 1679437)))) (node (node (node (lf 11208302727) (lf 102157552558725185994768402) (lf 3342675) (lf 11208302727)) (node (lf 33537319477275) (lf 120410684874907) (lf 10200793112) (lf 33537319477275)) (node (lf 401455) (lf 7315742819) (lf 15704342586) (lf 401455)) (node (lf 1441187618644951072) (lf 9150688575524852891828) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 86321394720907) (lf 7852433491) (lf 3539297) (lf 86321394720907)) (node (lf 4362346525) (lf 139103053766861) (lf 133051376877596) (lf 4362346525)) (node (lf 1089970077883973778) (lf 130307900154029) (lf 119861129461846) (lf 1089970077883973778)) (node (lf 15503794375) (lf 1711436585663037500) (lf 15503794375) (lf 15503794375))) (node (node (lf 86321931657363) (lf 119311441748119) (lf 3277173) (lf 86321931657363)) (node (lf 1876137) (lf 1089999767986790562) (lf 16912449566) (lf 1876137)) (node (lf 101167016493206) (lf 7584161841) (lf 16108003440) (lf 101167016493206)) (node (lf 15638012041) (lf 3547567) (lf 15638012041) (lf 15638012041))) (node (node (lf 31338296188951) (lf 119311441764505) (lf 3383707) (lf 31338296188951)) (node (lf 15637881001) (lf 127558852821190) (lf 524334) (lf 15637881001)) (node (lf 1414163272302936090) (lf 68727597867123) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15906480331) (lf 3522875) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 891803995751907463) (lf 133605361361107) (lf 3539287) (lf 891803995751907463)) (node (lf 8117414157133615890572) (lf 120960977551514) (lf 10201071640) (lf 8117414157133615890572)) (node (lf 35737416622125) (lf 129758144512202) (lf 16912449594) (lf 35737416622125)) (node (lf 811075) (lf 1693419988130267224) (lf 811075) (lf 811075))) (node (node (lf 3154370571) (lf 14295916693) (lf 3178857) (lf 3154370571)) (node (lf 88521223381137) (lf 995415378645057692) (lf 376862) (lf 88521223381137)) (node (lf 12685058227) (lf 8855504637150434525356) (lf 128657222615126) (lf 12685058227)) (node (lf 15503777927) (lf 139104597410012) (lf 15503777927) (lf 15503777927))) (node (node (lf 17044108140551) (lf 118761685827734) (lf 3375481) (lf 17044108140551)) (node (lf 15503532199) (lf 958565) (lf 1335354) (lf 15503532199)) (node (lf 66524816023593) (lf 1990771) (lf 136354877866086) (lf 66524816023593)) (node (lf 14698520779) (lf 3522847) (lf 14698520779) (lf 14698520779))) (node (node (lf 7969822186296669536392) (lf 136903762026649) (lf 9664053264) (lf 7969822186296669536392)) (node (lf 129204227498123) (lf 1908841) (lf 827438) (lf 129204227498123)) (node (lf 35738222026797) (lf 112434676543674628493180980) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663175) (lf 3440961) (lf 1663175) (lf 1663175))))) (node (node (node (node (lf 1335431) (lf 1646737) (lf 3260741) (lf 1335431)) (node (lf 50031738740763) (lf 1794139) (lf 119856431841296) (lf 50031738740763)) (node (lf 12684992683) (lf 132506789404841) (lf 16241279022) (lf 12684992683)) (node (lf 68723839311901) (lf 139104664576213) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 5033385995) (lf 133605092909203) (lf 3490139) (lf 5033385995)) (node (lf 2214846493) (lf 8389369947) (lf 10469359644) (lf 2214846493)) (node (lf 132503030800529) (lf 68727060930637) (lf 15704342592) (lf 132503030800529)) (node (lf 1876169) (lf 136904835801273) (lf 1876169) (lf 1876169))) (node (node (lf 5570453523) (lf 9003002018649834406036) (lf 3285391) (lf 5570453523)) (node (lf 1400995) (lf 23623041056) (lf 14630469662) (lf 1400995)) (node (lf 1515699) (lf 925743) (lf 126458467762266) (lf 1515699)) (node (lf 4899528713) (lf 3162371) (lf 4899528713) (lf 4899528713))) (node (node (lf 118207768879251) (lf 8120901719) (lf 3187075) (lf 118207768879251)) (node (lf 7046897705) (lf 1892455) (lf 14631067738) (lf 7046897705)) (node (lf 16711622825) (lf 134706483716275) (lf 133057014022256) (lf 16711622825)) (node (lf 15772246155) (lf 3162419) (lf 15772246155) (lf 15772246155)))) (node (node (node (lf 89070240874630) (lf 131955087179920) (lf 3162443) (lf 89070240874630)) (node (lf 119857237680274) (lf 1558295504352788506) (lf 133050571571216) (lf 119857237680274)) (node (lf 12684992653) (lf 9150634525732254580904) (lf 14362001466) (lf 12684992653)) (node (lf 35738221944865) (lf 139104933028021) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 11476885643) (lf 1089990970819895442) (lf 3440993) (lf 11476885643)) (node (lf 2214846481) (lf 8389369885) (lf 119857237147676) (lf 2214846481)) (node (lf 11289920812058490978322) (lf 132507057873069) (lf 16912449600) (lf 11289920812058490978322)) (node (lf 1630279) (lf 136904768684216) (lf 1630279) (lf 1630279))) (node (node (lf 12013756563) (lf 1540279456911376406) (lf 3424627) (lf 12013756563)) (node (lf 1482915) (lf 133606435250403) (lf 16107044894) (lf 1482915)) (node (lf 1466535) (lf 1648379043383132206) (lf 15435874405) (lf 1466535)) (node (lf 1777865) (lf 3326211) (lf 1777865) (lf 1777865))) (node (node (lf 14429642899) (lf 8120901705) (lf 3416479) (lf 14429642899)) (node (lf 15637749927) (lf 128108608643271) (lf 16241680498) (lf 15637749927)) (node (lf 33539064487963) (lf 134156727763122) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315497035) (lf 3359035) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 11208417415) (lf 102158438002440724053245970) (lf 3359063) (lf 11208417415)) (node (lf 6936696433977169445004) (lf 120960977617098) (lf 10939990040) (lf 6936696433977169445004)) (node (lf 385067) (lf 7315742763) (lf 16107044922) (lf 385067)) (node (lf 581699) (lf 9298262528114529304756) (lf 581699) (lf 581699))) (node (node (lf 95118293082253) (lf 14564368595) (lf 3162467) (lf 95118293082253)) (node (lf 2214797329) (lf 121510733389981) (lf 138548935098396) (lf 2214797329)) (node (lf 3825639475) (lf 139104396091597) (lf 14362124374) (lf 3825639475)) (node (lf 127008023060679) (lf 1711436585662906428) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 117108525703317) (lf 118211661586583) (lf 3309941) (lf 117108525703317)) (node (lf 1482925) (lf 827491) (lf 376867) (lf 1482925)) (node (lf 1515577) (lf 1657386792527921200) (lf 128658296356966) (lf 1515577)) (node (lf 1663051) (lf 3359007) (lf 1663051) (lf 1663051))) (node (node (lf 6789122479188201341064) (lf 136903762043081) (lf 85771570872336) (lf 6789122479188201341064)) (node (lf 15637749897) (lf 127558852821158) (lf 548910) (lf 15637749897)) (node (lf 1414162721943142426) (lf 68727329415221) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810637) (lf 3350935) (lf 1810637) (lf 1810637)))) (node (node (node (lf 84122371432583) (lf 120410819158163) (lf 3359067) (lf 84122371432583)) (node (lf 1288047087694594070) (lf 120410617757850) (lf 126454038577176) (lf 1288047087694594070)) (node (lf 35737416622121) (lf 129758144512170) (lf 14362001472) (lf 35737416622121)) (node (lf 630857) (lf 1693419988130267192) (lf 630857) (lf 630857))) (node (node (lf 3154370567) (lf 14832836821) (lf 3178861) (lf 3154370567)) (node (lf 10805772432) (lf 1135028616360984732) (lf 475166) (lf 10805772432)) (node (lf 16443154611) (lf 9298226494919463764140) (lf 131955757547606) (lf 16443154611)) (node (lf 127008023044231) (lf 139104597409980) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 47830836387863) (lf 118211594469526) (lf 3408249) (lf 47830836387863)) (node (lf 127004935774343) (lf 1876195) (lf 524323) (lf 127004935774343)) (node (lf 66524816023577) (lf 1666395641519816786) (lf 138553901154406) (lf 66524816023577)) (node (lf 15772262603) (lf 3178789) (lf 15772262603) (lf 15772262603))) (node (node (lf 1269787) (lf 136903761928345) (lf 9664151568) (lf 1269787)) (node (lf 94569476931722) (lf 66528037642313) (lf 1876014) (lf 94569476931722)) (node (lf 35738222026781) (lf 112434676557187076642734132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1654982) (lf 3506497) (lf 1654982) (lf 1654982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fa2b6c1cf0359 0xd1c280456f8392 0xd3428245718ab2 0xf5a2b8c571068a) (w 0x21c04f457388ea 0x10061ea84008aeb 0x118c2304577832a 0xbd22bdc3fd0af3)) (q (w 0x9e40d6457d859e 0x15fe231842e84f3 0x1606163846188c2 0x10aa2c1c0b1058d) (w 0x11d41f745858ae6 0x5d42c4c42b0b0f 0x163605d82c68b17 0x7fa2c7c1e3052d))) (q (q (w 0x3bc1884591835e 0x16560dd81fe8b27 0x6b22cbc1f10ad9 0xf722ccc203040e) (w 0x5fc259459b87aa 0x165e2cb81fe8b3b 0xf9a2cfc1e503fd 0x33409783df08ce)) (q (w 0x16860a1839887cf 0x168e0e481cf04b9 0x16960838109077d 0xdba2d3c58707f1) (w 0x11bc21645a98702 0x139400745ab88da 0x16be0b280768b5b 0xffc2d8c4330861)))) (q (q (q (w 0xfea2dac2c50b67 0x3a2dbc46d08de 0x107a2dcc0890116 0x16f621585bb88ea) (w 0xfc21e9c3d307e5 0xf4c21343f188de 0x139e273800e87a7 0x3a278c4f1001d)) (q (w 0x137400744e189c2 0x9e613a827889bb 0x23a2d9c5b30325 0xe82047c0910012) (w 0x4ac0b940918af6 0x16fe231841a8af7 0x170e12785c187b6 0x11742e2c475082d))) (q (q (w 0x172615a81ac8b8f 0x11b22e5c5c50855 0x139406d45cd88de 0x10140d044e58a72) (w 0xb8c17283be8b9f 0x174e1c083ac8ba3 0xdb22eac22504b5 0xb3c18f45d78702)) (q (w 0x176e23784208bb3 0xc0c29d45dd8832 0xc1c17c45df8a7e 0x178e0f282968bc3) (w 0x179626783430999 0x179e0c0817f096d 0x17a625381870a15 0xdaa2f5c4d9001d))))) (q (q (q (q (w 0x38a2f6c2df05ca 0x74418740e3818a 0xb941d5430f86b6 0xf4422445ef85c2) (w 0x15841a5850487a3 0xd1c1a185028893 0xc8416a43438892 0x99c28444498062)) (q (w 0x444190456189f2 0x7e41a045f1820e 0x118c22745f385c6 0x112e23a844a889f) (w 0x642231c32506b5 0xb222fac3b70b6e 0xb8c19f42c988c2 0x11860eb8590867f))) (q (q (w 0x2226c46f0899 0x7021e4c3c9078e 0x5d22fbc1ff0392 0x7740ff45a78b4e) (w 0x17ee10281ac8bf3 0xb4a1eac3d507e9 0x11aa169c0cb05be 0x79c0ff43f58b0e)) (q (w 0xbc01883228bfb 0x18060f181fe8bff 0xef2301c32b063d 0xcac1de460586e6) (w 0x172615885c88c0f 0x18261e181450779 0x104a305c2430785 0x1016202841388ce)))) (q (q (q (w 0xa7a207c467081d 0x88c14f460d83c6 0x18460dc81fe8c1f 0x6b2309c1830955) (w 0x18562d1825b047e 0x97a30bc2410359 0x8e40d646198376 0xebc0a183968c37)) (q (w 0x9ac1d0461d8752 0x18861b983a88c3f 0xea41d680f50619 0x125e24b800e8c47) (w 0xef2312c1d10359 0x21425646278482 0xb7c16846298a6a 0x16ce2d982c285a3))) (q (q (w 0xdaa315c03103fd 0x3d41d6462d8486 0x1704126462f8752 0x27c2c282c28c63) (w 0x183c14b807f0542 0x17c04f46338446 0x18de23783d88c6b 0x18e60e881c905f1)) (q (w 0x36a31dc2cf06d5 0x18bc1de81410222 0x61c0c8463d875a 0x24604881908c7f) (w 0x93c2e5c5cb058d 0x108631b84208c83 0x73c1ad833b0359 0x16162c282c68677)))))) (q (q (q (q (q (w 0x170a31bc081013d 0x170e31a805f04d2 0xa32321c1b904bd 0x16f41614645854e) (w 0x10cc22846478516 0x1042228c42706be 0x40ed83cf07ee 0x1926198831c8823)) (q (w 0x63c1dc464b83be 0xcbc188418f858a 0x19361c5838301b6 0x193e1b9812b06dd) (w 0xb0a328c32b0a15 0x27a20dc41b0afe 0xc1c17b457f8b0a 0x38a329c0dd0b0b))) (q (q (w 0x2ac24c40eb81d6 0x194632885708cab 0x10ac1618657854e 0x13cc2ba83d708ea) (w 0x1ec24c43d7897a 0x93c0ab80750142 0x10b420c83a10586 0xecc236846f08be)) (q (w 0xe1c122850b054e 0x161203ac3730482 0x161606d834101be 0x193417a801b05ed) (w 0xe2c1c3858501a2 0x16160d482cf06d6 0xdbc326c15104b5 0xf5a32cc38304e6)))) (q (q (q (w 0x9c41ebc4bd0156 0x96c02c806d0932 0x191a32dc5090482 0xfdc20a82170cae) (w 0x17402d8001079e 0x9d424c83d70156 0x8cc26b84f704b6 0x13cc25e80870492)) (q (w 0x1b41eb849880b7 0x96012805b00b2 0x96c02dc06d0931 0x3c012826104e2) (w 0x142432d836f0266 0x13ec1ae84d90cb2 0x1761ac83a8804b 0xb0410bc5ab0765))) (q (q (w 0xf5e0c084f284eb 0x7040ff441589ea 0x1641274025804a 0x5cc1fa83b88caf) (w 0x1fc09584f30306 0xdbc26c85b9094e 0xa8415882430a16 0xc94012829f052e)) (q (w 0xfd60f3800e804b 0x16e60f38133001d 0x9418d837109b2 0x10d4200863e804b) (w 0x96400c825a8c7f 0x11cc20a83b88cb3 0xa9c16084310866 0x15841c1805c8cb7))))) (q (q (q (q (w 0x15c42ca865b04c2 0x194427d8025064a 0xbac32b80748ca3 0x11bc22f8419073a) (w 0xdcc15383b308da 0xe1c28583830a12 0x13e42b080758a02 0xdac12083830cb2)) (q (w 0xc9427d86510636 0x60c0b94419804a 0x10cc27983f308db 0x129c03f82c10862) (w 0x15c2237c12b0a16 0xdbc237856100ba 0xac411f82430cb2 0xa7c14b82a10566))) (q (q (w 0x10640f18419004a 0xd0432980da804b 0x4242dc83228833 0x37417b446f859e) (w 0x6a423784188b73 0xe2c26c84ff0b0a 0xb3c1b5838706e2 0xcb42b84025804a)) (q (w 0x13fc0128419835a 0x161601780fe88df 0xe64328c30b0b71 0xdac1b8813f01b6) (w 0xcc419a846f059e 0x13fc26c8025035a 0x11be2de82c4804b 0x13d404380b10516)))) (q (q (q (w 0x12f232bc4f3097a 0xa9c32b465b8162 0x15c432ec32b0a16 0x106232fc0250422) (w 0x13fc32f84fb043a 0x7e40d64419804a 0x102421484568cbf 0x9321bec1a106fa)) (q (w 0x51c1d644578b7e 0xbdc07683ae8b7f 0xcd406d40ed8616 0x198611d8385035a) (w 0x198e16780ed075a 0x19961c2813106d9 0x8dc11c863d0781 0x18f61988381035a))) (q (q (w 0xb02333c4ff0cbd 0x19ae23a86698856 0x75c144866d883e 0x6a41a081090646) (w 0x84427f82a70cce 0xec420c82cf004a 0xc8c2c2829c8cdf 0x6b40fa81fb066a)) (q (w 0x19bc27d82cf043a 0x9431e850b0832 0xdb22c2c4d909fe 0x3b43318661028e) (w 0x13fc0128419059e 0x16162c2826109b2 0xbd417b801b07e9 0x34408483110646))))))) (q (q (q (q (q (q (w 0x18f609880da87eb 0x105a330c2cf0b71 0x6bc12586638cd6 0x18f433080ef05f6) (w 0x19be16784ff09b2 0x37c338c1bd05f5 0x19ba06fc1e7001e 0xdb42b084f90422)) (q (w 0x88410d83f50476 0xb3c2c280250cce 0x19be26c84ff0832 0x26421580a1058d) (w 0x105c017802b08ea 0x6bc0de824b001e 0xc8c33080ef05f6 0xb3c31e80df059e))) (q (q (w 0xfd433782a9094e 0x8e427c856106da 0x88410d823d0476 0x84427f84d90cce) (w 0x161420c82cf004a 0xbd42c982fa81bf 0x13ec10e865e87eb 0x37e27f802501be)) (q (w 0x13ea20bc3030751 0xcb40d6821d0cba 0x9410884ff01be 0x37e04384bc804b) (w 0xe041de417782ee 0x161632a84bc8833 0x164e26c800f00ce 0x11f431ec0bb09e9)))) (q (q (q (w 0x3e40eb83208cab 0x198605d847c8cbb 0xdba333c0ef0619 0xa0a337c3850262) (w 0x198c127467382d2 0x102620481a0849f 0xdac1b8813f0731 0x19d605c84f48cc7)) (q (w 0x13fc33bc2010359 0x13ca33dc5710cf3 0x10140d0467d810e 0x19fe0c984f4880b) (w 0x4ac07c817709e5 0x191433e84bc82ef 0x107c0bb832103ae 0x10ac219847507e6))) (q (q (w 0x18f416286818862 0x942b8820908fa 0xf4c1464683854e 0x17c404281d702e6) (w 0x18bc25380db09e6 0x8fc15c8179027a 0x136420c83bf0542 0xf4e095838309fe)) (q (w 0x941e986830a15 0xf4e33d838306de 0x78c14b823f0b7d 0xe0c1b783d309f6) (w 0x15d427943d38cf6 0x10d420183dd0d07 0x11f415380af058a 0x1642b88209097a))))) (q (q (q (q (w 0x76432243dd84b6 0x110433e80010652 0x184233845b078e 0x93c1ef83e100c6) (w 0xbac25e8103019a 0xe741db80e70276 0x1194239841f0742 0x10c4215843308ea)) (q (w 0x1d42b883510582 0x13dc1ee84f90ac2 0x142418984fd09ae 0x9041b9850107a6) (w 0x19ec1c3850b054e 0x1d42c784fa80eb 0xb0203ac67b0486 0x4ee01282a70d02))) (q (q (w 0x9841b7858f09f6 0x9411f83bd0a16 0x13ca0ecc67b00ea 0x15c123424f810a) (w 0xf4c2b0813a848f 0xfba09dc07506de 0x158412781730cd6 0xae40bc84a709e6)) (q (w 0x142c1de83bf0542 0xf4c33d80250276 0x193403a836f0256 0x4ee0ec807506de) (w 0xa7c017804f0119 0x163c0f182b30642 0xf1e15883bc83b3 0x9409d81d909f5)))) (q (q (q (w 0x1d603a836f0cf6 0x21c161858902e5 0x18fc161413b8162 0xf4e1de850a83b3) (w 0xc721eec2a1054e 0x41c07f43ef83ae 0x109c06f86448807 0x5dc27983f30866)) (q (w 0x5de0dc825881bf 0x142c0f180df09f5 0xdac1b885d9070e 0x94167831d03ae) (w 0x37c285441f80ea 0x7840f984fb0786 0x75c27f841f035a 0xdc418e80330806))) (q (q (w 0x9403a85d9059e 0x93c253407589b2 0xb4606582d081bf 0xe5209ac0c90269) (w 0xb941cb439585ca 0xb5606582d4872f 0xe4a07fc0c701fd 0xb942d0439385ca)) (q (w 0xe6617283988807 0xc3219ec2e30679 0xb84188430d85c2 0xd0617183408623) (w 0x76a16cc2d90601 0xb741bf41db8332 0xdee16e837a8603 0x4b2097c0c1025d)))))) (q (q (q (q (q (w 0xb6c194412d8182 0x66e0cd82148653 0xb320cbc1970361 0x3041f340c38186) (w 0x6660cc84108183 0x20d8c0cb0891 0xf3c0004215879a 0x61e58000859b)) (q (w 0x3321bfc3df0199 0xf8c06643cb87c2 0x3a61f280e8819b 0xd3a0d0c4070341) (w 0x110c1a743cd888a 0xf3e2338436869f 0xd3a1efc4670815 0x11a421c434f88ce))) (q (q (w 0xf2e22d83ca87c3 0x682000c4470001 0x10a410a41a1888e 0xf8e2148408842b) (w 0xb321f2c3f707d9 0x31400742cd87ee 0x33e067800e818b 0x3a065c0cb001d)) (q (w 0x32400740c7818e 0xf9e25d800e8193 0x3a1f6c4e9001d 0x13b400743f789de) (w 0x3e23d800e880f 0x36a003c00701b5 0x3406d400b8016 0xb5c0ce80c2801b)))) (q (q (q (w 0x36e16f82d48187 0x170a0cec02f0361 0x21423641b18156 0xb5e1a4850085ab) (w 0xd2428144098a06 0x2c00380c88817 0x8ac029836c8823 0x109e2008192883f)) (q (w 0xdc2214c2390c59 0xcf2218c36d0476 0xfd2219c3c10222 0xe0c20b4437835e) (w 0x3400385ea8873 0x9ac22b44438016 0x1c42f5444587b6 0xf5c0c8444780de))) (q (q (w 0x12f431a849887af 0x7fc0d782508893 0x116e04f84bc88af 0xc8c232c1090681) (w 0x1112234c31d08cf 0xdcc1af444580be 0x142a23ac2cb08db 0xbb41af447b8c0e)) (q (w 0x17aa26cc24b0977 0xc412d86590096 0x864274c2970536 0x13be2c8824a89db) (w 0xf0419981410885 0xe3431783ad077a 0x10cc1de458989fe 0xef22c8c38d0867))))) (q (q (q (q (w 0x78c23445a1871a 0x170e108825a88d3 0x18b60ab83730759 0xf4e1b9837507a5) (w 0xe5231fc1450785 0x11441444145828a 0xef40a283c288a3 0x82c3308192828b)) (q (w 0x1632326c35b0236 0x82c1ff847d0b62 0x13fc221420b8c9a 0x110c183820a8887) (w 0xe240bc818b09ea 0xa8419b83dd0786 0x5d2105c2a9094e 0x39c16c43dd8202))) (q (q (w 0xae415d81ac81cf 0xa2216cc3c30577 0x75c144458d8422 0x1d41678211063a) (w 0xe1c10d82468c9b 0x189e11f8626848f 0x8ba32cc5cd0765 0x198612e8259009a)) (q (w 0x40c194466b836e 0xca233dc3b3076e 0xc1417a43298882 0x19ae0d2866a8883) (w 0xd6a0dbc1b705e9 0xb3c331468183a2 0x1a16167831c8cc7 0x1a1e1c3821b06d5)))) (q (q (q (w 0x1a26098838906d9 0x15f2345c0b509e9 0x87403a468d8392 0xe82347c4ff035a) (w 0x17aa073c39d01ce 0xb2c17a46918112 0x11c0cd469386be 0x17aa023c36106be)) (q (w 0xa5c14e82250116 0x164c03585848337 0x13a611184e886c3 0x39e33d819f01cd) (w 0xedc2c9c5ab0585 0x198c0d280748d2b 0x1014023466389fe 0x4240d18340880b))) (q (q (w 0xb3c3428323004a 0xbec0e682f68683 0x6fe0df825c839b 0x19e03580670bd5) (w 0x1ae14e80510459 0xa6c1b7807f0af5 0x1a5e17a85008af7 0xd0433181d70b19)) (q (w 0x198e0af84f48b1b 0x1a660d281c90cc1 0xd7a2e1c0590b85 0x170c145469b8186) (w 0x1a762d882c48b87 0x118a34fc3f3055e 0x17340c983b90236 0xb1421a842d0802)))))))) (q (q (q (q (q (q (q (w 0xadc15981ac88c7 0xadc184861c856f 0x13d405a84a70566 0x7ec23242b389fe) (w 0x118a232c31d0646 0x5fc0b944638606 0xb142d583b88d43 0xfba2d5c2af0306)) (q (w 0x8ec30e43ef8656 0xeba351c303082e 0xc720a4c2f70292 0x9cc0d646a5865a) (w 0xbc07f46a784ee 0x1aae18482f48d53 0xb020dbc309036d 0x6b2356c2ab04c6))) (q (q (w 0x15fa357c27f04fa 0x90c30e46b180be 0x15b2359c303082e 0x1acc35ac23f03ee) (w 0xedc31681908d67 0x18b627a84f30302 0xf0a035c06b052d 0xc8a35bc3330be2)) (q (w 0x1aa614e86b70d52 0x64a35bc0890535 0xc0c0a446b98302 0xe3c0b183aa8d77) (w 0x7860f086488d7b 0x18760d281d10c39 0xf0a2e1c5c3013d 0xcce19986bf8316)))) (q (q (q (w 0x110a236c0c308d9 0xb4c18e46c1871e 0x6240c584428d87 0x116e02c845a8d8b) (w 0xf02363c1810b65 0xa8415484a70d8a 0xaa419984a68d93 0x1b141e243338542)) (q (w 0x1b3616781488d97 0x13fc01285c90831 0x118e0c084628d9f 0xa5a368c1110781) (w 0x10620fdc1fb03ea 0x2e416346d3856a 0x88c0fd86a68dab 0x1b5e0fb81ac83f7))) (q (q (w 0x126427a82690da9 0x7ec36946d582d2 0xa9c33441fb8d4e 0x110c0b585848cd3) (w 0x188631083b28b0b 0xdaa369c339077d 0xb3c0db441f883e 0x15c40dc8596836f)) (q (w 0x13fc35382730402 0xd8c0b7812c8db3 0xee40cb837705da 0x7bc20683eb0766) (w 0x6641668215033e 0xa2c0098043004e 0x1734125824d0512 0x10b42e285bb0896))))) (q (q (q (q (w 0x13e410982c10856 0x98426b84f70db2 0x7fa096c3130a0e 0x13fc35a858f04a6) (w 0x6a4035416f83c6 0x1aa1bbc46908ca 0x5bc35a858f046e 0x13fc09684fb03c6)) (q (w 0x14020b7c50b025b 0x140c1a483430606 0x6b20b7c16f07d7 0x6e417a4465865a) (w 0x92c2e286688db7 0x112236ec50b0426 0xa640d6807f04fa 0x84435a820103fa))) (q (q (w 0x10ac2cd85c50496 0x98427f82c3086a 0x1262224c1af039e 0x6b423e827d016e) (w 0x13ec22482010412 0x1b6c0d784f90dba 0xd0c28081cf05ea 0x4b428180db0692)) (q (w 0x98428384ff02de 0x8dc2c740b78a16 0xa2c36280de825b 0x10ac2b885bb0616) (w 0x1ad416086070782 0x98427f83a507d6 0xb9c303857081bf 0x67c0d681970482)))) (q (q (q (w 0x5be189819903da 0x36c224c3490d2d 0xb34206816f0a06 0x6bc00980270086) (w 0x92c12682890516 0xb0421585c50b76 0x84c06f81cf0d6a 0x13dc27f86d909f2)) (q (w 0x2dc130850709ae 0xa5c129859681bf 0x1a9c13982b503ba 0x774035416f89fe) (w 0x9f42e481ad04a7 0xd64224469784fe 0x140c06d81fd067a 0xf042c782970222))) (q (q (w 0x6a412082370c4e 0x1a5c0e786b50506 0x13fc06f84fb02de 0x67c0cb40b7816e) (w 0x10c1668199081a 0xa2c00980270087 0x37e126824b0512 0xb0421585c50b76)) (q (w 0x67e08480fe82df 0x6b4166c2b90b11 0xd2436d8500867b 0x103628180db07d6) (w 0x1922224c1d703fd 0x1a6433081ad03fa 0xa241b0846e8c93 0x9740ff81d703ce)))))) (q (q (q (q (q (w 0xd860bb81b90422 0x96410884490511 0x11240fe831c8893 0xb1421585bb0893) (w 0x11f41ac863d08df 0xc9432c46978412 0x11be162846f085a 0x1a5c1d483730c7a)) (q (w 0xb4c2b8820908fa 0x63232cc0b706c2 0xeb42d282b90282 0xe342c4831f077e) (w 0x15c428586490656 0x10341b0865905a6 0xd8605b828709fe 0x76e2e7840f03b5))) (q (q (w 0x25c05d803708f9 0x129c2c2805709ea 0x5e404a83ad0c5e 0xecc1dc81ad06e6) (w 0x1fc27f850b0c3a 0x4e418040958142 0xeb2180c35f06c6 0xd8e1af83730daa)) (q (w 0xc9c1ab818f09e9 0x63e17e83030a0a 0x63c1e683270c41 0x30c21d83e107c6) (w 0xf44227846b06c6 0x13f421284230b76 0x99435682e709ee 0xf84236418f8582)))) (q (q (q (w 0xb9c28283cd082e 0x10ec0618300864f 0x6860d083e308aa 0x92c12680130085) (w 0xdc04b4043804e 0x13d42f48057017a 0xeb4317816b0886 0xecc1dc837302f2)) (q (w 0x7b40f781ad041e 0x98c13481db0932 0x9c1a8804304ca 0xa24145832700fe) (w 0x17142dd844b0b9a 0x13f427f842b085a 0xb9c10984d709ee 0x16422b420f8a16))) (q (q (w 0x1b541d6824500f6 0x6b404a846b0b8a 0x9c0ed81ed03de 0xa24145849903ae) (w 0x63c050826504d2 0x83c35682c50582 0x13f427f850b0c3a 0x256283821309ee)) (q (w 0xc241d484750291 0x6840f682cd035a 0x93c1328263094e 0x112c144828b0086) (w 0x13f427f85c50b76 0x84c1cd84d709ee 0x63e1d882e70626 0x6b4107c1b503fd))))) (q (q (q (q (w 0x76c25381ed059a 0xa2c0eb8027049e 0x13dc27e84ff0512 0x1a2c253424f8626) (w 0x5240e881ad059a 0x6841b181ed0596 0x98c1278423089e 0x10ac16282c104ca)) (q (w 0xb9c04a83b1031e 0xe6c27b84fd09fe 0xd8427c85070426 0xc7204ac313016e) (w 0xd7c0c7c37300ba 0xeca127c1d705da 0x9940ed81ef031e 0x75c013824f0496))) (q (q (w 0x112c2e682890516 0x10ac21685c50b76 0xc4c10984f709fa 0x81410081ad0466) (w 0xfbc144402789fe 0x10ac01385bb0a16 0x82423e863d058a 0x25428082d30ae2)) (q (w 0xd8427c85070426 0x106c1254027816e 0x126427a82690172 0x140417a81af02d2) (w 0x36c1f58349075e 0x13e410980270a06 0x9e05b850706c2 0x13e40dc86010819)))) (q (q (q (w 0x17242c4806a812b 0x8ec2c7418f89fe 0x100431641db8486 0x8ce21685cd086a) (w 0x11a41d482ef03fd 0x1ac35181a90476 0x8cc127c2b30b1e 0x78c12484ff0a16)) (q (w 0x2dc01384fb012a 0x8cc12782c48467 0x13fc0f1820f031e 0x9c27d80950492) (w 0x5a41d74095816e 0x93e2c881ac8467 0x93c131c1a904a5 0x52418483030b92))) (q (q (w 0xfac0a4426581b6 0x25605b809501b6 0x1740d6824309d9 0x7e427f85f30c3a) (w 0xeec0e883a88567 0xacc35485c905db 0x78c18e83230212 0x13ec27c840d09fe)) (q (w 0x6b40ed805c8567 0xbbe0fc861d0be6 0xbbc35482ed031d 0x78c18e83230212) (w 0x6b20c7c2d309fe 0x102a176c5c90b42 0xb4c1598249031e 0x9c27d80950a02))))))) (q (q (q (q (q (q (w 0x78c1bb4027816e 0x2de15b829c812b 0x9341258013032d 0xe741a983b28027) (w 0xcc40a2418f86ea 0xc6c0ff4197835a 0xace27f81b907ea 0x13e406fc21301bd)) (q (w 0x142c0cb86270566 0x16ec2e68579031e 0x10ac216842f0b8a 0x9840e786b50582) (w 0x142426b84f709fe 0xb9c28285070626 0xc6c1e984508567 0x8e416581ff03ae))) (q (q (w 0x19ac108866107ea 0x142427f81770372 0x5ba177c4fb0a0e 0xbbc27c85610426) (w 0x135c27b82e70566 0x141c27d8313004e 0xdd4073416f8ae2 0x10f421f847b01cf)) (q (w 0x9042e68579069e 0xb040d6842d085e 0x9840e786b50402 0xb9c1a8831309fe) (w 0xecc0f7867a8567 0xd7c228844f08e2 0xf3421f83e10186 0x181c2858375069e)))) (q (q (q (w 0x198410882390476 0xb9c0dc82b302ee 0xd4428384fb0626 0xdd433183a083df) (w 0x12642bc86070a16 0x6b413c842f0482 0x73c35a82010582 0x141c28484ff04c2)) (q (w 0xbbe1ba846e8567 0xbbc285832b0891 0x18f4162842b0b76 0xb4c159820908fa) (w 0x141c27d850903de 0x73c313828083df 0x112c26c42b38656 0x84c1ba86690b8a))) (q (q (w 0x112c1f0869a85df 0xdd41778669079a 0x1b0a177c21306a2 0xa2402181d705ce) (w 0x18f42e285bb0c8e 0x824160847d0856 0x84c177850b0656 0x5bc0f784f90ac2)) (q (w 0x142426b84f709f6 0x10e1898507004e 0x15c40b7c1b90c01 0x4b611f812c83df) (w 0x10bc2e68579031d 0x141428382c1085a 0x163c10884ee831f 0x78c27f85c905df))))) (q (q (q (q (w 0xb0421585c5041e 0x15840c7850b09f2 0x15c4013850903c6 0xb120c7c04303de) (w 0x11cc2d882090caa 0xcac28583750766 0x5bc169831d064a 0x78c28380270a12)) (q (w 0x181a0f7c18f0086 0x10fc073850b0b92 0x17342bc834f087a 0x6b4216842f03b6) (w 0xb9c10082050582 0xd44189850709fe 0x142c1ba827481cf 0xb4c18e83250656))) (q (q (w 0x63c0f7856101ce 0x9c284804303c6 0x19c24c40438a0e 0x19e130827104ba) (w 0x39e1d183550329 0xbba0c7c1df0d49 0x19f42e1419583c6 0x142c25e86270c7a)) (q (w 0x1b6c17e839d06ea 0x10bc2cd85bb0af2 0x142416084350856 0x11f41ac84fb0a0e) (w 0xfd410081ad0412 0x1b6c0e880270372 0x7be27f804301b6 0x984138805b04b9)))) (q (q (q (w 0x5dc313850a80b7 0x6b41ce821906ea 0x10bc1ac82010af2 0x7bc0e882c107ea) (w 0x6e436d82fd00b6 0x141c013850909fe 0xa220f7c04301b6 0x17142dd824b08c2)) (q (w 0x84c160842b041f 0x1724285427589f6 0xd641ce837507a6 0xeda177c4ff05fa) (w 0x142c2f4830186ea 0xc9e27f85c9056e 0x13d419381fd052d 0xbd40d7824b0422))) (q (q (w 0x15e41a1820505de 0x10b421785c50b9a 0x158413a82c10856 0x9c28481ef09f2) (w 0x9e283804301b6 0x10220f7c1d107e9 0x1a4a013c043004e 0x1932021c24b035e)) (q (w 0x4dc0604275804a 0x1d4184868c864f 0x78c27d82890422 0x9c2b8834103ae) (w 0x1d21a7c42b0b76 0x8840d643538366 0x6d42f5807506af 0x13d21b0c4ff037a)))))) (q (q (q (q (q (w 0xd3c16043638cb6 0x1a121a7c5090686 0x1a1c01281ad03be 0x6de16784ff036e) (w 0x9420f84290831 0x6bc2be83090d9e 0x8440db84f90496 0x15c41c082cf0c76)) (q (w 0xd0c160842b0b8a 0xd3e0138509069e 0x13fc16781ef0af9 0xdde1a181ef8372) (w 0xece013834f0736 0x79425e86750c65 0x16403684470932 0xd0c336858c8777))) (q (q (w 0xd0c0f18340879b 0xe6c1e684fb07a3 0xf362b88027069e 0x8440d284370495) (w 0x9d21f0c36b083e 0xe7417e857d036a 0x16ec2bc83e106e6 0x13fc215842f0b8a)) (q (w 0xb3c143839b09f2 0x15f213ac3430582 0x78434781b503a2 0xf861a181e1859e) (w 0xd3c1d9827509f6 0x9d62b88027079a 0x6b411080e10bd5 0x15f417d830900ea)))) (q (q (q (w 0xd040ef81e706c2 0x142427f8343059e 0x89c037825a8683 0xd861c1836a869f) (w 0x15c21a9c35304b1 0x10621a0c0270682 0x18ec012841f0472 0xc2416781b703c2)) (q (w 0x74431141e18702 0xe041d484ff03c2 0x9d413080270682 0x15820f0c3430a12) (w 0x9d42b8839b06ee 0x1a9a0f0c1e1004e 0x11f213ac4ff0402 0x9f433b43418412))) (q (q (w 0xeac0a3836e86ef 0xddc1418383046e 0x9c181827509fe 0x18f41a0427583c2) (w 0x9d60e782748683 0x81403a82370ced 0xdde280840b09fe 0xdda1d9c2010bf5)) (q (w 0x9d60f0802704ea 0x8141a9821b0cf1 0x1b321a9c5010816 0x195c27d43778606) (w 0x1d43478211079b 0xb5a1f5c201040a 0x140c10085fb0872 0x9c27f827507d6))))) (q (q (q (q (w 0x86c1d9427583c2 0x9d613a850887d7 0xcac0e786270359 0x181c11c807487df) (w 0x6b410d8074881b 0x15d425e440f89fe 0x13ea20fc64300b2 0x190c279841f0776)) (q (w 0x166c33a836b05a2 0x10d424c821b0482 0xb0413c81ad081e 0x9c27f8201040a) (w 0x12f2211c26103c2 0x13d40c0813b8276 0x105620a857a884b 0x4ac20a842509f5))) (q (q (w 0x5c220ac4f306de 0xc5e0c083b9062e 0x90411b83d50829 0x1ad41608281086a) (w 0x13fc1308423040a 0x9d41cd81e1004e 0xfac0bb42818a16 0x13ea1a9c35309fe)) (q (w 0xb04347842b041e 0x13e403a82110402 0xeda107c39b0ac2 0x13cc0c083170c9e) (w 0x8741e6431789ea 0xf5418b83b98422 0xb0421685cd086a 0x140c27f8201035a)))) (q (q (q (w 0xe6c2b0850b041e 0x9c1408353040a 0x190a107c27503c2 0x1a1c1b782d102a2) (w 0x6b420783870436 0x4ea140c4ff0402 0xefc09dc4fb02f2 0xb0627a8387078e)) (q (w 0xb041ac814f05f1 0xe1c1b7812b09e6 0xe6c14085610772 0x53e27f8201035a) (w 0x13d41e082970275 0x129c04286a08277 0x4ec2e482b909f6 0x8441b7812b09e6))) (q (q (w 0x13d40d781fd0496 0xe1c2068409029e 0xf542e28201035a 0x158416184350856) (w 0xe6c27f828109f2 0x9d410782050682 0x186a013c02703c2 0x16ec06f413b83e6)) (q (w 0x37e161842b0b8a 0x1b6a0a7c4390765 0x16041ce41e18606 0x16e0dc805a83e7) (w 0xa840f185950335 0xa9c27d82af094e 0x66e2858343004e 0x17ac107c1bd03fd))))))))) (q (q (q (q (q (q (q (q (w 0xa7416980510116 0xd0c2c781e3012a 0xa9c27d82a10336 0x142c01382af094e) (w 0x10ac2e28194812b 0x65601382a1058e 0xc74191832f01fd 0x6542b0841705a6)) (q (w 0x8640ed812d09f2 0x81414e81ad0116 0x13fc2c781e30402 0x13ec15784a70542) (w 0x7ca0cdc027054e 0x78417e850906ea 0x140c28582d70db6 0x16c284427589f2))) (q (q (w 0x9d416b805b83c2 0x94a0f0c50309f2 0x17c24c86af04fa 0xbd40a481af0c82) (w 0x92406d84ff0606 0x94e21582c68293 0x8442f186910535 0xbf417a8043037a)) (q (w 0x129c1508581073a 0x171415384fb055e 0x9c1ba82530896 0x13ec15081490a12) (w 0x36c0f08027054e 0x141c04a850b0336 0x142c0cd850305ae 0x1aec16b4043812a)))) (q (q (q (w 0x92402182610ac2 0x66c28180db03c2 0x12f42858507012a 0x186402c857e8087) (w 0x1fc04484bd0bd6 0x88c13085e30536 0xabc25382a109d2 0x142c15384fb0086)) (q (w 0x3843384095804e 0x66e11486b68293 0x78607081bd05f1 0x774129c21d0bf5) (w 0x9d627f829d0536 0xfa40b98137025d 0x13d4000818107ae 0x18420083d50072))) (q (q (w 0xb1c2bf847d086a 0x17ac25e80110412 0x9d403f808b09e6 0x135c27b81950686) (w 0x66c04a84f906ba 0x13ec15784a70086 0x9c150850b054e 0x460ca840a8003)) (q (w 0x13ec27f814f07a1 0x4de013850b054e 0x140c10082050d1d 0x4dc28085710692) (w 0x25400082610ac2 0x142c15384fb0086 0x8dc1174001804e 0x2560dc85fc8087))))) (q (q (q (q (w 0x8dc09bc41f09e5 0x10d42cd84ff0b2e 0x164341414f8372 0x10d42cd814f04ba) (w 0x13e425e84fb0372 0x9040bb414f858e 0x9cc166419b8476 0xc7c0f380fe84eb)) (q (w 0xcac1998281863a 0xb4c2b8840b0573 0x427d814f0a02 0x79c033414f804e) (w 0x198413a81ff0a12 0x15c2033c2610372 0xb0616982758572 0x13ec15484a700ce))) (q (q (w 0x5341d64067804e 0x97411d83f5029b 0x19ac17d805b0cc2 0x98427f81b902ee) (w 0x19c28180db05ae 0x16e00084f9029e 0x19e18583a50d91 0xc6c1e180dd0d89)) (q (w 0xa8403382f505f2 0xe72033c2a9094e 0x1b242e2837308ba 0xf7c17e80ef0026) (w 0xc6c2e782fb05ea 0x13fc0cb81450386 0xa9415084f709fa 0xb9c28382130546)))) (q (q (q (w 0xd541ce414f8a12 0x1134200845f0326 0x5e41af84f508a6 0xb2c18d83c307a6) (w 0x13fc0a781a507ea 0x16c10980270542 0x141400084fb0a0e 0xbfc0f9414f8a12)) (q (w 0x7c4033833c832f 0xe6c0d081c303fe 0xec427b84fd09fe 0x129c15182a50002) (w 0xb9c18980270552 0x173c1ef801280cf 0x19c0a781fe8027 0x16c109842b0896))) (q (q (w 0x19e163850709f6 0x92a0a7c1790cfd 0x19c0d0c1af0b96 0x13ec283805b0426) (w 0x100408d814e80cf 0xd7c183845306b6 0xb2c1e183730d8a 0x19c15c832b0c0e)) (q (w 0x9c15484a70542 0x13ec283805b0426 0x9c00082c10002 0x68417a406789f6) (w 0xd6436541a18606 0xdcc17d82f501ba 0x4c0d781c5073a 0x10bc2e285790496)))))) (q (q (q (q (q (w 0x13dc27e82c70856 0xb060d0850905ce 0xf0c1c883390885 0xc1436286c9035a) (w 0x129c15084ff060e 0xb041a142cd8552 0xa8c15280010542 0x84c01382a9094e)) (q (w 0x36c27d850700b6 0x19c28182d700ce 0xc2c0b683ae80cf 0xccc36086c882db) (w 0x8cc18183428583 0x5b6013816d0582 0x102c01382750001 0x12640b6850105a6))) (q (q (w 0x19c130856104d2 0x427d805b0492 0x190c03f845a80b7 0x17e40d640678536) (w 0x13fc033821902db 0x13b40b640678372 0x15cc21582c704c2 0x36c36d81d100ce)) (q (w 0xa8427f81b902de 0x1582033c05b004e 0x65403582610b12 0x16c01382a103c6) (w 0x5b603384f90002 0xbd20b7c1b50d55 0x5bc127830303fa 0x8ce0bf8174832b)))) (q (q (q (w 0xbba124c16d0685 0x141c17a83050b02 0xa5c0ee81950a12 0xa840b680db0422) (w 0x412484ff004e 0x84414b81fd00b6 0x65601382a100b6 0x81428482ef05e9)) (q (w 0x92c1a181af0342 0x10ac21785c50af2 0x19c27c805b058e 0x654283816d01b6) (w 0x9841328560832b 0x13fc033816d032a 0x1aa2033c05b0002 0x402d82a103c6))) (q (q (w 0x102c013806705a6 0x7ba02dc0670a02 0x3bc2214067836e 0x6d40e6813f05ea) (w 0xb3c03a837106d6 0x10640b7802482db 0x172c0094195859e 0x65c01286048027)) (q (w 0x65428480130386 0x19c27c816d0422 0xb9c16782b90a0a 0xa9415084f709fa) (w 0x13ec01383330546 0x1d2009c00100b6 0xae43038365040a 0x4c2b840258542))))) (q (q (q (q (w 0x402d84fb004a 0x59c1d54013804e 0x166c09b40258616 0xb1c0d684350436) (w 0xd0c10584ff040a 0x402d80270026 0xe41e4406789f6 0x12f42ba806300c2)) (q (w 0xeac284815b06fe 0x13d40c8812302ae 0x166c26b84f709fa 0x5e40a780e509e6) (w 0xe1c20083c10d92 0xb1c23e81ad086a 0x19c27c8209040a 0x13fc1a1820b059a))) (q (q (w 0x13ec000805b0542 0x140c16b8013004e 0x54c31c40138026 0x7fc10d81f1035a) (w 0x13fc0dc817704ba 0xe602d801304c2 0x18e1c0862f0d91 0x98403180390ac1)) (q (w 0x9c000805b09f6 0xecc2b840398026 0x9c401c8499048e 0x13fc03185090ac2) (w 0x129c02d80010542 0x98401384fb0552 0x15fc25e40138026 0xe603f864300b2)))) (q (q (q (w 0xa140d983bb04bd 0x9e401c82d10d0e 0xa5c14d858f03ba 0x13a4111826103f6) (w 0x16c01382a109fe 0x201cc0130002 0x18e009805b07c2 0x110c0de80e10bc1)) (q (w 0xdbc027813d0bd6 0xcdc12985e30536 0x13fc1de83c10672 0x1d61c383b280cf) (w 0xa8427f806300ce 0x16c0098001004e 0xe400884f880c7 0x4603185010026))) (q (q (w 0x1b140b581110319 0x18bc1d684990782 0x158413483810832 0xe400884f904c2) (w 0x9c150800100b6 0x46109824c8003 0x92a000c3630001 0xdd404840138426)) (q (w 0xa242ee8250804f 0xef435a83a88073 0x18e157869480b7 0x5e00b804d0189) (w 0x972033c1e3041d 0xa9c36340e58376 0x4de15781d88247 0x53e0c382af0b65))))))) (q (q (q (q (q (q (w 0x165a0b5c2cf0645 0xdfa0b6c25d046e 0x1ae20cac11d023e 0x6420cbc1810b4e) (w 0x191a0acc17b02b2 0x8dc1b541a18552 0x70e16781b78482 0x73610986310ae9)) (q (w 0xa5a0ecc1f90641 0xa220eec29d00a2 0x177412541ef8b7a 0x4341e141fb851e) (w 0xb3c233420b8216 0x6cc0ff42478d0a 0x93e2d381928493 0xa7c14e82390dad))) (q (q (w 0x5b60b6864284a7 0x6ec30c823704b9 0xc8c0cf831c8377 0x9960dc82fa833f) (w 0x94e0ff81c904a5 0xb7c17086db0aa1 0x5b60dc816c84eb 0x1f2144c2090251)) (q (w 0x48435c40f381e6 0x8b611c822c8573 0x1192160c30305ed 0x7d419142cd839e) (w 0x2bc24041f5863e 0xabc16140af8982 0xbbe197831e85af 0xbfe1488239045d)))) (q (q (q (w 0x1324003800b07cd 0x138218bc4c9001a 0x148c003800b001a 0xd6c0fc833e8637) (w 0xb2616483a08667 0xbea00ec1bd0039 0xb3c17b4337859e 0xcfe11c822a867b)) (q (w 0xef21a0c60b0729 0xd041c943538da2 0xd5615484a88683 0x421acc32b06b5) (w 0x172415e40118836 0xd8e12182bb03ee 0xeac1d681d30ccd 0xdfe1a384bc86cb))) (q (q (w 0xeca1b3c36705a5 0x18fc303419b8336 0xd8c1e143918656 0xc0c1ad4363877e) (w 0x131413381f28727 0x134c18783730336 0x80415882ed077a 0xd6c17e84c90766)) (q (w 0xc642f884cc8337 0x16ec0ba828d03ae 0xb1421a842b07aa 0x66c26382a9010a) (w 0x5e406884790166 0x13040c584a50216 0xce41028363097e 0xc4046419b8992))))) (q (q (q (q (w 0x66e104819a8563 0xbb626583490999 0x18bc18cc38d0765 0xe562da81908693) (w 0x15da1cec32b077d 0x74c18843a18236 0x133a1d2c3a701ea 0xa9c263437f86fe)) (q (w 0x74c0e5857c874f 0x77c0fc868483a7 0x13240e181ad0773 0xe1406e83168777) (w 0xeea1e3c2cf06d6 0x3b418b43bb836a 0xc5a076c2cf070a 0x3b41b681310ca2))) (q (q (w 0xd5a076c2cf0776 0x3f434283e703be 0x6f426480ed0212 0x8841f340ed836a) (w 0xc8c0fa81e7035a 0x6f416784c901da 0xc2c17b40ed836a 0x1a1419a83c7062e)) (q (w 0xe0c1c281ad03be 0xb3c26480ed06d6 0x28404c40ed836a 0x10ac16a82c3094a) (w 0x92c20e85c507aa 0x7d626a82a704ce 0xcac125c347099d 0xac25f84bd03ea)))) (q (q (q (w 0x79c3428323005e 0x8f411084c707ce 0x10a42628211043a 0xae16784310256) (w 0x91c0848653062d 0x7f416786850646 0xac1b5838b070e 0x3b426983b9035a)) (q (w 0x13240dc81bd036a 0x6b2015c1af059e 0x91a076c32d060a 0xe2407683110346) (w 0x4c41b68431070a 0xcc07e8685062e 0xb3c17d80ef0992 0x3fa07ec02b0afa))) (q (q (w 0xdfa095c0fd01ae 0x4ac11d83990606 0xf9a0d1c02b0afa 0x14e02981f581c2) (w 0x3f402981a306d9 0xac16782fb0762 0xbec09981f480a7 0x13540cd824a8347)) (q (w 0x12f40d1837100a6 0x3bc07e812b062e 0xac2be82cf05f6 0xc5c098843080a7) (w 0x13241bf82ef01da 0xac2be82fb01de 0xae1678053063e 0x1282029c1d10621)))))) (q (q (q (q (q (w 0xac26840ed84d2 0xeac12082cc81fb 0xea2095c3af0666 0xb940d582e10506) (w 0x2ec23c419b834e 0x7c40ec41a38162 0xf040fc8616834f 0x6ae0e786b506c6)) (q (w 0x2ba0ecc05105fd 0x3420840af8346 0x67616f819c8347 0x53a0fac5ef06c9) (w 0x36419d414f816a 0x9de13b8698848f 0xa0e218839906d9 0x23600180050119))) (q (q (w 0xd6a166c1e304a5 0x3fa16ac2e105c6 0x17643428033020a 0xbbe0f1856e8067) (w 0x17da0c6c18d0781 0x151217bc00303ce 0x1b4a17fc54106ea 0x32a185c3390682)) (q (w 0xb7c003800b001a 0xc7e00680c4862f 0xc32199c23b072d 0x73c1d7430d83a2) (w 0x1b424a41d183a2 0xae01584cc866b 0xcee0b18167062d 0xd5e0c985b70601)))) (q (q (q (w 0xd6e0068007018d 0xd961a6834b0aad 0xeaa1b5c081095d 0x21c1b5437f8702) (w 0xe161a683ec86d7 0xe2e04280870949 0x143a1cbc0830951 0xec624d84bf00be)) (q (w 0xd2c245803b0999 0x123c01d84d08773 0xdec1f284588777 0xea2097c139025e) (w 0x209cc2e505c2 0x78c29e82e18696 0xaa429a82a1053a 0x64c1ff85b1058a))) (q (q (w 0x82424280bb02f2 0x3ec000437b895a 0x181c1d4c53d02ea 0xea21e3c07f02f2) (w 0xdec03f83c703b6 0xfe42c385390766 0x151415485350542 0xffc2d882c5055e)) (q (w 0x121405d81790326 0xdee28784ad0412 0xf8a1d4c03b0989 0x94a155c2ad0556) (w 0x78c0ee43c783ca 0xab42258404879b 0xfe4136826f054e 0xab60c880270bea))))) (q (q (q (q (w 0x21c0ba869d07e5 0xf460588181054e 0x14d21e9c3030755 0x9842c143d784a6) (w 0xca61e5832887bf 0x78c29a80870c89 0x77c19043cb83ae 0xdc4218822a87c3)) (q (w 0x20434f817287c7 0x62c27243e58306 0xc1c1ac41898312 0xc1e1c083c08317) (w 0xf7e2ef83df075d 0x4ac1d78241048d 0x14fc2ef839307a6 0x1212095c53b0a72))) (q (q (w 0xec24242478412 0xcac18c805a87a7 0x14e41a3853f0bbe 0x14f202dc34b0a7a) (w 0xd3402d43e98696 0xa5614a832280b7 0xf5a1f5c3470a7d 0xc8c07c802f07a2)) (q (w 0x14ec16783cb033e 0x14e41a5834d0a7a 0x6441fc85bb09f2 0x151428781810162) (w 0xba406143cb898a 0xed41cf843b062a 0x9bc2e685790556 0x9c15683fb07fa)))) (q (q (q (w 0x131405881910bea 0x14c41e5854105fe 0x143c2a281810a6e 0xbc12940278a86) (w 0x78c0cf826f8646 0x45c1e885350557 0xd3429e853b059e 0x13e428785390696)) (q (w 0xd5a156c545098a 0x60415383d10226 0x9b402342e98162 0xf3c20982c30186) (w 0x11cc0ca844b0b62 0x11e180835708d6 0x77404580670b59 0xabc25681e3053a))) (q (q (w 0xba429a80470542 0xd2c1a6853d0a76 0x138c29b80b109f2 0x15042a1850f0302) (w 0x56c15682ff098a 0x9e2a28543004e 0x11e0b1816709c9 0x19e082810d0641)) (q (w 0x5d40b88045064d 0x11c09283d2808b 0x147c26284f9004e 0x30c1a683de8187) (w 0x46c0c983ff0b62 0x9c28785450302 0x14fc262851f09f2 0x4161a6853a8187)))))))) (q (q (q (q (q (q (q (w 0x9c023832f0726 0x11c1a6812a808f 0x13e4013853f0186 0xfa427c83470a3e) (w 0x2c4262402789f2 0x9e28f8027008f 0xc2a061c0650b59 0x16e2086c4e50216)) (q (w 0x41427c412581ea 0x4ae1d48484820b 0xa320adc2cf0d11 0x161c2dd81750cba) (w 0x12b40bf819307f2 0x172415d85350c52 0x8340b3c2a10a72 0xcac28f811b0252))) (q (q (w 0x18a4089858a82e3 0xaec0b382c502f2 0x5c434083630b92 0x34c06b83910542) (w 0x13e428f850f0a72 0xd8a0b3c0270656 0x62c34084e5020e 0xcac29c80330bb2)) (q (w 0x434093812a8067 0x48412340338066 0x1a041b1818906f6 0x4140b380330316) (w 0x9c27c85390656 0xfa427c83eb0a3e 0x9c27c805b09f2 0xce10682d8804f)))) (q (q (q (w 0x5a4184827f075d 0x147c023802680b7 0x12d41ba84b6804f 0x41601d84d4808f) (w 0xe4a086c2a7076d 0x1232085c1110216 0xec24941278076 0x59e005835a8257)) (q (w 0x13520b8c33107c1 0x44c0c94189874e 0x15cc1f883f902ea 0x45c0ba419587b2) (w 0x8360c983f90b0e 0x21c08a8117032d 0x91e18183ae832f 0x7c03480e10039))) (q (q (w 0xc0028092803b 0x15c4167834284db 0xa361c683ac84ff 0xab608a80b10419) (w 0xf9a03cc23f00f1 0x34203423f80ca 0x12aa006c00b000e 0xaa425542d9814e)) (q (w 0xebc13e83b285d3 0x122a13ec1690606 0x41424942ff8076 0x49e09384ce820b) (w 0x2ae05880ab0939 0x2e605880b90929 0x1a12006c5550019 0xa02180c16b0212))))) (q (q (q (q (w 0xbdc0cf42818656 0xc9e0ed8402862b 0x11fa197c1db0731 0x27c01d8487010e) (w 0x1bc03880ca86af 0xdee045829886b7 0x1b6a0fec1fd0531 0x2541ad429980a6)) (q (w 0x9760dc825c8723 0x1e0058007063d 0x96c12f81cb0509 0x72e1c081f48017) (w 0x12ba0fac3550a21 0xc8a142c6370aea 0x8f403e431f818e 0x128c134853e86ab))) (q (q (w 0x3b6076853c8727 0xe6624d82690a1d 0xc3a1cfc0310bed 0x35c185430f85aa) (w 0xb6e16d83288617 0x4da053c0a707c9 0x4240b34137816a 0x21604281a08213)) (q (w 0xa620b3c2670a1d 0x68636d826501de 0x14fa14cc2a10b1d 0x146a194c56904ce) (w 0x904005416782ce 0xd3c099806f06de 0x1bc2ea4241844e 0x2ac05c84c0874f)))) (q (q (q (w 0x55406980e28157 0xdba05cc327065e 0xafc0a880e38486 0x164c08642bf8c2a) (w 0x22c05b410d854e 0x30e03680c2816f 0x984133825b004d 0xb6616c84c084b7)) (q (w 0x30e02580c3092d 0x10bc200857901cd 0x1482073c2c7086a 0x2c425242e985d2) (w 0x132a05ac2d9016a 0x216cc5250162 0xd34289432786ca 0x47c022432f8002))) (q (q (w 0x1ae40c8811d0226 0x149420083d50302 0xb0c1a684350a9e 0x65c2654045854e) (w 0x41a685250227 0xd342af411d865e 0x4741d4c001023f 0x5e42b78362823b)) (q (w 0x132c04381e7055a 0xcac1a685250aa2 0xcbc0008571023a 0x41c185411d864e) (w 0x4321dac2810c06 0x157a1dbc3750302 0xd3429285130226 0xc9c00082d3076a)))))) (q (q (q (q (q (w 0x1142af41138ae2 0x99c000834d0a26 0x5e403a83be808b 0x15442898087055a) (w 0xcac1a684cb0a4a 0x1161ae8001008a 0x33c06486030505 0x9a03ac0cb018e)) (q (w 0x44c1938571008a 0x17b41008278808b 0x114113834f0482 0x15c4193811300ea) (w 0xedc2784045823a 0x33e27084dd07ee 0x44e000834d0a8d 0x3d40aa4045808a))) (q (q (w 0xcac1ac830f01de 0x3ae0aa80eb01df 0x41e30181070501 0x149208ec3750d29) (w 0xa060008241869a 0xa0e16981e30629 0xa7411281e90709 0x60408e42258536)) (q (w 0x144c2ad855f055b 0xa0c11282a1069a 0x1141408001064e 0xc741718252844b) (w 0xe9c1b2838503d2 0x8941308267004e 0x7a6022800105a6 0x89600083b506c9)))) (q (q (q (w 0x7a60f482d30ae2 0x183c11482f707d9 0xd341b281e3053e 0x7a602281e90002) (w 0x12aa067c0cf09cd 0x7a2141c52f055e 0xc3e19382d30bfe 0x5d40ae81010181)) (q (w 0x10041ea819102e6 0x47416e8379086a 0x604153810d0586 0xa041d4832f0246) (w 0xc3c067804100fe 0x24a067c11303d2 0x9c4061825b00a2 0x7a418780cf04ce))) (q (q (w 0xb4c0f1831e819f 0xa0c0c1811c8203 0x1434295852f0956 0x18e0c380628227) (w 0x12a42f382990d29 0xf74060406380c6 0x10d40ae80a707aa 0x53c09b84d10a32)) (q (w 0xde41ba818705ae 0x11e03182dd008e 0xa8407c858b0585 0x179c0f1858f0646) (w 0x22408980470a3a 0x1fc080804100a2 0xa52023c2d30bfe 0x30c1d3825b018e))))) (q (q (q (q (w 0x9841338271004e 0xc9c06785ff008e 0x10d2023c2d303d2 0xb4c11240638742) (w 0xdc2023c571008e 0xa5a053c04f00a2 0xcb417b8223057e 0x17fc19082df0656)) (q (w 0x1d4018802f0116 0x11c193857103d2 0xa4c03340c1808a 0x3bc07883170416) (w 0xdbc05c838901d6 0x13c0258051014e 0xc9c0f485710182 0xb62022c045008e))) (q (q (w 0x1160228001069a 0x1142ae834d0a11 0x11e1a9818c808b 0x18040cf81bd05a5) (w 0x1862025c00303c6 0x13e00281bb045e 0xda417c83a502a9 0x25406d405184ca)) (q (w 0x2560f581fe80cf 0x2e616f82e30639 0x2b605680a508ed 0x15d421080870515) (w 0x30e05885268183 0x205dc0bb0915 0x4e431140c7832e 0x3ae1958680819f)))) (q (q (q (w 0x38a077c59d0a51 0x2cc23c40e38472 0xcac1b140b3894a 0x2ca089c5d10203) (w 0x1741de40ad815a 0x48e2e082508167 0x4de04f8575072d 0xcca09cc03b0001)) (q (w 0x50e20b82470286 0x3920a7c0350131 0x24039407180e2 0xd1c2b340e58006) (w 0x14320bac5070412 0x84c1474183810e 0x646210828e831b 0x1afa02ec38d00b9))) (q (q (w 0x4e424041bb8672 0x2bc1ca81e98982 0xeca0f5c20902f2 0x46c16a820b851a) (w 0x824057831b0326 0x364105419382f2 0xb1421a84010326 0x7ac0ab8209015e)) (q (w 0xd8c02e83b28327 0x1760c982050ba2 0x17602e80d50691 0x4de14281370a21) (w 0x1741c781630759 0x58e172831880bb 0x17602e82a10166 0x16ba059c0a90c69))))))) (q (q (q (q (q (w 0xb0a010c02100d2 0xac414d4193854e 0x59400641eb852e 0x21c28b400d82c2) (w 0xfbc02e41658a96 0x88e1a380008417 0x181a112c123013d 0x8141d985c903b6)) (q (w 0x96e0f1826e83b7 0x402024c04900f9 0x8ec11740eb81d6 0x992021c043075a) (w 0x5a40cd406780ce 0xc1cf41018bde 0x9960f881fe845f 0x6b209cc1390921))) (q (q (w 0x1bc12f426f84ca 0x98a12fc1b9044e 0x99c1634263856a 0x42617181088503) (w 0x12ac26080a30901 0x1a411f40a3815a 0x6e40288642815b 0x8fe2b7865e80a3)) (q (w 0x24c04780290139 0x126c0af851a8053 0xc1c0888418811f 0x12a40c3851c8127) (w 0xa404d409d8bce 0xa74116829e8053 0x8ac00b80488137 0xc8a024c1e303ce)))) (q (q (q (w 0x2da084c31d0212 0xd2c29340b783ca 0xa9c303852e8223 0x57c26941878542) (w 0xb84015422d892a 0xe2c254402b89a2 0x20e1b585110106 0x29626780a50965)) (q (w 0x9ae269826b0929 0xdba141c1a90765 0xe0c10e812d0b7e 0xb3c05342858766) (w 0x6ae2e881aa814f 0x6b2145c12d0ad9 0x163a0e9c1c303a6 0x148c2cc428d856e))) (q (q (w 0xa5608880008527 0xb3410e828d0119 0x43c18d408d834a 0x8404c802902c2) (w 0x7c05e805700ee 0x1ac2010c26d00d2 0x130424e80ab04d2 0x15c03c80208053)) (q (w 0xa4034801f017a 0x13042868521010e 0x7600e8240803f 0x23429080870052) (w 0x147c2918293052a 0x86000850d0982 0x130425580810051 0x4286851f003a))))) (q (q (q (q (w 0x7c0258110803b 0x7401080010a3e 0x7a427085230b32 0x7e0a48364803b) (w 0x3fc1d580d10619 0x67c190868506ce 0x7c41d981f90686 0x1a42f781550006)) (q (w 0x67a010c1a902d2 0x36c00f402983be 0x4d406b80ff034e 0xc00080050042) (w 0x7e0b4806902aa 0x4fc09a83830c49 0x7c35783af075a 0x1a40aa85ef000a))) (q (q (w 0x9140d6401f82d2 0x1abc03e81d1075a 0x5a403482650202 0x5600f80150036) (w 0x144c00dc30303c1 0x7e1a3834d0a2e 0x8626786b10945 0x15e00d827f0291)) (q (w 0x6f402b860101b5 0x14402740578292 0x384001835b037e 0x594010404f8292) (w 0xd1c01384cf0726 0x13c00a80ab0002 0x151a00dc01b00ae 0xd34010c4cb032e)))) (w 0xb1c0ab8062809f 0x148c2f782d50156 0x1c413086a704f6 0x518402))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,1026919682631073959),(5,9150553451042148909206),(6,1080965626938466416),(7,657604719695413264),(8,34760011924706101771370518),(9,12618090910408166268998),(10,136903560208519),(11,116009685147786),(13,16711999623),(14,117657543196736),(15,136898257829935),(16,569518309140589345071086034976),(18,136905574113449),(19,1753174),(20,129207784546442),(21,15503081502),(25,76473450484243692306800785),(28,27808651550416138681237526),(33,9187568539678109270162),(34,16644882566),(35,1139544860908748956),(36,39050453906558710195383569001162678408),(37,133056679338119),(39,69521277971243006419132448),(40,136905372655751),(41,136355549880488),(45,136904701452441),(46,139104932995288),(51,1089998117846433931),(53,8929215044004330766538),(56,14497276039),(58,74962367019223544285446278),(65,119857236664347),(66,3357703783266283421725),(71,1116976274834145337),(72,36574286084320138514333728),(73,1139547611231649965),(74,1053962173263954058),(77,8929210537655118545042),(78,138548934615101),(81,10470162465),(82,1080949679992610849),(83,1094503917570711699),(85,1245217),(86,84122774093854),(87,1179681),(89,10551929459065653248025),(90,1277985),(91,1026941124986773643),(92,15772459210),(93,1053921484755968033),(96,27808651527885493341773846),(97,128649974259743),(98,91819019944070),(99,4612095881731566207007),(100,98416089710726),(101,124804368777350),(102,14905419600110310195234),(103,9187577558973267247304),(109,16242262243),(111,19109802627393729415829663466138124320),(113,133605495578802),(114,117657945956491),(115,4464621020978478514208),(116,125732122414916735919767560),(117,9335137998015148032176),(118,1053959970750283865),(119,1080949679992578107),(121,65288783458239153595138196),(126,129208119345182),(130,138548129792047),(131,1139543212648317117),(132,1058470170803470504),(133,1121528813870096557),(134,4612208486017848016928),(137,1139543212648104124),(142,37783396492987540009615392),(143,138553901154351),(145,1292580927314640918),(146,127008761127081),(147,131951059927087),(149,1134986279256449055),(150,129207314882773),(151,4427745561524495081490),(154,133052988022930),(155,10552519480644684996630),(156,136349106503711),(157,1026942225236975816),(161,76171514204273961841918163),(162,9335169527061367455956),(164,15503999111),(166,1121530462130725015),(167,66496823744058005491163275),(172,11806208973589042167833),(173,1139544312159985845),(177,139104933028081),(178,1080983764852793371),(179,136353803870266),(181,1094503917571096746),(182,127008895590550),(183,136904701657289),(184,139103993176234),(186,16241533042),(187,127008090284242),(193,50032074285083),(195,9003096604679315611712),(196,138553095594014),(197,9335137998015349260457),(198,12765664862997775466522),(199,132506923581645),(200,1292583126337929242),(201,1585335794418778144),(202,86742825904327641916506138),(203,37782289463144991374442527),(204,32039338462675541940060166),(205,136904567341208),(206,1090000867430719627),(207,129207784521866),(208,1117024664487215319),(209,1026919683100868776),(213,16980320444),(216,391851652568793113),(219,133605831155925),(221,1139543211641249949),(225,1094503917571219669),(229,76473745663680668939780263),(230,284753715345052498618726211606),(233,8966176092744169758924),(236,133055739748507),(237,1139543212648333531),(238,120960977551507),(240,15571148935),(245,990912328638890130),(247,1589821252104241226),(249,544999333566283808),(250,119857237172282),(253,27506309415048039130251290),(254,990912328639242394),(261,9335174030111171969228),(262,19647258443765338683473946),(263,15503802503),(266,14942159955973048975366),(267,1589839395724034140),(273,113),(274,26297162157915841098891286),(278,1116976274834137118),(279,126458199761035),(281,11584848044703789326362),(287,130307430449354),(291,1121528813870317752),(292,14430060745),(293,16106512414),(295,19647258443765338347929626),(297,125359024062618),(301,1058471271926030475),(302,127008090284182),(303,133606166683795),(305,1139543761330290893),(306,1679558),(309,1116976276444995614),(311,125358554284230),(314,15369691238),(315,1121529362753708233),(316,1026940026482163865),(318,1121528813870416025),(319,16309420259),(320,193522167373856),(321,16175104205),(322,9187573055923731333339),(324,132503030825128),(325,1058471271456252108),(341,129207918936283),(342,309521584070553927759105056800),(345,9335169526511544508630),(347,1026942225773822109),(348,96718677547955175890878481),(349,1139536064882999453),(352,1121528813870399654),(356,4464634533977927385120),(358,129207918878874),(360,15705358563),(361,16242229475),(362,16175112368),(365,277331515939561726010775109666),(368,107),(372,119857237172288),(374,15705358366),(375,15772377289),(379,129208053055627),(383,1053921484755820575),(384,1094503917571096749),(389,9335169527061702738093),(392,1117024664621220008),(395,124806650757288),(399,8670987639219748421766),(403,1917158),(404,1117024663345430617),(407,1884218),(410,118207633670168),(411,1094503917571063974),(413,136904432885932),(414,1094503917638443174),(415,995415378779332754),(416,9150688575525389566132),(417,1966314),(423,133605160050835),(426,65289853522526062416937096),(427,86446239531406310368337942),(432,1121529913046376658),(434,15705358383),(443,9187573055923731357912),(445,8117553796212875042955),(446,2515308503280075497729613917339700),(447,1139547611231748280),(456,1058472921260548247),(457,1080981568514555993),(460,117657945448506),(462,1139544862318485692),(468,16913318012),(472,117657945194519),(473,16175104212),(474,9335169527061703123170),(476,15704653871),(477,133050571571247),(483,125359023669387),(484,14351864145614343323654),(486,129207382007955),(490,3547451),(497,8966135553199758000274),(499,80273610948638),(503,9335137998015148269772),(504,3416379),(512,3547457),(515,1080944184179867760),(531,1950094376806252576),(532,133605831188693),(536,133605831123122),(537,9335151511563212128460),(544,1085494518957547718),(546,10588976081698453446681),(549,3383667),(561,616566985867709920896671506464),(587,684627416971264024),(605,13651113095330674655303),(622,80273610948666),(624,80273610948672),(627,981864992377716826),(695,1654985),(696,1966310),(697,3383583),(698,10551947470165694996502),(700,3449209),(702,1094503917638443206),(703,396334361475235862),(711,129207382008018),(716,15302557841),(717,3547423),(719,14698463371),(721,14430052502),(724,1139547611231568050),(725,563009331008897053),(728,3514721),(738,3383639),(739,3088727),(740,1139536064883155144),(743,14315123807345938333762),(745,1139547611231617208),(747,1139547611231699122),(749,3416411),(754,16108044318),(763,126458200146054),(765,132506453704908),(768,15772377286),(771,1139544862318485724),(772,139104060407989),(774,129207314825370),(776,15503909066),(777,702630265642000443),(778,8412710711340798935190),(783,13872496542762007986201),(789,13288824971),(794,10551929440923711389721),(796,15503794342),(797,1099011915513651410),(800,396364600662294550),(803,3394610785512663023642),(805,139103993348301),(808,136904701657257),(809,132506655146153),(818,136905506963637),(823,136905506832565),(825,9187455947488468992185),(834,1094504467595583690),(851,1121521666105204940),(855,1121521666105114777),(857,76171514204273961842016477),(858,15302631641),(862,139104932921525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2356530,get4 s2356530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2356530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9c134834d093d 0x82c15c855e80af 0x7c1a683650912 0x10d420082090402) (w 0x2ac0cd8057058e 0x1400e80150002 0x15c400d80510006 0xbbc2e440058036)) (q (w 0xc4200ac1e30172 0x101a00dc1d501ee 0x9d4137401f868e 0x5dc10d80518372) (w 0x18e09883e280af 0x1a60ba83bb0a0d 0x13d203bc27101cd 0xcdc0344079868e))) (q (q (w 0x2061b8806880fb 0xdea046c5a900d1 0x4d205cc1e5056e 0xdb403440d186ba) (w 0x39e1b7806881af 0x36a07bc2cf00d1 0xe0403440db86ba 0x4061c3806881ff)) (q (w 0x1a2087c21b00d1 0x8840344111843a 0x4d61ae82308263 0x1a209fc22900d1) (w 0xe0c0344161844e 0x4ce099806882eb 0xb4a0cdc35d0339 0x19bc034419d86ba)))) (q (q (q (w 0x5161ae8144834f 0x1a20dec57d00d1 0x10c403441bf8852 0x7561bb806883a3) (w 0x1aa0f4c68500d1 0xd3c034406b86ba 0x6de0db806883e3 0x1a20fcc35d04ed)) (q (w 0xd741a041c38386 0x7661ae81d88437 0xc2a10ec5d700d1 0xdfc034422186ba) (w 0x8a62e98068844f 0x1a20adc15b00d1 0xf8c03442318cca 0x5ae0b580688483))) (q (q (w 0x1a2134c27f00d1 0x18ec034426d8602 0x72e0e5806884df 0x1a2138c35d0769) (w 0xd74025407580ea 0x50e1ae81428097 0x10a13ac33d00d1 0xd74131404386ba)) (q (w 0x19e1ae806684c7 0x1a212fc25f00d1 0xd7404d427786c2 0x24e04980688137) (w 0x1aca13dc28500d1 0x18c034427f86ba 0x29e053806880c7 0x1a20e9c1d300d1))))) (q (q (q (q (w 0x38c034405780ae 0x38e077851680d3 0x3be31a82130889 0x1102142c209015d) (w 0x184c29741c98392 0xa2416a428d813a 0x155206ac0d901aa 0x9aa06ac0d50446)) (q (w 0x3661f380ad000a 0x9ae05682f705d9 0x181c26381890071 0xbac300813b03ae) (w 0xbb410281ff06e6 0x1174267861f0746 0x134c11685c5068a 0x3640028019049a))) (q (q (w 0x9ac0728073092a 0x1304026821100b2 0xe606a84c50996 0x13401c81350055) (w 0x9342e383a28057 0x784269822d05fa 0x39403980d9000a 0x1304026821100b2)) (q (w 0x190206cc039098a 0x134c0ff8267035e 0x133c104827d015e 0xe42628059068e) (w 0x2b401581e50002 0x19a015c0d501b2 0x1da01cc0cf029a 0x133c01c84d3045a)))) (q (q (q (w 0x1b405583350982 0xf9c0d2810f0476 0xac12a804d00e2 0xaa40f782c48073) (w 0xb40188099094a 0x84405f81ff03ae 0x95403883e704ae 0x8f403680ab009a)) (q (w 0xac10c84c70472 0xeca01cc0390412 0x79c2f2407781aa 0x1c41f3803900ee) (w 0x7fc015804d04aa 0x642015c02b04ae 0x11fc1ab8039810e 0x3c0f280ab890e))) (q (q (w 0x2b6108803b03ae 0xb9c033863900ad 0x7fc05780ac80af 0x134015825500e2) (w 0xe42ba406780b2 0x19e03380008073 0x54c02180570089 0x1c40268599021e)) (q (w 0x794033814b04aa 0x1662021c0d503fe 0x137401c84e70432 0x10c27084970152) (w 0x1b40ff81d700ce 0x84402c825500e2 0xe606a802b009a 0x47a021c601064d)))))) (q (q (q (q (q (w 0x15c428980210c0e 0x74000834d06ca 0x134115823b067e 0x252010c0390086) (w 0x8ac09a81a900fa 0x18e408881ac8087 0xbec300826501b6 0x134010804301aa)) (q (w 0x7405880170072 0x5e01c802b009a 0x2bc01a862b0131 0x26200ec0b50142) (w 0x72010c02d0062 0x167c19f822b047a 0x12bc07d8232803b 0xa3c29085490a22))) (q (q (w 0x20c1ec83f10bb6 0xec055402d826e 0x40168021017a 0x84402c81d703ce) (w 0xcfc01580e5003a 0xe400b822b047a 0x5c2cf81ff009a 0x35414883c6802f)) (q (w 0x22c05a8224803b 0x84400e829d00fe 0x7601381e5035e 0xb600082e105fd) (w 0x95c01580590039 0x2f40a7401d802e 0x27c03f81370063 0x5ac17080c2806b)))) (q (q (q (w 0x2d40108031005e 0x10742cd80350142 0x6bc108802704a2 0x70409a823d067e) (w 0x2010c22b034a 0x48c1ab4031824e 0x6bc10880270002 0x16400e8021015e)) (q (w 0x13400c80730056 0x7a00ec01704ae 0x401d800f0412 0xac00b8019003a) (w 0x274286400f809a 0x3542cc4017851a 0x7606a81ac8033 0x172200fc0d504f1))) (q (q (w 0x3542fd402181aa 0xd606a86a68057 0x1ad201cc0d507dd 0x35415b404381aa) (w 0x15e06a86ae808b 0x5b2033c0d50575 0x354129406d81aa 0x1ce06a81a280e3)) (q (w 0xca03ec0d50c29 0x35413e403381aa 0x25606a81da8107 0x82a04cc0d504b5) (w 0x354003409d81aa 0x28606a823e800f 0xa0a054c0d5016d 0x35413d40ab81aa))))) (q (q (q (q (w 0x2de06a82cc815b 0x74a05fc0d504fd 0x35415540c381aa 0x36606a828a819f) (w 0x2e2072c0d501d5 0x3c12e40b981aa 0xd601a80d582ee 0x63c06140eb8402)) (q (w 0x4b403b40fb81ee 0x80401c410f81aa 0x3dc067403981aa 0x8241a385328247) (w 0x4b6261803b0906 0x3c04f807f0c19 0x4b427b409f80b2 0x4c60988276825b))) (q (q (w 0x64a033c0670785 0xdf209ac2a7042e 0x4de09682a50546 0x83206bc37301ad) (w 0x145c03f813b822a 0x22429480a501c6 0x29c1a1414b8002 0x6409340a78ae2)) (q (w 0x2dc1a140198002 0x60428b40b78296 0x9a406b414b8a52 0x122048c0b10122) (w 0x67c061801d0046 0xd0c014808103a2 0x4cc0aa800904d2 0xca4048815700ca)))) (q (q (q (w 0x15c42b4813304be 0x14a4000803b091a 0xbc41134023899e 0x2c40cb4049843a) (w 0x12602481ca8103 0x402480810ad5 0x152c0b481550a2e 0x14a409984cf016e)) (q (w 0x52c2b5409180ca 0x1ec05e812681af 0x35c03280010356 0x244011817900aa) (w 0xdc053809680cb 0x5e402a8031017a 0x19400680910046 0x36048802301c6))) (q (q (w 0x8d41ea812f02e5 0x64c0868647086a 0x2342b580d7054e 0x152c020839b0a2e) (w 0x14a40588133016e 0x7c41308161099e 0x15c40e183428047 0x1bc0f880230016)) (q (w 0x4da005c00d02c2 0x187c0d883a3038a 0x15e42a9856902be 0x10ac0c982c307b6) (w 0x2c429f80b30ae6 0xcec02481548047 0x234049821d009a 0x15ac28b81590046))))))) (q (q (q (q (q (q (w 0x10ac16181930542 0xe4c059857307f2 0x34251800b0a7e 0x152c09985290162) (w 0x852005c4cf016e 0x4b42e7400d825a 0xc609683c88047 0x55201bc12d01bd)) (q (w 0x14c06980f501a2 0x142b880e103c2 0x93a020c54b016e 0x38c09d4049822a) (w 0x403f808b014a 0x79428b85290136 0x152c05b8041080e 0x661a380188083))) (q (q (w 0x44403b80010222 0x14e0f28070809b 0x7aa02ac1e50add 0x22c026800903ee) (w 0x54403e406580a6 0x6fc03482d105ee 0x7ac02a8065003a 0x14c02680090116)) (q (w 0x7413481be80cb 0x22c0f5805503ee 0x136029804d0012 0x13402ac2090771) (w 0xbc032816b0002 0x12fa017c1e500a6 0x82423f80010076 0x158c0b48246809b)))) (q (q (q (w 0xb1c130826701da 0x9c15c83ff0b62 0x159429386110176 0x794000820905c2) (w 0xb84245404d809a 0x167a026c209009a 0x13419340658372 0x11fc2d58476809b)) (q (w 0x12fc2d584a480d3 0xc9408280690076 0x22c0cd80a30002 0x2640ce80650136) (w 0x7940048209009a 0x27c020404d805e 0x15641a181950c22 0xd1c28b84cf069a))) (q (q (w 0x13401781e5050e 0x10600b800100fe 0x104032c0790a51 0x17da020c0b5009a) (w 0x14a001c1e50006 0x92405c40418082 0x168c054404d83ca 0xe001804d001e)) (q (w 0xbc0f280090135 0xc30880410116 0x962001c1e50082 0x76401081b3039e) (w 0x86403b80188083 0xbc0f28041052e 0x6602980010006 0xbcc06780550865))))) (q (q (q (q (w 0x11c09e814102aa 0x98c04580010782 0x8bc0ff806b0476 0x640018297001e) (w 0x3e02981e5005e 0x794007856f0041 0xf3418f40038006 0x77400180cb0006)) (q (w 0x14a405884ce801f 0x860f1800e8033 0x2bc10482230031 0xbe18b81088033) (w 0x622008c2a70021 0x1482020c2a10786 0x11e29080ef0306 0xdd401b84bb0025))) (q (q (w 0x112c2e282a70426 0x1472009c1930856 0x302008c5110022 0x101a026c213054e) (w 0x34c0944053816e 0x3941ce80330436 0xc5a019c32b0442 0x114a02ac1bb0c12)) (q (w 0x62c1af811b084e 0x1a602a837302f2 0xa840fa86070786 0x136c2868167006e) (w 0xb2c195831305ce 0xaf2035c0270426 0xf0c23b82430406 0x5e40bf8033073a)))) (q (q (q (w 0x45408b803b049e 0xce04380010656 0x1540c580f101e5 0xba402c8145048a) (w 0xdc0e682a1030e 0x14b4023849d04ce 0xacc035803309be 0xcac1388039004e)) (q (w 0x1452019c2e70626 0x824016404785c2 0xb6a019c033005b 0x23c0ae801f03da) (w 0x43408182c9030a 0x3541308135054e 0xc4c28d84db06a2 0x59c1538036803f))) (q (q (w 0xc4c00f802709b6 0x11c28d837505ce 0x7e019850d0a3a 0x65c02ac2090255) (w 0x824240406b8002 0x1ae03584f50076 0x159202ac0550001 0xb84037c527018e)) (q (w 0xcc035801e80e3 0xce0838112803f 0xca035c0f70392 0x1ac0164033840a) (w 0x9b4017406b803e 0x3dc00481e700c6 0x6d418281bc80c7 0x1d409981d1003a)))))) (q (q (q (q (q (w 0x63c06180d500c6 0x18e07b86530292 0x1272023c01f008e 0x1c4023407580be) (w 0x7e00f806b00c6 0x11e01d8209090d 0x48421340638002 0xa042438179086a)) (q (w 0x148410282090226 0x7c031406b8a9a 0x88c28b401f850a 0x1b2038c01f00c7) (w 0x88c2b4406d8722 0x1b603681a080f3 0x7142ed815d01d1 0x6340fd80cd038e))) (q (q (w 0xc4011817d02f6 0x1841278199001a 0xf401f82a3054a 0x73408a81170232) (w 0x9c1948213006e 0x41a182e100da 0x21c17384eb0aa6 0x99c06a8026801b)) (q (w 0x88c006402384c2 0x36038801f00f2 0x34018c2230a95 0x192006c0b1003e) (w 0x128a006c00d003e 0x9bc00d805906aa 0x40413a857f0362 0x9c19481af0386)))) (q (q (q (w 0x7fc05080dd024a 0x9b40f4802f0c22 0x56c0a4840703ce 0x15ac1a1800b01ee) (w 0x88c28b8165018e 0x7c018800d003e 0x2e00c801f00ca 0x7ca006c2090271)) (q (w 0x78c00781e105fa 0x11400b811c8037 0x5e1ba801b0542 0x99c00b809500a9) (w 0x8140878095004e 0x14a006c00b001a 0x41a380030096 0x2c091800b001a))) (q (q (w 0x83c022800e801b 0x2d405781e3040e 0x7f2005c00d0016 0x2c016400d843e) (w 0x6c00583428037 0x6e1a380528017 0xd3401d82090911 0x2e00585710002)) (q (w 0x38a00fc38d0039 0x142016c17900ce 0x7e417380d504e6 0x3640a1858e805f) (w 0x11fa018c0ab017e 0x54007403d8412 0xc2400f83ac801f 0x7e325809c802b))))) (q (q (q (q (w 0x149201fc04d0a41 0x47c022c34d009e 0x15c00a83ae8097 0x1361538462802b) (w 0x2409880290039 0x761a584cc8013 0x224100800d0055 0x32c06282c0801b)) (q (w 0x41a684ca8053 0xab2027c00b0057 0xe408784d50312 0x1a4303403981fa) (w 0x2141508041094a 0xb2c0358213006e 0x9c019832b012a 0xd1c26780230072))) (q (q (w 0xb9c25c831301fa 0x134c25f84c10002 0x82019c00b009e 0x4c08e84c70542) (w 0x9c01984d50302 0xd1c26780230072 0x12e4260831301fa 0x402784d3097e)) (q (w 0x5c0c440138016 0x7840c0811d060a 0xcc009802309aa 0x407e8347099e) (w 0x130425f84d3009e 0x2c000801d0016 0x2c11184cf050a 0x3e0f1800e8017)))) (q (q (q (w 0x5a400a4013805e 0x128c02f81cc802b 0xb402440178726 0x540b8833101f2) (w 0x152c0b2801700b6 0x1940318223099e 0x40078013004e 0x3e2b8800b000a)) (q (w 0x1400080030035 0x2042a540138016 0x3c00082230ad6 0x92c03180650026) (w 0x324120400f8002 0x4240ef81e7006a 0x19440b782310012 0x15c400780f70246))) (q (q (w 0x192004c00b000a 0x412580090162 0x8a402180928013 0x2340d3814700e6) (w 0xd0a007c0ff004a 0x7c1d440098012 0x114005819d0012 0x67400080cf065e)) (q (w 0x272009c00106ca 0x58c1e240158156 0x194400383390216 0x10c00a80db0582) (w 0x1e181805d0d7a 0x5e000803b0079 0x118c157800d0961 0x5c1a585270aca)))))))) (q (q (q (q (w 0xb0417a80c5017e 0x14018800301b6 0x400980070606 0x42006c00b0012) (w 0x4601383b10732 0x6e2978075007d 0x6c02a80c7008d 0x3ac01380830022)) (q (w 0x240008013000e 0x1522006c00d0016 0x4600b834b00de 0x4e00580150011) (w 0x4c16881b700ed 0x4e004800b00ba 0x5600480ad0015 0x400a804b065d))) (q (q (w 0x4e193800d0026 0x1da00ac0fb03a9 0x4cc09f80e702ea 0xe00280030052) (w 0x89c0e782370ce5 0x3ac181805d001e 0x540018011000b 0x2c0098001001a)) (q (w 0x3e015800d8012 0xd2c0c480310999 0x130400384d508c6 0x131c02684d4800f) (w 0x3c0038003000a 0x2c00684bf0982 0xc80090002 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h48 h55 h59 h61 h91 h95 h97 h103 h104
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2356530 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u104 (R u103 Z2040 103) 104),Z3619,(R (R u1 Z18 1) u2 2)⟩,⟨Z621,(R Z2270 u112 112),(R Z3903 u96 96),Z621⟩,⟨(R u18 Z1077 18),Z2670,(R Z4028 u87 87),(R u18 Z1077 18)⟩,⟨Z1504,Z2992,Z1504,Z1504⟩⟩,⟨⟨Z175,Z2100,Z3735,Z175⟩,⟨Z777,Z2329,Z3935,Z777⟩,⟨Z1190,(R (R Z2750 u119 119) u125 125),(R Z4069 u96 96),Z1190⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z3094 u59 59) u64 64),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z406,(R u98 Z2157 98),Z3813,Z406⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),(R (R Z3966 u79 79) u96 96),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1325 82),Z2805,Z4121,(R u82 Z1325 82)⟩,⟨(R Z1796 u97 97),(R (R Z3226 u125 125) u128 128),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z525,Z2223,Z3860,Z525⟩,⟨(R u91 Z963 91),(R u98 (R u82 Z2583 82) 98),(R Z3988 u96 96),(R u91 Z963 91)⟩,⟨(R u91 Z1423 91),(R (R Z2934 u59 59) u61 61),Z4158,(R u91 Z1423 91)⟩,⟨Z1886,Z3491,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u104 (R u103 Z2047 103) 104),Z3639,(R u65 Z28 65)⟩,⟨Z651,(R (R Z2297 u47 47) u61 61),Z3912,Z651⟩,⟨(R u82 Z1109 82),Z2681,(R Z4032 u87 87),(R u82 Z1109 82)⟩,⟨Z1545,Z2998,Z1545,Z1545⟩⟩,⟨⟨(R u65 Z225 65),Z2109,Z3756,(R u65 Z225 65)⟩,⟨Z783,(R u48 Z2333 48),(R Z3945 u93 93),Z783⟩,⟨(R (R Z1229 u87 87) u96 96),Z2776,(R Z4075 u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z441 65),Z2170,Z3829,(R u65 Z441 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u48 (R Z2461 u40 40) 48) u64 64),(R Z3974 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R u63 (R u55 Z2817 55) 63),Z4128,(R u95 (R u91 Z1372 91) 95)⟩,⟨(R u104 (R u98 Z1826 98) 104),Z3318,(R u104 (R u98 Z1826 98) 104),(R u104 (R u98 Z1826 98) 104)⟩⟩,⟨⟨(R u91 Z546 91),(R u48 Z2230 48),Z3868,(R u91 Z546 91)⟩,⟨Z995,(R u55 Z2595 55),Z4006,Z995⟩,⟨(R u91 Z1430 91),Z2958,Z4163,(R u91 Z1430 91)⟩,⟨Z1898,Z3559,Z1898,Z1898⟩⟩⟩,⟨⟨⟨Z88,Z2064,Z3670,Z88⟩,⟨(R (R Z668 u79 79) u93 93),Z2309,Z3916,(R (R Z668 u79 79) u93 93)⟩,⟨(R u82 Z1120 82),Z2699,(R Z4055 u93 93),(R u82 Z1120 82)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3010,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2116 u97 97),Z3762,(R u65 Z238 65)⟩,⟨(R u48 Z787 48),Z2361,Z3956,(R u48 Z787 48)⟩,⟨(R u91 Z1265 91),Z2787,Z4081,(R u91 Z1265 91)⟩,⟨(R Z1769 u39 39),Z3177,(R Z1769 u39 39),(R Z1769 u39 39)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2196 u47 47) u59 59),Z3840,(R u65 Z450 65)⟩,⟨(R u82 Z906 82),(R Z2537 u97 97),(R Z3978 u79 79),(R u82 Z906 82)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z2859,Z4142,(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u104 (R u98 Z1837 98) 104),Z3335,(R u104 (R u98 Z1837 98) 104),(R u104 (R u98 Z1837 98) 104)⟩⟩,⟨⟨(R u91 Z558 91),(R u48 Z2242 48),Z3876,(R u91 Z558 91)⟩,⟨(R u82 Z1007 82),Z2624,Z4016,(R u82 Z1007 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u104 (R u98 Z1932 98) 104),Z3591,(R u104 (R u98 Z1932 98) 104),(R u104 (R u98 Z1932 98) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2091,Z3718,(R u65 Z129 65)⟩,⟨Z719,(R Z2324 u111 111),(R Z3922 u87 87),Z719⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u55 Z2716 55),(R Z4062 u93 93),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3017,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u7 Z302 7),(R u98 Z2148 98),Z3767,(R u7 Z302 7)⟩,⟨(R u48 Z796 48),Z2374,(R Z3961 u79 79),(R u48 Z796 48)⟩,⟨(R u18 Z1297 18),Z2794,Z4117,(R u18 Z1297 18)⟩,⟨(R u103 Z1789 103),(R (R Z3201 u61 61) u64 64),(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩,⟨⟨Z512,(R (R Z2217 u111 111) u123 123),Z3849,Z512⟩,⟨(R u82 Z912 82),(R u34 (R u18 Z2557 18) 34),(R Z3982 u87 87),(R u82 Z912 82)⟩,⟨Z1406,(R u104 Z2897 104),Z4154,Z1406⟩,⟨Z1861,Z3462,Z1861,Z1861⟩⟩,⟨⟨Z613,Z2258,(R Z3897 u79 79),Z613⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),(R Z4023 u87 87),Z1023⟩,⟨Z1500,Z2978,Z1500,Z1500⟩,⟨(R u104 (R u98 Z1943 98) 104),Z3614,(R u104 (R u98 Z1943 98) 104),(R u104 (R u98 Z1943 98) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u104 (R u103 Z2041 103) 104),Z3620,(R u65 Z24 65)⟩,⟨Z622,(R Z2271 u112 112),Z3904,Z622⟩,⟨(R u18 Z1094 18),Z2678,(R Z4029 u87 87),(R u18 Z1094 18)⟩,⟨Z1510,Z2994,Z1510,Z1510⟩⟩,⟨⟨Z185,Z2102,Z3737,Z185⟩,⟨Z779,(R u48 Z2330 48),Z3936,Z779⟩,⟨Z1196,(R (R Z2752 u119 119) u125 125),(R Z4072 u96 96),Z1196⟩,⟨(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z2160 98),Z3818,(R u1 Z417 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z3967 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1329 82),(R u63 (R u55 Z2808 55) 63),Z4122,(R u82 Z1329 82)⟩,⟨Z1799,(R (R Z3227 u125 125) u128 128),Z1799,Z1799⟩⟩,⟨⟨Z530,(R u48 Z2224 48),Z3861,Z530⟩,⟨(R Z966 u87 87),(R u98 (R u82 Z2586 82) 98),Z3995,(R Z966 u87 87)⟩,⟨(R u91 Z1424 91),(R (R Z2938 u59 59) u61 61),Z4160,(R u91 Z1424 91)⟩,⟨(R u103 Z1892 103),Z3495,(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u104 Z2053 104),Z3642,(R u65 Z29 65)⟩,⟨Z653,(R (R Z2299 u47 47) u61 61),Z3913,Z653⟩,⟨(R u82 Z1113 82),Z2682,(R Z4033 u87 87),(R u82 Z1113 82)⟩,⟨Z1546,Z3001,Z1546,Z1546⟩⟩,⟨⟨(R u65 Z226 65),(R Z2112 u97 97),Z3758,(R u65 Z226 65)⟩,⟨(R u48 Z784 48),(R u48 Z2341 48),(R Z3946 u96 96),(R u48 Z784 48)⟩,⟨Z1235,Z2781,(R Z4076 u96 96),Z1235⟩,⟨(R u98 Z1742 98),(R (R Z3119 u123 123) u128 128),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2191 u47 47) u59 59),Z3833,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2488,(R Z3975 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R u63 (R u55 Z2821 55) 63),Z4129,(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u98 Z1827 98),Z3323,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z547,Z2233,Z3873,Z547⟩,⟨(R u82 Z997 82),(R u55 Z2600 55),Z4009,(R u82 Z997 82)⟩,⟨Z1436,(R (R Z2959 u123 123) u125 125),Z4164,Z1436⟩,⟨(R Z1903 u97 97),Z3560,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2076,Z3697,(R u1 Z103 1)⟩,⟨(R (R Z670 u79 79) u93 93),Z2311,Z3917,(R (R Z670 u79 79) u93 93)⟩,⟨(R u55 Z1133 55),Z2700,(R Z4059 u93 93),(R u55 Z1133 55)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3013,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z2117,Z3763,(R u65 Z239 65)⟩,⟨Z791,Z2362,Z3957,Z791⟩,⟨(R u91 Z1277 91),Z2788,Z4095,(R u91 Z1277 91)⟩,⟨(R u103 Z1777 103),(R (R Z3198 u61 61) u64 64),(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨(R u65 Z452 65),Z2198,Z3841,(R u65 Z452 65)⟩,⟨(R u82 Z907 82),(R Z2538 u97 97),(R Z3979 u79 79),(R u82 Z907 82)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R u55 Z2860 55),Z4145,(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u98 Z1839 98),Z3337,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z560 u79 79),Z2252,Z3878,(R Z560 u79 79)⟩,⟨(R u82 Z1008 82),Z2636,(R (R Z4018 u87 87) u93 93),(R u82 Z1008 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2965,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1936 98),Z3595,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2093,Z3719,(R u65 Z130 65)⟩,⟨Z720,(R (R Z2325 u111 111) u125 125),(R Z3924 u93 93),Z720⟩,⟨Z1182,Z2732,(R Z4063 u93 93),Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3071,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z2151 98),Z3773,(R u7 Z308 7)⟩,⟨(R u48 Z797 48),Z2375,(R Z3962 u79 79),(R u48 Z797 48)⟩,⟨(R u18 Z1299 18),Z2795,Z4118,(R u18 Z1299 18)⟩,⟨(R u103 Z1790 103),Z3220,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩,⟨⟨Z513,(R (R Z2219 u111 111) u123 123),Z3854,Z513⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2560 18) 34),(R Z3985 u93 93),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1407,(R (R Z2907 u119 119) u128 128),Z4155,Z1407⟩,⟨(R Z1875 u39 39),Z3463,(R Z1875 u39 39),(R Z1875 u39 39)⟩⟩,⟨⟨Z614,Z2259,Z3899,Z614⟩,⟨Z1038,(R (R Z2646 u119 119) u123 123),(R Z4024 u87 87),Z1038⟩,⟨Z1501,Z2989,Z1501,Z1501⟩,⟨(R u98 Z1948 98),Z3615,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u104 (R u103 Z2043 103) 104),Z3632,(R u65 Z25 65)⟩,⟨Z628,(R Z2275 u112 112),Z3907,Z628⟩,⟨(R u82 Z1103 82),Z2679,(R Z4030 u87 87),(R u82 Z1103 82)⟩,⟨Z1513,Z2995,Z1513,Z1513⟩⟩,⟨⟨Z194,Z2103,Z3738,Z194⟩,⟨Z780,(R u48 Z2331 48),(R Z3940 u79 79),Z780⟩,⟨Z1224,Z2753,(R Z4073 u96 96),Z1224⟩,⟨(R u98 Z1736 98),Z3111,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z2163 98),Z3820,(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),(R Z3970 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u55 Z2811 55) 63),Z4123,(R u82 Z1332 82)⟩,⟨(R u34 Z1802 34),(R Z3229 u128 128),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u91 Z541 91),(R u48 Z2228 48),Z3863,(R u91 Z541 91)⟩,⟨Z970,(R u98 (R u82 Z2587 82) 98),Z3996,Z970⟩,⟨(R u91 Z1428 91),Z2946,Z4161,(R u91 Z1428 91)⟩,⟨(R u103 Z1893 103),Z3509,(R u103 Z1893 103),(R u103 Z1893 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u104 Z2056 104),Z3651,(R u65 Z31 65)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z2300 u47 47) u61 61),Z3914,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1115 82),Z2696,(R (R Z4050 u93 93) u96 96),(R u82 Z1115 82)⟩,⟨(R (R Z1547 u93 93) u96 96),Z3003,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z2114 u97 97),Z3759,(R u65 Z227 65)⟩,⟨Z785,(R u48 Z2343 48),Z3950,Z785⟩,⟨(R Z1256 u27 27),Z2782,(R Z4077 u96 96),(R Z1256 u27 27)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3120 u123 123) u128 128),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),Z3835,(R u65 Z447 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2511,(R Z3976 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u91 Z1375 91),(R u63 (R u55 Z2824 55) 63),Z4131,(R u91 Z1375 91)⟩,⟨(R u98 Z1828 98),Z3325,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u91 Z548 91),(R u48 Z2235 48),Z3874,(R u91 Z548 91)⟩,⟨(R u82 Z998 82),(R u55 Z2606 55),Z4010,(R u82 Z998 82)⟩,⟨Z1440,(R (R Z2960 u123 123) u125 125),Z1440,Z1440⟩,⟨Z1905,Z3561,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2086,Z3706,(R u65 Z117 65)⟩,⟨Z674,Z2320,(R Z3919 u79 79),Z674⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u55 Z2701 55),(R Z4060 u93 93),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3015,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z275,(R u34 Z2125 34),Z3764,Z275⟩,⟨(R u48 Z793 48),Z2363,Z3958,(R u48 Z793 48)⟩,⟨(R Z1286 u93 93),Z2789,Z4114,(R Z1286 u93 93)⟩,⟨(R u103 Z1778 103),(R (R Z3199 u61 61) u64 64),(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩,⟨⟨Z486,Z2200,Z3847,Z486⟩,⟨(R u82 Z909 82),(R Z2539 u97 97),(R Z3980 u79 79),(R u82 Z909 82)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u55 Z2866 55),Z4146,(R (R u91 Z1391 91) u123 123)⟩,⟨(R u98 Z1841 98),Z3339,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z571,Z2253,Z3881,Z571⟩,⟨(R u82 Z1011 82),(R (R Z2641 u119 119) u123 123),(R (R Z4019 u87 87) u96 96),(R u82 Z1011 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2966,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1937 98),Z3596,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z2096,Z3724,(R Z139 u71 71)⟩,⟨Z723,(R (R Z2326 u111 111) u125 125),(R Z3925 u96 96),Z723⟩,⟨Z1184,(R (R Z2747 u119 119) u125 125),(R Z4064 u93 93),Z1184⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u7 Z314 7),(R u98 Z2152 98),Z3793,(R u7 Z314 7)⟩,⟨Z814,(R Z2377 u112 112),(R (R Z3963 u79 79) u87 87),Z814⟩,⟨(R u82 Z1319 82),Z2802,Z4119,(R u82 Z1319 82)⟩,⟨(R u103 Z1791 103),(R (R Z3224 u125 125) u128 128),(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩,⟨⟨Z517,(R (R Z2221 u111 111) u123 123),Z3858,Z517⟩,⟨(R u91 Z952 91),(R u34 (R u18 Z2561 18) 34),(R Z3986 u93 93),(R u91 Z952 91)⟩,⟨Z1412,Z2912,Z4156,Z1412⟩,⟨(R u103 Z1880 103),Z3467,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨Z615,Z2265,(R Z3900 u87 87),Z615⟩,⟨Z1059,Z2647,(R Z4026 u87 87),Z1059⟩,⟨Z1502,Z2990,Z1502,Z1502⟩,⟨(R u104 (R u103 Z1985 103) 104),Z3616,(R u104 (R u103 Z1985 103) 104),(R u104 (R u103 Z1985 103) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u104 (R u103 Z2044 103) 104),Z3637,(R u65 Z26 65)⟩,⟨Z634,Z2276,Z3908,Z634⟩,⟨(R u82 Z1107 82),Z2680,(R Z4031 u87 87),(R u82 Z1107 82)⟩,⟨Z1516,Z2997,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z212 1),Z2106,Z3739,(R u1 Z212 1)⟩,⟨(R u48 Z781 48),(R u48 Z2332 48),(R Z3943 u87 87),(R u48 Z781 48)⟩,⟨Z1227,Z2767,(R Z4074 u96 96),Z1227⟩,⟨(R u98 Z1737 98),Z3117,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2166,Z3823,(R u1 Z426 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),(R Z3971 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R u63 (R u55 Z2815 55) 63),Z4127,(R u95 (R u91 Z1368 91) 95)⟩,⟨(R u34 Z1803 34),Z3317,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z542,(R u48 Z2229 48),Z3866,Z542⟩,⟨(R u18 Z985 18),Z2594,Z3998,(R u18 Z985 18)⟩,⟨(R u91 Z1429 91),Z2947,Z4162,(R u91 Z1429 91)⟩,⟨(R u103 Z1894 103),Z3553,(R u103 Z1894 103),(R u103 Z1894 103)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R u104 Z2063 104) u112 112),Z3661,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z2302 u47 47) u61 61),Z3915,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1119 82),Z2697,(R Z4054 u93 93),(R u82 Z1119 82)⟩,⟨Z1620,Z3004,Z1620,Z1620⟩⟩,⟨⟨(R u65 Z237 65),(R Z2115 u97 97),Z3760,(R u65 Z237 65)⟩,⟨(R u48 Z786 48),(R u48 Z2345 48),Z3951,(R u48 Z786 48)⟩,⟨(R Z1259 u27 27),Z2783,(R Z4078 u96 96),(R Z1259 u27 27)⟩,⟨Z1746,(R (R Z3122 u123 123) u128 128),Z1746,Z1746⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),Z3837,(R u65 Z449 65)⟩,⟨(R u82 Z903 82),Z2525,(R Z3977 u79 79),(R u82 Z903 82)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R u55 (R Z2829 u39 39) 55),Z4141,(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u104 (R u98 Z1836 98) 104),Z3327,(R u104 (R u98 Z1836 98) 104),(R u104 (R u98 Z1836 98) 104)⟩⟩,⟨⟨(R u91 Z554 91),(R u48 Z2240 48),Z3875,(R u91 Z554 91)⟩,⟨(R u82 Z1000 82),Z2623,Z4012,(R u82 Z1000 82)⟩,⟨Z1453,(R (R Z2961 u123 123) u125 125),Z1453,Z1453⟩,⟨(R u34 Z1911 34),Z3589,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2088,Z3716,(R u65 Z128 65)⟩,⟨Z718,(R (R Z2323 u111 111) u125 125),Z3921,Z718⟩,⟨(R u55 (R u7 Z1145 7) 55),(R u55 Z2704 55),(R Z4061 u93 93),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3016,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z287,(R u98 Z2145 98),Z3765,Z287⟩,⟨(R u48 Z795 48),Z2364,Z3960,(R u48 Z795 48)⟩,⟨(R u18 Z1290 18),Z2793,Z4116,(R u18 Z1290 18)⟩,⟨Z1780,(R (R Z3200 u61 61) u64 64),Z1780,Z1780⟩⟩,⟨⟨Z498,Z2211,Z3848,Z498⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2551 18) 34),(R Z3981 u87 87),(R u82 Z910 82)⟩,⟨Z1394,(R (R Z2885 u40 40) u64 64),Z4153,Z1394⟩,⟨Z1852,Z3460,Z1852,Z1852⟩⟩,⟨⟨Z612,Z2257,Z3896,Z612⟩,⟨(R u82 Z1012 82),(R (R Z2642 u119 119) u123 123),(R Z4020 u87 87),(R u82 Z1012 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2972,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u104 (R u98 Z1942 98) 104),Z3613,(R u104 (R u98 Z1942 98) 104),(R u104 (R u98 Z1942 98) 104)⟩⟩⟩,⟨⟨⟨Z172,Z2097,Z3733,Z172⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2328 u111 111) u125 125),Z3934,(R (R Z747 u31 31) u47 47)⟩,⟨Z1187,(R (R Z2748 u119 119) u125 125),(R Z4068 u96 96),Z1187⟩,⟨(R u34 Z1719 34),(R (R Z3093 u59 59) u64 64),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u7 Z317 7),(R u98 Z2154 98),Z3810,(R u7 Z317 7)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R Z2381 u112 112),(R (R Z3965 u79 79) u93 93),(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1323 82),Z2804,Z4120,(R u82 Z1323 82)⟩,⟨Z1792,(R (R Z3225 u125 125) u128 128),Z1792,Z1792⟩⟩,⟨⟨Z519,(R (R Z2222 u111 111) u123 123),Z3859,Z519⟩,⟨Z953,(R u98 (R u82 Z2577 82) 98),(R Z3987 u96 96),Z953⟩,⟨Z1413,(R (R Z2933 u59 59) u61 61),Z4157,Z1413⟩,⟨(R u103 Z1881 103),Z3488,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨Z618,Z2269,(R Z3902 u93 93),Z618⟩,⟨(R (R Z1070 u87 87) u93 93),Z2664,(R Z4027 u87 87),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1503,Z2991,Z1503,Z1503⟩,⟨(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3618,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
