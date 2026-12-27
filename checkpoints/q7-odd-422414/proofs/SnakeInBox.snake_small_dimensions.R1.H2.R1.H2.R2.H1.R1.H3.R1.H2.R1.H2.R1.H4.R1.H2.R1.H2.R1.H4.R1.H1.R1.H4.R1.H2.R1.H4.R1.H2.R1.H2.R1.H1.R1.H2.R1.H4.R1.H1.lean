import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2536742 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133056342933606) (lf 155655) (lf 155655)) (lf 3288670225) (lf 7852499029) (lf 1056893)) (node (lf 113810124955783) (lf 8120639543) (lf 105181121517887267174711324) (lf 3211577)) (node (lf 120407060603019) (lf 696393) (lf 13282160193960348811304) (lf 3178861)) (node (lf 100066833784966) (lf 6241755211) (lf 63228563054643) (lf 113260167282716))) (node (node (lf 10134610055) (lf 63225610002451) (lf 118211594469526) (lf 3449251)) (node (lf 14161191059) (lf 1414163272303001642) (lf 6510338139) (lf 3293509)) (node (lf 1302559) (lf 127007486189767) (lf 59930565173323) (lf 3342709)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 66528306159669) (lf 133051511095326))) (node (node (lf 5033517067) (lf 7852171315) (lf 1794139) (lf 3391773)) (node (lf 10256777031044682629126) (lf 8389107771) (lf 15101305049) (lf 3342675)) (node (lf 18144022470673) (lf 5973286921) (lf 1941613) (lf 3539327)) (node (lf 102266125508746) (lf 16175079625) (lf 2039929) (lf 123157785346106))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 120410617757850) (lf 3195179)) (node (lf 50031738724379) (lf 851282596235411612) (lf 1612345848116297766) (lf 3490145)) (node (lf 1417385) (lf 12175256455500821782538) (lf 139104396091597) (lf 1294366)) (node (lf 3288686607) (lf 63228026183699) (lf 68727329235005) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 132503030800529) (lf 47834326425623) (lf 8657969249)) (node (lf 10035244966473436872712) (lf 11511308765289750364200) (lf 123709890977949) (lf 3522875)) (node (lf 120409073901723) (lf 1630279) (lf 132506789404873) (lf 3285391)) (node (lf 3288670247) (lf 14832738507) (lf 1666395090623021106) (lf 128653330300956))) (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 53332287348809) (lf 3383707)) (node (lf 12013756563) (lf 12685107379) (lf 6376087639) (lf 3293511)) (node (lf 17044242358287) (lf 127007083520135) (lf 1630362445917274154) (lf 3449251)) (node (lf 1400875) (lf 15101190349) (lf 68727597867061) (lf 113261912113206))) (node (node (lf 11476885643) (lf 7852236853) (lf 12765570287955625001034) (lf 3473695)) (node (lf 118208171532423) (lf 68723570860061) (lf 194620672491619) (lf 3539287)) (node (lf 53328528793617) (lf 1777865) (lf 68726792478765) (lf 100065222246416)) (node (lf 7315234859) (lf 1080987069697327304) (lf 13872528070710125199448) (lf 133053390143546))) (node (node (lf 5301723147) (lf 1396146674501730326) (lf 68725987057755) (lf 3359023)) (node (lf 50029859659787) (lf 1532087) (lf 127558852821190) (lf 3309923)) (node (lf 1368103) (lf 129206509478091) (lf 1135037413930401964) (lf 1753174)) (node (lf 166029477363726) (lf 120410953375891) (lf 14020102025498287898684) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 138554572243056) (lf 1543626759) (lf 1543626759)) (lf 131953274978448) (lf 12617996332616565440534) (lf 3187075)) (node (lf 1812127763) (lf 136351858475188) (lf 139103322218701) (lf 3408193)) (node (lf 1286173) (lf 56630687948871) (lf 136905372803273) (lf 3482023)) (node (lf 3825606697) (lf 1679501) (lf 133605898215603) (lf 100066161770526))) (node (node (lf 109962438189190) (lf 133602945163411) (lf 66526963769417) (lf 3244303)) (node (lf 1237015) (lf 103916399648923) (lf 6376054815) (lf 3293515)) (node (lf 10551960965571011592206) (lf 127008023044231) (lf 130307900137643) (lf 3391869)) (node (lf 3959775243) (lf 16174932169) (lf 13724936103172250435636) (lf 126456051843126))) (node (node (lf 9887797121271134789642) (lf 12685090997) (lf 121510733439179) (lf 3195173)) (node (lf 963857191810515078) (lf 8389107741) (lf 15705358563) (lf 3490139)) (node (lf 6509830173) (lf 15638012041) (lf 13429788191944845393964) (lf 123154966773776)) (node (lf 11879686315) (lf 1728595) (lf 136905641238745) (lf 123159127523406))) (node (node (lf 5301854223) (lf 12416639143) (lf 68725718605853) (lf 3162419)) (node (lf 85231410240267290920763402) (lf 4094107697) (lf 1908841) (lf 3178857)) (node (lf 3691307015) (lf 129207314800843) (lf 1657395039200706664) (lf 1917034)) (node (lf 401453) (lf 133055269986450) (lf 139104597409980) (lf 138553095848026)))) (node (node (node (lf 4764917767) (lf 63225878454323) (lf 118761685926086) (lf 3285391)) (node (lf 5570256915) (lf 33539064487963) (lf 1135030266232520908) (lf 3522881)) (node (lf 8117288054694580748428) (lf 12027664488512367419398) (lf 1080992019110232232) (lf 3391859)) (node (lf 12416524455) (lf 43435743043599) (lf 133605831098546) (lf 123155906297886))) (node (node (lf 2885804043) (lf 1089973376486105234) (lf 136904298930377) (lf 3277079)) (node (lf 30238650327047) (lf 1548349) (lf 12987084341976450695256) (lf 3490127)) (node (lf 10805829775) (lf 1646665) (lf 1062978719843958954) (lf 3408255)) (node (lf 10994736881380184383498) (lf 16174932113) (lf 139104933028021) (lf 138550679928886))) (node (node (lf 1171471) (lf 16443220149) (lf 990912328639266970) (lf 3326245)) (node (lf 1269787) (lf 139100906021037) (lf 57731273482279) (lf 3375457)) (node (lf 123705863954577) (lf 58829979639883) (lf 132507057873069) (lf 133050571571216)) (node (lf 15906250925) (lf 63227623530515) (lf 1121530463204868280) (lf 133054732320846))) (node (node (lf 87420906365063) (lf 828762948696850582) (lf 53332555702301) (lf 3408183)) (node (lf 87421711769739) (lf 1441222253529727024) (lf 66527500755017) (lf 3359083)) (node (lf 10847144912192706764806) (lf 981897982156300426) (lf 16175177961) (lf 2064508)) (node (lf 401425) (lf 6241820755) (lf 25636634718) (lf 136354475212896))))) (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 7583703081) (lf 1761367) (lf 8658034801)) (node (lf 711647915559436422) (lf 66524279136297) (lf 105181121531399715324264476) (lf 3359035)) (node (lf 120409073885339) (lf 178126521466952) (lf 13282196222757367775272) (lf 3244397)) (node (lf 126456052383911) (lf 7315497035) (lf 1666395641519816786) (lf 119857237147676))) (node (node (lf 11208351879) (lf 63225878437907) (lf 1777753) (lf 3482023)) (node (lf 10403111059) (lf 1414163272303001626) (lf 6510338135) (lf 3342661)) (node (lf 18144022454295) (lf 113812943986823) (lf 59930564976683) (lf 3252619)) (node (lf 15637881001) (lf 13893198023) (lf 68727329415253) (lf 136350046027806))) (node (node (lf 10403045515) (lf 4094107701) (lf 51133398278219) (lf 3359007)) (node (lf 10256777044238822162438) (lf 33539064504349) (lf 123709823844512) (lf 3359063)) (node (lf 2214846493) (lf 1646791) (lf 68727060930667) (lf 1179664)) (node (lf 1417261) (lf 15101141137) (lf 66528306077785) (lf 126456320278586))) (node (node (lf 5301739535) (lf 30239992635415) (lf 1810525) (lf 3244331)) (node (lf 32437673615379) (lf 1135011022429913260) (lf 1612345848116068390) (lf 3514795)) (node (lf 1482921) (lf 12175328513094859710474) (lf 139104396091565) (lf 1490998)) (node (lf 3288653839) (lf 12470404365078758055954) (lf 14020102025498824900700) (lf 138552827412566)))) (node (node (node (node (lf 9799024774) (lf 136355146301546) (lf 9799024774) (lf 9799024774)) (lf 97318323159184) (lf 12617996333166656897094) (lf 1056881)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 139103053766861) (lf 3277117)) (node (lf 120409073868947) (lf 47834058006599) (lf 132506789404841) (lf 3375473)) (node (lf 3825541159) (lf 15906480331) (lf 134706483716307) (lf 131951865233436))) (node (node (lf 13356032135) (lf 133602945179827) (lf 66526963769431) (lf 3211529)) (node (lf 14161240211) (lf 12685107371) (lf 6376087631) (lf 3342663)) (node (lf 10551960966121102983190) (lf 127008023109831) (lf 1630361895557480490) (lf 3187075)) (node (lf 3959791659) (lf 16174932173) (lf 66528305913909) (lf 117659958689846))) (node (node (lf 13624369291) (lf 12416622771) (lf 12765570287955625000986) (lf 3490079)) (node (lf 118209782210711) (lf 4094074909) (lf 194621209362531) (lf 3359067)) (node (lf 6509830175) (lf 1908937) (lf 68727060930637) (lf 102264245534736)) (node (lf 4094042157) (lf 1008919579920498832) (lf 13872528070710125199416) (lf 136351925076026))) (node (node (lf 2080497671) (lf 1396146124410372118) (lf 53332555816989) (lf 3457327)) (node (lf 50031738740763) (lf 1532063) (lf 127558852821158) (lf 3342691)) (node (lf 3691323431) (lf 129207314784459) (lf 1135039063399170220) (lf 1785946)) (node (lf 166029477330958) (lf 133605092909203) (lf 139104664395965) (lf 131956025983066)))) (node (node (node (node (lf 2617368583) (lf 138554706460786) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 119311441748167) (lf 3195139)) (node (lf 3422740499) (lf 136351858475176) (lf 123709890863261) (lf 3440961)) (node (lf 51129237069837) (lf 47834057990151) (lf 136905372803241) (lf 3506545)) (node (lf 7046832169) (lf 15906611405) (lf 134156727894226) (lf 102265185058846))) (node (node (lf 1138699) (lf 133603213598867) (lf 123709622509769) (lf 3490065)) (node (lf 30238650327059) (lf 12550824107) (lf 6375989279) (lf 3342667)) (node (lf 88521357615255) (lf 963883583378350214) (lf 129207851638955) (lf 3416479)) (node (lf 7181131819) (lf 13893181585) (lf 139104933028083) (lf 128655075131446))) (node (node (lf 86321394720907) (lf 12416622741) (lf 121510733439131) (lf 3227941)) (node (lf 963870386419851410) (lf 95509714816837451367415836) (lf 16242229475) (lf 3178845)) (node (lf 6509830161) (lf 1663051) (lf 13429788193594314162220) (lf 126453501706256)) (node (lf 12684992683) (lf 50033618231379) (lf 136905574121688) (lf 126457662455886))) (node (node (lf 81605370651179753903570950) (lf 12282388647) (lf 68725987057749) (lf 3277107)) (node (lf 85232590831888008332066826) (lf 4094107681) (lf 66528037642343) (lf 3211625)) (node (lf 6912663591) (lf 120410416439435) (lf 13577380161132188991536) (lf 1966192)) (node (lf 7583703085) (lf 133055538421906) (lf 139104597278908) (lf 126458870415456)))) (node (node (node (lf 4765048839) (lf 63225475784723) (lf 118761685926038) (lf 3293443)) (node (lf 5570453523) (lf 33539064422427) (lf 1008927827197264028) (lf 3547567)) (node (lf 8117414157133615939732) (lf 12027736546106405347334) (lf 1117020816129196200) (lf 3424627)) (node (lf 15637749927) (lf 1504253957890457670) (lf 2007157) (lf 126454441230366))) (node (node (lf 5033287691) (lf 1482805) (lf 123159866687688) (lf 3162395)) (node (lf 47830836371463) (lf 4094124085) (lf 106390194929471084095537184) (lf 3539279)) (node (lf 10671579287) (lf 5973286983) (lf 129758144315562) (lf 3441023)) (node (lf 129205167038635) (lf 16175079629) (lf 136355885498548) (lf 113262180548666))) (node (node (lf 17043571204103) (lf 1499191) (lf 120960977617050) (lf 3162407)) (node (lf 17044376608787) (lf 139100906021021) (lf 57731273252903) (lf 3408225)) (node (lf 123705863938193) (lf 50033081278475) (lf 139104127639757) (lf 136349106503696)) (node (lf 15906349229) (lf 63228026216531) (lf 136904768684216) (lf 136353267253326))) (node (node (lf 113809185431687) (lf 1515577) (lf 68725987057693) (lf 3424567)) (node (lf 120407194837147) (lf 1441222253529727008) (lf 66527500754985) (lf 3391851)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 132506990739632) (lf 86871887822876)) (node (lf 925745) (lf 7852433491) (lf 8658067577) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 7583703057) (lf 48934106587159) (lf 8658034785)) (node (lf 1187857) (lf 8120639541) (lf 123709890977997) (lf 3391803)) (node (lf 120407194820755) (lf 1679561) (lf 13282196226605859799080) (lf 3309933)) (node (lf 126455112851590) (lf 7315628109) (lf 1666395641519816754) (lf 123155772080156))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 53332287348821) (lf 3514795)) (node (lf 12013723795) (lf 1414163272302936090) (lf 6510338127) (lf 3162439)) (node (lf 18144022454287) (lf 127008023060679) (lf 1630362445917470794) (lf 3375481)) (node (lf 15637749897) (lf 113813078204559) (lf 68727329415221) (lf 138549069316126))) (node (node (lf 11476787339) (lf 3825639445) (lf 51133398212635) (lf 3408159)) (node (lf 118208171532435) (lf 68723570860085) (lf 1859683) (lf 3424599)) (node (lf 53328528793629) (lf 14564270279) (lf 62129722712141) (lf 85771570872336)) (node (lf 3288703019) (lf 16174882961) (lf 66528305946681) (lf 128655343566906))) (node (node (lf 2080497675) (lf 1396146674501828646) (lf 53332555817045) (lf 3309867)) (node (lf 50029859659795) (lf 1135011022429913244) (lf 1612345298024710182) (lf 3539297)) (node (lf 1482925) (lf 12175328519691929477130) (lf 139104127393965) (lf 1523770)) (node (lf 2886000655) (lf 12470512453668838203410) (lf 14020102025498824900668) (lf 123159932829786)))) (node (node (node (node (lf 1105927) (lf 138554169589866) (lf 1105927) (lf 1105927)) (lf 131953275011240) (lf 12617996333166656897046) (lf 1056865)) (node (lf 1204243) (lf 136901614297257) (lf 121510733389981) (lf 3350935)) (node (lf 120409073868939) (lf 56630151028807) (lf 136904835915977) (lf 3441009)) (node (lf 2751782921) (lf 1810637) (lf 134706483716275) (lf 136349911810076))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 66526426882121) (lf 3326221)) (node (lf 14161436819) (lf 12685107355) (lf 6376087583) (lf 3162443)) (node (lf 10551960966121102983182) (lf 118211393151111) (lf 130307900334283) (lf 3219847)) (node (lf 7181017131) (lf 13893214353) (lf 13724918087124272185396) (lf 119858981978166))) (node (node (lf 13624500363) (lf 12685058227) (lf 12765570287955624935450) (lf 3522847)) (node (lf 118209782145159) (lf 8389107765) (lf 194621209395299) (lf 3391835)) (node (lf 2214830097) (lf 1646729) (lf 68727060930605) (lf 113259361976336)) (node (lf 7315267629) (lf 1080977173958426768) (lf 13872528070710125068344) (lf 138550948364346))) (node (node (lf 43432789794823) (lf 12416639155) (lf 68725718605909) (lf 3506479)) (node (lf 50031738707987) (lf 1499295) (lf 127558852591782) (lf 3424615)) (node (lf 6912548903) (lf 120410282221707) (lf 1974385) (lf 1835104)) (node (lf 166029074677774) (lf 133605361344659) (lf 139104127525053) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 119311441748119) (lf 3227907)) (node (lf 5570224147) (lf 1531963) (lf 139103322218653) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 132506789159081) (lf 3539313)) (node (lf 7046897705) (lf 15906480269) (lf 134156727894194) (lf 113260301500446))) (node (node (lf 1812045835) (lf 837769598330101906) (lf 136904298930391) (lf 3522833)) (node (lf 47830836371475) (lf 12550758555) (lf 1843297) (lf 3359055)) (node (lf 10805829787) (lf 1035941177416278150) (lf 129758144512202) (lf 3359103)) (node (lf 7181000715) (lf 16175079631) (lf 136905641320629) (lf 131953610063926))) (node (node (lf 95117487743115) (lf 16443187381) (lf 120410684874907) (lf 3260709)) (node (lf 963870385950048390) (lf 139100906021045) (lf 16242262243) (lf 3244381)) (node (lf 88521357631633) (lf 50033081294923) (lf 139104396091627) (lf 128652524994576)) (node (lf 15906218155) (lf 63227757764691) (lf 136905574121656) (lf 128656685744206))) (node (node (lf 87420906365067) (lf 100617327796375) (lf 53332555767837) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 4094042145) (lf 62129454243913) (lf 3309929)) (node (lf 6912532487) (lf 129206509461643) (lf 1657395039200706608) (lf 1982578)) (node (lf 401449) (lf 1089990970954113170) (lf 139104060407996) (lf 128657893703776)))) (node (node (node (lf 10134560903) (lf 32439284424723) (lf 972895731106496662) (lf 3326211)) (node (lf 10403094675) (lf 32439015923739) (lf 1135028616763637916) (lf 3178821)) (node (lf 8117414157133615939724) (lf 12027736550504451858438) (lf 1117024664621220008) (lf 3277173)) (node (lf 12416589993) (lf 1504253957890457614) (lf 68727597867123) (lf 128653464518686))) (node (node (lf 2885902347) (lf 3825639475) (lf 136354006221000) (lf 3244315)) (node (lf 47832447049751) (lf 4094124077) (lf 12987084341976450695200) (lf 3162451)) (node (lf 720663361889681550) (lf 7047028807) (lf 1062978719843958954) (lf 3473791)) (node (lf 129204227498123) (lf 15101173905) (lf 138554908754100) (lf 117660227125306))) (node (node (lf 43431850270727) (lf 31339772796967) (lf 120960977551514) (lf 3211559)) (node (lf 32437673631771) (lf 139100905971869) (lf 56631493189671) (lf 3440993)) (node (lf 123156108132496) (lf 58829174300683) (lf 139104127639725) (lf 138548129792016)) (node (lf 15906218125) (lf 50033618214931) (lf 2072701) (lf 138552290541646))) (node (node (lf 113810124972175) (lf 3825655861) (lf 68725718556701) (lf 3506487)) (node (lf 120407060603027) (lf 1441222253529661472) (lf 66528037642313) (lf 3457387)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 1990771) (lf 100066027552796)) (node (lf 7583703057) (lf 6241853525) (lf 8658067569) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 48934106488855) (lf 1056889)) (node (lf 10035244966473436872716) (lf 8120639529) (lf 139103322218715) (lf 3506491)) (node (lf 120407194820747) (lf 1671368) (lf 136905372803303) (lf 3342701)) (node (lf 1384489) (lf 1679563) (lf 1666395641519685682) (lf 126454307012636))) (node (node (lf 11208417415) (lf 11289920813158069854226) (lf 66526426882133) (lf 3547567)) (node (lf 14161207443) (lf 1414162721943142426) (lf 6510338079) (lf 3211591)) (node (lf 18144022421519) (lf 118210990497927) (lf 1630362445917470762) (lf 3424633)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 68727597867093) (lf 102266795671606))) (node (node (lf 13624270987) (lf 7852204085) (lf 50033349713947) (lf 3440927)) (node (lf 118209782145171) (lf 68723570860077) (lf 63229100089443) (lf 3490135)) (node (lf 2214846481) (lf 15638012103) (lf 62129722712109) (lf 86871082516496)) (node (lf 4094009387) (lf 16175079569) (lf 66527500640313) (lf 131953878499386))) (node (node (lf 43432789794827) (lf 1396146674501828630) (lf 53332555817037) (lf 3326251)) (node (lf 32437673615371) (lf 1135011022429847708) (lf 128108608643271) (lf 3162467)) (node (lf 12081004712) (lf 120410416455883) (lf 1080994218401956012) (lf 1687630)) (node (lf 166029477363750) (lf 133605361377491) (lf 14020102025498824769596) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 136355548954736) (lf 2617319431) (lf 2617319431)) (lf 131953275011216) (lf 12617996333166656798742) (lf 3162371)) (node (lf 5570207763) (lf 101717040857256) (lf 139103053766813) (lf 3375425)) (node (lf 6862900449933387776138) (lf 56630687899719) (lf 136904835915945) (lf 3457393)) (node (lf 7046766631) (lf 1941709) (lf 134706483585203) (lf 138548935098396))) (node (node (lf 1188989886728839174) (lf 133602810945683) (lf 66526963769429) (lf 3162383)) (node (lf 12080816274) (lf 103916399648939) (lf 6376054863) (lf 3244363)) (node (lf 10551960966121102950414) (lf 127007486173319) (lf 130307900334251) (lf 3375485)) (node (lf 58827831877675) (lf 15101190345) (lf 13724936101522781667380) (lf 123157516910646))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 12765570287405265141786) (lf 3178789)) (node (lf 819742003734659206) (lf 8389107757) (lf 133606435250403) (lf 3473755)) (node (lf 53328528777233) (lf 15638143177) (lf 13429734148749316948012) (lf 119856431841296)) (node (lf 7315365933) (lf 1080987069563076752) (lf 13872528070709319761976) (lf 119860592590926))) (node (node (lf 5301723143) (lf 101717107957911) (lf 68725718605901) (lf 3522863)) (node (lf 50031738707979) (lf 12483739806) (lf 127008761233574) (lf 3457383)) (node (lf 56628540153895) (lf 129206375243915) (lf 62129722695729) (lf 1884262)) (node (lf 1450033) (lf 119861130453138) (lf 139104597410012) (lf 136354072559706)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 118211661586583) (lf 3260675)) (node (lf 3422773267) (lf 33539064487979) (lf 139103053652125) (lf 3506497)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 136904835670185) (lf 3359091)) (node (lf 11879653543) (lf 1695823) (lf 134156727763122) (lf 119857371365406))) (node (node (lf 1812062219) (lf 1089971177462849682) (lf 136903762043081) (lf 3162391)) (node (lf 47832446984211) (lf 846779546229620890) (lf 53332555800609) (lf 3457359)) (node (lf 10805829783) (lf 1035945575462789254) (lf 129758144512170) (lf 3383707)) (node (lf 58827831861259) (lf 15101190289) (lf 139104664576181) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 12685058197) (lf 120960977617098) (lf 3309861)) (node (lf 963870386419851398) (lf 103916399599773) (lf 1892455) (lf 3318163)) (node (lf 123705863954589) (lf 58829174317131) (lf 132507057873101) (lf 131951059927056)) (node (lf 12685025453) (lf 63228026200147) (lf 136905573990584) (lf 131955220676686))) (node (node (lf 113809185431691) (lf 12282290327) (lf 68725987057741) (lf 3359031)) (node (lf 87421711769747) (lf 3825606689) (lf 62129454243881) (lf 3342697)) (node (lf 56628540137479) (lf 129207314768011) (lf 1657395039200673840) (lf 2031736)) (node (lf 7583703081) (lf 5973385299) (lf 1056863) (lf 131956428636256)))) (node (node (node (lf 13355786375) (lf 63225878470707) (lf 118761685827734) (lf 3350935)) (node (lf 12013707411) (lf 11584825526706189451290) (lf 1135030266232406172) (lf 3227973)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 1925227) (lf 3309941)) (node (lf 15637815465) (lf 1504253957890424846) (lf 66528306159701) (lf 131951999451166))) (node (node (lf 5033385995) (lf 4094074931) (lf 136354476007624) (lf 3293467)) (node (lf 47832446984199) (lf 4094124061) (lf 12987084341976450662432) (lf 3293523)) (node (lf 1318945) (lf 7047159881) (lf 129207784521898) (lf 3506559)) (node (lf 129205167022219) (lf 16174915729) (lf 138555110105268) (lf 119859250413626))) (node (node (lf 2080514063) (lf 31339772796951) (lf 990912328639266970) (lf 3162411)) (node (lf 50029859676187) (lf 139100905906333) (lf 1612345848116297798) (lf 3473761)) (node (lf 160532187676712) (lf 58829979607051) (lf 130307900154029) (lf 1277980)) (node (lf 3288686631) (lf 63227757748243) (lf 68727329366109) (lf 119861129461846))) (node (node (lf 113810124955787) (lf 3825655849) (lf 105180088500219139439820828) (lf 3522871)) (node (lf 102814874558603) (lf 1441222253261226016) (lf 66528037642281) (lf 3506539)) (node (lf 127005875298439) (lf 1679437) (lf 64329148424243) (lf 102265050841116)) (node (lf 7583703085) (lf 7852466261) (lf 8658067553) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6a40bc1fd0ea1 0xd241834819894a 0x20761a183a69037 0x190a40fc05f03d1) (w 0x208634786438e6e 0x208e3f984f30ff1 0x4aa412c7370d1d 0x12840a5882781d6)) (q (w 0x20a63f787a30f96 0x1a62415c0450105 0x189434b46998c4e 0x1c9a416c64b05fe) (w 0x20c6349882f8e52 0x10fa419c0eb0f81 0x133c27448358692 0x19a639b8668906f))) (q (q (w 0x1c9e39387290db9 0x20e60a584a7097d 0x1f0a41dc4f30b91 0x2a41ec7e701d6) (w 0x190c36c483f8042 0x18a439a85f89083 0x211639b87249087 0x1cd2423c7370db1)) (q (w 0x17e436c88498e6e 0x1a0a426c4bf1097 0x188c37746838e6e 0x1c92427c4e50ddf) (w 0x20ec2fc88499092 0x2116422867690a3 0x1472429c37108ad 0x66c28e48558696)))) (q (q (q (w 0x21661c3881a90af 0x1cd442dc7370e15 0xeb41d9830690bb 0x2186313864c90bf) (w 0x194c431c7230e05 0x1a7a432c15f0aa2 0x218e181855110c6 0x1c4c319c6e30c65)) (q (w 0x21a60b981e690cf 0xbfa435c6690e15 0x1cfc2fc486d83f6 0x17e4313874090df) (w 0x1c44324464d8c9a 0xafc3c548718cd6 0x21d6075812c90e7 0x21641d348778296))) (q (q (w 0x21ee0d981e890f3 0x21f60a581470ea1 0x1f2c43fc42b1099 0x15da440c7bd0f82) (w 0xbfc25f88838b8e 0x221634786d90e16 0x19c2443c2330015 0x89c32786718e56)) (q (w 0xa04132488982be 0x223616082f89117 0x223e1a18349083d 0xd0c19a83ab060d) (w 0x224e438812c9123 0x1a3a44ac24b0469 0x19540af48978d06 0x216426148998c32))))) (q (q (q (q (w 0x1c8c34f489b88ba 0x11fe23f83030daa 0x1b6a44ec5b30b2d 0x174a44fc7310e66) (w 0x18a439748a18a22 0x229637186e09147 0x22a625e88a78d2e 0x1db235bc7110d6d)) (q (w 0x1b8c35c48ab8c1a 0x19ea456c66d0d73 0x1ccc34846218c42 0x404005467b8e62) (w 0x1cdc36548af81fa 0x1a12459c6d91163 0x22d632286858e66 0x22de3e082db0ff5))) (q (q (w 0x1964181861f0d45 0x22ee1d783069173 0x22ea45ec4c30922 0x1cec2fc48bb890a) (w 0x22fe24883068e77 0x2306245836708b9 0x19aa461c3e70831 0x1a540f588c58c46)) (q (w 0x232603f800a918f 0xc1a465c27b04d1 0x41c00548cd8752 0x1cdc33b48cf820a) (w 0x234641885cc8cef 0x19f2469c2130545 0x19f632582690c4a 0x191c362c7290d89)))) (q (q (q (w 0x1b0e39b86c291ab 0x1cf246bc6210c8d 0x19ae2fc866b0e22 0x189c33748d983d6) (w 0x236e24583068cdf 0x1ebc3d5842b0f6d 0x237639987308f57 0x1fe2325c6250c95)) (q (w 0x194246fc7af0502 0x1a060af86810e5a 0x189631286e10979 0x195411486190ce5) (w 0x195634e83028c33 0x187e0af861f0cb1 0x116a32cc37308b9 0x16cc2eb48e1814e))) (q (q (w 0x1946328815e91c7 0x1b62472c417074d 0xbf2473c1eb0cd2 0x128c3de48e9914e) (w 0xfa420d48eb8f82 0x23be2d9859491db 0x14da478c4a50ecd 0x231c17e48f3899e)) (q (w 0x23de39b86b491eb 0xf0445f48f98db2 0x23f639986cc91f7 0x192247fc5b30ba5) (w 0x18243fc49018d6e 0x181c3fc49038c06 0x17f43b949058c1a 0xdcc22b49078ef2)))))) (q (q (q (q (q (w 0x20041ed87e69213 0xb0415f878e9003 0xbf441287349217 0xafc3c348258bf2) (w 0x13cc271490d8f86 0x20b6416812e921f 0x1e72144c6810511 0x131c3fa4681898e)) (q (w 0x7ac438812e9223 0x15ec1a5851a9227 0x1e6c06e87868a37 0x1b8c39f49158f86) (w 0x1936326812e8e7f 0x240c3fb8605101d 0x245e311870e9207 0x2466025853b09a9))) (q (q (w 0x246e0e981db0a75 0x1be248ec38f0ad5 0x6cc15246f98e6e 0x58c148491f8592) (w 0x7e417f42918526 0x1c6e394871a8527 0x1c5a1bec38706f9 0x248634787378e6e)) (q (w 0x15a62bd838f0ad1 0x60a491c19d0415 0x19ec17d41838332 0x1eb40b987e6924b) (w 0x24a62538760924f 0x19e638c87330cf1 0x1c5e2f388a30e2d 0x2322451c9290ed9)))) (q (q (q (w 0x1c942e748c98102 0x24ae062800a9253 0x225c151492d8192 0x1cac307492f85f6) (w 0x57c001864f1263 0x24d60d681b51267 0x1eec3c9807d0e95 0x24e62518768926f)) (q (w 0x1c6249dc59d0f45 0x6cc0f647198e66 0x24e649c876c927b 0x1e9249fc2811015) (w 0x183c001493b9276 0xd0c19b460f8c22 0x18462ce8586866f 0x1dda19bc337074d))) (q (q (w 0x225c15249418502 0x25160d987ca9287 0x1daa478c8f10ed9 0x25263b689478942) (w 0x2a4a5c3b1060d 0x189c344494d8146 0x1a260b984e48c4f 0x253e024804b0a7d)) (q (w 0x14fa4a8c371074d 0xbfa4a9c045008e 0x155429b49558502 0x1ad642d86b492af) (w 0x17ba311c6230d29 0xafc497485b8b36 0x188c387492f8bee 0x166c15c85f28c47))))) (q (q (q (q (w 0x25662aa85ee8e1f 0x59a4adc8db08ad 0x216a4aec2d505b2 0x116a42dc5830a82) (w 0x1c4437e495f8216 0x17d412c85ee8dfb 0x17bc12c85ba8e23 0x87c15149618bea)) (q (w 0x25960d9852892c7 0x17d237dc7330df5 0xa824b3c2b90a82 0x21ac0f449698c4e) (w 0x1af639586bc90d7 0x1f72356c72b0d59 0xdc4230496b8b3a 0x7ec0fc875692db))) (q (q (w 0x25c62a185e892df 0xcd24b9c5bf0b29 0x25d6210841b068a 0x107a4bbc0ab0015) (w 0x11824bcc433063e 0x150c2ba497b87ce 0x1bb639486ec92fb 0xc1a394c32b074d)) (q (w 0x223c183497f890a 0x107a4c1c38d1303 0x10cc183498590b2 0x26261968420930f) (w 0xe1c4c5c343060d 0x10e4183498d883e 0x26461a28306931f 0x16f24c9c3171269)))) (q (q (q (w 0x26562e985db04aa 0x83e1088161041d 0x161a108c98308b9 0x17dc10f82c90e2e) (w 0xe8e1d184188e2f 0x130a4c1c85b0a49 0x92c1474997826e 0x175c0d185189333)) (q (w 0x67c2ed499b8ba6 0x267e37e8528933b 0x17bc2f981db0acd 0x23361d788cc9343) (w 0x1daa4d1c86b0ae9 0x17a24d2c7670956 0x1a72314c6290e5e 0x24c618180031262))) (q (q (w 0x269e10a821d1265 0x17ae2f582590b7d 0xc1a4d4c9770835 0x13142ca49ab8782) (w 0x26be1e18306935b 0x26c63b384af0ed1 0x130a45cc8b902bd 0x5cc3b749b38692)) (q (w 0x26de05380d4936b 0x1c4a474c8e90975 0xf9c20d47138dc6 0x122c1b5845c9373) (w 0x26f624385f29377 0x26fe2e981a30bad 0x270621083450835 0x57a4e1c05f0e91))))))) (q (q (q (q (q (q (w 0x33400546198c32 0xe2422d49c5818e 0x1ccc32249c788c2 0x17e442485cc9393) (w 0x12ea4e5c59d1093 0x23f439c484b9096 0x273e2fc8449139b 0x274625085ff08d2)) (q (w 0x274e1aa835b1261 0x27561a5834309d9 0x116c22b804b06f5 0x180416882fa93af) (w 0x181c46882fa93b3 0x14ac14e858891a3 0x112431486ca93b7 0x1b2e2a185248c53))) (q (q (w 0x26aa366c9c90d99 0x37c22649ab8776 0x210425f49c986b2 0x4aa4eec061025a) (w 0x5043af49df81ba 0xcac21049e18e86 0x187434686b293c7 0x14d24f2c00306c6)) (q (w 0x27a61b489e78ab6 0x15ca370c7130dc1 0x13d42b847138406 0x1c4e27f871293d7) (w 0x27b60bd850b09d5 0x1cfe2fc873f0d8d 0x1ce42fc49ef881e 0x27ce0ea81c093e3)))) (q (q (q (w 0x212a4fac47b1095 0x1ccc39c49f788d2 0x178c398c5f90e62 0x1a8e35183028e73) (w 0x17a24fcc72f0bc9 0x75429f467b8cf6 0x211c25c49fb8ad6 0x1b8c36347358e6a)) (q (w 0x211e05e89ee8d8f 0x27be11a80090381 0xa9c4fec6270e81 0xdd400549ff8bf2) (w 0x19fe34d867e9403 0x280e2fc82670e82 0x281620c80290835 0x1062503c67f04d5))) (q (q (w 0x266a19aca05066a 0x2f40954a09886a 0x217642e85f89417 0xc0c373872b0d39) (w 0x283614681668d3b 0x1032507c4f309bd 0x176a36ec6dd0d8a 0x284628784eb0332)) (q (w 0x13aa136c26d0b29 0x1652509c50f02f6 0xc0a50ac5b50456 0xac199469f8d3e) (w 0x28662748a1789d6 0x13ba50dc32f09dd 0x8d242bc4e910ae 0x141c2e942af855e))))) (q (q (q (q (w 0x287e2d985ee943b 0x28860d483530a75 0x1072511c0eb054d 0x121422b441d8612) (w 0x166c2f34a2586d6 0x28a6075844c944f 0xc0a515c43f0831 0xdac22b43038d42)) (q (w 0x28b626285928d43 0x164c2cc824f0b7d 0x28be0e688628b7f 0x1412393c7270b91) (w 0x63e26f84e5031e 0x12f239ac7350bf1 0x28c6030839d11f2 0xf4e1ee83d313a5))) (q (q (w 0x1182368c6e30da1 0x27f42fc46e3821a 0x28ce002837893fb 0xde251ac0bd04cd) (w 0x28de29b8535009a 0x59a4fec9fd0545 0x112a51cc209040e 0x17ba4e6c5f9139a)) (q (w 0xc441cd4a3b917e 0x20661888818947b 0x106251fc0a50015 0x180c41d4a418656) (w 0x20e630688389077 0x12fa413c4ad104d 0x129c43b4a438c12 0x23a630688e890ef)))) (q (q (q (w 0x27da4eec4b313b9 0x181c44249f78942 0x186e30d8002910b 0xa30ec61d0005) (w 0x185400146138c26 0xe30b80028c2b 0x57a30bc64f02bd 0x195c0af464f8ca6)) (q (w 0x194e3a085f882bf 0x19022fcc73d0bf1 0x1a6c31a46418e66 0x195e39586e68c6b) (w 0x18ba34dc72b0d49 0x1cac31b462f8e56 0x18ee395863a8c6f 0x197a32dc72b0cb5))) (q (q (w 0x1cb4330465f8e56 0x184e39686128cc3 0x1852328c72d0ca1 0x1c8c32746158e46) (w 0x1a7e391869e8c9f 0x18fa001c7090005 0x1b5c354463f8dae 0x1aa636b86b08d4b)) (q (w 0x186a358c6d70d7d 0x1b5c181461b8dae 0x18b6346862c8607 0x1872333c68d0ccd) (w 0x1804446461d8d1a 0x1afe2588a0a8d1b 0x277236bc0491231 0x17fc4fb46e78292)))))) (q (q (q (q (q (w 0x1c8e25888468e13 0xc0a395c8eb1101 0xe82396c42d084e 0x1adc22784110252) (w 0x1cec2fc88fd0d8a 0xd6451e473393e2 0x1d0613788948e7b 0x22e2423c2bf05f5)) (q (w 0x1a3a440c4f909f6 0x21742ba488d9086 0x2466311857491d7 0x11724eec61b0ce9) (w 0x240409649f786da 0x187251ec3a11417 0x291e05d8a45816a 0xb3c30f4a49825e))) (q (q (w 0xc4c18589309497 0xb0431182fc949b 0x294647e89f0949f 0x15d2516c3d11459) (w 0x29c1f74a53922e 0x295e05683ee94ab 0xbf252cc61d0dd5 0x223417f49199232)) (q (w 0x1b0630e86c094b7 0x84c52ec3d10b2d 0x2986143888894bf 0x282e0308a0b0739) (w 0x23aa4d6c2131359 0xf4422d48eb8a86 0x115a532c0d914c7 0x12141f38a67870e)))) (q (q (q (w 0x29ae198842094d3 0x29b6437864b0255 0x17602e8315073d 0x18a2537c3e113a5) (w 0xbea314c54306b2 0x14842f14a71911a 0x148646e84490b06 0x15aa539c57f0bcd)) (q (w 0x27ec29a4a7583aa 0x29e6058841e94ef 0x29ee189830b13a5 0x29f6262859b0b05) (w 0x1c1253fc555146d 0x1402382c54f0606 0x22e2379c6510de6 0x15c2540c54d0a96))) (q (q (w 0x9440b34a838a86 0x1874355831a950b 0x2a2606c845c950f 0xdc453b4a8b86a6) (w 0x2a3e2838a18951b 0x15da548c3d10835 0x2a5617f8a938c46 0x2ba549ca9305f9)) (q (w 0x27608f811d013a 0x14d208fc0250841 0x7242a94a978712 0xd644e74a998a4a) (w 0x2a6e30e86aa939f 0x17d454ec497060d 0x2a861e88448953f 0x1062551c61f0e0d))))) (q (q (q (q (w 0x2a96224830907a2 0x107c20c80a707e5 0x153e381854e954f 0x2aa6192850909d1) (w 0x13a2555c4c50b09 0x133c5544aad864a 0x2ac61a5857a955f 0x14d2559c4cf0b7d)) (q (w 0x5ec2764ab5899e 0x2ade19284ec82f7 0xe6a55cc5b70b29 0x2541f24abb8702) (w 0xdea55ec40b081e 0x3ec22d4abf8716 0x2b0e053800a9583 0x1202562c0fd0015))) (q (q (w 0xf8a240c69f0daa 0xf8e2c285830136 0x1b562ab836b0a69 0xc1a535c0cd14d5) (w 0xe145174ac79552 0x28be27985710aee 0x1492564c309083d 0x1bda565c3850702)) (q (w 0x1e40054acd8c3e 0x2b461928418959f 0x227e2f3889f0975 0x14244e0827709d9) (w 0x4044bd4ad3864a 0x2b5e1bb845c95ab 0x2b66277834709d5 0x12ea156c2ad0be9)))) (q (q (q (w 0xe2451b46dd8dba 0x107a56dc4cf156a 0xc1421f4add8662 0x2b861a1841895bf) (w 0x2b82571c21304cd 0x162c2f84ae58692 0x2ba634782fe95cf 0xfc2573cae7146d)) (q (w 0x2894575c45d0156 0x1a32576c48506d6 0x2092577c203050e 0xd4c5504af18582) (w 0x2bce188840a9543 0x179a57ac3d10815 0x80c17c4af78b8a 0x16a42d38a81050e))) (q (q (w 0x2a9a57cc5e90bce 0xc945534afb8686 0x2bfe1e8858695fb 0x1172580c4c90b05) (w 0xfc400480ab06f6 0x1c3c17d4b0393ae 0x84561470f9092 0x2c1e2468306960b)) (q (w 0x14d429f839314e9 0x9ec2cd85d494eb 0x1a6446e82fb0bce 0x2c2625e86e50db6) (w 0x2c22585c0c915b9 0x1ab432a4b098a0e 0x1896312886e8d5b 0x17ba586c02b0301)))))))) (q (q (q (q (q (q (q (w 0xd4c4c14b0f8ac2 0x260e22d845d07a2 0x2c362758b0d09d1 0x2c461928437083d) (w 0x9ec589c4230bad 0x176c1388b0c962b 0x104258bc4eb1422 0x14d258cc3df016a)) (q (w 0x10dc1834b1b8aae 0x157c02481c0963b 0x13a22afc5350a7e 0x14345564b1f8a1a) (w 0x2c860668adc955b 0x2c8e23984250971 0x2c9627483451431 0x206a593c5071329))) (q (q (w 0x14444ca4b29871a 0x2bae57584569657 0x2cb62ae891b0be9 0x116a597c2c105f5) (w 0xb0417e4b3181fa 0x2cd62838b169667 0x2cde2dc828b0ba9 0xab24f3c36b13cd)) (q (w 0x2652156c9bb0ab6 0x1c6c2c149bb8696 0x13c42714b398e76 0x28440b34b3b8ba6) (w 0xb7c2fa4b3d8ab2 0x30a5a0c55d167f 0x176a061c0030c72 0x1554289857b033a)))) (q (q (q (w 0x2d0e0e8820a8c73 0x16f2527ca4f0aed 0x59a5a2c51902c6 0x29ba5a3c2dd05be) (w 0xf6c5794a6f87ae 0x26fc0b3473f8e7e 0x2d261f6859895e7 0x2c225a5c8db143d)) (q (w 0x76c2f94b098582 0x2d3e2a085f0969b 0x2d461c9838b08ad 0x10ea5a9c48b143d) (w 0x2d4458e4b55860a 0xe341834b5787ce 0x2a262318a8896b3 0x2d6e2da822d0b2d))) (q (q (w 0x2d4e58e8b5716a5 0x126a2b2c56502cd 0x16cc50f85f105b6 0x2d762b185f096af) (w 0x295e2c98a570b29 0x2c5a5afc4cf1559 0x140674b17899e 0x2d8e2ab830696c3)) (q (w 0x7025b2c32b09d1 0xd9c5754b678556 0x2dae1b4830696d3 0x11725b6c34b0ba5) (w 0x85c2c24b6f960e 0x156c4b04b718b4a 0xc7c5534b73860e 0x2c6e1b48b1a96eb))))) (q (q (q (q (w 0x187a5bbc59d0bcd 0x13825bcc1ff0406 0x4ba5bdc4fb02de 0x8f44444b7d817a) (w 0x42c086800a96ff 0x2e0e1c483069703 0x106a4a5c3ab1295 0x141c58b4b8587d6)) (q (w 0x2e1e3398224962f 0x286a5c4c1b70a55 0xfb45984a1b82fe 0x5fc19784ec9663) (w 0x107c0538a409717 0xd3c42b4b8d8656 0x1c9c25f4b8f89d2 0x2e46074861c8e4f))) (q (q (w 0x2c7a5c9c56112c1 0xe3c1834b1f8642 0x143c14685d4972b 0x2e663708576972f) (w 0xf6c2064b9b9486 0x2e7e07b813c973b 0x2baa5d0c3db0815 0x2e8e4c78435090a)) (q (w 0x2e961f3831f0831 0x175a5b9c8bf16e5 0x2ca42e94ba78b72 0x189c1524ba98bde) (w 0xea61d4898e9757 0x2a025d6c3391501 0x112a5d7c5a90b4e 0x133c42b4bb181c2)))) (q (q (q (w 0x2ece0138ac290af 0x6e25dac32d083d 0x11825dbc6170cbe 0xe961f48421074a) (w 0x22a623488a91665 0xe9a5dcc4cf0a7d 0x2eee4c4832d08aa 0xcb45dec879083d)) (q (w 0x13f427f8a80977f 0x19ee33d8b329783 0x186a5e1c62312f9 0x39c30e4bc58032) (w 0xb3417d4bc781c6 0x91c2f34bc9850a 0x185a5e5c2cd05f6 0x186a5e6c1f103ea))) (q (q (w 0xc1a5e7c0e501d2 0x7d40af4bd18926 0x13142744bd383e2 0x2f5e12685f297ab) (w 0x115a5ecc03b13c9 0xde25edc45d0156 0x27ea5eec5370716 0xc1a4fdcab5099e)) (q (w 0x133c5928bdf869e 0x2f8e2e185e297c3 0x4b2516ca2d0d95 0x1dea5f2c0df095a) (w 0x236c22d414f829e 0x2fa60b484ee97cf 0x2d164ca8b451335 0x1aba5f5c59b0bb1)))))) (q (q (q (q (q (w 0x19e413446af8c9e 0x176c2cd827b0b06 0x2ecc20f46798ba6 0x6cc4354bed8832) (w 0xe1c1e5486b92fa 0x250e4a182fc97df 0x117238bc59d0e2d 0x93c11a4b5996b2)) (q (w 0x59a5f8c5990b26 0x15242f24bf383aa 0x2fde1f3859897eb 0xf9c2c9824f0b31) (w 0x2fee0e3893297f3 0xf9c5fc82350b31 0x2ff64e3830697f3 0x2f0e1028bc31665))) (q (q (w 0x13a4277819b0301 0x296652c84cc97ff 0x300615f814d05f9 0x2ffa601c3b90ea1) (w 0x27cc29a4c05864a 0xd3c27649f38a7e 0x2ff64e08bfc980f 0x13ba495c92b0ed1)) (q (w 0x128c4954c098656 0x23c4040807f0eda 0x23244784c0b9146 0xe943b448c99146) (w 0x128c4a488c9020a 0x302c45188f10eda 0x2c5dd8766874b 0x4f4083876d094a)))) (q (q (q (w 0x24e445183a51292 0xe9c1a18b589193 0x41c47284609817 0x324251892b06e6) (w 0x3036192830691cb 0x232449c88e50ecd 0x1db425289491146 0x3143b448c9874a)) (q (w 0xe944648105027a 0x1db425189491146 0x23261958bfe874b 0x1daa472c3710a7d) (w 0x1db425088a3119e 0x5d40b689329273 0x303e1c9849a9293 0x251a608c5f30be2))) (q (q (w 0x228c09989391776 0x18c249cc76d074a 0x18c600880730c2a 0x2efc00583730421) (w 0x4dc3b58bfd07d2 0x128449c83a51146 0x197c30b42118eda 0x251e17687629273)) (q (w 0x79a5ddc7190b0d 0x87c1324c138cde 0xcac4c28728982b 0xd3c1a3841e930b) (w 0x84610888f0982f 0x176a478c06303d5 0x942774c19982e 0xc9420f40238046))))) (q (q (q (q (w 0x306e0fc8b32804b 0xe9445181390421 0x117209cc4a30ed2 0x352108c0fb091e) (w 0x1db21d2c0050012 0x5cc3f941398272 0x307628384ea9147 0xb1610a82c50541)) (q (w 0x2d8a603c321180d 0x131c3f44b638692 0x184c32e8178983f 0x308e26385849843) (w 0xacc29b855d02cd 0x175c4df88950496 0x114458e8a56984b 0xacc154853f0be6))) (q (q (w 0x309e2d985930b2a 0x225644a8bdf0ba9 0x164c0568c25184e 0x14f2612c5b30b2a) (w 0x17c41c4824d055e 0x2b4612855b0bde 0xabe2d985950b26 0x225415988590a7d)) (q (w 0x14f62ca8593015a 0x225629b838b0a7d 0xe3c29a836f0381 0x2254159823502ca) (w 0x16542c980ad0a7a 0x18c03887468a7b 0x1e5402f874c984b 0x1c43264c25984a)))) (q (q (q (w 0x228e45187ae984f 0x1172614c0bd0819 0x1de2615c36b090a 0x1e02616c76b08d2) (w 0x30be3dd879501ba 0x1f1c3cf80dd0f15 0x30ce06e87849863 0x175a61ac5590a6d)) (q (w 0x165429e89bf1332 0x30de30588108a7b 0x17661a4834b0bb1 0xb044b4c9690ca5) (w 0x30ee30d86649873 0xcca61ec45307e5 0x133c2774c3f95b2 0x310e26784ea9883))) (q (q (w 0x17ba622c30909dd 0x157429b4b4d969a 0x31262aa857a988f 0x312e30f86eb0995) (w 0x25d2626c3590735 0xe2c4c34c4f87d6 0x314e39b858698a3 0x20123ecc96b0fb1)) (q (w 0x22062ce85a11102 0x1d624b5c59d1011 0x17c262ac75d0b3a 0x131c3d84c578b66) (w 0x316e1c9856698b3 0x127252ec59b14b9 0x150c3ce4c5d860a 0x17c462d85f298bf))))))) (q (q (q (q (q (q (w 0x106c50280ce98b7 0x26be1de89ae98c3 0xe3c1a585790791 0x22fc46d849a8793) (w 0x15c2631ca9d071a 0x40422e4c658bfa 0x3c0174c6786ee 0x13cc2b9400f8682)) (q (w 0x13a2634c1fb005f 0x145628a8c6b8686 0x17d2636c69b0c2d 0x141c2bd4c6398c6) (w 0x31c6025810e98df 0x31ce2dc82d50be1 0x17ba63ac5550be1 0xd642264c778b72))) (q (q (w 0x31ee1e2830698f3 0x14f263ec2dd0be5 0x17ba136c4cf04da 0x6cc2934c7f8916) (w 0x320e23487969903 0xd161a78345106d 0xc1a642c3770015 0x16ba643c5570a12)) (q (w 0x14341834c898e42 0x9de13b841e9917 0xb96172816505cd 0xb9e263884f0bf1) (w 0x1da43bb842b0ed9 0x10641a38334909f 0xd8e3578362991b 0x323e1da83c71849)))) (q (q (q (w 0x2d8e2ed8b630ad1 0x176a648c5130ad1 0x213a649c419068e 0x1e6264ac4230bb6) (w 0x21f643e874702a6 0x226a64bc55b0be9 0x1c43d44c998912 0xd245ca8c629937)) (q (w 0x327e219897e993b 0x30f252ac41514a9 0x6340074c3d8156 0x6363008b32801f) (w 0x25f2514c4ad1451 0x17ec5bb497d8bfa 0x25c62fe89709667 0x2e725bbc4b11851))) (q (q (w 0x12ac4e44b9d8952 0x1cf6255873c9393 0x2bea251c4a31645 0x12b443a4afb8692) (w 0x2c662588b1890eb 0x2df2591c5fb1791 0x182425e4b7d8962 0x30a63018c689793)) (q (w 0x2a0a634c4371925 0x12ac39f4a838c12 0x2f0e3058bc28e7f 0x2142648c1611921) (w 0x17ec4e548518c06 0x1cd630487349397 0x293a505c4b31415 0x12844544a4f8bfa))))) (q (q (q (q (w 0x2f2e3008bca9153 0x2202393c6050e4d 0x12c452448818b3e 0x1cae481872a8963) (w 0x35a399c4b30e65 0x27aa069c0d3000e 0x17fc25140d78c12 0x12a62548ba08947)) (q (w 0xe72481c43716e9 0x12945e449eb894a 0x2e863008c1a9493 0x273a39ac4a50e69) (w 0x183445449cf8956 0x2bc63008af09153 0xab25e4c6011871 0x17f443542ad8916))) (q (q (w 0x28be3018a2e90d7 0x2092584c60d1611 0x8408f4c1b857e 0x14003810e823f) (w 0x30e6231845a821f 0x285e41b84cf142d 0x302a649c4c709c1 0xc442714ca186e2)) (q (w 0x32961c383789947 0x1472506c28b1419 0x2052653c4eb15b2 0x186a654c80509e6) (w 0x1340e04cab8076 0x140a656c5370a6a 0x22542b54caf959a 0x13cc4054cb18a6e)))) (q (q (q (w 0x30fc2774cb38ffa 0x141ba833689df 0x32d61ac852a987f 0xc2552caa50735) (w 0x16ec5ae435186a2 0x32e62498986996f 0x1a2a433c8670111 0x16743db468b9132)) (q (w 0x32f627985ca9977 0x281265fc3e70b25 0x40c22e4cc187ce 0x1b8e1bb86e29987) (w 0x17c2662ca270bad 0x16ec62d4cc78b76 0x332e19884ec9993 0x33361a583490bb5))) (q (q (w 0x1182667c1fd0e8d 0xf4461c4cd186a6 0x17ec3988b329873 0x112c52e85e68e63) (w 0x210c368872f14bb 0x30e42c34cd390de 0x335e188879499ab 0x2a045e0842d0b91)) (q (w 0x87c1334cd98bf6 0x21bc35c83a099b7 0x124026897a99bb 0x3386466813899bf) (w 0x1dc25c6cb8d0015 0x8145494ce38a86 0x2a4e2fb814d05a2 0x1d941e887170eed)))))) (q (q (q (q (q (w 0xbac20c89950ec6 0xd2c461877505da 0x12cc3b084630686 0x261c18384890ebe) (w 0x1d9c2578769090a 0x33844d284870ef2 0x5cc3d447178272 0x15846314ce58fa6)) (q (w 0x33a606e878299cf 0x1d8a675c12d10ea 0x141c5864ced817a 0x33c62d985d499df) (w 0x33ce3e883590fc9 0x130a674c0eb19d1 0x2f43b44cf5917e 0x1e9c0d987b299ef))) (q (q (w 0x33ee302862499f3 0x1dea67ec6051099 0x1d8a67fc0e101d6 0x23f44e44cf799ee) (w 0x7a443888749a03 0x7a4456839c9a07 0x341602f8d02915b 0x200a609cc130ca5)) (q (w 0x2ff2683c7b702e6 0xd3c4614d0987ce 0xd244614d0b868e 0x342c1834d0d8686) (w 0x28f2685c3e7138e 0x17f42fc4a3d8966 0xc4403883a09a1f 0x344e05e82689a23)))) (q (q (q (w 0x7ac0f3803917f5 0x13842cd89ac9a2b 0x188437685cb1116 0x8b455c49ad905e) (w 0x311e0dd8c469a2f 0x9aa68cc1fb05f9 0xe542b54d1b843a 0x3476123815e872b)) (q (w 0x1c43e84d1f8316 0x45c02b84989a43 0x166c5894d238236 0x1ecc0b987fc9627) (w 0xbe2692c1eb10f6 0x83261bc68d186e 0x181c407419d833a 0xa0452d4d278c16))) (q (q (w 0x34a6052841a94b7 0x23aa695c311073d 0x17c09648eb8bfa 0x6cc6824d2d81d6) (w 0x34be23983029a0b 0x1c82525c2cd1495 0xe40dc4d3196f2 0x11dc23986a29a67)) (q (w 0x91c69885ac9a6b 0x79c69981ea8b5b 0x34ce21884be9a63 0x312a697c4771a5d) (w 0x32ba625c59d0b52 0x4c0bc4caf832a 0x12e269bc1e703d2 0x196c69b4be397c6))))) (q (q (q (q (w 0xfb44af465b8c2e 0x218e1c2886292bf 0x12f269bc6fd0a4d 0x10c45404d3988d2) (w 0x2a2c2954d3b885e 0x2a2e34186f9054a 0x183a69ec1cd0e09 0x141c2ea4d3f81ce)) (q (w 0x153e327854e9a83 0x2eac329464f88ee 0x129c0a58a709757 0x350e1b4853a894f) (w 0x35162ab836b0a75 0x16626a3c2050aed 0x23f452e4d4987de 0x17f469c4a5d91ba))) (q (q (w 0x352e05c860e9a73 0x236a6a6c50b1891 0x11ac5d84d4f9562 0x354e64e84c29aa3) (w 0x2bfa1fdc3fb0b61 0x166c4ac45b18b36 0x35562d985f295ff 0x18926abc6031979)) (q (w 0x6c43074d5988d6 0x139419e85049ab7 0x5ac1324d5d89c2 0x8744ff4d5f8506) (w 0x4a41354d6181c6 0x5ac4994d6383da 0x358c6b3c1711acb 0x27fc15080e7058e)))) (q (q (q (w 0x19fc33782c51ac2 0x24ca6b0c6530c4e 0x34fa6b4c0b30172 0x35ae30b8d3f81c6) (w 0x35726a5c0b31a95 0x35b637586f7099a 0x25a26b7c4310971 0x5cc47849698366)) (q (w 0x35c62b0830691e3 0xfee2c283fb0b11 0x187c32b87210992 0x133c1574d738c2e) (w 0x13242d085849aeb 0x186a6bbc6e902be 0x79a6bcc06b00ca 0x2b411a4d7b8356))) (q (q (w 0x72c0e785749afb 0x36066bc815e9aff 0x263a6c1c87103d1 0x3ac52e4d858ab6) (w 0x133c2774a5d88d2 0x254c0248c0a89df 0x34bc5e94d878a7e 0x3ac4698a5c9b13)) (q (w 0x7440ec853a91a7 0x297600b80c283b3 0xa826c5c3bf18f5 0x25c5bf4d8d8366) (w 0x17c26c7c2a50542 0x318a6c8c25504a2 0xa1c4324d939562 0x35541a78a9c9b2b))))))))) (q (q (q (q (q (q (q (q (w 0x175a6cbc8e319e2 0x2cdc2dc8519069e 0x366e031839c9b33 0x16ba115c22b1571) (w 0x36762e585cf07fe 0x154a551caa30aa5 0x1c1c2a94d9f8706 0x1c841fd4da18706)) (q (w 0x368e4a4861f0446 0x357254fc3c5153d 0x32026d2c61f0dee 0x7342a74da79546) (w 0x2bc26d5c3851b53 0x1c443a4dad83f6 0x36c66bc8bd29b5f 0x15ea4b2c35912c9))) (q (q (w 0xa043be4b6396c6 0x8a64ee82289b67 0x277640a84690fdd 0x57a6dac1f912a9) (w 0xc242764db7979e 0x185431e80f49b73 0x4bc43881ec81eb 0x8a604b82289b77)) (q (w 0x36f613f820105fd 0x8fc169c68b05a5 0x36fe23485e68d17 0x185a6e0c3110d11) (w 0x164429e4dc384fa 0x145c2ed458f8b1e 0x75c6374dc5860e 0x1ac5e74dc783b6)))) (q (q (q (w 0x17541a7843a9b93 0x326c3c8434f8bae 0x372e4a087629937 0x1d826dcc1691b71) (w 0x37362018cf799ee 0x20926e7c071025d 0x16cc52b4dd183f6 0x350e2ad8d429ba7)) (q (w 0x375636884050895 0x14d2579c5b315e5 0x21742bb4b6b96d6 0x27961c089e490bb) (w 0x29b246cc17311b1 0x3756425886f1baa 0x375e3ad82810e91 0x376617e82fb03f2))) (q (q (w 0x2afe0268531157d 0x29226edc1fb0ae9 0x29226eecddb0dc2 0x11a43a74b999732) (w 0x320c3d24ddf8eba 0x2924453886c9907 0x378e30787009bc3 0x11d623c84750d45)) (q (w 0x375223cc42f0ca9 0x3ac5364dd581d6 0x379e61d81b89bcb 0x21d26f4c21313f9) (w 0x2bc45d5864b03c2 0x37ae07582c110de 0x1a1c17e81e10549 0x141c2ed46878d2e))))) (q (q (q (q (w 0x1f7c05e87ac9bdb 0x37be07289308fbf 0xc6a6f8c64b17c9 0x119c3124df38676) (w 0x37de5258d349beb 0x4626fcc0eb0f4d 0x7e4682405780ae 0x25164a2880a9a0b)) (q (w 0x315a6fdcd4b1799 0x296a6fec55d05be 0x37aa6ffc60703f6 0x182c6e84deb8c02) (w 0x31162628c449ba3 0x3c2700c21f13f9 0x112a078c6150c7a 0x328a31ec44d14de))) (q (q (w 0x10ac2e74a6f82e6 0x1f5a651c60d0502 0x1e32701c7d50a86 0xa043ed4db39b66) (w 0x123c2fa4e058f52 0x3826214884c9c0f 0x382e10f83db0b11 0x306e30681511835)) (q (w 0x383640684690fd1 0x383e07680ef0c35 0x3846183855b16d5 0x1a8a22fc3d108bd) (w 0x1ac093861d1bea 0x6cc5114e1380ca 0x272623589c89447 0x3856074835f089d)))) (q (q (q (w 0x27263e289c90efd 0x1d3270bc1731925 0x1f2a696c7951a5a 0x38663e187c7197a) (w 0x386e0a281490e89 0x247a667cccf0f3d 0x20543c687a301ba 0x6cc4034e1d8f96)) (q (w 0x21ac3ab4e1f8f8e 0x21ae3a587550eba 0x38863e688750f49 0x53e70d814f0e8d) (w 0x386e3dd80710f25 0x268a711c14513bd 0x1e124d1c1a90a82 0x52c3b041418282))) (q (q (w 0x1d946d787609c4b 0x1d7a713c7670ed6 0x1ffa0a2c761028a 0xa2c5d34e298622) (w 0x1e0423d87dc9c57 0x38be03887669c5b 0x17a2718ce030fb9 0x45a719c7dd1c06)) (q (w 0x145c21d4e35815e 0x29b228bccf111c6 0x32b271bcc27185e 0x254c61f4e398aaa) (w 0x11842c88a7492a7 0x38843f84e3b88ba 0x1f3407587f09c43 0x1d94711875e9c7b)))))) (q (q (q (q (q (w 0x38fe1c684989c47 0x116270ece1d1015 0x34b43e744598202 0x6cc4064d2d8f76) (w 0x21545b24e418f9a 0x3916195841e9c87 0x24a2723c1bf0a7d 0x3ac3e749299086)) (q (w 0x4bc09580711c36 0x238c52a85929c93 0x13cc4944a558b66 0x393619588789c97) (w 0x28aa727c5bb0be5 0x7cc0af4a2b8612 0x1dfc06f87be9ca3 0x39562798d469ca7))) (q (q (w 0x25aa42ec4f310b9 0x35e433a496b8a86 0x260e26389829caf 0x7a272cc5430e71) (w 0x25943c048939126 0xc272dc7830f12 0x1f6a018c08b069a 0xd421a6c75b00c6)) (q (w 0x7741ca4351834a 0xe5612d8dcc83bb 0x3132695c4af1a55 0x182c6a34c4d8956) (w 0x35462508d509a8f 0x3442256c4ad1c29 0x182c43644af895e 0x34462528d3290db)))) (q (q (q (w 0x34e2017c603005d 0x18146b74d338942 0x35be3018e549a73 0x129a65bc165196d) (w 0x18346f044a78c1a 0x309e2598c269b9b 0x2f8a66ec4ab19b9 0x12844694be38c0a)) (q (w 0x2be63058af891a7 0x3442250c4a11ab1 0x129469c4d118c0a 0x34e62ff8dbe894b) (w 0x26ea63cc4ab18f1 0x18245cc49bb8692 0x35663058dda9733 0x296a6dac6071b69))) (q (q (w 0x182c6ee4a5b8c0e 0x12ae255863c9b7f 0x47a31ec5ff11a5 0xbc3f5411f87e6) (w 0x376e2a187f491a7 0x148647e87190a41 0x1d7a66bccd70f35 0x27843b04ddd81ba)) (q (w 0x38560ed8cb09bc3 0x39563c380e10fcd 0x1ef63de842b0f81 0x1e625c3c003170d) (w 0x5060a787510282 0x1f343e089f50efd 0x1fec21587e2829f 0x29e61848a788fc7))))) (q (q (q (q (w 0x2ec272ec6ab0631 0x1a0c45882a314be 0x31965408c6494bf 0x2d94604819b1c85) (w 0x397e1f384569c87 0xc1a730c0dd0545 0x108c5484ad195a2 0x39961f385be9cc7)) (q (w 0x222432e800102f1 0x234c3f740018ca2 0x2d3c01746518fce 0x2a6e54d831891a7) (w 0x203c3f0842b0fed 0x2d3e3de87ca8fc3 0x137a733c46b0fdd 0x277c26380b11592))) (q (q (w 0x1d7c3b087750ee2 0x31c47649df8846 0x2b261768e2491db 0x34bc5258bd31049) (w 0x2f6a734c84b1a6a 0x4045b74e6b86e2 0x39be6f287609cdb 0x11741e884630db9)) (q (w 0x210c44246dd88c2 0xdc44f9488583f6 0x221656488849ce3 0x108c215841b0ed1) (w 0x25de4a689771ce7 0x1d82442c8850ee5 0x1daa711c0b11c46 0x2c43b08765104e)))) (q (q (q (w 0x2c453687609ceb 0x39e60a587949cef 0x1e6a73dc48f08b5 0x22143bb4e7d8296) (w 0x3a0611d81669cff 0x2d22741c48f0f19 0x398c2254b498462 0x398e43786d11096)) (q (w 0x1de2446c88d0525 0x72c17d4e858e12 0x119c409888105fe 0x1c2449488490d1e) (w 0x39a2440c8431096 0x2c8c2e4828709f2 0x1cec417859d1396 0x2eaa734c8430d1e))) (q (q (w 0x14ac55181cf088a 0xa1414384c71902 0x204c4408e0d100a 0x27c437d87cd1c82) (w 0x220642584670e12 0x39d2706c0eb0ec1 0x17c7104e758196 0x33ec6ef84691906)) (q (w 0xfcc4ba4e878772 0x203451187a49d13 0x3a364e787709d17 0x38846f280931c25) (w 0x21bc3258e8b0f4a 0x107a709c6530c4e 0x1da473a88919122 0x33f432584230856))))))) (q (q (q (q (q (q (w 0x3a2e1748e7f10de 0x1482747c08d0015 0x3ac3d0879d1276 0x27c470984691cc6) (w 0x1e867068e628a43 0x1e842318b93060d 0x1e845ba8e268f43 0x39cc1e882ed0a42)) (q (w 0x10bc21887691cea 0x1d9442684230856 0xba473f886f0c96 0x255c0e98cb68a43) (w 0x10c46c447a19c72 0x39a45788b230e62 0x384e421868f0582 0x1c3e421868f0e1d))) (q (q (w 0x38e2713c0b51265 0x353a731c95703a6 0x384c3ba45ed8bda 0xba43b287790ede) (w 0x6345918d889a9f 0x11826c4c7c3100a 0x10ac3b488ed190a 0x260c3b84c858846)) (q (w 0x2f5a4c1c76f0eea 0x123c7114bd7849e 0x2ce2709c45b1ce6 0x1dc44ef84c70b86) (w 0x192c3b2876f0eea 0x277e39d86ed10de 0x260c711c4630c49 0x1cec4f8871b0df6)))) (q (q (q (w 0xba42698e7f0f42 0x36224c1ce8b1a9e 0x1da26a7c7690622 0x116c1f3887f90fe) (w 0x16fa6c4ce8b1306 0x1da41f38c8509a2 0x3a2c4c1884b0856 0x384a642cd8908c6)) (q (w 0x1da41f3841b0196 0x212c32584230856 0xba46c4846310de 0x260e7458983190a) (w 0x10ac7398e750ed1 0x1fb473487f0990b 0x3a1a3f6c8810fce 0x1dac73a8e8905da))) (q (q (w 0x10ac64287690156 0xba4437864b0fda 0x1fb64c18e7f0ada 0x6cc72089f50f11) (w 0x12d40a7890b1756 0x220606c8101029f 0x220400580fd029d 0x277a0a7cb8101b2)) (q (w 0x36473b8e7307a2 0x41c080842b0ed2 0x10ac3b488ed0016 0x1fb45c0814f0846) (w 0x253c4c1414f9306 0x22223f6c14f09a6 0x3a143b54881838a 0x1fb64c187ed12ee))))) (q (q (q (q (w 0x10ac3b488ed0015 0x1fb44a7884d0846 0x53e2698983029e 0x1f4a3f6c94f0015) (w 0x14843b5497786b2 0x39fc0a784d30f42 0x10c19b414f85d2 0x39dc44843378096)) (q (w 0x108c2158769119e 0x39fc4c180d9109a 0x2ac2cc414f829e 0x343446d45218152) (w 0x2c02584571cca 0x3a2c290887f07ce 0x21fe4c1814f09a2 0x115c7048d4f15e9))) (q (q (w 0x1b1434c84631c5a 0x10ac39d86531096 0x115a448cc3f0ed2 0x155c44883e7093e) (w 0x124080853b0aaa 0xba4005804b0086 0x21fc73f8983096a 0x2132025ce8b029e)) (q (w 0x12c05180ab1ce6 0x54c3a1404b9306 0x1e7463c8794829f 0x12e564804a90ff) (w 0x31c68448918eee 0x2d141c78c62919f 0x260e09c89ab060e 0x134a4efc8c1060d)))) (q (q (q (w 0xdc44a889f3065e 0xe3c4b04ac9800a 0x1d84259876695eb 0x1c1f989888967) (w 0x47e003811e9703 0x30fe182855b1475 0x1662490c9210c21 0x115a642c23107d6)) (q (w 0x76c72743a38746 0x121c4b0856702ca 0xdb422b45678272 0x12ce67084b286db) (w 0x12ca1c5c38b15d5 0x41c4fb4d4f85da 0x21b40fd88c693ef 0x36260fd81ea918f))) (q (q (w 0x13b21b6c36d13ad 0x384e1928e0984ee 0x261a727c9ab0271 0x130c57ac43515ea) (w 0x17dc49285e49ccb 0x1c941e88c52924b 0x108c4c385cd144a 0x275a629c1390bee)) (q (w 0xe3c2b34a6794ce 0x2c4133456792c2 0x87c490868c9cd3 0x26ac2b349218502) (w 0x39ce1b389868acf 0x299a73ac2810ec5 0x4e41f384350746 0x9540d0828e8747)))))) (q (q (q (q (q (w 0x29d273bc5db0ba6 0x4d42594e859706 0x3a260b9888a9d0f 0x315434a820514a5) (w 0x294e2fb88d105f6 0x294a745c14d0e85 0x4fc16888d112d6 0x234609c84b302b2)) (q (w 0x150c26483e31011 0x195449286570d7a 0x15c21f1c5c309e6 0x25ae2fb85cb12d6) (w 0x116a748c2171115 0x351c62a41338266 0x4fc52989250b86 0x170e09c84b302b2))) (q (q (w 0x4ce25981330835 0x353c09f8dcb13b1 0x294e0628b84924b 0x3a2c3af4b858966) (w 0x2e165c2800a98ab 0x12cc1928137083d 0x2b5a745c1390866 0x5dc4994ad7820e)) (q (w 0x3a5660688c29d27 0x175c4df89990b29 0x1df448f87a69333 0x351c3da4e978f66) (w 0x141c5924e998e92 0x13ac0cb8c909d37 0x1d92648ccef0a0e 0x2c2c259490b9216)))) (q (q (q (w 0x3a7e67089a49d3b 0x1a6417e82d10ebd 0x8142fb897d0e2a 0x3a8e72787729d43) (w 0x34341f3897f14cd 0x1f22752ce9f0272 0x1d663ac88091786 0x13f42a5847d07c5)) (q (w 0x25ac46885c31666 0xb4409f8e9f0882 0x4e425981570ebe 0x202c750875a87c7) (w 0x1cdc09f875907c6 0x20bc34888dd0d1e 0x249434a89170d26 0x55c6a78dcb0ebe))) (q (q (w 0xbac09c84b302b2 0xf8e75184030966 0x1d0c10289210ec9 0x4e223ecd4f0ec6) (w 0x2f0a2e1ce9f1136 0x1d6c3e5878d029a 0x42407d847d1016 0xf444d787750b86)) (q (w 0x12cc09c871714ce 0x3a8c75283e31d3e 0xf9c2b343e38ef2 0x4e41f1848714ce) (w 0x26ea1f1cce11d3e 0x4e4243897f1a1a 0x159e1c3830688fb 0x1d7a2e1c9ab0ee5))))) (q (q (q (q (w 0x5640ab87431526 0x265427884b30986 0x11f41d18139086a 0x1de475183e31d3e) (w 0x10d44cb84b28747 0x3a7c1f1847d0272 0x3a7428c85da8eb3 0xb840b0800b051e)) (q (w 0x42463185ef04b2 0xc1c22e838f13ee 0xfa43ac888f131a 0x55c1d18e4f14ce) (w 0x10d4670847d0986 0x12cc6a7813907c6 0x42667089b11d3e 0xddc4c38cc11709))) (q (q (w 0x42409c8e5f06d6 0x6c40d589a684b3 0x1c5c12c89b08747 0x30ac1834259934a) (w 0x42409c8e8b1d0e 0x364531861087c7 0x1d7c347892f0e6e 0x130c09f815705f6)) (q (w 0x17dc6e582c118a6 0x167408484b30272 0x353c3b1821f0eee 0x26c43bc87650eea) (w 0x42638b89a504b2 0xf9c21a81330985 0x269438b89b10272 0xb944c141338212)))) (q (q (q (w 0x130c4dd815707c6 0x26c409c84b3086a 0x1c5c4d281090266 0x42667084b305d6) (w 0x4e2099c38f0a69 0x1172172c1091cca 0x2bd409a8137131a 0x42424384b305ca)) (q (w 0x9644d289b10272 0x2042084c139119a 0x1dca09ac6030bf6 0x17f4407413983f6) (w 0x273c3ce42598bf6 0x112a172c7970f2a 0x1b341f1c10901d6 0x424437447d904e))) (q (q (w 0x1ff403888d88967 0x17de084879d0f66 0x1fd2308ce790fa1 0x38943b646cd8296) (w 0x1cde0a587968e2f 0x25c2366c6cd0f39 0x1cbc2948c790536 0x21bc42186fd0da2)) (q (w 0x4242a185fd1a1e 0x1f26084884a8eb3 0x20260848de919a5 0x234656d83930939) (w 0x2bc2490c0e11011 0xc1424c49258212 0x25ae4d58e3e925f 0x1d720a7c14f0ed9)))))))) (q (q (q (q (q (q (q (w 0x260e08487dd1b36 0x212c25388dd15ed 0x7b2425c10913e2 0x19ae08481730cd6) (w 0x126239bc7370fc9 0x331224ccadb0726 0xb04719498d84f6 0x26c61608808934b)) (q (w 0x1d523acc3590eb1 0x1dcc3468759040a 0x96432986991b96 0x269417689af0212) (w 0x25ac12c89f111ba 0x1e724fbc10908c6 0x26944fb879f0eb2 0x96423189f111ba))) (q (q (w 0x18a23acc10912d6 0x51c3a146298212 0x1d6407589b093ef 0x1d664b5825908c6) (w 0x26c65e8833915f1 0x1dca3acc7590ed5 0x129457c4a638a86 0x298c3fa88071016)) (q (w 0x22944d282c10bd2 0x27c4437869911ba 0x118c08482590ca6 0x24823acc96b0eb2) (w 0x26c43c049218592 0x27c4490869911ba 0x42416084630ca6 0x269612c87d70fb6)))) (q (q (q (w 0x73438283831549 0xbb43da82810d1a 0xce407585a70f3e 0x2f4440485e90bce) (w 0x269428f878b0582 0x1a6423189210eb2 0x27c446e88fd0ca6 0x25ac12c886f0d72)) (q (w 0x3a4c3be47058212 0x16a418682ed09c6 0x3bc0768cff0a9a 0x17a42f38af909e6) (w 0xb0457787871012 0x24843ac89a511a2 0x2374329869908c6 0x96439d86ed13e2))) (q (q (w 0x1df6084870512d6 0x169c5778bad17a1 0x118c2f485e70b52 0x27c446e86530d32) (w 0x2a844fd49b18212 0x26c2533c1091566 0x1c144b582590582 0x383c68e47058efa)) (q (w 0x351c02e8c37032a 0x200c1e1875b040a 0x17a42f38a670a9a 0x2f4416084931012) (w 0x1c2c382880f0f1a 0x1a6447e88dd0d72 0x27c443788431242 0x269412c84630ca6))))) (q (q (q (q (w 0x176084896b0eb2 0x1fcc382c4a5175d 0x1ebc0bb890e8efb 0x57c252830d1c1e) (w 0x11241b1877d175e 0x3bc176833507a2 0x4242a5854d0b52 0x1e543828798861b)) (q (w 0x1dcc57780eb061a 0x1a6440485e90bce 0x27c446e88fd0ca6 0x1cec376886f114a) (w 0x1ddc12c82c10212 0x118c02e892f0932 0x1dac3ac851f12d6 0x124c64585d280bb))) (q (q (w 0x17a45318806861b 0x338c08489f111ba 0x27c446e82c10bd2 0xd8e4b584630212) (w 0x2d7c4688bd10931 0x289a1b1c05d06c6 0x118c62e899b0582 0x179c2cd8b6c8933)) (q (w 0xb0408489f111ba 0x2374231849917a2 0x266a24cc10913e2 0x27c446e85e70b36) (w 0x24bc23182c10212 0x25ac02e83630932 0xc942c584e880bb 0xc345e88ad10a1a)))) (q (q (q (w 0xd8e0528740861b 0x18f202ec60100b9 0x129632284998d0a 0x1de231ecc5f0f3d) (w 0x4d440a405d80ba 0x1c160a1875e826b 0x1fda02ec4c100b9 0x1cd43b944c19bb6)) (q (w 0x1d660e0853a8e6b 0x1b2a02ec05d1c7d 0x36bc3cc46cb86b2 0x2ec43c4477d8fca) (w 0x2fc2404c109139e 0x2346529841b0196 0x4244f888fd1011 0x269647d805c9013))) (q (q (w 0x1a643c18c010e9d 0x25bc08486531012 0xd0c20c83d10ece 0x22fc23189a5135e) (w 0x349a404c05d092a 0x17445f88090782 0x269608488429013 0x1daa4d8c38d0935)) (q (w 0x1d9c4828a279d1a 0x125c2318ad107a2 0x294e02e88091362 0x24143b584631d19) (w 0x134446883d10ece 0x2346404829514a6 0x1e6225ec1090979 0x5160a287850286)))))) (q (q (q (q (q (w 0x1fd46798a290f31 0x2fc405285989453 0x18945144a538836 0x241423189f111fa) (w 0x298e08488d11012 0x20242318e251451 0x24145318a5111a2 0x20263b581091012)) (q (w 0x372c436887305f5 0xbb408486530d32 0x17424883070782 0x23c1408a6091a3) (w 0x4545d882fb048a 0x190447e8699038a 0x194c4fe8bab104a 0x1e1407082bf13e2))) (q (q (w 0x15f423188d10ff2 0x23ec693408f8212 0x1740478115920a 0x106c0588e6e811f) (w 0x27c447e844b07a2 0x23c231810919fe 0x2ac2047c05d022a 0x12543b641158aaa)) (q (w 0x23e047805d048b 0x1daa320cc0f15b5 0x12d44d8408f811e 0x126e182849a91a3) (w 0x42425a89051c45 0x22fc4d8408f811e 0x29861e0849a9453 0xd0c41b4a299452)))) (q (q (q (w 0x298e32088bf0696 0x4243c28a511761 0x118c19a83d1117e 0x1b445d8875e94a3) (w 0xd0c20c83d110de 0x118c5318a510212 0x174122880900ba 0x349c24a8a28848b)) (q (w 0x5343a74a29920a 0x1f9424a8783135e 0x1740478a29048a 0x53a468c8d1048b) (w 0xb7416f81670412 0xc1c572811515ce 0x294624b84b50aaa 0x372c531c1fb05f1))) (q (q (w 0x2b8457382b90ee6 0x35643b94a67892e 0x1a3c53385411527 0x28a417688430e16) (w 0x9144688a51153a 0x424404805d011e 0x23e04782451c4a 0x13442ca826f1331)) (q (w 0x238c45f850d182e 0x23c4d885b30ba6 0xfac3a0424580ba 0x305c2688c8d0b2a) (w 0xa541228a9d0a1a 0x23c2d985d311c6 0x16cc136424580ba 0x174c1a588be84db))))) (q (q (q (q (w 0xb823a0c5b304df 0x30445c182511236 0x16cc14a87410936 0x182c54a474191c6) (w 0x183431248098fee 0x25bc0a781091012 0x94c07c811700a6 0x4dc147800b05ba)) (q (w 0xfac13d80cb0192 0x1f9423e87988197 0x2c423e8760826f 0x1f3c6e687ea88fb) (w 0x2c413d813708fa 0x144460b80cb0e2e 0xf443a08495153a 0x118c122826d191a))) (q (q (w 0x174c27889bf11c6 0x23e02e808f0b66 0x2b6420f802717fd 0x4de26780cb864a) (w 0x15545738ae5060d 0x9b621988be848b 0x1db223ecdcb05fd 0x1d0602e808f04da)) (q (w 0x1d0404784b51069 0x1d0421a89b08e83 0x38452f4809811e 0x12e608484b8906b) (w 0x10dc02e8a9d1011 0x20d202ec08f0e82 0x424412408f8212 0x180430388148e83)))) (q (q (q (w 0x12761c6849c9013 0x1d82412cd0113e1 0x131436547058e0a 0x42453848358b7e) (w 0x1bec2cd8a2c91a3 0xd644f88e59139e 0x28a602e87649333 0x4d24ccc1091331)) (q (w 0x5cc3a4413584b2 0x34a463042598ea6 0x28c60848a30945b 0x189220ec3d10839) (w 0x273c3e24a518212 0x1c4c6254a5f8f76 0x1bf439786cb0bc6 0xb3c36788b1122e))) (q (q (w 0x150c1ac86290892 0x32e456846298212 0x2f8c54146cb8926 0x1be4452870b0e5e) (w 0x20d408485430dfe 0x18a41e886cb0f82 0x1f143e687c70f96 0x202426b84630f76)) (q (w 0x1f5c0fd88ea8c53 0x1be608487dd0faa 0x36415c81a9056d 0x192c09882f903d2) (w 0xa040fd868f118a 0x210c2fc886f00e2 0x202c3ce87b3100e 0x118c17586f9139e))))))) (q (q (q (q (q (q (w 0x4242c883d11012 0xc9420f80b105d2 0x1b2e65c8bd10d96 0x1b2c65c80cb17a1) (w 0x26643fb40cb85d2 0x2942365c7fb0fea 0xbac3b386cb1c4a 0x18a4065880908c6)) (q (w 0x32e02e849d12d6 0xc3624984350619 0x1fea314c109073d 0xc3471f44c18982) (w 0x13b2065c49d0196 0x7ec5cc430d8332 0x1be650981668d97 0x28c2065c0cb0ed5))) (q (q (w 0x118c52f46ff8292 0x30a43e94713826a 0x1f743ed8e030fae 0x17dc0fd88069013) (w 0x1c2c40489cf0bef 0x4d423182e91086 0x16fc1e8871305d6 0x1744b580cb09a2)) (q (w 0x305a389c76b0212 0x174c109827b1cd2 0x166c31085950bae 0x4243d487390e76) (w 0x1f74701860105d2 0x1adc1ce480989a2 0xb9422480710d9e 0x28b42cc42e58212)))) (q (q (q (w 0x17dc1ac82e507a2 0x2f4440484d105d6 0x1c4c02e8765086a 0x118c24e896b0196) (w 0x1743b282e9120e 0x108c39a42e592d6 0x17dc4e783d1066a 0x1d9c483876d05d6)) (q (w 0x24bc02e876508c6 0xba44b580cb05ca 0x32e3b5805d0eca 0x4da172c4c513e5) (w 0x17de2678e851972 0x7ec421868f08f9 0x51c3cd46cf8212 0x1b3c4d7885d0ea6))) (q (q (w 0x42409a877303f6 0x341c0388d888d9f 0x1b3c3ed87a3101e 0x42409a85f9118a) (w 0x26ac2fb8a2905d6 0x26b209ac49d0196 0xba409a45f78502 0x99209ace3f1452)) (q (w 0x20b2367c621136a 0xb5c15b4713828e 0xde42b581d501fe 0x10642c58a75146e) (w 0x124c1a583430ba6 0x28a421a8bd11356 0x28b207fc49d0196 0x10d417580ff0b1e))))) (q (q (q (q (w 0x32e06581351452 0x1d2c13d80b10e25 0x4244d78ccd111e 0x18044d587c703f6) (w 0x386c3c98bd10f9a 0x4d4065849d05da 0x32e06582e900ba 0x3fe3ff81730f69)) (q (w 0x32c71f413583f6 0x4de1a281368197 0x756084867d1b9d 0x289a16bc8fb0195) (w 0x9b456883d11a4e 0xb5c3b3849108c6 0x2c457144938196 0x194c4c085990cfe))) (q (q (w 0x42423189cf07a2 0x13441408771093b 0x202c41287a28b1f 0x349c2c781090f1a) (w 0x28a4175876b08c6 0x124c3b382d70922 0xf0c74c458f8196 0x1ed427985f9122e)) (q (w 0x22fc2c787b70f62 0x124c16b8d270196 0x42467d44938212 0x124e24989b08b1f) (w 0x19042488137060d 0x17dc34946418196 0x13cc3d48ce510da 0x1c342bb467d8fa6)))) (q (q (q (w 0x13cc0fd8ce50bee 0x1f6c3d487d70fa6 0x23c43ab470d9a4e 0x198435347138ffe) (w 0x5c41ad831d0372 0xe741cf81e90392 0x1d4c031857503d6 0x13cc2fb431d8212)) (q (w 0xe7c1a681ea873f 0x245c389831d02e6 0x1a4c34a866911ee 0x25044b782ff0d1e) (w 0xce469384030786 0x21b41cf8692863b 0x1f9c3f5828102e6 0x17445f831d0fde))) (q (q (w 0xb5c3868d270a3e 0xc7606584930c82 0x13cc0fd8dcb1529 0xc743db87b10f6a) (w 0x124c32082d71a4e 0x1dec0a6874685af 0xb5c4d789e105d6 0x19f43eb42d79452)) (q (w 0x17da18ec7db1c0a 0x1fcc411869302e6 0xe7e1408dcd10da 0x1ec43da84f30d95) (w 0xb5c4d844938f5e 0x1e5c078887e85af 0xe4038806f0126 0x79c0f5888b04d2)))))) (q (q (q (q (q (w 0x1a3c33486771162 0x752078c28105fe 0xd243a3841f0162 0xa0407881f9078a) (w 0xc9428484ed02d2 0x241402e82eb0eee 0x1fda02ec4630ece 0x189408487f91bfe)) (q (w 0x2414088846300ba 0x32c16b8a9d092a 0x1763b181091452 0x25043b8849d0ed5) (w 0x125c3b384d1120a 0x17406582d7092a 0xe7c3b9405d8ec6 0x1c447340f188c6))) (q (q (w 0x341c3d181fb1492 0x124a1cfc80f0ff2 0xc74175839f01e2 0x118c02e8245026e) (w 0x2a7424a8905092e 0x32c16b8a2905b6 0x1fe40a587a280bb 0x28a4175871681e3)) (q (w 0x32c16b849500ba 0x4de08489cc80bb 0x9ba122c55518c5 0x32c02e85b3086a) (w 0x12541e4426f9362 0x16cc24b8b1d0ba6 0x9bc24b849516ae 0xba40658a2900ba)))) (q (q (q (w 0x1f643ed405d9452 0x2f4465c8afc8197 0x4ae084812a84df 0x102a097c109025d) (w 0x42425f42d78212 0xe7e08484ba863b 0x4c2096c1090259 0x42422641318212)) (q (w 0x102e084844a8793 0x103a224c1090891 0x424208440f8212 0x1036084840c8823) (w 0xe72225c109089d 0x4241cd439d8212 0xe8608483a08737 0x244a226c1090c99))) (q (q (w 0x424416444f8212 0x125e08488e88927 0x272a24ec1091485 0x42450144bb8212) (w 0x17de0848848897f 0x1cea312c1090ca5 0x4244f846418212 0x17e608485f88c9b)) (q (w 0x2af2329c10913fd 0x42453646618212 0x1a9e0848aba8cfb 0x2132365c1091611) (w 0x4245e4470d8212 0xb9e08482e68e27 0x1c9a39ac1091671 0x42442847278212))))) (q (q (q (q (w 0x1f6608488ac8e77 0x33aa39cc1090e71 0x42439848098212 0x209608489fc8e63) (w 0x296a416c10919a5 0x42447548358212 0x21260848cfc9087 0x36b2426c10912d1)) (q (w 0x4246b048518212 0x21fe0848c1290df 0x2362456c1091ba9 0x4246fa48d98212) (w 0x23a60848baa91cf 0x37aa475c1091835 0x4246ff48f18212 0x241e0848dd0920b))) (q (q (w 0x224a489c1091c01 0x42472548938212 0x25a60848d2c925f 0x24a24b5c1091b75) (w 0x42471b49298212 0x26b60848e489333 0x2e6a4e5c10913e9 0x42402549cd8212)) (q (w 0x2236084888c8097 0x39fa44fc109113d 0x42444249e18212 0x2176084885c910b) (w 0x373a4f8c1091bc9 0x42436e49f58212 0x1c3e084870e8dbb 0x16f2084c1091121)))) (q (q (q (w 0x22466378d410ac6 0x12ca4fecdf10965 0x5cc22749ff8da2 0x289e363840e9407) (w 0x28da514c1b30fd1 0x4ba2bcc3bb0af2 0x2c745c64a3180c2 0x290e39483ad00ee)) (q (w 0x9ba52dca790c51 0x954147426f8912 0xd640d987d894bf 0x299e347818c8fb3) (w 0x3004536c8210259 0xe142ba4a7181ba 0x29e636c870b097a 0xc1a541c0cd1769))) (q (q (w 0x18a254ac5db0a22 0x119c25e4aa180e2 0x146660b8518954b 0x4ba55dc0dd0259) (w 0x1b6418e4abd9b06 0x2644984ad18c86 0x62c0f34ae387f2 0x5c0c58bfa95cf)) (q (w 0x7ac0f48091007a 0x2184337812f025a 0xfa44f14af18486 0x23e647c84bc95eb) (w 0x15422acc55918dd 0xa2257bc1b3031a 0x2c261218195039e 0xbf232dcae70cb5)))))))))) (q (q (q (q (q (q (q (w 0x2bc634c82ff15e2 0x57c13e82bb05f1 0x5c40d581b10c36 0x19bc0f581e902d6) (w 0x229425c4b398d32 0x2d5e302842b0966 0x4c45afc8610c49 0x2e1624a8d5296db)) (q (w 0x2be25c6c38f0a75 0x18944d286990e5e 0x193257cc6010582 0x3e408c4b9991ba) (w 0x6cc329411980a6 0x191c3108d129737 0x207e0fe881e9757 0xe9a5d6c8fd0895))) (q (q (w 0x1ad41ce437d86fa 0x29545a988e28d6b 0x2ebe1ed813694ab 0x17ca5d8c3db0895) (w 0x9462dc85d704a2 0x202a5dac60b0ee5 0x378c2a94bc3898e 0x2f8e1c483789793)) (q (w 0x2fee35d88610259 0x2f2246ac8d50819 0xa925e4c1b7035e 0x2e4a600c1cf0392) (w 0xf0c67a4c0f8922 0x55c26143c382b2 0x32342e94c13892a 0xde261bca1d1837)))) (q (q (q (w 0x2fec1ce4c4b8012 0xd4c06c8a3c97f7 0x2cfa629c45717ce 0x18e426a4b3f8ac6) (w 0x144e28988ff1422 0x18e65da89ab1155 0x2ba2455c35917f5 0x17c0964ae9934a)) (q (w 0x1f0c46c87a6976b 0x22d41524c5d9a4a 0x32e61ed841098bf 0x1e12662c63911a1) (w 0x334e31c87c1108e 0x338629a8387146d 0x255c1c681d30be9 0x252c3b34ce38ac6))) (q (q (w 0x33d623184bc99d7 0x17e2635cc6b1431 0x8142ba4cfb922e 0x2ba448b888299fb) (w 0x11c449048838bf2 0x24862fe87dc88e3 0xe82680c6c70821 0x343e35c81310812)) (q (w 0x37ba5ddcbbb0c99 0x11bc236844b095a 0x273c189830b11fa 0xf6c1ac87330c9a) (w 0x347603881308e67 0x112c09883990821 0x267e4cf85f89a4b 0x1bfa693c469073d))))) (q (q (q (q (w 0x59410646ff86b2 0x297c2ed420d82c6 0x1bf42fc4a5f8ba6 0x17f44d289f89a53) (w 0x2b411b49f98a86 0x34b60498618815b 0x316a30cc23f0c31 0x1bca62dc1650b72)) (q (w 0x9746ae46f38326 0x353e35c84b29a8f 0x17d46638b290a25 0x135426981630aaa) (w 0x267e1ac899e9aa7 0x358622980ab07dd 0x17a26c1c3590895 0x6bc4994b999732))) (q (q (w 0x4b415280390022 0x1a14259864b0cfa 0x10a43514d9b8c9a 0x9b44b04dad884a) (w 0x36ee6a7873c84db 0x37362ff847b14a1 0xafc6e7c6390e81 0x12ca0a6c14d1ba3)) (q (w 0x2e62513c311144e 0x167439c4b998582 0x115c638845a9bab 0x376e0a1884698e3) (w 0x14aa6f2c6390c99 0x1f7c3cb452b9a52 0x1f2a254c4a9081e 0x3ac3e347df8502)))) (q (q (q (w 0xe142a74d298fd6 0x281e50386249bd3 0x146e0b085630a35 0x79a6f5c21f0ca5) (w 0x17f42594def83f6 0xf3e1a483ce8bfb 0x103c20883f707c9 0x188e3118d589be3)) (q (w 0x37d62fa81d30a6d 0x352c15182bb0c2d 0x34fc6e14dff8252 0x269c6ff867d097e) (w 0x370e31c86250c4e 0x644132829705f5 0xbf26ffc6390312 0xdc46c34a6d94da))) (q (q (w 0x1ad635a85749b0f 0x3462051c0a311c1 0x7ec2bb46238c46 0x38061b8881c91c3) (w 0x176a701c1ef1a99 0x1c41d049919322 0x38de02f844e9c47 0x15541df83b9146d)) (q (w 0x2a261a98a889c7f 0x1fca724c5770f3d 0x30e420649119222 0x392e32086c50f92) (w 0x32e2727c1fb12f9 0xea445e4cb98622 0x22f61c38b8c8753 0x1e225c6cb1d01a1)))))) (q (q (q (q (q (w 0x20042064c239846 0x18e42594801944e 0x39960fd88109cb3 0x1e62734c1fb0fad) (w 0x24047114c839906 0x1c43cd490193ea 0x1402a80309cdf 0x1e3c55d87a480ab)) (q (w 0x22ac3fa4e798f9a 0x2d7e5af88749157 0x38da37fc4690dfd 0x4843a8881710fa) (w 0x3a1623488ac9cff 0x3502743c28f1a81 0x10ea745c28b0b6a 0x3a366f683491356))) (q (q (w 0xe9a19bc005066d 0x113c3cc4e93870e 0x1f5a227c7f7102e 0x15fc69c48179242) (w 0x52c3b6492187c6 0x3a6643687729a73 0x24d25b4c48b16d1 0x10ac1cf4e9d80d6)) (q (w 0x3a8620687689d3f 0x387a751c50d11b5 0x39ec0a24ea583f6 0x3aa62d985929d4f) (w 0x2e4a0ddc1bb1869 0x18045974b938916 0x182e3058d18965f 0x12f208cc1550231)))) (q (q (q (w 0x17fc6934c358c12 0x12e302804a9a33 0xdb21c5c3930715 0x182453c436d9212) (w 0x1560b080549213 0x27324d6c1211359 0x17fc44f49cd8c12 0x29c60a18a70913f)) (q (w 0x38ca311c60d0c45 0x17fc4e54817902e 0x2176301885c8bff 0x12a24e5c5610be9) (w 0x182444244a98806 0x29e6306870c910b 0x212a57bc1c915ed 0x181c387484b8c1a))) (q (q (w 0x1c3e31c82fc8c0f 0x24ba025c5c10095 0x594448492f8c06 0x17ee2fd8dd49123) (w 0x3662300c6011731 0x1824386428b8516 0x15e61da85788c13 0x29b602f81f914d9)) (q (w 0x2e662f9839318ad 0x1bca693c2810f21 0xdb40054d9983e2 0x17440e8a9c86db) (w 0x147268bec9bab 0x232460480230656 0x3aae40e8b949c67 0x2fd2756c58b0831))))) (q (q (q (q (w 0x314422e4bf5858e 0xe6a136c48704da 0x18c3ab4c5186a6 0x33cc0758a0a9d5f) (w 0x1d0a505c3970fca 0x282c3a84eb183f2 0x10c0238b589417 0x3ace6418a50808f)) (q (w 0x3082616cc2d0979 0x129443b4c21802e 0x155c67044a58582 0x1f3c07587ba8aaf) (w 0x3ac6c148778f2a 0x2024729812c9b07 0xfac11985989013 0x1fd450587c09ca7))) (q (q (w 0x2942505c7990fa2 0x8f41144eb58292 0x3ade10288828453 0x1e9a75ccd270f45) (w 0xa0440747df8fbe 0x32f43d14ebb8f6a 0x155c53f4cbd8f36 0x1f9445587d09d7b)) (q (w 0x192c09648ab8f32 0x35540ed8a1e9d7f 0x3b061408b2e83b7 0x1e62568cad10259) (w 0x34843cc4eb39d66 0x3b0e23487dc9a43 0x3b163cf80710fad 0x1f3a2dbc5b718f9)))) (q (q (q (w 0xc4416b4c7d9d86 0x3b1e1f884609d87 0x14fa33dc2c10cf5 0x39b25f9c53517e6) (w 0x87c4094ec986e6 0xa9e15282a70582 0x1e6a409ce290fad 0x246a714c7b1017a)) (q (w 0xddc56a4b839706 0x3b2e4c785da95ab 0x3b362678a1117e5 0x16d62da8a150a79) (w 0x116a767c36b1639 0x28141bb841b129a 0x2fca4a6ce5f07ce 0x25bc3a04ed18b6a))) (q (q (w 0x2f2c0e686169da7 0xbf417d81910bd2 0x2a744e5830685fb 0x10ac66087689397) (w 0x40c64c4cc18846 0x11fe1c2847e9933 0xc1a76acb29164d 0x25544054ed78696)) (q (w 0x124464549558f66 0x315e62b87749db3 0xe724ffc9ff18f1 0x33fc3bf4c7986b2) (w 0x33a667487bf01be 0x1e0267fc5b3137d 0x192c6874edb857e 0x3b760d988e89a1f))))))) (q (q (q (q (q (w 0x1d3a76fc3091541 0x13cc3a94ee1828e 0x37e43d64ee38eb6 0x1e7c0a1878a9bf3) (w 0x39646878bac9dcb 0x2eb603883591bca 0x12f2687ccfd0e85 0x23a2773c6430db2)) (q (w 0x313a774c0e1057e 0x15f45954c4f800e 0x2f346bd86169657 0x19aa6bdc27d04fe) (w 0x346a775c1b100d2 0x62c2704d1b816e 0x15746fa4eed832a 0x3bbe1c78c6e9beb))) (q (q (w 0xcfc1a088670aed 0x238c67f8a848683 0x2fb456c48679aaa 0x2a162678325068a) (w 0x1d925f6c6d50aad 0x9743464ef18d1a 0x2694426887f0d1e 0x21fa779c2c10366)) (q (w 0x1a3c346871304ba 0x5443b64ef5934a 0x131c3e14ef78ebe 0x31643d94ef98f8a) (w 0x1c36215870c98b3 0x206a77dc1b310d1 0x1bdc2824efd9726 0x3c0635c83a09dff)))) (q (q (q (w 0x1c5c781c4890e09 0x219e0ed88669e0b 0x2a5e2aa8a9714fd 0x3074637819719dd) (w 0x3c262798e169e0f 0x16cc471898f069d 0x14d44d1853e9e17 0xd161a283069347)) (q (w 0xf2c5f7838d08ad 0x2d5a786cd0d07ce 0x95c08e4f0f88d2 0x2be0048053015e) (w 0x95e1ed80eb0895 0xd8267dccfb0aed 0x1abe1c181cf0d5e 0x2912788c05f15e1))) (q (q (w 0x7e47884a4580ca 0x3c4e0f78ae89e23 0x1e7a49dc93b1979 0x1d8265ec75700be) (w 0x25bc5744f1593ee 0x3c6609c8ae89e2f 0x27ca5ccc5b31731 0x3c443124f1b86d2)) (q (w 0x1fdc42887fa9e3b 0x3c62790c7c11e3f 0x21443bc4f198c72 0x3c9617487649e47) (w 0x1a8c33e8a4515e1 0x10a43b989090ec2 0x29164d28625084a 0x24243b08bc71b59))))) (q (q (q (q (w 0x29e44d28773148a 0x1da4006863905e2 0x241c3b94a4585da 0x3c643b68a451e4f) (w 0x1b1c2064a459e4a 0x3ca617687169e4b 0x2a0c795c42314f1 0x2a0e4a588cd148a)) (q (w 0x1892796c0cd177d 0x3c743cc4f2f8c72 0x217c3a88f2d0102 0x29144668a830c72) (w 0x2334794894b119a 0x246e48d8758948b 0x26224e6c1fb1399 0x9fc6c04989819a))) (q (q (w 0x2ba416782cd15e2 0x2a0e0fd89070c4a 0x21226c0c1fb15d1 0x269a424c1fb1106) (w 0xff42f14883817e 0x292c35185a70bee 0x2694397868f05f2 0x2694385857309fa)) (q (w 0x3cc651289869e53 0x3cce17c856f0bc9 0xa1414385c718c9 0x21b4453849c8b8f) (w 0x319611e8d76914f 0x4f270ace150a6d 0x2fc279ac0f900ea 0x2aa279bcbff082e)))) (q (q (w 0x287418383431d5a 0xc1a756ceef163a 0x2b8419a4f399d26 0x2b860aa8f34866b) (w 0x112279ac32b1e71 0x35443c448b39166 0x10642738a529aa3 0x139c05284209e73)) (q (w 0x394a79dc5930b2e 0x174420c8f3909ce 0x132439a44e79e76 0x186c4e986e90b46) (w 0x1f422d1c35b06b2 0x4ffc7f513fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,145141507874825),(17,127008760782983),(18,1040450275608436886),(23,13577348635934797389872),(24,53198934889708114599313542),(35,120409946185867),(37,1035928528602734689),(42,6494033124651959435403),(43,66498483964537087903039633),(46,1094496220117393614),(71,1022612225890252600466699935773),(78,8117414168128933568652),(81,120960977133715),(86,1089987120515678387),(87,66496823744058005558272139),(97,3173083187703512645638),(101,9298276038911934242894),(105,117659959279767),(107,13577312604388663763017),(120,1117015863494377505),(122,27202970889757340920266758),(127,1080990366620844071),(132,9150620989088540393569),(135,837756402579759239),(138,1139543212648112304),(140,8117283551094550700171),(143,1089990971020664967),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,1288046537603203086),(153,129207784546506),(154,1080990366620327975),(155,576511335945879578),(156,1966129),(160,1008893188419747873),(162,123155906789409),(166,32438814482449),(167,15033565217),(175,222104838832168),(189,1044962120432017577),(193,126456253825191),(198,1441220604195110944),(199,891425031574052344718489616454),(206,131953811923116),(221,1085496717980688557),(234,23878351220444054044270614),(236,129206173704365),(237,1139547611231649965),(238,138554573168781),(262,16107610289),(263,16107577488),(264,1139531115805270173),(276,34456525938062699905761286),(277,1139544311555612853),(290,1139543212648104124),(296,1139547609688113333),(299,104576326557677776622018591),(300,1035927979517337616),(310,626472622208456088110457610394),(311,8929264586899236511901),(315,972895730301067431),(324,4427475312559356477480),(325,76473745650164369345388712),(328,16644513974),(329,1441222253261094929),(339,94909975088665088936460314),(342,1139539913039519931),(343,9335174031210683580598),(354,11585118260682304167978),(361,37478951172067865624117276),(363,1540279456911474758),(370,1058456975589851235),(371,4722884455657577693222),(382,960756330244811219745385185312),(385,222656742391880),(390,1044962120432033961),(398,1585337444088872992),(410,1035946675981140174),(411,1035945575932190859),(416,316946805495310697931886174222),(418,1094503917571219660),(422,1117005966950203407),(423,1121530462667980984),(424,15637487750),(433,102266997989527),(438,8634067138824708964486),(446,8634058125027579117706),(453,1090001416650145997),(458,86867257516055),(461,183623744045126),(462,183623744045070),(463,12987084341976316444704),(464,1504245711217672206),(465,2176963526717664985094),(466,117659959222411),(468,1139547610023583904),(481,1139534415279677585),(484,1558296054712582170),(487,1080987070435524752),(489,27506272503543844001349638),(497,12765561280206010277919),(509,921139219441970303187357696050),(517,1558296054712647706),(518,1540279456911474710),(519,1540279456911376406),(520,1540278906820018198),(526,972895727079022663),(548,1558296054712647754),(549,1558295504352788506),(550,576478346570022926),(551,4868332949771883721548032964214798),(556,8117553796212875042955),(559,990912328102002771),(568,8965694149300729634845),(570,1837521980522823709),(572,14315218390085811142728),(574,11807033199945849372704),(575,32946770778245046251094044),(576,37480131907821365445066780),(585,38687692479194765440761870),(587,3579082729847909646368),(588,1032515439619671655611281924127),(589,1008927827197239452),(590,1585329197751664672),(592,576514084724539421),(593,1585335794821423189),(594,73446855664506345344983054),(595,53330340937759),(596,846816880043695580120248672326),(597,856689267197407851383156326406),(598,12765628834200420605963),(599,12322888959833657655327),(600,123623216985036756824997898),(601,3506304),(604,1585337444088905816),(605,563016481593032760),(606,1585337444088905760),(607,576491542320398358),(608,9298240005718076661856),(627,616567590404884153696295239827),(631,73450914551752541345202310),(649,9335174030110903435433),(650,1085494518957547689),(651,76473745663671871773016233),(652,8855486620552029077654),(653,9335169526511208628397),(656,133605830647955),(661,576519582752784426),(670,9187577560622870315190),(679,33853944816841031007174696),(683,8892389113699881304269),(684,9187564045425672847533),(687,8670987640872774353051),(690,1139541011611418792),(691,1663176),(692,9298244509318241452204),(700,8892389117548709028058),(711,66526963793952),(721,174245343383684304297806255406904695209990),(726,36272091640024608841080881),(728,1666466566462398514),(730,1121529913650462901),(731,1139544311152943261),(735,1135043461848514770),(737,1843312),(739,911161652310523861016974524473),(748,136905573867704),(757,136355885326525),(758,9335137990317962666160),(763,576527280542253112),(764,3473536),(765,563016481593196636),(766,28723617905),(767,563003285641101341),(768,68726725247035),(771,9335043359741414146080),(772,62128917250080),(773,175929444237344),(775,213856219643910),(776,1008919576832491553),(777,216055242899462),(778,218254266155014),(779,213308745809960),(780,34456636623030742931537938),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,3449143),(785,508966138030817312),(786,3539072),(787,3547451),(788,183623744012302),(790,3350797),(791,3186959),(792,23575160390722379587903498),(793,3514641),(794,3547409),(795,3186967),(796,129),(797,3186971),(798,8855491084563197567006),(799,3318043),(800,3440768),(801,3383583),(805,3514655),(806,3408000),(807,2535578531972398459317549885915176),(808,911198831170329092483483123760),(809,576493191252230170),(810,213310893555784),(811,3187043),(812,990912328437547147),(813,747746613439941906456316837930),(815,3186987),(816,846853145309220565352855535686),(819,3350827),(820,3383599),(821,576517380843585550),(823,3547439),(824,3186995),(827,3383607),(828,5050894460773731803735194545209366),(829,38690238400125902229209120),(830,576478346570055702),(831,3547447),(832,8633787858466026315806),(833,3383611),(834,3416379),(835,129359785335496606721720335),(836,1612345298024710199),(837,37478951172067315868303388),(838,1441220604195176496),(844,3547457),(845,3187015),(846,195168951697480),(847,218258695880776),(848,1058466873409683661),(849,224306009833544),(850,3318087),(851,1504253408134668358),(852,3318091),(854,181974812164168),(855,269898132273184108093777444874),(856,3318099),(858,38689795678260987381022734),(859,3481935),(860,3514703),(862,3187027),(863,10551929453568162258970),(864,186368428949510),(865,3383639),(866,3449175),(867,3514711),(869,616566985867709923647262515232),(870,1053965468711075873),(871,1896141890718720050),(872,3514715),(874,1085496717980950733),(875,1090000867430719627),(878,4442347877523953975019148354519062),(880,3023201),(881,1058466323049701515),(883,38689205292378633242099729),(886,3449191),(887,3481959),(889,33853797224871843798065196),(892,9187519004478375624876),(893,3416427),(894,3481963),(895,316950432936960438506665271313),(898,10604478497),(900,563003285842886688),(902,576527279267176480),(903,175925887369248),(904,139104060407989),(905,68723436568618),(907,15033679905),(908,3416435),(909,3449203),(913,4722762847470307696671),(915,4464634540575601393696),(916,1040449725315760270),(917,74962256262186366174445600),(918,1824024375511933004),(920,563016481593065532),(921,316950433232153379682829066271),(922,576524531696156754),(923,1008926173902356513),(924,576529479565672540),(925,544999334170386520),(926,12322906983029065572431),(927,38689869442725882091987023),(928,70372771102752),(940,8707921659766498492554),(958,708169410360627974136431861792),(976,76473708765689471985008826),(981,9150593984536427307062),(990,8265105217604838694970),(996,576514084792107040),(1004,3948013102774603874318),(1007,1116994974383554617),(1008,9150666047630171045977),(1009,9298167937122211668057),(1014,1058470167649075334),(1024,6937183316949163393809462680215574),(1028,86446239720617418101612558),(1033,8855473096552094556231),(1035,940910601039015841510602686524),(1036,12322888965331752706122),(1037,1777868),(1038,113813011112078),(1039,1360149212691685393),(1040,2629919),(1041,9150621011627119288416),(1042,576493741612089370),(1043,10551947470165694996502),(1044,708176663915671796788658708502),(1045,770202407363797126),(1046,601692661014597148005957599258),(1047,3449209),(1048,3088705),(1049,8264979067335235330075),(1050,66524144861216),(1051,1094503917638443206),(1052,193520556769311),(1053,13872496542763753201752),(1054,8486484160886587252763),(1055,83022926962826),(1056,2892063),(1057,68727060914224),(1058,3088695),(1059,11806492700365767835677),(1060,576527280341000224),(1061,37783396411922744837668895),(1062,576519580202524722),(1063,136354475982937),(1064,68727060520992),(1065,1058466873409683663),(1066,136355549880488),(1067,74962367014719950362837190),(1068,1777867),(1069,111834973357709642949214290),(1070,66528037625904),(1071,1695889),(1072,3547423),(1073,37480722275694266527842348),(1074,37480722275684918531293224),(1075,1139547611231650008),(1076,1360143716006101034),(1077,623994323982922511494460604430),(1078,175929444204576),(1079,38690238179429178918912031),(1080,2482463),(1081,1080949679992578107),(1082,10551947470165694996494),(1083,8043708259925788049435),(1084,119310904770702),(1085,1360145915297792014),(1086,123155906691105),(1087,70371965747238),(1088,282266651374322594358569009170),(1089,215419400520867039493761458186),(1090,1080964524003958881),(1091,1094477525801844870),(1092,34456378341592113233592338),(1093,1396182408629731366),(1094,70372502536209),(1095,14430052502),(1096,75264561580636857687212205),(1097,1771076599854733148174),(1098,129207784546474),(1099,2629947),(1100,220455571390504),(1101,1013430877135569050),(1102,1139547611231568050),(1103,37783211944482009621430304),(1104,1121530463808848073),(1105,1035951071812124711),(1106,3514721),(1107,508960090112852000),(1108,4612122917622981722144),(1109,4746638510286148668743989795700750),(1110,316941969902793790093026131999),(1111,120407060603014),(1112,3383643),(1113,1589821252104241226),(1114,2580767),(1115,8264992611671437213754),(1116,3099395317540793450536),(1117,123709890977999),(1118,15772262570),(1119,139103322218696),(1120,1139531116141191322),(1121,1094495120471548102),(1122,3481903),(1123,508937546768842766),(1124,8523413693780991590534),(1125,1396217593001721878),(1126,1843407),(1127,8966104026351018393747),(1128,70372771168288),(1129,911200342474988358849300062256),(1130,1292581477406097430),(1131,2547999),(1132,576517380843634702),(1133,139103053766856),(1134,3416445),(1135,1117015865104793657),(1136,202318730371176),(1137,1139547611231617208),(1138,1058470171944542378),(1139,576514084724908064),(1140,576493741612023834),(1141,53330273763357),(1142,986407080079843475),(1143,1139547611231699122),(1144,562999985160060959),(1145,1094504467595583658),(1146,4722636725238116909070),(1147,3383631),(1148,1508776250423607328),(1149,139104395993309),(1150,3416411),(1151,1139547611231748312),(1152,2914918868503589281814),(1153,9187568539678377894089),(1154,66528037232672),(1155,7583793184),(1156,15200626076826045120544),(1157,138550948626493),(1158,1035930179346415677),(1159,13208413754460270542886),(1160,8634112177563386011744),(1161,4722884429816101527578),(1162,8486340030308973068315),(1163,3481969),(1164,4722875449005192904736),(1165,8707921659766699933834),(1166,138554573168812),(1167,11585118287070851473434),(1168,517286689366230118061172669833153459150879),(1169,101716705247376),(1170,68723436552224),(1171,1035947773277192231),(1172,576527279736946744),(1173,716155363141926998),(1174,118208171532426),(1175,544997684231733304),(1176,3099395317538511470598),(1177,1918659564040838266886),(1178,3947837442596651810822),(1179,6862832853051513225232),(1180,164380478373928),(1181,62478827583198944797349875342035583006),(1182,1360145915297710094),(1183,1117021357562339383),(1184,16643465271),(1185,38687840102695747849551898),(1186,1117021362931564587),(1187,1302582),(1188,3800263490556664102922),(1189,1974479),(1190,8966176086696251818199),(1191,129207784136843),(1192,1058466322848465038),(1193,8671005666816961405067),(1194,792356587177355434948380983328),(1195,1139543212648317098),(1196,1139544862318485724),(1197,1139531116342493384),(1198,139100906021032),(1199,1094495670428459155),(1200,1139547061408858332),(1201,11585073225236054728730),(1202,13355929156955451023419),(1203,139102985756733),(1204,708167596529302829302429630496),(1205,1549697656571709014030),(1206,1058466323049865370),(1207,16107307057),(1208,14020088508102268911676),(1209,9298276039463032750258),(1210,8486470663288824971398),(1211,8486430074260350001227),(1212,1013428127551529110),(1213,1094495120404332698),(1214,1657393389933256752),(1215,123709890977992),(1216,14430077078),(1217,12323560061603440197706),(1218,1040449725315334286),(1219,123709622509772),(1220,968389382498607239),(1221,1671367),(1222,940909693458729988909940834361),(1223,136904298930380),(1224,1121523864255914168),(1225,264950301456979708518854885394),(1226,1135044011537268952),(1227,1013430876934234263),(1228,510087517066062512720043040790),(1229,9187577558973267247304),(1230,1121515066820534441),(1231,4722852930459380867114),(1232,9335151511563212128460),(1233,71032730740478281788030990),(1234,3383424),(1235,17833685210871661313736710),(1236,7969961798984629567622),(1237,1974497),(1238,86446239810705903323439126),(1239,1843345),(1240,123160135155868),(1241,123709823721632),(1242,15435489319),(1243,963886330949066886),(1244,1094495120471548054),(1245,138555177189577),(1246,1139544861244612796),(1247,136905573990569),(1248,118211594494102),(1249,819734300642762767),(1250,118209782145162),(1251,120410617782426),(1252,7018293135022669957784852675117087),(1253,1139543210299195549),(1254,508963939007791136),(1255,4722848418613416312911),(1256,563003285842837578),(1257,27506161805062804009533446),(1258,15503794342),(1259,8634067138824709456076),(1260,1441220603993653277),(1261,7505387856700126030729720984199195),(1262,9298276025712023183453),(1263,1139531116141150362),(1264,1117024661265186913),(1265,1040449725517127830),(1266,32039965665507386935296006),(1267,1139539913509396685),(1268,1139539913509298381),(1269,1504255607157899278),(1270,1085494518957400233),(1271,6863008549520195027115),(1272,4722776342873476685846),(1273,1058470170803519626),(1274,1288072926284996630),(1275,9663946783),(1276,563013732679901244),(1277,76171292834334579537576138),(1278,4722776328030002585614),(1279,579423645832091459789945266202),(1280,1058459725509836934),(1281,31131869213115185679745038),(1282,118761685926023),(1283,576490992228941846),(1284,75264635363109005894017224),(1285,4746638510286148794878871739301920),(1286,136901614297260),(1287,13208413754460270772294),(1288,1121523315976634537),(1289,1121523315976364201),(1290,1121529913046130869),(1291,73450914556265487358607560),(1292,8560329705974331457736),(1293,1040455772629557383),(1294,1121530463808970968),(1295,1139547611231781084),(1296,129758143275051),(1297,11585037213481465954335),(1298,1058469622188753101),(1299,4722830402015615115286),(1300,1053962165612404779),(1301,9150593985088063078471),(1302,7969961829223347151006),(1303,7464233779847732975262145941504072),(1304,10551893412126692392977),(1305,981897982156300423),(1306,11437373169657520209951),(1307,8707921672962785788108),(1308,132503232192657),(1309,1139544861982859464),(1310,23879015370781403396653070),(1311,98416425255046),(1312,1040450275608510671),(1313,75264155635160452833616006),(1314,13893034119),(1315,1842020078430904330),(1316,12987016787981905813536),(1317,224858516987944),(1318,26297235985448724523532298),(1319,4612194982363845230624),(1320,70375254491168),(1321,73450582442805770187129014),(1322,76473745663672971351752855),(1323,1099011914909565142),(1324,4206335084793312657414),(1325,12323397936960294281230),(1326,3173083196499941277706),(1327,1121523865061081256),(1328,1085489020862537884),(1329,1441222257086529592),(1330,120960976576539),(1331,1855551769913196576),(1332,1094498419207758029),(1333,1040449725516931207),(1334,4722636716441554075665),(1335,13208337187767973437495),(1336,38687803159658657807998990),(1337,940873120095320660024565923891),(1338,9298240006267967611082),(1339,9298240006267967471818),(1340,6510280736),(1341,27506272508047443628711954),(1342,1666466567536140370),(1343,76473450479738995181469900),(1344,37783101318056363772248104),(1345,38690238422623557588869138),(1346,8966176092743297212554),(1347,30830486416546749686562822),(1348,120402764980251),(1349,1022604971449958754996294475818),(1350,76171182131347190535807180),(1351,75264524642109967228846280),(1352,118761685434451),(1353,24698028140),(1354,1121528812863586488),(1355,76473450479738995382894798),(1356,7383693401798483610300883088785451),(1357,25994783138088232987738118),(1358,139103053611165),(1359,9335137998562219237521),(1360,183623744012319),(1361,37480832969660159670714408),(1362,12987084341976249245728),(1363,1089990971088363718),(1364,1085494518957662409),(1365,1666456664482406450),(1366,1121523315976626377),(1367,8966203116541158547657),(1368,132506990485680),(1369,9298276039463637147858),(1370,1094504467595583690),(1371,1044962121573015718),(1372,1139544311555596466),(1373,10551803340134145040398),(1374,1771076599854733115406),(1375,130305953980587),(1376,990912328638914717),(1377,116008611299462),(1378,986374640459923590),(1379,1085494518957662412),(1380,73148683042801838890008711),(1381,1630361895557636173),(1382,198465338834984),(1383,716152614832693386),(1384,38689205292352794718846990),(1385,8892371093253520957623),(1386,8966176086146227085451),(1387,1058466873409265803),(1388,127008761258150),(1389,73450951463264434129682638),(1390,1040450275608019079),(1391,136354476007629),(1392,716158662482206859),(1393,28110587807869520008265734),(1394,14430126281),(1395,1360118426768850985),(1396,70372502667296),(1397,1089992070801309898),(1398,8929282601297611768013),(1399,11806479223655571611689),(1400,15975456854975201927182),(1401,9335174031209408135340),(1402,8523382168583599734931),(1403,901317066687058524539715936288),(1404,4612231016110881308731),(1405,133055538454729),(1406,8929264583050610270409),(1407,1139543212648267893),(1408,111838699131638170830815314),(1409,73148646153823890047615180),(1410,116008611340426),(1411,121510733349021),(1412,4427709527778130337846),(1413,1040450275608092807),(1414,1044962122311057576),(1415,1139544862318362829),(1416,1121523315238314134),(1417,136901546647641),(1418,136905572950073),(1419,9187573055923731357912),(1420,12618090908207934595091),(1421,1085496717980852429),(1422,136903762043084),(1423,1121523315976560841),(1424,1040450275608289415),(1425,1441220608355901472),(1426,8560329705974532849870),(1427,9298280542513911357656),(1428,1810649),(1429,9298280541962477576307),(1430,1139539913106604205),(1431,1441220604195176480),(1432,1094495670428213395),(1433,14020088512500852293692),(1434,1121528813870399704),(1435,1139547610493149365),(1436,130870942605509095613153294),(1437,108208048433055081739894822),(1438,616566986089566322167060824244),(1439,1139543211641249949),(1440,1139539913106366621),(1441,97318256050320),(1442,76171514204273412018995400),(1443,139100905865373),(1444,1094498968963309715),(1445,9335174031210750632136),(1446,139104597278893),(1447,9150593984536695742522),(1448,130306826453197),(1449,9335174031209609765079),(1450,123159866687693),(1451,66526963794007),(1452,120410080870554),(1453,1121529911972421813),(1454,1139544862318100653),(1455,4722776342873476685838),(1456,819742003734659211),(1457,76171514199765411257778348),(1458,1044962122311327951),(1459,103915392950410),(1460,9335142492817743012045),(1461,1062978719843999944),(1462,576477796478664718),(1463,986399382491603098),(1464,13651153627726985224245),(1465,9335169527061300388040),(1466,8929206035155875651785),(1467,12617969311018801094687),(1468,224857711607857),(1469,13208413748962376736809),(1470,10551929453568162258958),(1471,34456489031063754745643026),(1472,8929206034605582499975),(1473,1058467421890257069),(1474,1139534413400637597),(1475,17531416866987303042629638),(1476,13355924648406880313355),(1477,1044962121035997319),(1478,75263639076759851607670918),(1479,9150666051479267909830),(1480,15089846496904746254342),(1481,9335169527061702992077),(1482,1941704),(1483,1121530463137489065),(1484,1139547611231527100),(1485,576519580135342106),(1486,12618090910408166268950),(1487,5903674262249538740366),(1488,1441220604194979857),(1489,9187568543526937108682),(1490,8966104026902922125513),(1491,1139547609419415733),(1492,1139547611298889960),(1493,10588822942266880737311),(1494,3948013107173992423450),(1495,4722884447410435317786),(1496,12765664862997775466522),(1497,116009685147786),(1498,1288047087694594065),(1499,32038674276311596202786826),(1500,1094503917571096746),(1501,576524531696025650),(1502,968387732626915470),(1503,968387729405624455),(1504,37783396483989687744757812),(1505,9150638968851158327395),(1506,1823996883291488266),(1507,1842004685268148230),(1508,2515296122368783587787465577086982),(1509,14020966716625668972576),(1510,26038665265),(1511,1824007878944710662),(1512,123709890822301),(1513,27112407089),(1514,127558852591715),(1515,139102986346675),(1516,32039412254177976394047494),(1517,120960977551507),(1518,71032730812578762820239498),(1519,15638143180),(1520,73450914551754191149842636),(1521,995415378242396298),(1522,10551947455322220896270),(1523,1139531116342476954),(1524,127008761233447),(1525,1121523865061097589),(1526,1085496717980844237),(1527,1008919579853389968),(1528,8966135548799832473746),(1529,1058470170803470504),(1530,114852675792886373519155245),(1531,1094498968963571890),(1532,73450582456316567458594962),(1533,2914918847612801204238),(1534,986406529988247702),(1535,1040455772025569414),(1536,1414190210337841178),(1537,1085490669390921744),(1538,8523413693780588937350),(1539,1040450824827379878),(1540,1040455773166624934),(1541,986402131404865678),(1542,127008023085255),(1543,9335169527061703041229),(1544,9335151502766045102236),(1545,1139534415279677597),(1546,11437499272096421175334),(1547,128107534688406),(1548,9187451444437859106966),(1549,75264635318065312367788238),(1550,1121528813870399654),(1551,8634058074443668545626),(1552,30829600828698431701794826),(1553,916146356987535491015058538524),(1554,113260302041103),(1555,576504185160458262),(1556,1657391190910009447),(1557,1058469622188712090),(1558,12987642854852979859488),(1559,7600896314770914394139),(1560,8855274911783164182555),(1561,8264843959344266731547),(1562,1585329197751697440),(1563,75264635367604908268863694),(1564,120406858768467),(1565,164378196393990),(1566,133055739748507),(1567,1139544861915750605),(1568,1094503917571063974),(1569,1094503917638443174),(1570,127004733890631),(1571,1139539913509134509),(1572,1139543212648366256),(1573,981897982156300435),(1574,1504261105521385542),(1575,8966153565948462940307),(1576,183632065585222),(1577,42041298039091981039655947453574930446),(1578,10470162465),(1579,1139547610761625714),(1580,8634112154473641828406),(1581,9335174029561348718773),(1582,747786514375157185347024453646),(1583,1292566082363932698),(1584,7969961829223346978962),(1585,139104060244156),(1586,67133518578307852735244206269549346856),(1587,1058466873409249419),(1588,1121514518809747640),(1589,1044962122311319758),(1590,179773641162792),(1591,1121528814205984944),(1592,66499000698567076326113426),(1593,1139547610761617589),(1594,1139544862318485692),(1595,1139547610761887925),(1596,1504261105521385486),(1597,16174907537),(1598,9298140911124588765262),(1599,1139544861982810317),(1600,1630362445917470779),(1601,9298167939323516395550),(1602,1094498968694874259),(1603,1085497818096672999),(1604,15053101674829869383732),(1605,136904835915980),(1606,8597218685024632193230),(1607,132506251935759),(1608,76171514199766513923932342),(1609,13208386729564038815782),(1610,1044958273215070297),(1611,1139539913106628796),(1612,1013430325232271517),(1613,927841589400092687),(1614,16980320444),(1615,1013431426891849943),(1616,1058466322848104590),(1617,13872496536165609562167),(1618,119860593516682),(1619,9150666051479267508390),(1620,9298276032309361516649),(1621,1823999081979174918),(1622,1062978719843827884),(1623,36271648864101102483046444),(1624,9298240006267967209642),(1625,9150639029324163661929),(1626,13355924648408021327914),(1627,9335169527061702738093),(1628,103367400792108542871592982),(1629,9150404784419448447030),(1630,1080950781652107279),(1631,1099011914909573335),(1632,8966103982366392066137),(1633,990912328102273181),(1634,4026990624),(1635,9335169527061367193780),(1636,626472622208523650349258932396),(1637,1044962121572728967),(1638,16711753912),(1639,1080950781651591198),(1640,120410617364555),(1641,96722330548270654896406560),(1642,111833718681875605451677746),(1643,8486430102296889712670),(1644,62476251402708055010567876863376916520),(1645,11437499272096421175318),(1646,4722776353871411855374),(1647,1094495120404078731),(1648,1062978719844090062),(1649,9335137998015013953709),(1650,1035941176207327271),(1651,1139543210634838204),(1652,8043618172539943247899),(1653,1974350),(1654,100061396852759),(1655,9187564043226314096808),(1656,1139547611231748280),(1657,8265123242997524987979),(1658,1585388573460013088),(1659,117659959279639),(1660,1053944579600334891),(1661,70376328331312),(1662,1657395039200706577),(1663,1139547611231617193),(1664,1932092074401251350),(1665,27505239328229385457360910),(1666,3948013091777675517969),(1667,1117019163639873575),(1668,1094495120403939478),(1669,1094502817254269082),(1670,133605361377481),(1671,1657403836300402796),(1672,12987052816778052313120),(1673,11437373169657520111647),(1674,747734221765796387574675292166),(1675,1139544311555645621),(1676,12987070831177367224352),(1677,11437373171306787553299),(1678,1288072926217846806),(1679,1819518574713471015),(1680,1008919576832638991),(1681,5111721883151214662629129322659985),(1682,57496048109911269118111202800784588822),(1683,819742001720664094),(1684,8855419042361449373723),(1685,1504258906229694478),(1686,34456525915544702910005271),(1687,1824026575072108616),(1688,91284894117785883143143462),(1689,12987070839973862924320),(1690,1837537373954220104),(1691,1914089222441812010),(1692,15032655903),(1693,309521583996843517607345029160),(1694,33853944816845430664527921),(1695,1751932692720738310),(1696,1121530463808970936),(1697,1139539912234213546),(1698,1085496717511073962),(1699,59822521210098784730594229708680224808),(1700,8966135553199758000274),(1701,1751930493697449994),(1702,9335137998015349260457),(1703,2744448),(1704,856725235101792191927217176635),(1705,9335142504913243177129),(1706,1139547611231649980),(1707,13872496542763753201720),(1708,24696987756),(1709,1751932693525970950),(1710,891425031574052344718489354278),(1711,1396182408629731369),(1712,121510397894811),(1713,767614100285683726121861111835),(1714,16624648679264642234662918),(1715,2029376059480547147786),(1716,16624648679265192862998538),(1717,17833574498879822037737478),(1718,8276109519629990815796426610901030),(1719,1657391190909968401),(1720,139104396091592),(1721,61479310120983581885907971940762877992),(1722,9335174031210683621558),(1723,8195009592078595304595239553302568),(1724,222653185146895),(1725,14316033520725496619046),(1726,950361788171845811),(1727,1657395039200321581),(1728,70376327938080),(1729,104576031409769848825667615),(1730,9335174027912148689113),(1731,1058470171944542347),(1732,166033839407118),(1733,1974417),(1734,1414189110893436978),(1735,6368958884011645846577117779017768),(1736,139104060121269),(1737,1139543212715114672),(1738,307045703770685282121968681004),(1739,9335174031207529119901),(1740,4132543606551738744881),(1741,21269818298956882983922769333749760018),(1742,7627107077052457967525339045756980),(1743,13429788193594314154028),(1744,15053101672080754696236),(1745,4125806661722910735585412702219999988033052682),(1746,7261399777570449922909246547361830),(1747,60150082105389207237533856302507589672),(1748,33853944816841031007215656),(1749,33853944816850376856051752),(1750,1837521980254511180),(1751,10551947481162623221791),(1752,234214120738668559),(1753,1116992773615460380),(1754,1441218404903288849),(1755,27504981055796855435386886),(1756,127558851551271),(1757,4722848424660730306639),(1758,11806492698165737947153),(1759,4169450602750603288608),(1760,13208332681419566997559),(1761,1196798353319429846262175928238086),(1762,1121515068162769065),(1763,1121528813870096557),(1764,1824007878944710671),(1765,16644489273),(1766,68725986557981),(1767,4026925088),(1768,32438814507037),(1769,9335174031210079535318),(1770,626471110276386791330766102670),(1771,1116992772810154000),(1772,96723215973965199523151904),(1773,11806492700365767827485),(1774,85765866643483),(1775,9298140877039728304144),(1776,86871888756769),(1777,200662080110598),(1778,416),(1779,32038674240282247750041606),(1780,33853944816850376856010792),(1781,4722884429266077171738),(1782,1121528813870317752),(1783,166033839439910),(1784,846853145309220564801958363154),(1785,12027736552154121953286),(1786,1139539913509404845),(1787,4612122918723365871656),(1788,8043618185727237677083),(1789,2029376062228789387274),(1790,9335174031210683146397),(1791,792375319070627035314632597536),(1792,1058466322848489614),(1793,9335137998015349202993),(1794,1117005969499996217),(1795,1139540462795194525),(1796,8560329700476840362167),(1797,111829881506892948957519927),(1798,86867525984283),(1799,1824007880823758854),(1800,1139539913509298376),(1801,8560329700476840386743),(1802,9298240006267967348906),(1803,13208386729564038815799),(1804,7626800101776549144912080545464376),(1805,927843788423381007),(1806,777502516148493539412584661112),(1807,1080992565912535083),(1808,708177872841491411418101317646),(1809,1504245711217672223),(1810,10603995169),(1811,215417284494804797527227973638),(1812,8486322015906839584791),(1813,1139547609419407541),(1814,9298086840441269624910),(1815,13824679951),(1816,9298240005716868702286),(1817,1040455773166624950),(1818,56826155070416369027793036),(1819,1771058585456223633425),(1820,9335137998015013798060),(1821,623995230898868868974619549850),(1822,9298140900131283918875),(1823,9335137998015014060177),(1824,1135035761441079339),(1825,9150666051479267893455),(1826,1040450275608486038),(1827,1058470170803527819),(1828,111230030553340381506175006),(1829,542264285573855104046893105174),(1830,1040450825364299918),(1831,202318529044587),(1832,1819516375354712104),(1833,1094498968694907027),(1834,8486484144393913065499),(1835,168777115385871),(1836,428),(1837,896339318646771018263444283420),(1838,15052930516600733884422),(1839,1094495670428688586),(1840,11584825526706189361181),(1841,9335137998015013822650),(1842,138554572242993),(1843,9150566911255912357917),(1844,131955220398129),(1845,1058466873409659027),(1846,986399382491603083),(1847,1035914782559559695),(1848,8670987648569691291786),(1849,8302021240799134081227),(1850,12214804537),(1851,1121523865061081225),(1852,708177871660773688811612012558),(1853,1139531116342124698),(1854,1035914782559707169),(1855,67705159069671999135801366),(1856,11544100917),(1857,9335169515515353694236),(1858,316950432567998533234344591391),(1859,75264635367613152391233704),(1860,1396182411850997810),(1861,9187573055923462529205),(1862,1121528813870301368),(1863,9262120979),(1864,11437526324480443850790),(1865,113813212414094),(1866,8966158071747785187532),(1867,777497073694674804765800972314),(1868,175937967030304),(1869,75264524642109967430238414),(1870,32340684329751772506767375),(1871,106390195037559124419862560),(1872,1540348726211133462),(1873,9335174025712856965339),(1874,1080992565912018987),(1875,76472823218374094898806817),(1876,1139547611231699154),(1877,130306021081230),(1878,9187573055923462791344),(1879,1080943082922958863),(1880,1179697),(1881,76170591758938248661172254),(1882,576514084791640081),(1883,4722911480552936964113),(1884,1116992773749678110),(1885,1117024661197946937),(1886,9335137998015014060238),(1887,1932061834408574990),(1888,11806479223651947700256),(1889,12618036865563303231567),(1890,1080977170870697999),(1891,8929210537655118545042),(1892,986402131270672523),(1893,1121523865665241272),(1894,75264598447103409489789108),(1895,9187537015030876397771),(1896,9187573052624592257192),(1897,1080943083996545056),(1898,9298280542513911357661),(1899,1908940),(1900,9335174025712856998109),(1901,927827290380279867),(1902,576519580202524698),(1903,183631797149727),(1904,981863889644036127),(1905,9150620967646654177296),(1906,1080950782457413665),(1907,1292603468309823520),(1908,576510784042254365),(1909,4722830397065933545483),(1910,1612345298024603689),(1911,1121528813870227632),(1912,1441254143729008688),(1913,4722929491650898485296),(1914,4722929465262350925866),(1915,15033663521),(1916,8634112156672665083962),(1917,11142315362309506523184),(1918,9335169527061702992089),(1919,15053083657681976754216),(1920,1932087675817869326),(1921,1013431426891366433),(1922,121510733004833),(1923,9187564045975429071030),(1924,108203325485551235583762487),(1925,9335174031209274114232),(1926,8966126546550326411408),(1927,563016480385097815),(1928,1950129009543340049),(1929,97315369451552),(1930,10604380193),(1931,1080943083996512288),(1932,16106586144),(1933,8670987641972487307402),(1934,70370891915281),(1935,9298240000211928178720),(1936,9298240000217968279584),(1937,138546048884768),(1938,1932092624492707862),(1939,16106618912),(1940,2596457950851410653267708795551784),(1941,14563418144),(1942,968387731620216967),(1943,432),(1944,8670983144970735247570),(1945,7708107969703015840642138135560248),(1946,1040449725315743886),(1947,4929197530297747504654025319661702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536742,get4 s2536742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ce640581fb1085 0x4bc095805b1a7d 0x15bc69d872680b7 0x18ae309862a8e4f) (w 0x330a69dcd871ce1 0x158c2fa4cc3891e 0x2542254e7185b2 0x12cc36880e50cfa)) (q (w 0x118c47c839c9e77 0x23e6230845b06a6 0xd4c36c8cf508ad 0x3640968bfb0c86) (w 0x2afc2fa48f991f2 0x22d645a8aba957f 0x91267ac0931875 0x110c1cd4f3d822a))) (q (q (w 0xf7405a8d248887 0x27e412388d09a4b 0x2342123cb791496 0x13b25bcca4b0502) (w 0x59a79fc19f032e 0xa6425f4d4d9a9a 0x3d0631c867d11a2 0x276a7a1c0eb0261)) (q (w 0x123c1e8845d06a6 0xf642c449db9cf6 0x1c0c307869f0436 0x15bc2a98aa30e02) (w 0xec00a81cd0326 0x324c0f6887f067a 0x17e437786250cde 0x14ac1c1864d0e32)))) (q (q (q (w 0x23343b3421b898e 0x1ddc0fd885c87b3 0x15be2e1876f086a 0x2b6c3ba82d10e61) (w 0x25fc1c987790ebe 0xe4e23188bf17a2 0x185c1eb86571601 0xf5e2ce81cf1782)) (q (w 0x17ec2368a4b0d45 0x190438d824307ae 0xf5e27e81950c06 0x15345e0830318c9) (w 0xf5c2f385e508da 0x1c6c4d2872f0b3a 0x13f40ca86030c82 0x160c2628b8e87af))) (q (q (w 0x1dac51283d10826 0x1c9438d85c907ae 0x167425d89a50c82 0x261c1bf84230eea) (w 0x180c2b784d70a3e 0x26ac3b984350eee 0x215c2098ab287af 0x10cc21a85dd07ae)) (q (w 0x2d9a1ebc9ab0ade 0x14d44798df506de 0x2dcc2ad85f5099e 0x15bc1c983d70ef2) (w 0x10d43bb83d9072e 0x210a1c9c433130e 0xf5e1de874303fa 0x26bc3a189f71e21))))) (q (q (q (q (w 0x18e431282eb0ec2 0x26ac1eb877288db 0xf5e1c98771130e 0x10d413683e717cd) (w 0x343c3b9426d8866 0x17d42a08561135e 0x26943858edd0572 0x11b43b28771130e)) (q (w 0x364219897f0726 0x9b61eb877904da 0x1ddc13686030b85 0x7f43ec426d886a) (w 0xf6403189ab0ee6 0x11b43b283930ee2 0xef43a1826d0ed6 0x26bc3a1426d930e))) (q (q (w 0xf5e2ce89f88727 0x7b21ecc1f90725 0x11141ce44339af2 0x11b646c8946888b) (w 0x1d0a27ecd4f1899 0x304c1e1875f029a 0x9b442881fb0ef2 0xbac3b289ab0ee6)) (q (w 0x170e47987748adf 0x180e4338ed911fd 0x172326cd0d12fd 0x372a326c64d119a) (w 0x12fc278827b0bb6 0x19343ba821f19f6 0x4f4058899703f6 0x1dcc136856f027e)))) (q (q (q (w 0xbac3b286391356 0x11c43bc456f8ec6 0x18e40a687430786 0xafc489877503f6) (w 0x41c07c876b0ebe 0x18e43b1856f01b2 0x26ac3b982eb0eca 0x18a22b7c2ed04da)) (q (w 0x1adc27881eb1b72 0x1dbc2fc8cfb118a 0x25bc176876311b2 0x16403a807f0ece) (w 0x18e44d587730ade 0x2c2c7478b388adf 0x18e446c876f0c4a 0xbac3b2826d128e))) (q (q (w 0x1d7a326c0590ade 0x193409e8157029a 0x1d944d58773040a 0x536175856f125a) (w 0x56409e81fb0c99 0x26ac3b9814d0e86 0x11b20a6c56f125a 0xcb43b7876700c6)) (q (w 0x106c055800b1616 0x18e4136892d083e 0x1d0c102814d0ade 0x5364d58773135e) (w 0x234a0abc2c10ef1 0x1d0a0acc2b905e2 0x5343b089af1e22 0x130a196c6390c4a)))))) (q (q (q (q (q (w 0x4fc382846d892a 0x534136832d0adf 0x8140a389248c9b 0x19343bc83930d3f) (w 0x5343b089ab0ee6 0x1c0e11180c28c9b 0x1f662e582f70aed 0x2cba326c64d0ec9)) (q (w 0x176a42ec2c1131a 0x1a3c305436386c6 0x2c4382812b0c86 0x1dcc13689b90912) (w 0x234e0a687611356 0x4dc41683d11459 0x9b4469876b05d2 0x118c326814d0c72))) (q (q (w 0x1c14483482d8ef2 0x5344d5877304de 0x26541a38b4491a7 0x4dc3bb83d10832) (w 0x9b43b588d30e62 0x1de423186391356 0x3062469c82d0eea 0x23443bb80b104f6)) (q (w 0x18e413687310cfa 0x1c143ba814d0ec2 0x20b4469848912fe 0x20b63bc8463029a) (w 0xba43b08a830ec5 0x1c1406d87790ee6 0x18e44d584890ebe 0x20b4326814d0ec2)))) (q (q (q (w 0x1cc44ca87768c9b 0x1d7c5e88aa7068e 0x1dd4326876b01be 0x118c0a6876104da) (w 0x1721a3c82d0ef2 0x12245e8864d875e 0xd4c480876691a3 0x25ec184831f0162)) (q (w 0x1dac46189b912fe 0x1d843af870501be 0x234413680d9029a 0x1d7a1a3c82d068e) (w 0x1de41a382d111a2 0x57c5e784aa905b 0x1c40f5816d02ea 0x1894368866f03f6))) (q (q (w 0x2dd43b787670bfa 0xce4416877504de 0x1d7c2448bd10ed6 0xd1c16882cf059a) (w 0x26ac3b9826d0ef2 0x118c0a687610c72 0x4436884aa84df 0x1d9c4fe84b30cfa)) (q (w 0x118c31c877516ea 0x22fc19c826d0ade 0x1d84243876b01be 0x9bc24a875f029a) (w 0x9bc45f84870c9a 0x18e478e8392829b 0x130c09f832c84df 0x28c20a6c14d04da))))) (q (q (q (q (w 0x2592136c06114b6 0x31043ba42d18a82 0x10a41e9839a865b 0xc445138411068f) (w 0xe4e25986c70d72 0x1ddc28388e10ee5 0xf4e27684f11946 0xe4c38587250ede)) (q (w 0x18341e944ab934a 0x12dc202840a87a7 0x23a417a887e8bfb 0x1bc18986288c9b) (w 0x109425b844913a6 0x119c32a44b78852 0x2442fe482d88ca 0xc4476184b70822))) (q (q (w 0x34ac03783928bfb 0x1b1c36885fd080a 0x12e21c9c4b30d72 0x396445284438886) (w 0x183472c86b90622 0xc2422145fd8eda 0x23461e880c90842 0x9ac6bd809b0c1d)) (q (w 0x2c40b98eeb04d2 0xbb44ba87650ec6 0x135c1cb83d105d6 0x3894312867f0cde) (w 0x1da4468876d0c1a 0x396445286b90bfa 0x17f63b6860d1c4a 0x17f403783150c51)))) (q (q (q (w 0x1da22fece590d72 0x17f42118393066a 0xf443b6860d09ae 0xaf44d34335872e) (w 0x23a4329839382d6 0x1bc02781a90c9a 0xe6c3148353088e 0x17f60198e590d72)) (q (w 0x17f2057c0af0231 0xbac3b2860d0612 0x1d407c82ed0ec6 0x53c029876d1c4a) (w 0x3e405741199dee 0x46420c85fd9652 0x4fc0a78ef707a2 0x209208cc76d1c4a))) (q (q (w 0x2ce41d082f5088e 0x87c72c86250d72 0x1dc426789f2888f 0x1ae41d0835306b2) (w 0x111c3ba83a19cb2 0x23407b813d00b2 0x108418483310016 0x1d943b18119125a)) (q (w 0x3bdc30682eb05da 0xf4409f876d1c4a 0x2b8208cc3350ede 0xd1c22143a5874a) (w 0xf6c3ba83a100de 0x12cc35c89a50db2 0x356c43f43478c1a 0x5a413482f71af6))))))) (q (q (q (q (q (q (w 0xc24189840907a6 0xf741758765068e 0x19fc33783350ede 0x2694392870b0c4a) (w 0xe9430687690ec6 0x1db47128ef70232 0xbd44744119829e 0x1a40d880ef1672)) (q (w 0x183c41684b881df 0x103416b80190616 0x1ae436386d1096e 0x269425980ef0db2) (w 0x1dc2077c60d0c4a 0x7ec3b98f3d18f2 0x18343128b3903de 0xcd65cc87748617))) (q (q (w 0x1ae41854347963a 0x24ac09e80590966 0x4fc005808d01de 0x1da2185ce250c1a) (w 0x24b401480270956 0x3403c813d0162 0xbb43b1860d0616 0x12fa185ce25027e)) (q (w 0xfcc634821f1282 0x17454e82530eea 0x2c408e8e35022e 0x245708053074a) (w 0xbb43b1860d0616 0xe5c220813f1c4a 0x15042aa8a92823b 0x112c1ac87710bea)))) (q (q (q (w 0x4dc38586d108c6 0x36430689a50966 0x87c5dd411d823a 0x17bc3ba859b04a7) (w 0xbe42a08dcb143e 0x189434c81fb1ab2 0xc2e30689a50e16 0x1dc21d0cab1060d)) (q (w 0xe842a0855512ca 0xc2c3b98209077e 0x18342fc86fd0ec6 0x17457d8a9c8413) (w 0xae41cb84410412 0x82616f82dd02ce 0x3bc10e80ed1049 0x1d8c30682090ed2))) (q (q (w 0x47415c8e2505da 0xbb408c82eb0eca 0x53c3b68e251dee 0x7c40fa854e81db) (w 0x6a477a82c503f6 0xd543b885410a76 0x273c300862706a6 0x11a4306862513a2)) (q (w 0x3b43bc82eb0eca 0x389417687630232 0x217c3b340ed8eda 0x466157877481df) (w 0x3b60a780ed01dd 0x1dba077c85f029d 0x1044184831107a6 0x2c43b383d11766))))) (q (q (q (q (w 0x116c1e28b06823b 0x1c2c39286c7023a 0x3ec30689a50966 0x47671282ed0ec6) (w 0x87c60a81df0541 0x1de42a086008413 0x118c583848f1562 0xbdc10487751662)) (q (w 0x23459c81ef05ea 0x4f402c80790016 0x189408e867f0c4e 0xbb43b180fb0c1a) (w 0x1de208ec13f1c4a 0xbe477882b91c0e 0x10ea157c76d0c1a 0x1de42398a810672))) (q (q (w 0x1dd2185c76d19e2 0x116c18583d104a6 0x175425c859b08c6 0x9fc13e8c950bb6) (w 0x1504157827b1b96 0x1b6438584f11ab2 0x18944d28cfb0d32 0x7ec3b1876d0c1a)) (q (w 0xbac3b2811d0ee6 0xe94076876b01f6 0x389477b82ed0ed2 0x3be077814f0eda) (w 0x2ff409e83e9159d 0x87c389411d925a 0x123c3ba81a90ef2 0x319c56a8377009e)))) (q (q (q (w 0x1dcc1a88568809f 0x7bc0fd80550116 0x1dc400287791de6 0x15424780ae80ab) (w 0x47403a8053009e 0x3ec07782eb0eca 0xbb43b180ed0ed6 0x53c3068e251dee)) (q (w 0x21ba027c76d027e 0x2fdc3ba40558366 0x37ac5328bba815f 0x12643ba40ef843e) (w 0x94e3e4876c823b 0x113a157c6050639 0x228c3a880bd00be 0x85c49a430b8f5e))) (q (q (w 0x7f450143a58442 0xf4e02f8811100a 0x110e30786f11ab9 0x339a223c14d0ed1) (w 0x121c22d4499860a 0x12de2cc87748957 0x318a2b4c3b50ecd 0x269c15043c18782)) (q (w 0x13142c084b68b33 0x2f4223458187a2 0x183638d8d728c0b 0xb0e16182190545) (w 0x3d0a312c89d0ee9 0x17450f486f80e2 0x234658e8dc4913b 0x108c21a8b9d0ed1)))))) (q (q (q (q (q (w 0x238658e8ba691a7 0x1dd2259cebf0965 0x3b943a048f3989e 0x1d0631c87c710e6) (w 0x209409b872f14e5 0x12ca480c639134a 0x13a259c63900e2 0x210c3e3492b896a)) (q (w 0x298a496c7cd0f8a 0x18e467d49478c72 0x25fe659880692cb 0x18e41ed859d0e69) (w 0x3ac16082a2931b 0x11bc2a58738932f 0xd6c225446f8c72 0x394692435b81d2))) (q (q (w 0x1f1c50787c28a97 0x273e53d839c8e73 0x11661b98b0708b1 0x37ac10f81e5140d) (w 0x3abc3eb49fd8c72 0x281e26785b49407 0x8e21f3c3e70ee9 0x8b43ba42398afa)) (q (w 0x8be1178774845b 0x1dd22cac5950ee9 0x165c3ba45938b26 0x133e26787748b2f) (w 0x1dd22dec57d0b79 0x15f426a4887910e 0x16362c6877489ab 0x1dd22c8c5910ee9)))) (q (q (q (w 0x18e417f458b8b16 0xbe631c82f885ff 0xfca11bc57d046d 0x18e418e43f38afa) (w 0xe7e31c839e863b 0x17322d9c5b30ee9 0x18e42e745cd8c72 0x172631c85c88b9f)) (q (w 0xfc22e5c6390b95 0x15f41fa43f18afa 0xfb61f6877487eb 0x15d21f5c3eb0ee9) (w 0x18e42b845758c72 0x178e31c85e28ae3 0x15ca2f4c6390bd1 0x18e42f245738c72))) (q (q (w 0x12f631c84bc8bcb 0x179a25cc6390971 0x8cc3ba45e78c72 0x8c611887748467) (w 0x15da17dc63905f5 0x18e422645778c72 0x124e31c8492889b 0x1dd236bc57d0dad)) (q (w 0x15f4269497b92f6 0x16ee2be85ba89a7 0x1f224cac57d1329 0x16fc3ba47c98c72) (w 0x1b9e31c86e68b7f 0x1dd225fc639097d 0x18e43914a0f943e 0x287e53487748e47))))) (q (q (q (q (w 0x2a9a518cab30ee9 0x2abc3ba4a5b8afa 0x20de41b877494c7 0x17da4d2c6391349) (w 0x18e432045f78c72 0x17e631c85f88c83 0x19f2329c6390ca5 0x15f4593467d8c72)) (q (w 0x29a658b877494cb 0x2bf2539cab50ee9 0x230c3ba4a7b8afa 0x2a062be8b029187) (w 0x2baa541cb530ee9 0x15f44dd4a938afa 0x295e52b87749377 0x1cfa553c57d15d9))) (q (q (w 0x15f44b0473f8c72 0x215e42b877492c3 0x2e8a557cba50ee9 0x15f44814ab38afa) (w 0x2ad659887749207 0x1dd2567cbf90ee9 0x27ec3ba453d8a7a 0x2b6e5f0877493f7)) (q (w 0xb9a570c57d1879 0x18e439a42e78c72 0x23be47787748e6b 0x1dd24b9c9730ee9) (w 0x32fc3ba4a17942e 0x294631c8a5095d7 0x1dd2576c57d196d 0x15f46634ab99572)))) (q (q (q (w 0x2bf62be8cc895f7 0x1dd2580ccf10ee9 0x2fc43ba4b0396b6 0x2c9e66f8774962f) (w 0x2092598cb4b0ee9 0x342c3ba48258c72 0x2d2e6868774968b 0x1dd25a9cd090ee9)) (q (w 0x18e466e4b5b9a2e 0x213631c884c96cf 0x1dd25b9cd550ee9 0x365c3ba48e391c6) (w 0x8ae115877496eb 0x1dd250aca150ee9 0x35d43ba4b8f9a92 0x2e8e31c8d9c9733))) (q (q (w 0x35fa250c6390941 0x2ee43ba4ba58c72 0x257e4af87749773 0x22b243fc63910fd) (w 0x18e434348ad8c72 0xa4e31c82928d0f 0x309a46cc63911b1 0x18e44734bd18c72)) (q (w 0x23a631c88e891cf 0x23d25f0c6391b79 0x18e470c48f58c72 0x244e31c891297e3) (w 0x1dd25fbce3b0ee9 0x18e449445178a2e 0x266631c89989253 0x2782446c6391119)))))))) (q (q (q (q (q (q (q (w 0x32143ba49e18c72 0x2d265a4877497f3 0x27c23d0c57d0f41 0x18e436e49f18c72) (w 0xe2e2be838a8dbb 0x47a5c9c57d1725 0x15f45c0411f8afa 0x2b262be8ac89703)) (q (w 0x1dd2084c6390211 0x14843ba48cf919e 0x17602e87748a43 0x11f2335c6390cd5) (w 0x294c3ba447d8c72 0x306672f877494a7 0x1dd2047c08f0ee9 0x3a543ba4c279bfa))) (q (q (w 0x4de31c8136987b 0x11c63ba863908e1 0x2242065c57d0195 0x15f460748918afa) (w 0x2a9631c8aa4981f 0x2eba578c63915e1 0x18e45744baf8c72 0x2ce631c8b3895d3)) (q (w 0x1dd2620c63918b9 0x3aa43ba4c4d9ba6 0x23fe47f8774989f 0x376a52aca550ee9) (w 0x18e45384c5d8c72 0x319631c8dea94e3 0x211a634c6391b35 0x18e46ec48478c72)))) (q (q (q (w 0x310e6218774990b 0x1ad2513c639144d 0x18e439946b58c72 0x14ae31c852a8e67) (w 0x354a4cfc639133d 0x18e46dd4c958afa 0x32de31c8e9e9967 0x200265fc6391c95)) (q (w 0x2db2400c6390afa 0x18e47424b6d8c72 0x30b631c8c2c998f 0x3922664ce8b0ee9) (w 0x15f45b44cdd8c72 0x2eee31c8bba96d3 0x2fd2536c63914d9 0x37543ba4bf58c72))) (q (q (w 0x339e2be8ec699bf 0x1dd2568c63915a1 0x18e437f41db83b6 0x2bce57987748dff) (w 0x1dd24a6c94d0ee9 0x16dc3ba4cf19d9a 0x16d62da87748b6f 0x3ba267dc6391da5)) (q (w 0x18e475b4d098c72 0x246631c89189a17 0x33f233dc6390cf5 0x18e45cd4cfd8c72) (w 0xa9e2be82a69737 0x1dd25afc63916bd 0x33043ba4cff99fe 0x343631c8eb29983))))) (q (q (q (q (w 0x1dd256acad50ee9 0x18e41a04d0f9ca6 0x345e31c8ee68683 0x1dd217ec63905f9) (w 0x18e44aa44a5894a 0x3496768877492ab 0x3c4a6a4c6391dd5 0x18e478e4d4f8c72)) (q (w 0x2a1654287749aa7 0x3b526aacf0b0ee9 0x18e476e4d5b8afa 0xd161a287749aeb) (w 0x36024ffc63913fd 0x18e478b4d7f8c72 0x365e31c8eb49b03 0x1dd2424c6391091))) (q (q (w 0x18e449d4d9b9e6e 0x367631c8f329277 0x1dd2433c8670ee9 0x18e44d149b99372) (w 0x36e631c8f109347 0x3ca26ddcf0d0ee9 0x18e42d14dbd8c72 0x2b62be80ac8b47)) (q (w 0x3bca6e2cead0ee9 0x15f477e4dd38c72 0x139e27387748afb 0x3cea47cc63911f1) (w 0x18e44a14dd58c72 0x91e31c82469287 0x1c325bcc63916f1 0x13bc3ba470d8c72)))) (q (q (q (w 0x86e31c821a89df 0x1f6227ec63909f9 0x180c3ba47d98c72 0x217631c885c8c07) (w 0x152326c6390c99 0x18e407740558c72 0x94e31c825281df 0x1dd231cc89d0ee9)) (q (w 0x7143874775940e 0x97c30b82bd053e 0x189c34c827f04fa 0x21ce43987c6853f) (w 0x32d244ece670ff1 0x16742e54a07898e 0x376e6e58ae89bb3 0x34da6f5cb1d1439))) (q (q (w 0x1fba69bc5f9098e 0x1f0a6fec7e50856 0x1e7a70cc7c505ce 0x21ec3b84e258aea) (w 0x1e743408c809c77 0x9245dd4e498f36 0x3cbc31382191b1a 0x394e2798c929c97)) (q (w 0x1e9a145c1630515 0x397e3e287c31c2e 0x12fa733c71d07f5 0x87c5cd4e85843e) (w 0x2ccc23f85e49d17 0x1b143204e8f8b3a 0xec5d84e95973a 0x3aa636c831c9d3f)))))) (q (q (q (q (q (w 0xb8a756c0a90b2d 0x84c2cb42e383ae 0xdb655a836c9d5f 0x2942655c0111955) (w 0x1c2c2ba4eb388d2 0x75c2f64eb5934a 0x158c2f6c1db18ae 0x3afe52887f89d6f)) (q (w 0x341a761c9a50d1d 0x2f471b816913aa 0x37443e582eb0f46 0x53c41a878d0eb6) (w 0x123c12d81ef040e 0x158c3b48ab1090e 0x374646d8b4b11b6 0x3cbc34c894105f5))) (q (q (w 0x362c0a782b91d8f 0x158c6e885f51356 0x23622f6c5630bda 0x297a6e8c1ef00c6) (w 0x14440b0825b1652 0x9742c24ecd91b6 0x1f1477c8c93198a 0x190438d86ed0f86)) (q (w 0x161c06c845e9da3 0x3b4222fc21f1226 0x362c1c3845f029e 0x13c4320871b0b36) (w 0x255c4d58511060e 0xae46e381d309a6 0x17b473885630bea 0x75c2bd8ecd169a)))) (q (q (q (w 0x117e2b18ecd0bea 0x2e4c57681d70741 0xe862b185ed08be 0x117e0b282d915f5) (w 0x53c10385631b25 0x26ac77b42079356 0x1f02103c20705be 0x2cfa2f6c77f02a2)) (q (w 0x17d2738c3c5153a 0x3b3616f8563092a 0x1da2768c16119dd 0x13f439e830914b6) (w 0x1adc3f287f50fe6 0x134c54b85f914a2 0x118c16f856318ae 0x329239ecceb072e))) (q (q (w 0x27540ec8181000a 0x31bc7688a9d09aa 0x96c67583970e7a 0x315c10383a102c2) (w 0x2cfc76682df0ac6 0x764211825283b3 0x81c7668b3f08c6 0x94e02f88d883b3)) (q (w 0x17d424a84631d7d 0x20d239ec2df0ac6 0x1cf44e58ab103de 0x158c16f81d9040e) (w 0x1cf637785f883b3 0xafc6624a9789c2 0xfea75fc7810f76 0x187c38e86f71a8e))))) (q (q (q (q (w 0x1c7613e827f1132 0x353c66282b91b25 0x70c2ee856d0e3a 0x1c6c37682070ac6) (w 0x7d46d24d478c82 0x338c4a58a7e9a9f 0x362c6e8875494ff 0xb6467585631b26)) (q (w 0x17046a384c71df2 0x338e1d084d314fe 0x117c3ef82b91989 0x1dba6a3c56315da) (w 0x81c12d8d4719c6 0x1e1c15f891299c7 0x307c38e4d479caa 0xa0407081a912ae))) (q (q (w 0xafc42389630542 0x81c0e185dd0ada 0x189c34c821f09a6 0x190438d86ed1e5e) (w 0xe840ec8ce31a8e 0x211e263878881c3 0x17c42cd8a7f1845 0x211c38e4a7f8ac6)) (q (w 0x74c66289570502 0x351c0708a7f0572 0x87c32086ed0e36 0x17742b684d319c6) (w 0xe840ec82070386 0x36cc0f78c6e81c3 0x3b420e9ccc51b9e 0x17c4576859b1556)))) (q (q (q (w 0x237c66948478ac6 0x1a6445f8cd294ff 0x22fc46f4aab9e5e 0x96c2318a511556) (w 0x166c14085ca9557 0x13c43bb8aab169a 0x371c0eb857b1562 0x96c14a821f108e)) (q (w 0x3840ec82070ac6 0x211e320871b105e 0x13541228a610be9 0x29862b18ed11b8e) (w 0x118c47d84bd0f81 0x22942e5859b0bde 0xbec3498697105e 0x15ec27887cb0fbe))) (q (q (w 0x172c41882fa9563 0x75c4238ab09063 0x2984576845f0572 0xe842b1825b01c2) (w 0x20c2070c1d9040e 0x118c528445f8502 0x74a423c1db1063 0x96c528845f113a)) (q (w 0x13c40ec82070742 0x74e2b1851b0af6 0x13c40e9845f0ff1 0x74e10385630af6) (w 0xe840e989b103b5 0x26c20e9c0e103b2 0x75c2fa81d90742 0x12f20e9c56303a6))))))) (q (q (q (q (q (q (w 0x1f7c17d8697114a 0x146e16c87c1108e 0xe8424d82d91555 0x2d742b185ef03b2) (w 0x126e10381d30b36 0x2ca4669827b11c5 0x1f943c2808f0d1e 0x158c2f784630a36)) (q (w 0x126c4238b5d05b2 0xe8412d81d30b36 0x26ac07081d9040e 0x23c15c83c0811f) (w 0xae42fa89b10ac6 0x158c1d081d9011e 0x50c06f84b2811f 0x1eb45af879081bf))) (q (q (w 0x10ac49740e18f4e 0x7664fe8b6c83a7 0x822103c495009d 0x26bc02743a185ea) (w 0x7aa103c20718aa 0x352c30b816b03ee 0x12ac75343c1824e 0x146e46a812e8937)) (q (w 0x7ec34a89170ae5 0x2945a945638c16 0x29656780af0a42 0x2282290c59b1d5d) (w 0x155459885b30692 0x1b9434c82fa8af7 0x2ca42eb84bd04f6 0x100439a484788c6)))) (q (q (q (w 0x90c16943d587aa 0x182c4e681cf032a 0x1b9434c8d5910da 0x227624e86df122e) (w 0x1622450c2bd1ae5 0x13c78c48d5988a 0x27362898a5e9363 0xbea4fec9dd0ff1)) (q (w 0x1a6417c4a618502 0x3a6c5954aab9e5e 0x17845dd4ab1951e 0x87c1ed8913175e) (w 0x25c446e8de4959f 0x2d362a18d369663 0x6e25aec4fb0b95 0x118c5244c1f8392))) (q (q (w 0x31160668b809847 0x20fa129c1fd04a5 0x22cc25e483f80fe 0x315602f844c9167) (w 0x53443e4ce38e86 0x338e058876119c6 0x1f1a6a3c9d51e69 0x217c6714dd19afe)) (q (w 0x29c52280d099c7 0x275418340d199c6 0x39561db8f1499c7 0x1d52680cd011cb1) (w 0x3a9e3a487531c2e 0x29421e9c3d30eb9 0x373c5f08eaf9bee 0x210c3da87570fee))))) (q (q (q (q (w 0x2052766cf2f0d32 0x342c3a847e38fc6 0x7f471b4d0b8856 0xf4e1e987b89c6f) (w 0x3b463a88ddf0979 0xa41d383531165 0x34406948b38042 0x249c0a48e369da7)) (q (w 0x38de3cb874f0fd6 0x21f43b2876d13e2 0x311c0b34ed58ec2 0x2d6c1078291034e) (w 0x39fa76ec1191daa 0x22ca73fc7f71146 0x38dc1e988b388d2 0x21f40588d0d1cfe))) (q (q (w 0x69c4ae85f087a7 0x162c296820f0522 0xf4c47f8edd1daa 0x7442f83d10162) (w 0x252c1d38027065a 0x8474983070696 0x29c06880cf082e 0x195200eced3082a)) (q (w 0x11a423b87bf00b6 0xff46ef864b1c7a 0x294472c867d14f2 0x105c52d801c80b7) (w 0x1daa00eced3082a 0x372c6bf41a79166 0x112a148c773041f 0x333c71243d38da2)))) (q (q (q (w 0x1b7c4308917025e 0x50422784bd0dca 0x6040b0891d091e 0x2754231854102d2) (w 0x11c269845d0a76 0xdc46c38043008a 0x217c005895100b2 0xf9c4a880211296)) (q (w 0x34405380b1003a 0xe9a00eced3082e 0x5067698417160a 0x5cc3d184f10cf1) (w 0x1e6c6b78965098e 0x1e743a3879f199e 0x2fac3ad444f8f22 0x131c72984f10e6a))) (q (q (w 0x1bb412987551d4e 0x4ba129c1730c82 0x1d5c3fb8cbd0292 0x5cc46582528dbf) (w 0x3152129cf2f0cfe 0x5263a987f30292 0x1b7c0a482530ec5 0x1c2c325844f0293)) (q (w 0x217c46489a51cb2 0x2c44a58141000a 0x135420a80d107a2 0x50600e8ed307ce) (w 0x10541e880b10291 0x2ecc6048e590c96 0x7426a814106e6 0x252c76983e701a2)))))) (q (q (q (q (q (w 0x26843d2414990be 0x1cd4292859b0c7a 0x379434086fb0762 0x30240a4879d0f36) (w 0xd9c1b983071766 0x13540a0835308a2 0x7476983d107ce 0x3440538b608283)) (q (w 0x94e2d9899a8293 0x29c005802106f9 0x52400e8141082e 0x534769401d9da6) (w 0x3ae46bf401d803a 0xdcc60540218f3e 0x526176801c8283 0x1d0a1bec6c31d51))) (q (q (w 0x11441f744158772 0x1146466876c889f 0x1da4427837d0819 0xdf646683d10162) (w 0x18f600e80c91585 0x1b7e05383f314a9 0x9ec6e589d10ef2 0xf4405882690ed6)) (q (w 0x1b7c3dc48b3936a 0x35fc4e8827b1b96 0xf4445987ad0f6a 0x52426886410c42) (w 0x1a3c2ec847c8dbf 0x6044b789a50332 0x13542c58f3510be 0x52436f8d471192)))) (q (q (q (w 0x7431e807f0192 0xd4c31e837306ea 0x1dc22ecc94b08a2 0x3b34403463d9086) (w 0xce44b787790c7a 0xfc4433830710be 0x1144466837d10f2 0xa400e8081089e)) (q (w 0x17644a580a701aa 0xd9c1f743398292 0x219c0d3877887e3 0xdc443c83f506fa) (w 0x20401483f10672 0x11442ec80d5089e 0x52400e80a707a2 0x35641f83a68103))) (q (q (w 0x5240148417136d 0xa405380d48053 0x19aa00ec01d0102 0x233402740298366) (w 0x2c6c5f6401d803a 0x26436083e48103 0xc445138d0107ee 0x113433e803700da)) (q (w 0x35646f8a34814f 0x33146e784010b59 0x18a20a4c9f91662 0x44c02841a7939e) (w 0x18cc3258087025a 0x1514351862d1cb2 0xd041fe85750a8e 0x18ac007405183fa))))) (q (q (q (q (w 0x4b404480170122 0x218431a81eb025e 0x12f402887150cde 0x1b62007c1fd093a) (w 0x21a007c00f134a 0x207c01a866d0c66 0x3c0fe81b51126 0x984574400f80b2)) (q (w 0x290400e8e44806b 0xeac043cb1d00a3 0x44e2f585968113 0xce60f782b91e79) (w 0xd0614082ff14c2 0x298c1bec6d5060d 0xeac40d43e5899e 0xc3458043ab80a2))) (q (q (w 0x2bcc312850f0826 0xb6416a82a902ce 0xc360e38bb685b3 0x34ea1f8c17d0659) (w 0x133c71943f5899e 0x256c1a48aae87ef 0x2c72200c3e706e2 0x105e2d98867161e)) (q (w 0x3982228c42310b9 0x23341bc45ad857e 0xacc5f988950bb3 0x164c25b8b17049e) (w 0x1c00288370336 0x164e196817f099e 0x2a1418383bb10ad 0x14003859307de)))) (q (q (q (w 0x14342b38d248b27 0x66c26785930acf 0x2ffa2c9c32d106e 0x12da2c9c593099e) (w 0x9ce19684cf04e6 0xd14139827707dd 0x164c19684cf112a 0xc144fd42738012)) (q (w 0x28541158c870a3a 0x9cc0268a7317e6 0xcb441b819b099e 0x17644f9422b8b26) (w 0x133c28e830505d2 0xcb42c988370336 0x133c2b3422b8456 0x15e4115419b8336))) (q (q (w 0x20dc19684cf0336 0x133c44a898a8337 0xdd450b422b8336 0x329c28e802b0016) (w 0x9ce267856b02c2 0x66e0cd855b1315 0x66c13bc8cd19c1 0xfac005419b899e)) (q (w 0x9de26782768a3b 0x26ac4fd4567972a 0x9dc298819b060a 0x297a0cdc5670456) (w 0x9de183822b8a1a 0x19e03380e90259 0x12fc74a859b1629 0x17420b45319776))))))))) (q (q (q (q (q (q (q (q (w 0x4ac41082fa882f 0x137c20e85888acf 0x4b441082fe883b 0x275446d85f48af3) (w 0x7ac38781690572 0x2a341b881328b27 0x17661f48bfc8267 0x25ea2f5ce6f19c9)) (q (w 0x3ac3b5462b86e2 0x18ce62f812a8c5b 0x16e53c842900b5 0x9ac68980370451) (w 0x218433f86bf16fa 0x11ac17a8a508c6b 0x11ae0ff820305a6 0x2a8a31ec0c715e9))) (q (q (w 0x19b60e681fb03ea 0x2532360c4cf12e5 0xd1236fc3e71e62 0x207e26789b913ce) (w 0x9618383450049 0x2b7c20d8add0a39 0xda431c8895009a 0x207c0cd855b14e6)) (q (w 0x215a28ec4cf004a 0x14f22abc4cf0aae 0x5fc1f385570ba2 0x393441b832d0842) (w 0xcc40118a85068a 0x14f6267800515ba 0x1f1a2abc3eb1461 0x20443da880f1d82)))) (q (q (q (w 0x202643888088c73 0x2c026838f14e5 0x9444a853d0aae 0x28540b3404d899e) (w 0x33c22abc4cf1426 0x2ffc58b84130b6a 0xdbc0de81bf0aae 0x9444a853d0012)) (q (w 0x6f628e804d099e 0x8bc0c0816113dd 0x2fe427384b71886 0x6f400583eb1a1e) (w 0x9444a853d009a 0x3312012c51d099e 0x2694347860b1d76 0x1f5c7028d7e809b))) (q (q (w 0x3cbc0388af08303 0x1bc034860e837b 0x12cc01e8d4a837f 0x8bc175879e845f) (w 0x6fc0f682970f8e 0x20d4049823f179a 0x203c75d826904ca 0x60410787b501fe)) (q (w 0x17e446286410c42 0x2c44c2436f809a 0x2e7a273c769096f 0x78c31a451d82aa) (w 0x11347978ae900d6 0x37240954557817a 0x5454345b5825e 0x3404214803701ca))))) (q (q (q (q (w 0xf6c74a844d0cfa 0x137c19d85c8903f 0x1a9c49844df89f2 0x2d9c224844b006e) (w 0xf6c216842713a6 0xabe21582ae8893 0x13f22e4cd4b1059 0x2a27ec82d0676)) (q (w 0x235c09548219692 0x305c55b483f84ce 0x21c6198832c90bb 0x106403b8987079d) (w 0x9c43843cf874e 0x21cc66240278a7a 0x192c0f08aba8a7b 0x1e7c72c874111d2))) (q (q (w 0x3b94439878b0f8e 0xbec0c88d8e8e83 0x21c634c86270e1e 0x34fa43cc6f70a01) (w 0x36c443f48938176 0x22ce2fc88c5127a 0xe82465c4c7100d 0x4f402c8b3905ee)) (q (w 0x31e440343a1827e 0x1ae40d348d78fae 0x31401249319cb2 0x25461608810929b) (w 0x25ce1ac8a991969 0x14862fb8521097d 0x3b24c3c12119d1 0x15b444240ed896a)))) (q (q (q (w 0x26660908998910b 0x58c0d1823904f1 0x217c3ab41a390aa 0x3643cf887314da) (w 0x241c6858b088473 0xb5c4b285751afe 0x217c18488cd12de 0xf4412d8373074e)) (q (w 0x269438580430ed2 0x1c1411c86410d8a 0xf9c17482ed0202 0x218479742399296) (w 0x1d12439cabb05af 0x354c3a5499b9aa6 0x1c143b0899b10e6 0x266e14d81e890e7))) (q (q (w 0x19bc09689b78e1e 0x3964797864b0d32 0x1f0433d87fa939f 0x25bc1748a510982) (w 0x9e413d8d808983 0x2fdc2b58161030a 0x114260853b13f6 0x14247885f0282)) (q (w 0x3c144a5846301a2 0xbb41b9845d08c2 0x16443940d1860a 0x3440a0807705d2) (w 0x3461b98b5905da 0x50402c807710e5 0xdcc22e80d10912 0x2072068c2ed05d2)))))) (q (q (q (q (q (w 0x616068804306e6 0xbb4004838d18e1 0x34408082e90472 0x1e7a068c185060e) (w 0x8e60838185920e 0x36453689070ead 0x252c79342398472 0x130608387051216)) (q (w 0x61233dc2ed0e09 0x29c43ab41859216 0x61448387c70f16 0x16403b807f12de) (w 0x504485867b1296 0xc7c1e741858982 0xf3e1b98459060a 0xf3c00e888f1d91))) (q (q (w 0x3441b9800919ce 0xba44a581850202 0x7444788da830b 0x24673846108ba) (w 0x3460c280d106e6 0x236c18f83490831 0xae411c431f95c2 0x3aac4a5885f18c6)) (q (w 0xbb41b98705103a 0x3440218101030a 0x1ed461a87ae81a3 0x1f14760880a830b) (w 0x1e6211cc80d0f66 0x1dc78a430b8616 0x19621e7c14100fe 0x223c02344599176)))) (q (q (q (w 0xdcc2308141003a 0x1ed400787b2808f 0x2f4226400f8e92 0x252c00780590983) (w 0x1da41e7814100ee 0x1eba007c0d1008e 0x50402c800f0982 0x11c3b48459079e)) (q (w 0x50403f876101a2 0x196668b8b7c801f 0x6140fe86e10ae9 0x252c32c87490f6a) (w 0x14ec3b085410ed2 0x1174231800f008a 0x1fc1e78459008e 0x3440a0805900ee))) (q (q (w 0x252c185418586e6 0x339c0078bb9030a 0xf3c22c80470ed2 0x50403b804500fe) (w 0x3e06883730012 0x1241b98eab0a75 0x4b2022c00f0086 0x11e32580bd1386)) (q (w 0x11426880a5066d 0x126068800f021a 0x14ac359854506c1 0x33e43d3861d1902) (w 0x2d462c87b30f6a 0x1de6f286fb017a 0x150415c831f0be9 0x1e9c64082a50f72))))) (q (q (q (q (w 0x31643d98cf91d2e 0x3cbc313810101b2 0x3c0868de50df6 0xb9a03fc04501a2) (w 0x5cc30e84f51cba 0x3a2c3e387c31cbe 0x1fc05987710283 0x4b400880770ed2)) (q (w 0x190433e864b0dda 0x11041cb80491cb2 0x1144a580d90066 0x1de068800f021a) (w 0x1af418b80111be1 0x7dc3b48617134e 0x8fc10e81cb0d8e 0x3964335887f014a))) (q (q (w 0x5cc74586531aea 0x1e6c3c9879f0366 0x134422087910f3a 0x2f40ec876480ff) (w 0x36403f87630ed2 0x252c083803301a2 0x3c08680450092 0x7de110826a830b)) (q (w 0x1f1403581730282 0x19fc0ec8b6d0f86 0x7f632086ed1e5e 0x1e240f982c30781) (w 0x49c0a08c410f8a 0x100c0fe80b30172 0x19bc31386ed030a 0x1dcc0248f2f0c82)))) (q (q (q (w 0x252c03f80770ec6 0x3440198397008a 0x41c086810101b2 0x4040a24045801e) (w 0x3782024c00f020e 0x41c0808049076e 0x41c3b04049801e 0x11c33e4077801e)) (q (w 0x1da406c885f1cb2 0x10c1b980450e52 0x1dc02480d1001e 0x3c735800a801f) (w 0x10a421284808087 0x1adc52888390d4e 0x1164d286d90bf2 0x7a2023c3e708b5))) (q (q (w 0x324a024c1f900c6 0x12cc3b340778e7a 0x17342bf826680ff 0x13642b940d18502) (w 0x4064d2887f0e16 0x185a086c1c516fd 0x373c57482cf050e 0x5064d2868f1646)) (q (w 0x1d020c2c9250ef1 0xd745c441f39862 0x149c26c8ba283fb 0x187c33687211a6e) (w 0x1bf416082bb05e2 0x179c2a942678bf2 0x17dc26c83fd1902 0x195414285ab0b96))))))) (q (q (q (q (q (q (w 0x25c30789490e02 0x2694397884d1aea 0xa8a161c5f90dfa 0x19f218fc2a1007a) (w 0x17a219bc82504be 0x1462163c2c71802 0x2c5a1aec8ff19fe 0x52c3c94361899e)) (q (w 0xf060a587a486e7 0x189c66d82f30541 0x87c3208f2f0c42 0x86e10d8d36879f) (w 0x11662348d1710e9 0x36b405d80b51721 0x29e4226812d08ce 0x119e72c864b14a2))) (q (q (w 0x154e1888f011cb1 0x1274121833f195d 0x1a3c36c870f05fe 0x16ae7778dea8aff) (w 0x17a6283889116c5 0x17de7778b1d1bd9 0x9562fb82550b55 0x17de4b1889714c1)) (q (w 0x22940338d110b91 0x1bcc2e545c98c96 0x19ee16e89ca8cb3 0x2942353c4630c0d) (w 0x396435c839d0702 0x15d40e7857e8d67 0x11142c746bd8aee 0x352c23c8a78888b)))) (q (q (q (w 0x11e672c864b00ce 0x1902370c17304d1 0x210c3bc46fd8c42 0x1d061dc87668e53) (w 0x189c15183a311d1 0x133c58643a39e5e 0x210e0e4854e903b 0x3ab2439c4f112c9)) (q (w 0xfcc21043eb87d6 0x225e1c8808a9123 0x16fa4e9c14d009d 0x39f43f949ef89a2) (w 0xdce1b987c093f3 0x17621e0c3c10ff5 0x142082c0c5020a 0xb0439845d98846))) (q (q (w 0x285e79c881493f7 0x290648982f31d09 0x172a11bc237056d 0x51c75c4a559b3a) (w 0x6fc30b4a639bae 0xa5c0fa87dd0cd6 0x331457482c1057a 0xdba538c21d042a)) (q (w 0x331415c8b731b16 0x99402e8a7109ae 0x3ec17689d3182a 0x1e40aa80c9027a) (w 0xde237ec6fd02e6 0x15540e0853b077e 0x18243b94a71811e 0x176c2118a738eda))))) (q (q (q (q (w 0x225a542c27b13a6 0x14640d288d1033e 0x9ec4e9836f150a 0xbc477d8770833f) (w 0x340cf8a710746 0x19bc13f84d701b2 0xbb45df86fd1e5e 0x32409e80fb05d6)) (q (w 0x67e005807902aa 0x9fc0cf81570745 0x3645df800d0dfa 0x1e40aa80c9027a) (w 0x67e17687630016 0x112c272835305c9 0x281420f83d10612 0x1bb472c86d10192))) (q (q (w 0xae464e41a58c82 0x33cc1ac8d7518fa 0xb9453c87f485cb 0x3644e9840b0896) (w 0x2c2c2118e590da2 0x55409e80fb177e 0xcc421083d100f2 0x29e43f242e58192)) (q (w 0x274c585842305ca 0x554064813d01f6 0x1744b342e580f2 0x6cc4cf8d75100a) (w 0x1f9c3fe8eb31d16 0x274c17287f30fa6 0x55409e80d901f6 0xb960648079177e)))) (q (q (q (w 0x17d45b9855506dd 0x59c0c383a30572 0x274c02e85b71682 0x2f744f9440b801a) (w 0x102c63284d30352 0x1fcc3f38eb3100a 0x2244012440b93a6 0xbb4172840b0662)) (q (w 0x4f406c80fb033e 0x32403c8bbf02aa 0xbb43b182eb0016 0xb962ad8a0e833f) (w 0x1f1472c835907a5 0x2244210802707a2 0xcc63df80c90662 0x1c2444e8d8b0f8d))) (q (q (w 0x4444e9841f0846 0xdbc129892c87a7 0x225c0f783bf034a 0x1efc4e98413060e) (w 0x55409e80d901f6 0x5cc0648079177e 0x7c17687a70f86 0x1cf4272401f864e)) (q (w 0xc2400f8b17098a 0x1f0c0b987bf07a6 0x3ec5df87bb0662 0x554064813d01b2) (w 0x7e17687a700f2 0xc2470c8ca513e5 0x5cc00f889109a6 0x1f043dd83310f86)))))) (q (q (q (q (q (w 0x36407d819f0f4e 0x1e40648bbf027a 0xbac17681550016 0xde45f18056803f) (w 0x31046c5813880af 0x3cbc337805713e6 0x23cc4ba84d30142 0x554082800705da)) (q (w 0x147403e805901ee 0x217454e4057818a 0xae40b4811b1a46 0x19bc0fd890703d6) (w 0x4144e987731e5e 0x147402c80f702aa 0x15c6c580a1018a 0x29ca02bc2eb003e))) (q (q (w 0x15c20d84231b16 0x7e00f80c513a6 0x39da02bc1550bf9 0xae4026407986a2) (w 0x14c4e98e3500fb 0xbb40aa800901f2 0x58c10680308143 0x2d1c0ce899c8063)) (q (w 0x1e404582e303ae 0x362c0188e350142 0x1d407c805300ae 0xbac00f80050012) (w 0x22aa00fc15505da 0xdc4a440319a42 0x2694347887f136e 0x3cba029cf2f0cde)))) (q (q (q (w 0x1d60fd805795e2 0x35ec0d5825d0541 0xbcc59c81bf0c2e 0x19bc17b827f04fa) (w 0x27c4552847880f3 0xc72045c9a50db2 0x31623b80a19b5a 0x32632a869b0635)) (q (w 0x19f207bcb1d1879 0x5417340f981ca 0xfc29541058026 0x87c135411b807a) (w 0x6760c88ae682ab 0x67e4338ea311fd 0x370413582130b01 0x2e743f741a582e6))) (q (q (w 0x83635387c883af 0x1c3a171c2bd0cb5 0x123c3c24327857a 0xd462678ebc8663) (w 0x1e8c40a87330fb5 0x10321e9c7ef1016 0x20bc31086c501a2 0x102e420839e81a3)) (q (w 0x14765138a790fa1 0x147628e8a790fe5 0x1efa2c0c4ad0c1d 0x1f922dbc21f07b6) (w 0x2f6409645fd9066 0x1b4432588e71762 0x3440eb469b9cb2 0x211460a41d78d8a))))) (q (q (q (q (w 0x552353c4f10b9e 0x2d3c53c4155817a 0x239c5238dac8dfb 0x12b2399ca79103e) (w 0x12b672c87330da2 0x160239ec3031a3d 0x22b441680b50176 0x20a43d1880b07b6)) (q (w 0x10a42158b4f1bfa 0x1a7c3df45818ed2 0x1a7e3cb87f10e9e 0x37e43998e9f16bd) (w 0x396436887af0f4e 0x1afc40f85fc905b 0x3964325882d017a 0xb040a4482d8ed2))) (q (q (w 0xcce18283328293 0x10ac40180a70fb5 0x2eac5be451d8a3a 0x21060f888709067) (w 0x7aa422cb231799 0x82a42ec1ed1d4a 0x31d454f85bb02c6 0x22462aa8aed1e7a)) (q (w 0xb7c3878e0302cd 0xb7644882b905ba 0x11e216fc0eb0ec9 0x2a943e587a71a22) (w 0x13f223cce59114a 0x1edc4058a791a96 0x13f672c864b00ce 0x1ee232cc2cf0cb1)))) (q (q (q (w 0x29444fe84690b92 0x1fea2e4ce590cfa 0x1f2a44bc7af1d82 0x12cc43a85fd088a) (w 0x1c472c86b90c96 0x1cd457f83c0888b 0x187437584c9131a 0xd6c05d84630d9a)) (q (w 0x152c43783e31b06 0x1da41b980f107b6 0x23f426b844513a6 0x1b1c32581211bca) (w 0x117c0bc435b9cb2 0x1974280859f0576 0x184c37b86a3179a 0x7d400b861d0c1e))) (q (q (w 0xd9400c8e2288bf 0xa746bb86a90c36 0x117c49e859f83da 0x39c07181f503e2) (w 0x1acc25989ad136e 0x1cdc3df87ef1a22 0x19bc038835b0fca 0x192c35c88a50d32)) (q (w 0x379472c8f2f0e32 0xe5c2b684d70242 0x11e623c87c086b7 0x19541ac8dd50c1d) (w 0x396432580670f66 0x13f42328d110116 0x19f44528aa514a2 0x3964325812d00da)))))))) (q (q (q (q (q (q (q (w 0x13f633d816688cb 0xe5c1a88bad0d99 0xd4609089d30ed2 0x2e3c5dc88951895) (w 0x265c47482130352 0x2eb436684cf0582 0x379434283510782 0x274c3b4837301d6)) (q (w 0xd6c1cb8121088a 0x18143b143518ed6 0x111607584b286b7 0xf1c4fb46558eca) (w 0x1dac1a886550d53 0x1816302883e86a3 0x1d2a32ac763043e 0x16425b483f8772))) (q (q (w 0x2d44f28bb0896f 0x1ac4c28769175e 0x1b44058805900ca 0x3ac72c89f116be) (w 0x1f6c1a087a890df 0x6240db8dc290eb 0x319460a80b9057a 0x27c45af85f7106a)) (q (w 0x1f6c3ea87a91c0a 0x19fc09087bb10ee 0x29e43b641b79e5e 0x17643b445f78846) (w 0x1ea476087dc8bb3 0x1f3244ec7bb0fb6 0x22ae3e587df0976 0x12de4f884b716bd)))) (q (q (q (w 0x16ea1a8c3510ecd 0x2aa454e85f30cf6 0x234647888148cf7 0x24ca496c9c513c5) (w 0x252c1a84967850e 0x267609082ee86a3 0x267e3e08b4f1a31 0x2d9421181690d4d)) (q (w 0x1f92353c0511812 0x1f1a157c7ef055e 0x1f2c4f2c7c11092 0x2816222876693fb) (w 0x22e045843114f1 0x2e12513c3510ee5 0x4a403a415b82b6 0x1f1c523c4b317a2))) (q (q (w 0x29ce1a88a718f76 0x182c34786431b5d 0x1dac5028a72950f 0x26143998768940b) (w 0x29ce058805900ca 0x2a362118051169d 0x135c5af8a7313e1 0x2a663fc8a73872e)) (q (w 0xaf454fc1b30cb5 0x182c0fd886f050a 0x3cbc34c866f10da 0x21be12d839709ae) (w 0x108c21580510ed1 0x2a6443787729547 0x2a663b28a0506a2 0xd443f588490fdd))))) (q (q (q (q (w 0x32f254cca990fca 0x2ade0908b5f076e 0xafc3ad815b0f19 0x1a64305805f0572) (w 0x21bc7978b5f11a2 0x28143b28a990ee6 0x1f02437c76b06a2 0x108c25b88d194f2)) (q (w 0xe5c26b882d00a2 0x234225bc86f140a 0x176453c482d951a 0x12dc3f787e50e1a) (w 0x372c30244b7940a 0x1f2c3db80eb043e 0x176448287a68bb3 0x181643784b7144e))) (q (q (w 0x3ac32a8e750bb1 0x1dac25b886f0c0a 0x176605e8a40896f 0x13244c683d50905) (w 0x183c30e86d30dd6 0x5421380c88907 0x340474a81310676 0xe0479788611a3a)) (q (w 0xf6c72c86d10896 0x10424140c9975e 0x2ec05a81e910f6 0x1ddc0fd80c9024e) (w 0x19bc368844b0702 0x52c7978e59175e 0x1d9407583db0286 0x12dc4e98769144e)))) (q (q (q (w 0x15da020c76b09ae 0x34143ad40c98afe 0xafc40a878d02b6 0xa92098c2b90582) (w 0x182c3478683128a 0x4c6075880b0262 0x56e3e588490f81 0x183c473870115ed)) (q (w 0x7ec3fc85750cb6 0x241c15e8d7f0486 0x1c2c797866f0d32 0x1da405a8967134a) (w 0x1ac03280b1004a 0x2d7c4f88243057a 0x135c0ad8d7f120e 0xaec000415b84b6))) (q (q (w 0x7ec43f819d057a 0x2514305886d1446 0x3cbc34c866f0c4e 0x112e12d84d71016) (w 0x2c44c28e270ed1 0xa1414382bd00b2 0x273c035806513e2 0x120e6bf890703f6)) (q (w 0x1dcc0ad882d0896 0x56e502804106a2 0x4c2225cab70f8d 0x66c22587650906) (w 0x2814020835102b6 0x1eac53c41318ed6 0x24143e3415b8f5e 0x120e38688de8897)))))) (q (q (q (q (q (w 0x4c6098820f144d 0x28ca25bc70d0ed1 0x6a42778bb9112a 0x19bc0f581e902d2) (w 0x1fdc0fd80711e5e 0x4840cd84cf0c22 0x1d9a2bfc14b13a6 0x3ac2bf8771175a)) (q (w 0x274c3b483510eca 0x15fe3b581310082 0x104090819b0e2d 0x13fc4b246058262) (w 0x193415e82bb0002 0x7ec0d98b9b1aea 0x3c43fb85fd0d9a 0x4841a884d706e6))) (q (q (w 0x96c098814b0082 0xedc4fb40018c0a 0x15fc09880010083 0x251c03283928003) (w 0x1a6433f8d130026 0x237c5b68f2f097e 0x4841b987f70bfa 0x1da43b180bd0296)) (q (w 0x26bc4fb439393a6 0xd4409880010726 0x365c544839c8003 0x1f043a584b300c2) (w 0x18672c86b90f76 0x39c071845f0b3d 0x19bc2268e590d72 0x12cc0f881f51e5e)))) (q (q (q (w 0x1d6c098cd110d66 0x273c0fc87510e9a 0x1b6438c8061184a 0x135c09089a51bca) (w 0x15b4000851f0882 0xe4e23b84bc86a3 0x13fe5c98115060d 0x1dfc485847b0e61)) (q (w 0x34bc2fd457f8f9a 0x1f345918bd30a9e 0x7bc0fa81f109fe 0x344470d8af10d66) (w 0x4843dd87cb0f82 0x3cbc34c856d0a3e 0x2f2a2cfc9a50db2 0xa242d2821919aa))) (q (q (w 0x20540fa81f1165e 0x1e3416e8071139e 0x1f6c25980d901ba 0x1cbc797869904b6) (w 0x17ee6f28719134a 0x31ea302c1e111d1 0x4c43ee46559726 0x1792098c9a50db2)) (q (w 0x167459187310c9e 0x7d40f881310582 0x3cbc3378699136e 0x2492098c9a50e5e) (w 0x1ac3ee8d3f108a 0x37a42f2464f80e2 0xb042ce8b230e62 0x4c40fa81f10ff6))))) (q (q (q (q (w 0x19bc34c864f136e 0x4c64d2872f1e5e 0x1f7416086051249 0x195409884b3025a) (w 0x218438c859f0bf6 0x135c1a88f2f1bca 0x15b428f80010882 0x20d43dc4351933a)) (q (w 0x354c3ad459f924a 0x379438c81308bf7 0x28e46a641318966 0x10c416686588c0b) (w 0x26944558cc50e4a 0x1f2c3e6859d0fbe 0x19bc1178d7a8cab 0x3cbc662871304c2))) (q (q (w 0x205410f82c117a2 0xd444fe422f8f6e 0x32638580c88cb3 0x203c26b82bd134a) (w 0x120406e8c008cb7 0xcfc1fe838510c6 0x22942bb8a49093a 0x1a5434b8683122e)) (q (w 0x196c30589190d1e 0x203c2ee851f0882 0x1dca24ec80f03f6 0x424e884906a2) (w 0x12763b3865906a2 0x1aec0b48edf09d9 0x293c57888f509e2 0x203c40a81fb0582)))) (q (q (q (w 0x2124098465b80e2 0x205232dc4d70cb6 0x196a369c80f10a2 0xd44000851f0882) (w 0x12763b3849d0cb2 0x1eba32cca470fed 0x19643e8465b920a 0xd461a8849d0cb3)) (q (w 0x2bc41a986bb13d5 0x31aa24ec1fb1346 0x1b5418388458a12 0xd4400083e5099e) (w 0x2f1c1c98dac87cb 0x269433e806d0db2 0x203a431c44d14f2 0x12da24ec071093a))) (q (q (w 0x133c4f38345187a 0xf9c518486f8002 0x424e886f096e 0xd461f28351099e) (w 0xc9e34783270191 0x2ec69f82851799 0x2f4425989cf198a 0xd443b643e580e2)) (q (w 0x310c4a78b4486a3 0x9c0578275147e 0x1d9a13ac4cf004a 0x12764a5835186a2) (w 0x1e346058ac91589 0x7ec03a88eb00b2 0x203c3e5800f06e2 0x12741a880010ff2))))))) (q (q (q (q (w 0x23ae424877290df 0x1e12437c49d10de 0xafc6058ac9158a 0x1fdc03a890700b2) (w 0xdc424e886f0f82 0x12760008351001e 0xfd2068c0bd01a1 0xd460008351093a)) (q (w 0x21be538849d9356 0x23d60388139139d 0x12763b3886f093a 0x133c4f38ed718d5) (w 0x28c248cc27510df 0x259e2678a75089e 0x329c13981611959 0xdac0bf832d15b2))) (q (q (w 0x2d2413a89f30016 0xed40d14273899e 0x2e2c429801d1cd6 0x68e45d804302fe) (w 0x1d8c3ef80bd03b1 0x215c02c81a30af2 0x3641da896f074e 0x11741d783b7065e)) (q (w 0x5343b488bb0086 0x41a8849d06e2 0xd461608b3284eb 0xebe090871704e9) (w 0x1c42a081fb0d69 0x1d9c549896106a6 0x122435489d30ee6 0x9d41d781210e0a)))) (q (q (q (w 0x86466c449d8002 0x1c942ce858507aa 0x1ad6320871b134a 0x1c40d481fb03d1) (w 0x150435a84c50a6e 0x1cbc3378aef0bca 0x1cc44d28f2f0d1e 0x1de43b982c10b3a)) (q (w 0xebc35487690eee 0x1d943b3827513a6 0x7643a5449d893a 0x1d8c1db80d9017a) (w 0x12741b881a308ba 0x12240a389d30ed2 0x9d41d781210e0a 0x246413941a38002))) (q (w 0xc245f48d1283b3 0x298c3208d010c42 0x1da46768763099e 0x7641b083d113a6) (w 0x122455a8c670d52 0x48413a83af0e0a 0xebc4d781a30002 0xd1c3af119a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019715812147231),(1,220453289410566),(7,14698537099),(14,14161666199),(15,1008924524702572689),(16,9150666024536668110878),(17,127008760782983),(18,1058472920454709362),(19,1058472920454586482),(20,481941788937347086),(23,13577348635934797389872),(24,579423646275164632415037816858),(26,247724370401951767),(32,123708949930015),(33,1058466873409659014),(34,2515258978424469526963627099414556),(35,990912328974418034),(36,166031557738513),(37,1035928528602734689),(38,1117024661197520928),(39,1835041),(40,127008090284239),(41,2089234281818564469141735863443474),(42,4612167936026800963615),(43,26390426804238),(45,5111707018197713083905043075424278),(46,995415378846400626),(48,554663333889370571169878769695),(51,10551947481160811274251),(58,62124554706958),(59,517972787999858726),(60,1072150977612830373816752676882),(62,1117024661668282400),(63,113251845398554),(64,132506923581645),(67,1121523315238363340),(68,1121528813870309583),(69,299610809315850919508059619359),(71,139104395567159),(78,8117414168128933568652),(80,15054128484547981574176),(81,120960977133715),(82,8338914727845095194738),(83,282281462117727569246406565910),(86,950359589014364275),(87,1017933926738837618),(97,3173083187703512645638),(98,123323420671523353321463840),(100,1020098864315165366542005534752),(101,9298276019114752237646),(104,127243907144467899847467039),(105,117659959279767),(106,6288161063098064325695458599387167),(107,13577312604388663763017),(111,50033080918045),(112,65893320177534707198853134),(118,6510305313),(119,66499000275189672045895722),(120,1117015863494377505),(122,27202970889757340920266758),(123,9187519000632232607858),(124,409845160357314579),(127,1080990366620844071),(128,4169450606049607680042),(130,517972787932028935),(132,1117019163707097185),(134,282267558142474281625288245266),(135,837756402579759239),(137,9150580471538992431218),(138,1139543212648112304),(140,9335174026812032729202),(141,58830448975883),(142,1032479775902164654429017956383),(143,981902925864427635),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,23021148751836733640543863891166125663255666098207),(153,9298240006267967594703),(154,1080990366620327975),(155,50583642456090),(156,1966129),(160,1747465383017054240),(162,123155906789409),(164,37783359595007339110293536),(166,1843415),(167,15033565217),(170,93695994163116321102151711),(171,16911933499),(172,911200342474686613275548295225),(173,9150593984536427020320),(175,222104838832168),(189,1044962120432017577),(192,9150666037732418633760),(193,126456253825191),(194,138542424916000),(198,1441220604195110944),(199,891425031574052344718489616454),(205,1058472921126355058),(206,166030081343529),(207,9335174024612539990130),(209,1117021915707818015),(210,886458763679773548575596142614),(211,100948663637102303597707278),(219,337598992326523045658965520909663547424799),(221,1085496717980688557),(222,43433930784799),(223,213860313350159),(233,4464621029226963460152),(234,23878351220444054044270614),(235,1042420474522404676952757035030),(237,1139547609687761010),(238,138554573168781),(249,1080966175754780784),(251,11437499269896189689875),(254,13355924648407215857675),(259,16980353057),(260,777520040665260331767880409137),(262,9334597490184164933664),(263,136351656583200),(264,1139531115805270173),(269,37480943641132247355310118),(276,34456525938062699905761286),(277,9187518998982025461928),(278,102816485367922),(279,5111781293390259024451766847799327),(280,100617327632498),(281,102816350888050),(283,465521978768795551508016021619),(284,792357796619918102712984354848),(290,1139543212648104124),(291,123617277250579845555224608),(296,1139547609688113333),(297,76473745650164371560136818),(298,9187564043225575891120),(299,104576326557677776622018591),(300,1035927979517337616),(307,4192704811769860604822781497773401088194838567),(310,827030392408698226813874462737),(311,15099756575),(315,9187518998982226788520),(324,4427475312559356477480),(325,9335174029561080242357),(328,136355549462560),(329,175925618802705),(335,1072173342002614473207792746519),(339,94909974516707936260407322),(342,1139539913039519931),(343,106394622720074096650674208),(353,34346637824825010574787089186152118293740663160838),(354,11585118260682304167978),(355,114859537981668596111482906),(360,13356510121307381817403),(361,37478951172067865624117276),(363,287),(364,76473745609623726764548210),(366,6490997545790706143305672766152736),(367,102260688543771),(369,6125540258509114407266811015200810),(370,9335174026811630264434),(371,517972787932479526),(380,175925887434800),(381,175925887434784),(382,117279825469335655615528992),(383,175925618933792),(385,222656742391880),(389,4868347825001033401583770371022880),(390,32038784983802034270830602),(398,193520556769312),(399,1414163272303001611),(403,1020098864315165366542743765024),(406,1058472919313989746),(408,9335061429124296605724),(409,963883583713894534),(410,1139547608681250930),(411,18136064266755552825303066),(412,1139543212646965297),(416,96723400707168341942788128),(418,1058472920589369458),(419,9335174016915689930866),(422,1117005966950203407),(423,1121530462667980984),(424,14020088512500852293691),(429,123707272192023),(430,626472924366146531821647741042),(432,71032915243979706371031154),(433,9187523502580646174871),(438,70730278001252016575266930),(439,9150666050928169631776),(441,1008908581716049953),(446,1085496717980950728),(453,1067473522573025395),(457,1585335794821341216),(458,86867257516055),(461,183623744045126),(462,183623744045070),(463,1585320401323098144),(464,589421237993840665280265473181736889491474),(465,2213875031462415384582),(466,34760565164878382554742790),(468,1139547610023583904),(469,132506655056079),(480,1135030262003892257),(481,1139534415279677585),(484,1558296054712582170),(487,4243016879570600337430),(489,5111781309109910651151394085429335),(490,517967839459205205),(491,4612231017211802509372),(492,1843249),(497,12765561280206010277919),(498,36573216132628717867630623),(499,120410953375858),(501,1098996516981465202),(502,120410684416114),(504,8671010155020405497970),(505,119860928594035),(506,8671010166567828144242),(507,8671010164368804855922),(509,921139219441970303187357696050),(512,9335110967620418527346),(517,1292586425544015904),(518,1540279456911474710),(519,1540279456911376406),(520,1540278906820018198),(522,16174931984),(523,76473745654661374050680946),(526,61484056442545548688442607980019204146),(537,14943222809884497272850),(545,59485386977857125768418501220448157702),(546,409871000759697439),(547,1843286),(548,471006293541859169428238257925715126272006),(549,8855274891435621933088),(550,17594266599438),(551,995413179554685074),(552,940931153109499728501596971040),(556,37782510941167465194053646),(559,11053888577627318408914105236836758158944948600842),(562,41210814403819140659564535569700872218),(563,3579078225696647274510),(565,307043285476256632853909372977),(566,1139534415279685789),(567,563013732679770189),(568,563012631691485213),(570,1837521980522823709),(572,41210611589652314130810148616587698199),(574,1441288232414609440),(575,32946770778245046251094044),(576,37480131907821365445066780),(577,74961665777173689184755744),(585,2066251526631850164238),(587,3579082729847909646368),(588,139104395829436),(589,9335038905074752634913),(592,53332421115933),(593,1585335794821423189),(594,37783138157505163081015310),(595,53330340937759),(596,846816880043695580120248672326),(597,1139534415481421978),(598,19109822909804844224770099352256643103),(599,12322888959833657655327),(600,123623216985036756824997898),(601,43432857034778),(603,117655865139232),(604,193520556802136),(605,563016481593032760),(606,193520556802080),(607,30790016974870),(608,391843406298734606),(615,129208120270962),(617,15436898419),(618,15705333875),(623,113652235457531251960594505),(627,1040445322906222615),(631,71032915262005098922950770),(638,9335137978769936285853),(639,76473708761182572748603507),(649,9335174030110903435433),(650,1085494518957547689),(651,76473745578097979281449074),(652,8855486620552029077654),(653,26599578134303431016497166),(654,337598327834219589059138279401768351948822),(656,63473070155292609173970966),(661,58830449360938),(664,616528899539132577154924429334),(670,8855274910680699306016),(677,856757880895007686586643243027),(679,33853944816841031007174696),(681,463918595677175822),(683,34457595853725325345423391),(684,9187564045425672847533),(687,8670987640872774353051),(689,508966138500579360),(690,1139541011611418792),(691,2213861508018545573910),(692,16175079502),(695,1139534415279669281),(696,202317723697256),(697,1657386792527921200),(698,202317723697200),(699,202317723664432),(700,2066251526631850197006),(701,9335174030111171895410),(702,9335169526510470766707),(703,76169189527145128001282106),(704,31608162251443157933511146419649506518672821919776),(709,134705409843314),(710,134705409581170),(711,66526963793952),(712,124808731189362),(713,6491118865425528899629159358398478),(714,134155586650226),(715,134154512908402),(716,6368825186185023938097789209231366),(719,9297978734806208741408),(721,20771520163811004558456401839370944518),(725,9187577559523090161840),(726,1414162721943052317),(728,1666466566462398514),(729,139104933027954),(730,14943150779228091572246),(731,65893319875754501448589363),(733,136355884990579),(734,138554908246131),(735,1135043460707532914),(737,1062978720179241074),(739,911161652310523861016974524473),(740,343045836467974851647948093761057403953178),(741,1693419988130267192),(742,1693419988130136120),(743,1693419987324829752),(748,34759827313132031034253338),(753,1711436585663037532),(754,1711436585663037500),(755,1711436585662906428),(756,76171514199764861501964403),(757,69520835506141546326319119),(758,1008908581581832225),(763,15034163232),(764,424),(765,1116971880478408735),(766,8265123232001669980187),(767,563003285641101341),(768,68726725247035),(769,9335174024612942643314),(770,76473450479741741410123921),(771,9335043359741414146080),(772,62128917250080),(773,175929444237344),(774,69953138594112420575669741950050074664),(775,213856219643910),(776,1008919576832491553),(777,216055242899462),(778,218254266155014),(779,213308745809960),(780,34456636623030742931537938),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,3449143),(785,508966138030817312),(786,1139547609016713330),(787,3547451),(788,183623744012302),(789,8670956121173276180594),(790,119850727104539),(791,3186959),(792,23575160390722379587903498),(793,18136064199188913963876374),(794,71946777681972486200700469567958466566),(795,3186967),(796,792357796619945124310748626976),(797,3186971),(798,8523382168583600005267),(799,3318043),(800,420),(801,3383583),(805,3514655),(806,265735470309449754),(807,6490995057212478455270882060492815),(808,911198831170329092483483123760),(809,32438948806682),(810,343045835697154134777402043597934979063840),(811,3187043),(812,8855446074953256140831),(813,8264961066682098122784),(815,3186987),(816,846853145309220565352855535686),(819,3350827),(820,3383599),(821,56628540162062),(822,558506282278354993),(823,3547439),(824,3186995),(827,3383607),(828,5050894460773731803735194545209366),(829,5132063720829662211350192033341555),(830,17594266632214),(831,3547447),(832,8633787858466026315806),(833,3383611),(834,3416379),(835,15790683175510759129103),(836,1612345298024710199),(837,37478951172067315868303388),(838,1441220604195176496),(844,3547457),(845,156547503022194906266844678020992598163462),(846,195168951697480),(847,76170370253894177145102426),(848,1058466873409683661),(849,224306009833544),(850,3318087),(851,4685796232328693161147684136353847),(852,132506250911775),(854,181974812164168),(855,269898132273184108093777444874),(856,3318099),(857,436892599731879950),(859,3481935),(860,3514703),(862,8357263916845346266568619284889632),(863,10551929453568162258970),(864,76171477279255116050219122),(865,3383639),(866,3449175),(867,3514711),(869,616566985867709923647262515232),(870,1053965468711075873),(871,1896141890718720050),(872,3514715),(873,9298276037806650777632),(874,1085496717980950733),(875,1062974317032202355),(878,542278793642921171429886263318),(879,8670983145520625279090),(880,1396172513092231190),(881,1058466323049701515),(883,3579064710499651502097),(886,3449191),(887,3481959),(889,33853797224871843798065196),(892,9187519004478375624876),(893,3416427),(894,74961665921324612059611168),(895,37782879903088132489469969),(897,284752203117718200870749945862),(898,10604478497),(900,563003285842886688),(902,66526963752992),(903,175925887369248),(904,139104060407989),(905,68723436568618),(907,15033679905),(908,3416435),(909,3449203),(910,503677388511116232134092336718140674596908),(913,396364600662482975),(915,20771641892937597656682705808196436000),(916,138546049278000),(917,74962256262186366174445600),(918,1824024375511933004),(920,563016481593065532),(921,2332729673507765141262236626706442),(922,63779392733266),(923,1008926173902356513),(924,886437612163849164542370693178),(925,544999334170386520),(926,35364179619045444489150503),(927,4243215057748501389391),(928,16174424142),(940,8707921659766498492554),(954,1121525515335147634),(958,708169410360627974136431861792),(976,76473708761182573218447475),(981,9150593984536427307062),(990,8265105217604838694970),(996,53332488683552),(1004,113652604392412726822764577),(1007,1116994974383554617),(1008,9150666047630171045977),(1009,9298276029016866521177),(1014,1058470167649075334),(1024,846820508149126327687409426454),(1028,91584174453979592094113806),(1033,8855473096552094556231),(1035,940910601039015841510602686524),(1036,12322888965331752706122),(1037,1777868),(1038,8671014676762847412338),(1039,2332729673507765141262236626706454),(1040,8338914710249687531634),(1041,9150621011627119288416),(1042,32989308665882),(1043,10551947470165694996502),(1044,708176663915671796788658708502),(1045,770202407363797126),(1046,74961924220789191111819296),(1047,3449209),(1048,14831853600),(1049,26296202859673312393682958),(1050,66524144861216),(1051,1058473471284658290),(1052,193520556769311),(1053,13872496542763753201752),(1054,8486484160886587252763),(1055,1085481322132488208),(1056,1072090530620873365907384385568),(1057,33853944816841031007166504),(1058,8892371099301103386825),(1059,9187577548518980026400),(1060,66528037576736),(1061,37783396411922744837668895),(1062,58827899101234),(1063,136354475982937),(1064,68727060520992),(1065,1058466873409683663),(1066,136355549880488),(1068,1777867),(1069,111834973357709642949214290),(1070,11142914413086481104910),(1071,1695889),(1072,3547423),(1073,309514329482560009116032688150),(1074,37480722275684918531293224),(1075,1139547609688113266),(1076,1360143716006101034),(1077,623994323982922511494460604430),(1078,175929444204576),(1079,76473229100791863598235762),(1080,1072090530620873365907048841248),(1081,15637291056),(1082,6490997545790706143291930548224032),(1083,8043708259925788049435),(1084,15053047625036465766440),(1085,1360145915297792014),(1086,123155906691105),(1087,3221569574),(1088,282266651374322594358569009170),(1089,215419400520867039493761458186),(1090,100613435039841),(1091,842271545871089778),(1092,34456378341592113233592338),(1093,1396182408629731366),(1094,3758358545),(1095,14430052502),(1096,76473708761182570668073075),(1097,14351958734951286005783),(1098,129207784546474),(1099,792357795734240164254402961440),(1100,220455571390504),(1101,1013430877135569050),(1102,792357796619792001923417751584),(1103,37783211944482009621430304),(1104,503638508511097502809358146676074482122792),(1105,1035951071812124711),(1106,3514721),(1107,508960090112852000),(1108,4612122917622981722144),(1109,76171477058551791911370810),(1110,29319845736439718850330655),(1111,120407060603014),(1112,3383643),(1113,32340942624702301068320786),(1114,11621714496409299034126),(1115,8264992611671437213754),(1116,3099395317540793450536),(1118,15772262570),(1119,139103322218696),(1120,1139531116141191322),(1121,986407080079966322),(1122,3481903),(1123,508937546768842766),(1124,8523413693780991590534),(1125,8855491060922825105507),(1126,1843407),(1127,8080642278820318175346),(1128,1008908577018429472),(1129,103372345069028722682322966),(1130,111834161457776018038775858),(1131,100954161428932486692036622),(1132,56628540211214),(1133,139103053766856),(1134,3416445),(1135,1117015865104793657),(1136,9335174015815440072885),(1137,1139547609419415666),(1138,1058470171944542378),(1139,53332421484576),(1140,32989308600346),(1141,131949516300320),(1142,986407080079843475),(1143,1139547610090455154),(1144,562999985160060959),(1145,8486470661086043594866),(1146,1080907345237901343),(1147,3383631),(1148,66196436693304502038814734),(1149,139104395993309),(1150,3416411),(1151,1139547610493419634),(1152,37783175028475312430604314),(1153,9187460451637516640371),(1154,66528037232672),(1155,7583793184),(1156,15200626076826045120544),(1157,138550948626493),(1158,1035930179346415677),(1159,13208413754460270542886),(1160,8634112177563386011744),(1161,517946946456313882),(1162,8486340030308973068315),(1163,3481969),(1165,8707921659766699933834),(1166,138554573168812),(1167,11585118287070851473434),(1168,517286689366230118061172669833153459150879),(1169,101716705247376),(1170,68723436552224),(1171,1035947773277192231),(1172,66527433523256),(1173,794657),(1174,8523364151436311453834),(1175,544997684231733304),(1176,3357699280767509741582),(1177,1918659564040838266886),(1178,3947837442596651810822),(1179,6862832853051513225232),(1180,164380478373928),(1181,7626810007714714941075601494573086),(1182,1360145915297710094),(1183,1117021357562339383),(1184,16643465271),(1185,2213875027614258954266),(1186,1117021362931564587),(1187,175929444237368),(1188,3800263490556664102922),(1189,1974479),(1190,8671010164365583343730),(1191,129207784136843),(1192,1135039055009390651),(1193,8671005666816961405067),(1194,96723216208173269390852128),(1195,1139543212648317098),(1196,1139544862318485724),(1197,1139531116342493384),(1198,139100906021032),(1199,990912327095312498),(1201,11585073225236054728730),(1202,7584153648),(1203,5111781310923926682496475581268082),(1204,708167596529302829302429630496),(1205,1549697656571709014030),(1206,1058466323049865370),(1207,16107307057),(1208,14020088508102268911676),(1209,7383693401798483610300884095459404),(1210,8486470663288824971398),(1211,8486430074260350001227),(1212,1013428127551529110),(1213,986406529451376754),(1214,1657393389933256752),(1215,9150666053128802877545),(1216,14430077078),(1217,12323560061603440197706),(1218,1040449725315334286),(1219,981886983817388059),(1220,968389382498607239),(1221,1671367),(1223,136904298930380),(1224,1121523864255914168),(1225,264950301456979708518854885394),(1226,1135044010866049139),(1227,11585118278274758623263),(1228,7600896313663080882198),(1229,11142108172536653242382),(1230,12483739679),(1231,7140022266452615480466820164960288),(1232,9335151511563212128460),(1234,413),(1235,17833685210871661313736710),(1236,7969961798984629567622),(1237,1974497),(1238,86446239810705903323439126),(1239,1843345),(1240,16107962424),(1241,123709823721632),(1242,15435489319),(1243,96725207668329622987300878),(1244,986407080079573106),(1245,138555176853619),(1246,1139544861244612796),(1247,136905573990569),(1248,118211594494102),(1249,819734300642762767),(1250,118209782145162),(1251,120410617782426),(1252,7018293135022669957784852675117087),(1253,1139543210299195549),(1254,76473745654669071705899190),(1255,265738768441663502),(1256,563003285842837578),(1257,1761313),(1258,15503794342),(1259,8634067138824709456076),(1260,1441220603993653277),(1261,503678055741790088286143465109240276279323),(1262,9298276025712023183453),(1263,1139531116141150362),(1264,136355549470817),(1265,1040449725517127830),(1266,8855446063959817797664),(1267,1139539913509396685),(1268,1139539913509298381),(1270,1085494518957400233),(1271,9298276034515499106418),(1272,409860003831472150),(1273,1058470170803519626),(1274,1288072926284996630),(1275,9663946783),(1276,1035951070201561121),(1277,563016481593065531),(1278,9150666047628291555360),(1279,70730425516595134570651674),(1280,1058459725509836934),(1281,1080977169931173903),(1283,109412029908202684592807978),(1284,75264635363109005894017224),(1285,4746638510286148794878871739301920),(1286,136901614297260),(1287,1139547610761887858),(1288,1121523315976634537),(1289,1121523315976364201),(1290,1121520564311597170),(1291,1135043461243666545),(1292,8560329705974331457736),(1293,1040455772629557383),(1294,1121530463808970968),(1295,1013430327111688306),(1296,129758143275051),(1297,11585037213481465954335),(1298,1058469622188753101),(1300,1053962165612404779),(1301,9150593985088063078471),(1302,7969961829223347151006),(1303,7464233779847732975262145941504072),(1304,9298276035065322029170),(1306,11437373169657520209951),(1307,8707921672962785788108),(1309,1139544861982859464),(1310,23879015370781403396653070),(1311,98416425255046),(1313,75264155635160452833616006),(1314,13893034119),(1315,62127708831775),(1316,12987016787981905813536),(1317,224858516987944),(1318,26297235985448724523532298),(1320,6510313504),(1321,68312278770055771986509938),(1322,7708246677015855167254775164534840),(1323,1099002568523825266),(1324,4206335084793312657414),(1325,981903480452595827),(1326,3173083196499941277706),(1327,1121523865061081256),(1328,1441218405239021600),(1330,9298280541963484332147),(1331,1855551769913196576),(1332,9187564045425673175154),(1333,1040449725516931207),(1334,270233571908861969),(1335,13208337187767973437495),(1336,8855364999162297057311),(1337,571990864304198780211976994847),(1338,9298240006267967611082),(1339,9298240006267967471818),(1340,6510280736),(1341,8523377665534265466995),(1342,1666466567536140370),(1343,792356586808438597562869219360),(1344,70730278001254218887430259),(1345,9335174018015335997554),(1346,9187559540176308592697),(1347,34155512067352049194631199),(1349,1022604971449958754996294475818),(1351,75264524642109967228846280),(1352,118761685434451),(1353,990912328907702387),(1354,1121528812863586488),(1355,57181517660198),(1357,25994783138088232987738118),(1358,139103053611165),(1359,6125552650300996912119509047181356),(1360,183623744012319),(1361,1040445321497026649),(1362,1585320401255899168),(1363,8670983144970533838963),(1364,1085494518957662409),(1365,4026990640),(1366,1121523315976626377),(1367,8080646800015688802418),(1368,623997044324473768516387455091),(1369,9187491979034602586227),(1372,1139534962686836850),(1374,1771076599854733115406),(1375,9335043406478376927403),(1376,990912328638914717),(1379,1085494518957662412),(1381,1630361895557636173),(1382,198465338834984),(1383,37783175023969513712836634),(1384,3579064684661128249358),(1385,8892371093253520957623),(1386,8670956121169920614514),(1387,1058466873409265803),(1388,127008761258150),(1389,71032915275520298536501362),(1393,28110587807869520008265734),(1394,14430126281),(1396,3758489632),(1397,1099002568590942322),(1399,11806479223655571611689),(1400,1950085029078229006),(1401,9335174016363585175666),(1404,4612231016110881308731),(1405,9335169523759611019379),(1406,626472622134709627167352127603),(1408,1139547610493157490),(1409,1121511768487010418),(1411,121510733349021),(1414,1044962122311057576),(1415,1139544862318362829),(1416,1121523315238314134),(1417,136901546647641),(1420,12618090908207934595091),(1421,1085496717980852429),(1422,136903762043084),(1423,1121523315976560841),(1424,1040450275608289415),(1425,1441220608355901472),(1426,8560329705974532849870),(1427,986406527370879090),(1428,1810649),(1429,9298280541962477576307),(1430,1139539913106604205),(1431,1441220604195176480),(1434,1121528813870399704),(1435,1139547610493149365),(1436,15975146110450277695502),(1437,108208048433055081739894822),(1438,616566986089566322167060824244),(1439,1139543211641249949),(1440,1139539913106366621),(1441,97318256050320),(1442,1049459124130234482),(1444,1017933924591100018),(1445,120410953293938),(1446,4612203994514123972650),(1447,9150593984536695742522),(1448,130306826453197),(1449,986406526230118514),(1450,123159866687693),(1451,66526963794007),(1453,1139534963089514610),(1454,13872496542763081728041),(1455,409860003831472142),(1460,9335038907277064642675),(1461,1062978719843999944),(1462,17044175241230),(1463,986399382491603098),(1464,13651153627726985224245),(1465,1139547609687883890),(1466,9335174000970690699378),(1467,12617969311018801094687),(1468,15089999668771979329568),(1469,13208413748962376736809),(1470,10551929453568162258958),(1472,8043748803866770071667),(1473,1058467421890257069),(1475,17531416866987303042629638),(1478,75263639076759851607670918),(1481,9335169526510470668403),(1483,1121530463137489065),(1484,9335174026812368273522),(1485,58827831918618),(1486,12618090910408166268950),(1488,1441220604194979857),(1490,202317723312173),(1491,1139547609419415733),(1492,1139547611298889960),(1495,517964540790104090),(1496,12765664862997775466522),(1498,1288047087694594065),(1501,63779392602162),(1502,968387732626915470),(1503,968387729405624455),(1504,37783396483989687744757812),(1505,9150638968851158327395),(1506,1823996883291488266),(1507,1842004685268148230),(1508,2515296122368783587787465577086982),(1509,14020966716625668972576),(1510,26038665265),(1511,1824007878944710662),(1512,43432857034774),(1513,27112407089),(1514,127558852591715),(1515,139102986346675),(1516,32039412254177976394047494),(1517,120960977551507),(1519,15638143180),(1520,1441182120080048145),(1522,10551947455322220896270),(1523,1139531116342476954),(1525,1121523865061097589),(1527,1008919579853389968),(1528,931005871798895159290219675704),(1529,1058470170803470504),(1530,14020088509751536082989),(1533,2914918847612801204238),(1535,1040455772025569414),(1537,1085490669390921744),(1538,8523413693780588937350),(1539,1040450824827379878),(1542,127008023085255),(1543,9335169526510873321587),(1544,9335151502766045102236),(1545,1139534415279677597),(1546,11437499272096421175334),(1548,990912328974811250),(1549,75264635318065312367788238),(1550,1121528813870399654),(1551,10994750418568285085706),(1552,30829600828698431701794826),(1553,12987503185538090393632),(1554,113260302041103),(1555,9335174026808475754610),(1556,1657391190910009447),(1557,1058469622188712090),(1558,1585405621930041376),(1559,7600896314770914394139),(1560,8855274911783164182555),(1561,8264843959344266731547),(1563,75264635367604908268863694),(1564,120406858768467),(1565,164378196393990),(1566,8523382169133892862066),(1567,1139544861915750605),(1569,1058473471284396146),(1570,8043748803868984664179),(1571,1139539913509134509),(1572,1139543212648366256),(1574,9335174021863693795442),(1575,1139547610090717298),(1576,183632065585222),(1577,42041298039091981039655947453574930446),(1579,1139547610761625714),(1580,8634112154473641828406),(1581,9335174029561348718773),(1582,1441184320109928477),(1584,7969961829223346978962),(1586,517946396431958042),(1588,2170366398229017461856369264246802),(1589,1044962122311319758),(1590,179773641162792),(1591,1121528814205984944),(1592,66499000698567076326113426),(1593,1139547610761617589),(1594,1139544862318485692),(1595,1139547610761887925),(1597,16174907537),(1598,9298140911124588765262),(1599,1139544861982810317),(1600,1630362445917470779),(1601,9298167939323516395550),(1602,11807033199946923212832),(1604,15053101674829869383732),(1605,136904835915980),(1606,8597218685024632193230),(1607,132506251935759),(1608,76171514199766513923932342),(1610,9335137993614417010803),(1611,1139539913106628796),(1612,1013430325232271517),(1613,927841589400092687),(1614,16980320444),(1615,1013431426891849943),(1616,1058466322848104590),(1617,13872496536165609562167),(1620,9298276032309361516649),(1621,1823999082314743823),(1622,1062978719843827884),(1624,9298240006267967209642),(1625,481941791085092943),(1626,13355924648408021327914),(1627,12987052816778924843040),(1628,103367400792108542871592982),(1629,9150404784419448447030),(1631,66194370657973198062354454),(1632,8080281956762583310425),(1633,1139531115805499549),(1634,4026990624),(1635,37782510941182860168790047),(1636,9187564043223428407410),(1637,1044962121572728967),(1638,16711753912),(1640,120410617364555),(1641,96722330548270654896406560),(1643,8486430102296889712670),(1645,11437499272096421175318),(1646,13577884589029197217822),(1647,626464461073684928479320195186),(1649,15503818918),(1650,1035941176207327271),(1651,8080637785666051260531),(1653,1974350),(1655,9187564043226314096808),(1657,8265123242997524987979),(1658,1346604327673872390),(1659,117659959279639),(1660,1053944579600334891),(1661,131951059501088),(1662,202317723697169),(1663,1139547609419292786),(1664,47834259308566),(1665,27505239328229385457360910),(1667,1117019163639873575),(1668,50031738830877),(1670,9298167939323515895838),(1671,1017931725836279922),(1672,12987052816778052313120),(1673,11437373169657520111647),(1674,747734221765796387574675292166),(1676,12987070831177367224352),(1677,11437373171306787553299),(1678,1288072926217846806),(1680,1008919576832638991),(1682,9187537018878160076914),(1683,819742001720664094),(1684,8855419042361449373723),(1685,1504258906229694478),(1686,34456525915544702910005271),(1687,1824026575072108616),(1688,91284894117785883143143462),(1689,12987070839973862924320),(1690,1837537373954220104),(1691,517973337956999210),(1692,15032655903),(1693,1058470171944542394),(1694,33853944816845430664527921),(1695,1751932692720738310),(1696,1121530463808970936),(1697,1139539912234213546),(1698,1085496717511073962),(1700,463914196288331787),(1701,1751930493697449994),(1703,7261399777570449922909246882938918),(1704,856725235101792191927217176635),(1705,2147737617),(1706,9335174015265684258930),(1707,13872496542763753201720),(1708,24696987756),(1709,9298280541963484373107),(1710,891425031574052344718489354278),(1711,1396182408629731369),(1712,121510397894811),(1713,767614100285683726121861111835),(1714,16624648679264642234662918),(1715,2029376059480547147786),(1716,16624648679265192862998538),(1717,17833574498879822037737478),(1718,8276109519629990815796426610901030),(1720,139104396091592),(1721,61479310120983581885907971940762877992),(1722,58827899101210),(1723,8195009592078595304595239553302568),(1724,222653185146895),(1725,14316033520725496619046),(1726,950361788171845811),(1727,7583760416),(1728,131951059468320),(1729,104576031409769848825667615),(1730,9335174027912148689113),(1732,166033839407118),(1733,1974417),(1734,1414189110893436978),(1736,139104060121269),(1737,1139543212715114672),(1738,307045703770685282121968681004),(1740,4132543606551738744881),(1741,4685796232327918672635962653196402),(1743,13429788193594314154028),(1744,15053101672080754696236),(1745,4125806661722910735585412702219999988033052682),(1746,7261399777570449922909246547361830),(1747,60150082105389207237533856302507589672),(1748,33853944816841031007215656),(1749,33853944816850376856051752),(1750,1837521980254511180),(1751,10551947481162623221791),(1752,234214120738668559),(1753,1116992773615460380),(1754,1441218404903288849),(1755,27504981055796855435386886),(1756,238046415151121),(1757,8265127751551598854258),(1758,309521583996839002460630941736),(1759,4169450602750603288608),(1760,13208332681419566997559),(1761,1196798353319429846262175928238086),(1762,9187564043225575850098),(1763,1121528813870096557),(1765,16644489273),(1766,68725986557981),(1767,4026925088),(1768,1080966169043075104),(1769,563008781253271600),(1770,409868250168680467),(1772,13872514559911175979064),(1773,136351656050720),(1774,85765866643483),(1777,200662080110598),(1778,416),(1779,32038674240282247750041606),(1782,1121528813870317752),(1783,166033839439910),(1785,12027736552154121953286),(1786,1139539913509404845),(1787,4612122918723365871656),(1788,8043618185727237677083),(1789,2029376062228789387274),(1790,9150593986729276547159),(1791,792375319070627035314632597536),(1792,1058466322848489614),(1794,1117005969499996217),(1795,1139540462795194525),(1796,8560329700476840362167),(1797,111829881506892948957519927),(1798,86867525984283),(1799,1824007880823758854),(1800,1139539913509298376),(1801,8560329700476840386743),(1802,9298240006267967348906),(1803,13208386729564038815799),(1804,70730646787462470421659686),(1805,927843788423381007),(1806,777502516148493539412584661112),(1807,1080992565912535083),(1808,708177872841491411418101317646),(1809,1504245711217672223),(1812,8486322015906839584791),(1813,1139547609419407541),(1814,9298086840441269624910),(1815,13824679951),(1816,9298240005716868702286),(1820,9335137998015013798060),(1821,1360215734286155790),(1822,9298140900131283918875),(1823,9335137998015014060177),(1824,1135035761441079339),(1825,9150666051479267893455),(1827,1058470170803527819),(1828,896339319089276680710371368990),(1829,517972786523103285),(1831,202318529044587),(1832,1819516375354712104),(1833,108203325485551235583762470),(1834,123708950954017),(1835,168777115385871),(1836,428),(1837,896339318646771018263444283420),(1839,886435798775119776134854410298),(1841,9335137998015013822650),(1842,138554572242993),(1843,990463861641951598581708652594),(1844,131955220398129),(1846,986399382491603083),(1848,1139543208487002257),(1849,8302021240799134081227),(1852,708177871660773688811612012558),(1853,1139531116342124698),(1856,11544100917),(1857,9335169515515353694236),(1858,517946396499173398),(1859,75264635367613152391233704),(1860,1396182411850997810),(1861,517972784979566618),(1862,1121528813870301368),(1863,63140865400600210088290008187105935388),(1864,11437526324480443850790),(1866,517963990832963606),(1868,175937967030304),(1869,75264524642109967430238414),(1870,32340684329751772506767375),(1872,1540348726211133462),(1877,130306021081230),(1879,4612122907177755410464),(1880,1179697),(1881,68725987041312),(1882,7584186416),(1883,9335174030110097776754),(1884,1116992773749678110),(1885,1117024661197946937),(1886,9335137998015014060238),(1887,7600896313666168094752),(1888,11806479223651947700256),(1889,321),(1890,1080977170870697999),(1891,136343468826656),(1893,1121523865665241272),(1895,9187537015030876397771),(1896,106394770294026689950515216),(1899,1908940),(1900,9335174025712856998109),(1901,927827290380279867),(1904,981863889644036127),(1905,9150620967646654177296),(1910,1612345298024603689),(1911,1121528813870227632),(1916,8634112156672665083962),(1917,11142315362309506523184),(1919,15053083657681976754216),(1921,1013431426891366433),(1923,9187564045975429071030),(1924,108203325485551235583762487),(1927,563016480385097815),(1930,10604380193),(1933,8670987641972487307402),(1935,9298240000211928178720),(1936,9298240000217968279584),(1937,138546048884768),(1938,1932092624492707862),(1939,16106618912),(1941,14563418144),(1942,968387731620216967),(1943,432),(1946,1040449725315743886),(1950,1139543212648005808),(1951,127006882013353),(1952,2176968032515577339926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135446d8aa91089 0x1f740388e7883b3 0x192c3138e1d0e62 0x9ce0908e591e5e) (w 0x68c00081d91216 0x163c3e041d988c6 0x29243c242758f96 0x48425980dd1862)) (q (w 0xebc52887d0875f 0x76413a89a50db2 0x32dc3e041d988c6 0x1c449e42758f96) (w 0x24f21d7c7db1016 0xebc65b87f51a42 0x3cbc36c866f04ea 0x2b643b48169134a))) (q (q (w 0x9d626a81211552 0x9d21d7cb4f1155 0x12f479042758346 0x9d41dbc9a50db2) (w 0x40ec848f160e 0x27ec3fd41d988c6 0x3c40a2814b091e 0x48423181d906e6)) (q (w 0x31ec03041d98002 0x1f2c3e0857f1726 0x2b1c54040618002 0x68c26a80011726) (w 0x24f4359845e84eb 0x1c468880e701c6 0x135c71681310966 0x3cbc33789a50db2)))) (q (q (q (w 0x1e1406e8d74893b 0x38744cc849d0fea 0x3cbc1398dcf0c4e 0x48403082751216) (w 0x7640d180010882 0x2aa454040618ada 0x13545c98b3f09fa 0x2f4452e893c84e7)) (q (w 0x12cc07380e300e2 0x19bc12d87db1016 0x308213ac4031e5e 0x39c071887b0312) (w 0x12cc0388bd1127a 0x19bc12d84d70262 0x5c22641319e5e 0x88c3278d3f1166))) (q (q (w 0x2c8c38988e9179a 0x1f740d982c1124a 0x269434781310faa 0x15b422082750263) (w 0x13544f6806104e6 0x9d60d1800103b2 0x4a424ec4b10141 0x12cc431839301ce)) (q (w 0x1b643ed87f9102a 0x4c472c864b134a 0x15b422082750ed2 0x1d9426a89ed04e6) (w 0x40d181d900c2 0x1e3410f85ac80c3 0xc1a098c7cb0f6e 0x9ce26a8aa91726))))) (q (q (q (q (w 0x205410f82c11099 0x1a3c11c87cb0f6e 0x9d603081a3134a 0x1f043d386551069) (w 0x39c071845e89fb 0x2f4449e84b30d66 0x269436c8d1100e2 0x225c2cf8f2f0cde)) (q (w 0x227411c827509fa 0x15b400084d704e6 0x68c03089a50d1e 0x9ce5c98a808473) (w 0x9d41d7870d112d 0x1a3c11c876904e6 0x68c0008061134a 0x19a40f4406183b2))) (q (q (w 0x251403881fb064e 0x1f6c3e587f9101e 0x201c22f893c83b3 0x1acc07380e303f6) (w 0x12cc5e88d11139e 0x3cbc33784d700e2 0x1f5a11cc9a50db2 0x8e611c82739092)) (q (w 0x1fdc13acd2100e9 0x4840ec89e50472 0x18603081a309ae 0x3a120ecc4731a79) (w 0x8e63b188df017a 0x186090871700c1 0x3444351842f0639 0xee43ad43af8726)))) (q (q (q (w 0x15fe7978db908bf 0x286c007863d0015 0x1da4386857e8b1f 0x68c26a80610b1e) (w 0x36e4601458f8002 0x163e0308f2f0b1e 0x16b63b182810d4d 0x1da421580d10ec5)) (q (w 0x8e432084d50b5a 0x163c41685ad0ed2 0x1840d184d50afe 0x1f2c4a282e28473) (w 0x390c395457f8486 0x68c26a823900c2 0x1c3454f87f48b1f 0x90c2bf858f057a))) (q (q (w 0x1dcc6bf81fb120e 0x19bc3b484d704b6 0x18411c8e431e5e 0x10422bfc1a309aa) (w 0x1aac1e884290636 0x3645e38e7b197e 0x55435f8b7d0026 0x1edc0988a17017a)) (q (w 0x1b1c32587f9101e 0x189c32086211cb2 0x3440ad40139e5e 0x28d2068c6410856) (w 0x3443d788df043e 0x18842bf882d0026 0x8e472187690c82 0x68c26a800109ae)))))) (q (q (q (q (q (w 0x48438b8061072e 0x1c45158c528027 0x1861f38ad311b6 0x34600783e71259) (w 0x37415f833718b9 0x11a0aac9a50d1e 0x1f2433e846301b2 0x108c20589f482b7)) (q (w 0x12344e08c3d0162 0x29ac1b68463160e 0x3774259423987ce 0x3b6c6ba431b8eca) (w 0xc6c3ea8c2f066f 0xc6e3b281a30242 0x68c18d82390ecd 0x247a11cc0130002))) (q (q (w 0x1e1406e8d21116a 0x5a44b5431b8242 0xc944e084ed0162 0x2c1c69081b30a12) (w 0x1843fd831b06da 0x29ac11c87f50fa2 0x40d1812107ce 0x1ddc25b87650026)) (q (w 0x1c447c40618eda 0xc6e0fd89428473 0x30bc76d87d70366 0x102e09082390faa) (w 0x102c1f3848f06d9 0x425b83e714d6 0xb043ee448d8346 0x218446e89f5102e)))) (q (q (q (w 0x2c425e86e50db6 0xdb42318b071382 0x1da41f38a6b0816 0x40d1848d0e1a) (w 0x1843b287770026 0x9d6090827486db 0x1c5c030836d0cb1 0x2e409740618242)) (q (w 0x186030899c86db 0x1db400080d1096d 0x1c5c009877700c2 0x2c429040138242) (w 0xf9c211828113c6 0x2672030c0510ec6 0xa7413540138026 0x1084058815a81a3))) (q (q (w 0x14419583e70846 0xcae4d5801282b7 0x102e3ed8a47101d 0x2f32246cbd10ecd) (w 0x148609689b71a7e 0x1c42bfc8510fb9 0x30f22c7c1211d8a 0x273a242c485193e)) (q (w 0xcac53881391c5e 0x26cc21e846c8657 0x1c1424489d3027e 0x26bc612886a887b) (w 0x1aa40a3877303f6 0x4009832b087a 0x1d0a000c1a30242 0x2334000432b976a))))) (q (q (q (q (w 0x39cc60c40018026 0x3aec1408a168027 0x1442428012887b 0x1eec4e487c0890b) (w 0x27fc3f245ad8f7e 0x1fa46a887f48c7b 0xcde25983368c9f 0x19563f28cf31761)) (q (w 0x25cc6ea800d1bc5 0x2a941ac80670096 0x1f043e287a71df2 0x1b643df87bb0f96) (w 0x1a9e72c864b134a 0x192c3f48daf0fa9 0x1c1f946b59cb2 0x1f42084c41b0212))) (q (q (w 0xf4408487e51b06 0x42672c86d10836 0x3754292806d1791 0x18f45658b5f196a) (w 0x1f942fe8cf30fa2 0x2c40848f2b1222 0x15b42ee86b5135a 0x134c75e8e590c96)) (q (w 0x4842c08a788213 0xfce72c86d10c96 0x1ad41f985fd0ca9 0x3af43b48e590da2) (w 0x1bec084800109a6 0x1192084c0011bca 0x1eb43d787a91bf2 0x379437d86a70212)))) (q (q (q (w 0x177400084d31d7a 0x134c3d041098ada 0x24406143f38002 0x100c5e884b30236) (w 0x3be402586fd001a 0x1f2c3e087c50f4e 0x5d416145258f76 0x6cc49e8d1104ce)) (q (w 0x1e243c681f103ea 0x37407386b3139e 0x4842598071122a 0x269439286d90002) (w 0xcda133cf2f0cde 0xb0e09087d5185e 0xb0c25982671865 0xfcc292856d04cf))) (q (q (w 0x392c5e643378002 0x64025860f1016 0xd4c1bd8e23000a 0x39c07189cf08ba) (w 0x2f44259807101b2 0x34da002ce590d72 0x1f4c0d984c710b6 0x190438d80050faa)) (q (w 0x1482002c9d707a2 0x3484725893d02ea 0xf4400287f50fe6 0x48419b848f13ae) (w 0x396432589a50d1e 0xfcc2928f2f0cde 0x1600081091726 0x34dc143829d18d1))))))) (q (q (q (q (q (q (w 0x17bc15c8541094e 0x88c10c859b0be6 0x275c1e885890b06 0x1ecc62c8267091e) (w 0x143d887af0f6e 0xfcc320871b0a4a 0x15b400081091726 0x4267618340800b)) (q (w 0x166c07742678f96 0x3b6c045878281df 0x29fc098896302aa 0x1a3c12d89870b5a) (w 0x189c72c86d1134a 0x714345408b9e5e 0x29845038b7b097e 0x1f0c77c8479106a))) (q (q (w 0x1eec3e587c50fbe 0x2694347825b0f7e 0x379437d86410dda 0x22e04581110002) (w 0x1f3a19bc0eb08c9 0x1c401441b7836e 0x96c19b87e70fd2 0x96c04581b70efa)) (q (w 0x40908e590c96 0x187c23a84bc8053 0x8fc2c2408b8596 0x72c04582d30b42) (w 0x20d45308d1116f6 0x1f2c3e087c31df2 0x1b6434785dd0f76 0x190438d86ed134a)))) (q (q (q (w 0x7f40598932836f 0xaec15e816f02ee 0x298444584c71e82 0x4c43c387891b66) (w 0x18844d2868f04b6 0x87c79786270c82 0x131c401416f82aa 0xae46628a61127e)) (q (w 0x16242c3859b0be6 0x269434789d707a2 0x1e020bbc6410e36 0x5540bb848f02de) (w 0xa45c981b7043e 0x141f98de50df6 0x164a585dd0002 0x3cbc313821f1445))) (q (q (w 0x374741845c8053 0x3cb4025415581b2 0x3744ed878482df 0x1684235417781b2) (w 0x1f7c41a8a6117e2 0x1c9444281b78f4e 0x1f1c3df89a50d1e 0x177400087cb0f82)) (q (w 0x212469441cb800a 0x7f4259827283fb 0xdba0fec0050816 0x1df43e8427384b6) (w 0x3964325812103fa 0xb2e05a869a83fb 0xe4307829f10d9 0x27843db8c650166))))) (q (q (q (q (w 0x20a40758b5f0022 0x3cbc09087ef101e 0x396432589a50d1e 0x12c62284b6853f) (w 0xaec15e8d94866f 0x239c0268d7f1852 0x1c2c3d887ad0f6a 0x4b2232c001134a)) (q (w 0x5c0c48d6b03c6 0x222c7a082bb057a 0x87c41a828114c2 0x1a3c14f833708ca) (w 0x188472c864b134a 0x2f6214fc0010c82 0x2ebc12b80b50702 0x93c13c43378022))) (q (q (w 0x5a40ac827b0b76 0xc2448789071afe 0x1bb44d2870b177a 0x1da432d80590c82) (w 0x2d7c4f880b1066e 0x17f43fc87f30fee 0x7f41cb829f0fca 0x17740008e590da2)) (q (w 0x5660e5851f000a 0x72e2698d3b0815 0x12cc07380e30185 0x96c025800d17a2) (w 0x28ba0fec4030fae 0x18245248d11085e 0x56447581ca849f 0x34ea13cc001000a)))) (q (q (q (w 0x4a42a9429f89a6 0x11741e883531a02 0x3743c2848f1cf6 0x196219bc31101b2) (w 0x15c2232c279000a 0x11941b885350a82 0x1fdc4d284f30e16 0x134c0e582790fe6)) (q (w 0x5660ac80050002 0x1efa0e5c00513c1 0x1a3c3e587c7036e 0x1eda0dbc9a50e4a) (w 0xa63f7880b0052 0x288c03284830e05 0x3844f881051afe 0x4843d987b10f5a))) (q (q (w 0xa43b98f2f0c4e 0x5640e585dd036e 0x1dcc48280050002 0x17740e581b70052) (w 0xa6000800502b2 0x151c15d82231291 0x30a44838a2300ca 0x1fcc3fb8b5f1ca6)) (q (w 0x1f943fa87c10ff2 0x1bb44d2870b0052 0x56479786270c82 0x29e2014c001000a) (w 0x102c4fe81fd0fc2 0x14000840b1092 0x1dc4263841c81c3 0x29e43b480b10846)))))) (q (q (q (q (q (w 0x14070836e8397 0x2a7c3fe40e18002 0x924636831883fb 0x2fc4218801b03fe) (w 0x2dec41a8a610e1a 0x1f7c46887391ca6 0x1f1c3e18ef90f4e 0x1c9434787cb0f8a)) (q (w 0x6e32086ed134a 0xf4422b83671341 0x123c2c285890b36 0x1edc09884c7043e) (w 0x190438d88031016 0x1ec2098cf2f0c4e 0x1aba0ffc7ff120a 0x5b429582bb00ca))) (q (q (w 0x13403a8c290493 0x1ecc62c8e5319f2 0x7fc4d283970e16 0x9e600086410dda) (w 0xa0438681cb1e81 0x1dcc2798279043e 0x278400d813103fe 0x1c6c37680e1072e)) (q (w 0x400281590c82 0x241a00dc0290882 0x1c2c61481b30492 0x4b413a8397134a) (w 0x1fcc3fb81771ca6 0x24443fa87c10ff2 0x1bec01484410036 0x379432586ed0e36)))) (q (q (q (w 0x140ac8e590c82 0x3acc3df40058002 0x3acc40a401b8f9a 0x210a070c7ef0053) (w 0x17945e388e9050e 0xebc1608b2f1646 0x11143f8859d0726 0x1cbc36c868f0ada)) (q (w 0xd443ee4131934a 0x12c006813118fa 0x2694397801b01c2 0x1f046d787d08263) (w 0x56672c864b0fca 0x1eb20bbc0eb0b91 0x22740bb87f11d82 0x56400d813101c2))) (q (q (w 0x1400089a50d1e 0x12c066898081c3 0x1f7c5ae8b788263 0x16741d781310f4e) (w 0x1f343e187bb0dfa 0x269439286d90f96 0x2eea098c001000a 0x169410c8bcb1872)) (q (w 0x12cc0f880d90512 0x1f6c59789250322 0x2694397868f102a 0x7642f2415984b6) (w 0xe4c16089250bce 0x147c68887790b3a 0x269439786d90ada 0xa1c23b8da882ef))))) (q (q (q (q (w 0x2c8c2f381cb8bca 0x32c1608b2f124a 0x147c0ac81770fba 0x2694397868f0ada) (w 0x1ee410f8e8882b3 0xa1c6d44177900a 0x2cbc59181d98bca 0x5dc2ce83930582)) (q (w 0x56444e822f0b3e 0x1b64347856d0262 0x190431089a50e5e 0x147c07086d5000a) (w 0x36aa070c00109a6 0x2c8c2f385e5050e 0x16741608b2f124a 0x4c63e087f90ff6))) (q (q (w 0x2694347872f01c2 0x3862b6851f000a 0x1fbc4ee80eb1201 0x20541608d3b102a) (w 0xa7c3df41598f96 0x35a20bbc7cd1d66 0xaec15e80391bfe 0x167c3dc8a61054e)) (q (w 0x1c3402c876902de 0x1fc471e8e2113e2 0x192c4d2868f0242 0x189c32086211cb2) (w 0x72c425422f9e5e 0xb044928b2f1646 0x1cbc347822f0b3a 0x5640bb8d3b134a)))) (q (q (q (w 0x4c4000851f09a6 0x144d2868f0e5e 0x386070856d0a3e 0x22c446e8921132d) (w 0xb0434786910d06 0x56600287788263 0x10bc21885c70b95 0x269439d870b0e4a)) (q (w 0x1f343e184f30b3a 0x8ba0bbc7cb0f8e 0x1c2c12787dd1a76 0x205440889a50db2) (w 0x5dc28f84d3100a 0x8be42887ea8397 0x72c124c8510ee5 0x14070800102ee))) (q (q (w 0x34bc52840e18eda 0x2dec75741778cea 0x26c0bb822514c2 0x1c6c59184df0b0a) (w 0x190434c87250dda 0x3cbc2ce8735134a 0x1f2c3e687c31df2 0x6bc2a4852682ef)) (q (w 0x72e4a488b2835f 0x213407380e30432 0x6bc40589451aea 0x202c2638de50df6) (w 0x5dc0ac82c11006 0x6be000800501c2 0x1cbc23b828503b1 0x2694492884b198a)))))))) (q (q (q (q (q (q (q (w 0x35ac6ba41d98582 0xa1c2f281cd03b2 0x2494662872f050a 0x15b4025800d134a) (w 0x137c45c424f8582 0xa1c5fa8c590f62 0x11dc2398281050a 0x764392872f0dda)) (q (w 0x2694320884b198a 0x1674127859d0582 0x5dc2b68159035e 0x566000800501c2) (w 0x91c2a180d71a69 0x200c405880f12e2 0x35e4d2872f0e16 0x137a0d7c727100d))) (q (q (w 0xf5c3ff88b9098e 0x11dc23981cd035e 0x1674591884b0bca 0x2494597819101ae) (w 0x1cbc37687790582 0x2694320868f0e4a 0x14000817702b2 0xfe445c40d781c2)) (q (w 0x137c5fa81911596 0x1bec66287311646 0x1a3c392872f0dda 0x379416089250e6a) (w 0x1fec2ce89a50c82 0x1fd43e087f90fe6 0x1407080d71222 0x367c29540058002)))) (q (q (q (w 0x1c841fd82970a4e 0xaec15e861f0e0e 0x1da06bc6410e36 0x2ba406b81930312) (w 0x14aa070c4c7198a 0xa5c33e812d1956 0x1c841fd82230532 0xaec15e861f02be)) (q (w 0x190438d8e590c96 0x5de1f9877882b3 0xbc44e780710ad1 0x36842954189800a) (w 0x131c0d9861f1902 0x7663c48787035f 0xf1c3aa81af0ea5 0x62457481f903ea))) (q (q (w 0x15b400282bb057a 0x46f286fb02ee 0xf1c75841778eca 0x5de00281771b9e) (w 0x62627982f10aed 0x1dca0d7c7730ede 0x12542f9859b1aae 0x2694392876f0ebe)) (q (w 0x1c2c0d782bf0572 0x5dc3bb8f27134a 0x1de43b280050002 0x17940c88daa82ef) (w 0xb044928b2f0e62 0x1ddc2ce8b230eca 0x5dc4d2868f0e5e 0x1a8a0d7c51f0ada))))) (q (q (q (q (w 0x187c3b484df07aa 0x1dc43b7814d098e 0x190437689a50e4a 0xa142f28385039a) (w 0x3314398872f0322 0xb042ce89a5124a 0x140d787770eca 0x1da20d7c1770002)) (q (w 0x53441d815f0e5a 0xe140e687730ede 0x1cbc0c882850bca 0x249466287310e4a) (w 0x1d94160859d134a 0x40d780050eee 0x864634400582ee 0x5de33e88250126))) (q (q (w 0x1c2c48381891afd 0x18b43b241af934a 0x354c6c5875a839b 0xaec15e80528433) (w 0x251448381fb048f 0x38c40c87db06e2 0x93e72c86b906a6 0x93c3fc89af0bf5)) (q (w 0x11c3b48219101e 0x20540aa878d091e 0x55606e80d91006 0x11c09483d11d41) (w 0xa14231852108b6 0x34660820d073e 0x1b6434780d90096 0x3964363864b134a)))) (q (q (q (w 0x1342006cf2f0cde 0x12e3b180a50682 0x2694347800d096e 0x12ac73d8784801b) (w 0x93e24383308433 0x1d0a13ac94b0fa1 0x12bc13a83c71aa6 0xd4c3b78e590d72)) (q (w 0xf9c3b4824f08ba 0x14000800d0432 0x5543bc80dd01b2 0x400281cd0eca) (w 0x108c5578780801b 0x118c3c587c91492 0xf9c0238e7b17ce 0x37425b89a50db2))) (q (q (w 0x73406c876502aa 0x5560068001000a 0x241c0fd81b3048d 0xcdc3e883710fea) (w 0x117407187f70fe6 0x9bc06c80dd049e 0x141f387690002 0x55406c80dd0432)) (q (w 0x3600681cd0eca 0x5562a98129014d 0x1052006c00d0ef1 0x1fc72c864b176a) (w 0x21b40c487d280ff 0x48476284b30c16 0x4b44d2870b0d1e 0x108c30341cd85ae)))))) (q (q (q (q (q (w 0x1fc00081cc8433 0x5ba0e6c00d0eee 0x3964325812d00b2 0x43bb81cd096e) (w 0x6bc3f9416f801a 0x40b78773119a 0x734006877700fe 0x36006807f0522)) (q (w 0x3c1f389890015 0x121c36f407f9692 0x64405a810c82df 0x19f44748825198a) (w 0x395c096410d924a 0x24c11e81af844e 0x331433e88250c96 0x1d94160862d1cb2))) (q (q (w 0x736002825b001a 0x1a3c3b28dcb165d 0x7340068247934a 0x183c5e98140839b) (w 0x1a3c59180651af2 0xddc4f74141934a 0x2d4c4bd80cd0016 0x93e06c83e7119e)) (q (w 0x1f6c28e81291a55 0x1fe44018e590d72 0xdc4418845c84df 0x1fe406c844104de) (w 0x9d64a2884084df 0x24943b4825b04de 0x1774160824f1e5e 0x1f6c1b8827484df)))) (q (q (q (w 0x122422e835302aa 0x1104401878d04de 0x24943b480d904b6 0xb0406e824f1e5e) (w 0x14743f941558bba 0x7140af40a7814e 0x186c33982270e26 0x64405380bb0006)) (q (w 0xb046628285124a 0xbf2001c25b0ece 0x164231812f1126 0xc1b88ca108ba) (w 0x39c06c82c10882 0x2694397868f01c6 0x502001ce590c96 0x562268d01002a))) (q (q (w 0x29e09480bb0a41 0x13442df83d1002a 0x1a3c3b480e30006 0x19bc72c864b134a) (w 0x33140aa82851e5e 0xe16085dd049e 0x179a00ac2c107c9 0x109c2e285e508fe)) (q (w 0xf44680840d0676 0x16465084d10b7e 0x1b1c22085dd089a 0x29c4d2872f1cb2) (w 0xc25a80150ece 0x192c3378155050a 0x39647978cc50d1e 0x3741278769134a))))) (q (q (q (q (w 0x142ee800101b2 0x343b282c1039a 0x6440e282888007 0x1a3c151818d047a) (w 0x18cc32286430d0a 0x56160812b0ace 0x30641a980711479 0x10840878b070612)) (q (w 0x2c45a989751382 0x48412d8397002a 0x166c44f401587ce 0x26e41f584630846) (w 0x2714005862b10a6 0x3c03f898909a2 0xf9c16080150fb6 0x1b7c23185e6802b))) (q (q (w 0x2bc2cb84d10b36 0x1a1446e82a30426 0x4c3ed407f87ce 0x2c44dc8c9f00e2) (w 0x1fc322812b025a 0x4e16080150ff2 0x64414280931101 0x331433e882511d2)) (q (w 0xb0412d8013124a 0x4c08687688027 0x96c3b282c10006 0x73400680050002) (w 0x127a001c00d048e 0x2c9c56a8c711a8a 0x1122002c3e70012 0xc442a58cb90176)))) (q (q (q (w 0x1b1c35c864b0e7e 0xa006ce590da2 0x32e43f740139a72 0xb0474740159006) (w 0x109c41e8cb90f7e 0x11b471e8015085a 0x261c43b88010846 0x1da409f81210246)) (q (w 0x2694397814b0286 0x564e98e590d8e 0x1cfc1fe81271261 0x1f6c5d78cb90a96) (w 0x192c3b488030fde 0x274c72c86d10d8e 0x29e000876e80ff 0x1da4053800d0ed5))) (q (q (w 0x4c00a807f13a6 0x1043b380010006 0x2952006c0130006 0x34aa00ac2850b52) (w 0xbdc2bb4041824e 0x4fc2368423125e 0x1c143b9877909e6 0x1aa44d2870b0242)) (q (w 0xc00980a70eee 0x10b4391888880ff 0x2be41638015061e 0x1d941608aef132e) (w 0x1c94347813707ba 0x3cbc31389a50e5e 0x15c42ef87d8802b 0x1c943858769002a))))))) (q (q (q (q (q (q (w 0x1dcc27989d3134a 0x1ddc16f86a900fe 0xc0538013001a 0x314422b400d8ed6) (w 0x104244841107a2 0x1ae44e987690622 0x29c3b38e590d8e 0xc00981210e0a)) (q (w 0x4840098e55001a 0x162c4f340038006 0x1b9a006ca25187e 0x1fec3ee875d1c7a) (w 0xae466682448027 0x7bc5748dcf04f6 0x24943e040159892 0x108c0f78a790026))) (q (q (w 0x26ec18389951dde 0x141c00a80418a0e 0x7aa03fcd8b0006 0x574612809d1012) (w 0x65c63b81671b8e 0x15841c6839103de 0x48455683071dde 0x2760018c1d02d2)) (q (w 0x102053c50718d5 0x1fc26a80a7013a 0x28da020cd8b0006 0x133c0408345167a) (w 0xd246b8407f8eea 0x141c2d988ff1752 0x25a41368ed0813b 0x1a5c32188f7114a)))) (q (q (q (w 0x37140f782ff0d1e 0x4366f6827b0242 0xbfc34b88a51859 0x43e6f6827b03de) (w 0x9c43b180bd00b5 0x43c77783cb13aa 0x2746f6810d0ed2 0x10403f81211416)) (q (w 0x1bfc3e2405b8006 0x6343a587bf0f76 0x1b94777869903de 0xd240098839060e) (w 0x274505805b0846 0xc020807f0242 0xc2452d40139b16 0x36bc32486b70c52))) (q (q (w 0x1d9c3b580710eca 0x34a47628ad08083 0x38bc578405b8242 0x20e4372805b03f6) (w 0x156c510405b8846 0xc45fd81fb1a06 0x17f43fb8d21163a 0x16c3e087d10fca)) (q (w 0x1a6a018c1210082 0x2a843e78877095a 0x48453c8407080a 0x26b405a80bb0d72) (w 0x19643b48e590c96 0xc00984d70062 0xb04098860a8063 0x1f5c3dd87dd18fa))))) (q (q (q (q (w 0x1fdc1608a868083 0x1f043e887e50ff6 0x1fe10182fe80b7 0x1fac408807108b1) (w 0x36bc3218326813b 0x1dac26b85c103f6 0x1f3a04ec765013a 0x10602d809d0082)) (q (w 0x10204eceb30f99 0xc600980030062 0x174020cf2b10cd 0x22b42318040821b) (w 0x1dac3b2810d0ed2 0x3b1425240418eda 0x22a2086c1211022 0x12cc3ee410f83f6))) (q (q (w 0x434075810f0247 0x8bc3f8410d813a 0x16c08687bf021f 0xc00980310082) (w 0xc613f807e8027 0x388a020c06d06d9 0x25cc380860f062a 0x1ae437d8aa500ce)) (q (w 0x37946ea86d90c96 0x1f144d28e5906b2 0x16e3e187bb1df2 0x38477680d702ed) (w 0x379426386ed0df6 0x17043e987d50c82 0x16c07584450006 0x134c2b685dd1d7a)))) (q (q (q (w 0x274075812280b7 0xb04234890080cf 0x16c04e80eb00ce 0x48470d846680b7) (w 0x25642688c4c80cf 0x1da403388ad08c6 0x274033c5b3082e 0x19e033877880db)) (q (w 0x2c42118a9107c5 0x1a1c4138d190da2 0x129408e86450db6 0x1da423482c101d6) (w 0x16c0368067198e 0x4e3b580030026 0x16e0fc8d8b0e9d 0x29c2033c0c711e5))) (q (q (w 0x1b60098767088a 0x1b43e78a470fd5 0x2c7443340138026 0x4c3b6406d85ca) (w 0x11747678a648027 0x5fc665407f9ab6 0x314c2098b34813b 0x31e556830911b6)) (q (w 0x35e59a841311f1 0x13a2086c5bd0b55 0x35e28384d501ae 0x16cc75b8b9702cd) (w 0x162c50e411d9992 0x1c52093c8f90247 0x108c704413195e2 0x1b9455088390612)))))) (q (q (q (q (q (w 0x19bc2c941378d76 0x31240f781370d32 0x13a20aac0710aaa 0x1c40aa84d5018e) (w 0x218409b40c78a0e 0x1fc06c8071025a 0x1c406b41378a0e 0x29a063c0c7026e)) (q (w 0x29e283801509aa 0x7bc2f485591419 0x2ac426a8071139e 0x1d9400980c7014e) (w 0x95408640a78006 0x29c67540c783de 0x59c1bb8b2c814f 0x31fa06bce2b0016))) (q (q (w 0x43658e85d10ab6 0x43459088ed01ad 0x35e286850f11b6 0x15da086ca7508b9) (w 0x4c603881fb0262 0x1ab209bc4f10ee6 0xcec1c0836507fa 0x2a841ce8839097a)) (q (w 0x2c35d86e50066 0x7ec47c83e915e2 0x4dc04e877300e2 0x4c28f80a70882) (w 0x4c40538772826f 0xc24274413189e2 0x7ec57886bb1542 0x4c426a80710ee6)))) (q (q (q (w 0x35ca098c0a7026e 0xaf414c80c90406 0x1dcc30582c10576 0x1d9426b85c10a3e) (w 0x1c6c4d2868f014e 0x32600184b30c82 0x1824022840717a1 0x1da422085dd0ee6)) (q (w 0x2ec5e380a0808b 0x20444318393026f 0xd5c1c2852882ab 0xb0414d8481101a) (w 0x182c52484250852 0x110402281550c12 0x3744d286d90d1e 0x1bec06487690966))) (q (q (w 0x1d9400981311bca 0x26440bd4045814e 0x1b5c0b38a0d0ab6 0x2cdc1bb845d165a) (w 0x23b47678bda8193 0x3245098bf281bb 0x2cdc06e800b06ee 0x384a04ec0d7013a)) (q (w 0x35c04e88db086e 0x17d204ec7d70afe 0x241a064cc5b0aca 0x236c18380c90572) (w 0x2ab426a8a130fae 0x1f5c04e857f09aa 0x2d0429686f8813b 0x2a4c2dc838b1502))))) (q (q (q (q (w 0x1f7424785f30bea 0x182c15c82c11db6 0x1f5c04e89a50d1e 0x4c00180a7008a) (w 0xf9c11c40458eca 0x5fc56c8306813b 0x2fcc1b583770016 0x133c5098b49142a)) (q (w 0xc1c5aa8126814f 0x32628380711432 0x3241a481271669 0x1d43b940c980e2) (w 0x27400180c900e2 0x22ba064c013008a 0x11e1f3804714d6 0x3bbc54581ef14cd))) (q (q (w 0xb045478307098a 0x275c0918b3481af 0x11c06b83050692 0x1b2c0d984631c5a) (w 0x29c3ea811d0fba 0x123c76d8496808f 0x13c42b140d788c6 0x59c15c8541166e)) (q (w 0x35c0ed8b73141e 0x67c5cb842303f6 0x5243ee40d78b66 0x1f5402387d701ae) (w 0x1d9402280a70192 0x11600980030b82 0x255c71c81d11e79 0xaec0ec40479cc6)))) (q (q (q (w 0x317437d81f503e2 0x1a3c6f289cf198a 0x14442ed827b134a 0x15b424788db086e) (w 0xc26980470bba 0x388c00c80c2814f 0x38c22e80c986a6 0x2f4435c80d901ce)) (q (w 0x100c0538e590966 0x29e038876504b6 0x35e2318dad0f91 0x154c3fe81791279) (w 0x197406b845d06a6 0x2ec0fa84b10c26 0x19bc06c80e701c6 0x2f444e786b30c96))) (q (q (w 0x1da472c8f2f0966 0x96c0388047014e 0x2caa053c76509a6 0x96c06440bb886e) (w 0xe3422e80e301ce 0x12cc5e886b901b2 0x100c05d83071cb2 0x11405387650006)) (q (w 0x39c24e40a78026 0x192c03884b30d66 0x1da44d28e590db2 0x1d92053c765014e) (w 0x29e3b380a711ea 0x271c0668b8d06c5 0x2ee1f38b53168a 0xf9c2d98a83186d))))))))) (q (q (q (q (q (q (q (q (w 0x1acc36c81368193 0x1da44d284b317a2 0x29c0388765013a 0x14268409d8026) (w 0x2ec06680af0016 0x16064806716a6 0x3645368d8b0e99 0x3243ee82c1000a)) (q (w 0x306a002c7bb0242 0x19e1f385b31506 0x19c3ee88510f75 0x1600180050fae) (w 0x39c40b3828d0a2d 0x15ec26882c3142a 0x35b2057c0030f76 0x6c40f081df0962))) (q (q (w 0x7d40f888710366 0x2bc3ee82c1124a 0x17042b68d530e9a 0x192c79787bb04b6) (w 0x1da432086ed1cb2 0x1f4c00980a7000a 0x160018045013a 0x9ec15c8b751db5)) (q (w 0x1eec0018d7f120e 0x143eb857f0fae 0x1db4053809d0f76 0x2012009c99d000b) (w 0x1af46e740458e26 0x19e204ec9a50e16 0x1064058816907a2 0x14341928b1109da)))) (q (q (q (w 0x279c5568306814f 0x1ac15e8dc2815f 0x3a2c03a890701ce 0x2ee4d2868f0062) (w 0x3da066c9af0e95 0x303420f40d7943e 0x3de0be816681bb 0x47628485151039)) (q (w 0xf32091c59b1775 0x4944cd41279366 0x476267811c8263 0x9aa09bc4cf06f9) (w 0x19aa0aacbd119ca 0x2f4092817301a2 0xc1a068c9d30ed2 0x8fc0d741259c02))) (q (q (w 0x35d433e864b0126 0x2a6a0aece591736 0x5de05e80b90166 0xe920bccb4d0435) (w 0x1884226826b00d6 0x264c0bc417b8c82 0x386427b8221042e 0x1f0c0b98e5f04d6)) (q (w 0x1bb431087c50f4e 0x8a413441798c82 0xdc0b9806b04d6 0xf40e28de682ff) (w 0x2e4094866b11b2 0x5fc097418d8166 0x4ae430867f0256 0x1f320bfc3db13a1))))) (q (q (q (q (w 0x1f1a0c8c7bf133e 0x65e3df87cd1a66 0x24083837719cd 0xfa4051841a833f) (w 0x2fc0d28d008147 0x37046a48d1b14b2 0x19fc28f81730622 0x6be32086ed1e5e)) (q (w 0x14ac1a98b4b12b5 0x6cc05283e7098a 0x108c028876e839b 0x7664818f3483a3) (w 0x179a0edc4c90b11 0x11ec16485ff1626 0x313a101c9a50e5e 0x14aa113c8ef1afa))) (q (q (w 0x1c6c2c483d119a2 0x204c34442298c82 0x8e64e98768845f 0x133a123c3db0a61) (w 0xde2127c4c51c16 0x9564f98bff0666 0x1f02136c0030ec1 0x19fc74441b7836e)) (q (w 0x87c12d8f2f03fe 0x1f1a0dbc25b036e 0x74e3e087c303a6 0x15041a98bb10ca1) (w 0x6a417a85370a7e 0xe8406c8c6512c6 0x19fc31380b1016e 0x3cbc25f870b0da2)))) (q (q (q (w 0xa0426989a51cb2 0x8e40e9821f0472 0xa7c2ee8281036e 0x150467e41b784da) (w 0x6a4317853700e6 0x9ac6bd80110072 0x21b40b988d910d2 0x1a3c10f839703f6)) (q (w 0x19fc33789a50e16 0x203c40180ed1e5e 0x6dc3e587f90fde 0x1ce2698003053e) (w 0x1e84039804f04e5 0x1f84106407389a6 0x24146c0853d003e 0x1fda076c26d0502))) (q (q (w 0x1ddc02780ed120a 0x6de6c58dba81db 0x912084c10901d9 0x7bc1d88dcf0572) (w 0x1bb427084f11892 0x373a0e9c8030c82 0x1740f785f50572 0x13c43b48c49036e)) (q (w 0x190437684e11b82 0x341c0e987db0aaa 0x1cc12d81091006 0x13c0768047098a) (w 0x74e1608cc480e7 0x1d9448289510099 0x7fe027807304b6 0x1e2137c0bf0c35)))))) (q (q (q (q (q (w 0x7fc3bb40799a36 0x22341dc875c83ff 0x223441f42718502 0x7fc039827103a6) (w 0x7c5a741d38502 0x13ec3a5892903ff 0x242c1d78b790402 0x20d44d28cc50db2)) (q (w 0xa043e187cd0f76 0x222c44187688403 0x35240b9801f04d2 0xb0444e88050eba) (w 0x7d4347867f1216 0x26947978cc503e2 0x96c100888d106a 0x74c140807304da))) (q (q (w 0x16433540738eda 0x74e06c829d027a 0xe8a039c04f00e5 0x2c405f820183a6) (w 0x19fc0b9888b04d2 0xa0455581f51e5e 0x2fc0fa820084e3 0x9a455582650162)) (q (w 0x1dda100cf2f0cfe 0x33dc134407380e6 0x862139cf2f0cfe 0x8661408c13092a) (w 0x86414089050a79 0x86613680731356 0x1d7213ac3c70e95 0x223413a8b2f078e)))) (q (q (q (w 0x1a3c48286390502 0x864039825b134a 0x26cc006830680e7 0xa5c138400d890e) (w 0x2c43b281d30c9a 0x3cbc33f826504d2 0x8e409f826d02e6 0x1ddc3b7828100e6)) (q (w 0xb041e38c8480e7 0x175c2d88c8c83a7 0x19c02e42198bb6 0xe34172406780da) (w 0x9e60358d1484e3 0x9ac68d80bf1a29 0x96c177428782e6 0xa3648183068513))) (q (q (w 0x236443480390619 0xa1c6b942998f86 0x90c14c821f057a 0x7ec48380311afe) (w 0x19fc33789a50d1e 0xa1e320871b1e5e 0x27a414687690ee6 0x170428f84d31a76)) (q (w 0x304214ec0730bba 0x35fc15c827b16ea 0x1dcc14fc5b3120e 0x9ec6aa42a38802) (w 0x9c43b982a79afe 0x9c6039829d0546 0xa8e0fd88731509 0x35fc15182870ed1))))) (q (q (q (q (w 0xa8e3b985dd0b82 0xa9c15c855b18ad 0x8bc3ff42c3920e 0x131403387690586) (w 0x96c13882a30232 0x1cc32086ed0a3e 0x71c67a81b8845f 0x99413480390022)) (q (w 0x5cc46c8869182a 0xaec0b58d7284e3 0x1f0c10f82bd182a 0xa8e0fd894704e2) (w 0x8ba163c173152d 0x9c44a3422f809e 0x1e460a427183f6 0x15ba03cc0ff0fae))) (q (q (w 0x33f44c7874b0786 0xd4c29a85410ab6 0x1f1c3dd83110736 0x4fc1d482390f86) (w 0x263c1de8f148593 0x9f414c42d78ade 0x37440fd89070062 0x19bc4d2868f0f8e)) (q (w 0x10d410c42999e5e 0x35fc143827b0ed2 0x1dcc320871b0b82 0x147c14e8299043e) (w 0x866039822f0bba 0x269438582c9045d 0x134c0398e590d72 0x4430742878432)))) (q (q (q (w 0x5cc46c8d1b04d6 0xa840d58d730c2e 0xbcc13f827d063e 0x87c11c81fb0546) (w 0xa1c1d48079053b 0x96c10c813f0472 0x8bc2ee85c10a3e 0x19fc33789a50d1e)) (q (w 0x190438d8f2f0c4e 0xd2c47f407980e6 0x16cc61f898f04a6 0x1e6039822f00f2) (w 0x138c5dd84f117d5 0x107c20d830907a2 0x3cbc33f826b0162 0x370a10cc6410dda))) (q (q (w 0x1e94710806500d6 0x182c4288031057a 0x3cbc43089a50d1e 0x1e7c42887a4845f) (w 0x1e4791877284a7 0x14e2143c51f0532 0x18040d483530a82 0x1e64641871313a2)) (q (w 0x1cdc1ed8acf01d6 0x3ae10f83c10472 0x204214cc04f050d 0x19bc4d2868f053a) (w 0x1c6c79786270cfe 0x2dc1d042a38c82 0x189c33f82390162 0x1bac1ef81da8593))))))) (q (q (q (q (q (q (w 0x76e30f86170c1e 0x3363c981470199 0x8e43d28e3d0bb1 0x263c78184c285bf) (w 0xb964e9813f154e 0x244c4d78e0d0d3d 0x33417282df0582 0xa6403c80cd8ee6)) (q (w 0xc7c30742df80e6 0x35ec1358d1b017e 0xb7e16f828685cb 0x36416489b504d5) (w 0x87c15182c11226 0x19fc14382df0eca 0x1cc2e0851f1e5e 0x23c43f5407980f2))) (q (q (w 0x153c30042a390a2 0x20140d787dc85bf 0xa66466829885fb 0x1d943b381af0edd) (w 0x1e414382390532 0x3ca143c94b00f3 0x1c22101c7e50406 0x1cbc347846908a2)) (q (w 0x80c3b68299934a 0x1f340bf87be85ff 0x2cac183417f8f82 0xc441cd430d963a) (w 0x396435c87c30f76 0x346c0df8d7a861f 0x20140b98553182a 0x9bc13543158fba)))) (q (q (q (w 0x6c40ef8bd31a36 0x2cbc389892504fa 0x2694347821f062a 0xc3c797867f0cde) (w 0x1da40cf89f306a6 0xa1c03986d5061a 0xa2403c84d3008e 0x18fc14c8202833f)) (q (w 0x244c5e9826b0122 0x9ec13e81b103be 0x2cbc38982c1124a 0x1a3c00d821f0ef2) (w 0x484797867f134a 0x1cc144819f0eda 0x13c03c84d3008e 0x2c7409d89c6833f))) (q (q (w 0x1a2418488c30842 0x1bb405283e7098a 0x1dbc12d82ef0c82 0x6c66c5875c8277) (w 0x2c7454a827b111a 0x2362101c0670102 0x260c3ae839903f2 0x1a24250878f003e)) (q (w 0x20143f88203098a 0x1bb472c86b90fba 0x16a101c0670c82 0x6c10189250532) (w 0x96c033813b05de 0x1cc143819f00f2 0x1e1400f875080b7 0x1f043fd84711742))))) (q (q (q (q (w 0x19c09d805b0fca 0xbbc14389a50d1e 0x16e12d8073033e 0x133419f84250d39) (w 0x3704537839314f2 0x1f043e187bb0f9a 0x190437689a50db2 0x80e1c980a08277)) (q (w 0x1d9c0d7861f0fe6 0x249413f827d03e2 0x147c09d82fd165e 0xa1c4d286d90d1e) (w 0x16e02d8769033e 0xae416388470fe5 0x283c62b84c509e2 0x155402385b3002a))) (q (q (w 0x67c039807900b6 0x26ac03c4015809e 0xdc6324015802a 0x2ce40af81e50c36) (w 0xaf415d8c151abe 0x2aac33f80bf016e 0x87c79784bf0472 0x1e7c3c98d7f03f6)) (q (w 0x16e12d87a31a4e 0x1dca039c44b0f95 0xaf43064079920a 0x241c320827f04fa) (w 0x203c6bf88510277 0x5426b851f00f2 0x2ce2039c073043e 0x209463282f503ca)))) (q (q (q (w 0x2dc60a83a101b2 0x12fc33f86270162 0x67e10f82391e5e 0x19fc31382090d19) (w 0x1d920d7c2c10d32 0x68c02d8281033e 0x1622104c073002a 0x5c4264861b07be)) (q (w 0x57c30b826b0cae 0xc7c06c81ab0592 0x189c38d88250542 0xbcc13f827d0cfe) (w 0x87c0cf8f2f0c82 0x1cc11c82090f96 0x68c26b851f00b6 0x13f43e5405b802a))) (q (q (w 0x5426b825b04ce 0x7c25b40738ada 0x242c3d287fb0eba 0x29847608db50413) (w 0x1cc4d2868f0682 0x16c3bb80150346 0x1f7c446827480e7 0x99e039805b04b6)) (q (w 0x9be1a08ec10ef1 0x206c15f83c31909 0x205416e8c0f0f1a 0x1a3c13787a303a6) (w 0x96c0398267134a 0x1ce02d80150346 0x9aa0e9c0fb16dd 0x35da133c0bf02e2)))))) (q (q (q (q (q (w 0x99c30d87771abe 0xae4150831f0356 0x16141ef859b18ea 0x19fc313871b0b12) (w 0x135c28f8f2f0c82 0x11c262821f0472 0xc7c0d581da84df 0x16c137801483b7)) (q (w 0x1e9202dc76500e6 0x9be797819f035e 0x540d1805b1282 0x366a02dc76500e6) (w 0x133c0138025129a 0x35fc38687f680e7 0x203a13ac2810ed2 0x16c26780471afe))) (q (q (w 0x21942ba4287802a 0x1c2c4848299857a 0x203c0fd89a5009a 0x1fe4143827f04fa) (w 0x177428f81090f96 0x5402d84cf008e 0xfd4437404784b6 0x1d8403980470336)) (q (w 0x16c12d80150346 0x96c0398274808f 0x540d1805b0ec2 0x42436987ca8213) (w 0x8d43604109808e 0x14241f68b0d02c6 0x4de26781371462 0x644160870d0ff5)))) (q (q (q (w 0x269414086d9198a 0x68c3b080730ed2 0x5402d8109026e 0x1fe20c8c04704b6) (w 0x4dc0c887ef0052 0x5402d80470212 0x215441b402984b6 0xc1c56c832902fa)) (q (w 0x2b5c4f9800b06d6 0x4dc51883ed12ce 0x11c03980290336 0x5426781a30ec2) (w 0x13c014c05b04b6 0x11c006819a808f 0xa409f805b002a 0x27cc22a889a801b))) (q (q (w 0x28c41f6896715ae 0x34023819b026e 0x133c014813f13a6 0x96c0d1805b0ec2) (w 0x29c183400d802a 0xa600a800d163a 0x11e58e8a7b060d 0xdac2fa8ad71235)) (q (w 0xa202dc55b0916 0x5400680af098a 0x143c5928a108053 0x29c6458b0c814f) (w 0x54006825b1a76 0x26c413d834e815f 0x16c01481670b72 0x26c2084c00d0512))))) (q (q (q (q (w 0x16142cd85d504f6 0x190438d8765043e 0x4de00a800d0a1e 0x14342cd828f0ba9) (w 0x59410f83070b0a 0x4dc38d81090eca 0xa405784c50c82 0x54144825b00b6)) (q (w 0x15c43b94029801a 0x1c2c12d8b0d09e2 0x6644c8405b934a 0x2be28784eb09d2) (w 0x156c057854100b5 0x16e00a800d195a 0x2fcc58683891915 0x16c0b281611bea))) (q (q (w 0x16e006801504b6 0x118c5d384230f91 0x11c2ad85ef1b22 0x2a7417041098b72) (w 0x16142cd85ef0be2 0xc142ad8765043e 0x190438d8109008e 0x4262628015001a)) (q (w 0x166c2f78b830be1 0x1d94182821f0b0a 0x42438d855d008e 0x131400680150c82) (w 0x1d94127876a8213 0x16c00a81090ed2 0xa6320871b0052 0x1fdc10f813b1afd)))) (q (q (q (w 0x135c28f80290f82 0x3400a85dd0b82 0x248c2fb8dec8053 0x141c0478c491b16) (w 0xa600a800d0052 0x1c6c2c285b70e69 0x13c014405b8c82 0x94476c85d28053)) (q (w 0x263c05781670b72 0x2bc2ad8cac815f 0x37d476c8b0c815f 0x1c42057c0af02c2) (w 0x338a084c2511b0a 0x4de2878ecb0332 0x325c14480fb05c1 0x4240b381371856))) (q (q (w 0x3400a8029090e 0x4de4c7822a81f7 0x584596836b060e 0x34014848701f6) (w 0x22fa07dc25b002a 0x59c0848491026e 0x1da42cd805a8213 0x13144c78047137e)) (q (w 0x3ec12d8029015e 0x3312023c015001a 0x143c21a85db04f6 0x11c2488c970572) (w 0x5400680290212 0x16c3b4413784b6 0x17bc2cd80fb098a 0x42402384910ab6)))))))) (q (q (q (q (q (w 0x96c00a800d015e 0x274c09b40478052 0x3b5c52f4047808e 0xa4023898f02c2) (w 0x2cb202dc25b001a 0x11c02d8491070e 0x15ac65640298052 0x1fb202dc029008f)) (q (w 0x356c58e807f0146 0x252c2748ab10056 0x3402d8507183a 0x432015c0150052) (w 0xac36a836b0abe 0xf44230402b8052 0x87c632858901b2 0x1e4a02dc6410e36))) (q (q (w 0x7ec04e407f8026 0x16a057c7c70147 0x3ee26281a90a66 0x42600783710eb1) (w 0x3401489bb060d 0x37340e9877e826f 0x3ec3e087cd00fe 0x16c73685ed0052)) (q (w 0x14ec08481a90382 0xdac182802b098a 0xae014891d026e 0x1a8454984131e7d) (w 0xefc6ad8a651686 0xdac0158d451dde 0xa400a800d026e 0x6e00d87c08057)))) (q (q (q (w 0x8e4075824f0e6d 0x228202dc6410e36 0x35fc483803104fa 0x3ae10f881100ff) (w 0x1904347871b0492 0x170426b851f134a 0xa400680150eca 0x5402d837281f7)) (q (w 0xc24680405b8052 0xd4c09e83a70162 0x24dc5d7817f01b2 0x1efc0a9846907b6) (w 0x4fc1cb87c10f9a 0xa82084c1210472 0xbcc13e827f03b6 0x189c38d826704de))) (q (q (w 0x8e479786410cfe 0x4840848137843e 0x135c28f80fb00b6 0xb7a084c029002a) (w 0x11a40d581f504fa 0x2a943898925035e 0x87c08780eb10a2 0x135c28f8f210036)) (q (w 0x3cbc01485c1002a 0x1c6c4d286d90d1e 0x140a075c00d0c82 0x199c37a8d3102d6) (w 0x15342148dad0606 0x128c25c896506aa 0x5fc0fd84691ab2 0x1f043e687bf0f76))))) (q (w 0x16c09081370f8e 0x1c2c33780eb0472 0x4244d28f2f0db2 0x170400a84d70a3e) (w 0x16e0158029001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,16644522015),(2,8265069188811980013599),(6,136355213951031),(7,14698537099),(9,1008919578711162911),(10,129208052826167),(13,9298167939325395157024),(14,14161666199),(15,1008924524702572689),(16,9150666024536668110878),(17,127008760782983),(18,1058472920454709362),(19,1058472920454586482),(20,1139539910824190007),(21,71032657030095070412300343),(23,13577348635934797389872),(24,1441214006856851488),(26,247724370401951767),(32,10551893424771143294983),(33,1058466873409659014),(34,9298194897142962077738),(35,76171182131347189529002156),(36,166031557738513),(37,435603471382798164292345489130922626138144),(38,1117024661197520928),(39,1835041),(40,127008090284239),(41,2089234281818564469141735863443474),(42,4612167936026800963615),(43,26390426804238),(45,72544220155500976627671095),(46,995415378846400626),(48,69823546725036851175825522),(51,76473745627646373356224626),(54,9335174026811630346354),(57,71032915266497704507990130),(58,62124554706958),(59,517972787999858726),(60,131949515956256),(62,1117024661668282400),(63,4126073443763292190996340331608062375101874208),(64,132506923581645),(67,1121523315238363340),(68,1121528813870309583),(69,871539106764639258669855539229),(71,139104395567159),(78,4427727540529788223520),(80,15054128484547981574176),(81,540494084537327648),(82,8338914727845095194738),(83,9187519004480456212649),(86,950359589014364275),(87,72542411906161207323082784),(93,34760786759998846544379935),(97,3173083187703512645638),(98,123323420671523353321463840),(99,76171514199764863581839409),(100,76473745654661923806494834),(101,9298276019114752237646),(102,41875732781498410813162966249120391201),(104,93695551315155562006831131),(105,117659959279767),(106,6288161063098064325695458599387167),(107,9187519003931036016754),(110,1040450275608461462),(111,50033080918045),(112,60150082125198666234387639801284591648),(118,9335169525961050243127),(119,74054824005140013426073642),(120,1117015863494377505),(122,27202970889757340920266758),(123,1040430481513177223),(124,409845160357314579),(125,8855495603555316195360),(127,1080990366620844071),(128,4169450606049607680042),(130,517972787932028935),(134,76171182131347190535766170),(137,9150580471538992431218),(138,1139543212648112304),(140,9335174026812032729202),(141,58830448975883),(142,8892389116447519326322),(143,981902925864427635),(145,134697892593714),(146,1058466322848514190),(147,72543851202616101191286928),(149,1072090532207288853195393327126),(150,1288047087694594062),(151,1288047087694561294),(152,91276150149420263764385819),(153,9298240006267967594703),(154,1080990366620327975),(155,623956540328314722365632421918),(156,1966129),(160,37783396119155231135227910),(162,123155906789409),(164,37783359595007339110293536),(166,1843415),(167,15033565217),(170,6288116491816483679071803713773590),(171,16911933499),(172,20605468108577185647608628124340977695),(173,571994494771501847447356047391),(174,34458333727990772299718682),(175,222104838832168),(183,9335110970919221911666),(187,23576710133417695275835402),(188,4746653355894327899029282692218902),(189,2332742040212665789989130447609878),(192,9150666037732418633760),(193,126456253825191),(194,138542424916000),(196,13577348635934461501497),(198,32040334510305874335195159),(199,891425031574052344718489616454),(203,871585958838962477527432904736),(205,1058472921126355058),(206,166030081343529),(207,5866582561836136587297),(210,886458763679773548575596142614),(211,100948663637102303597707278),(215,15975443381011771490359),(216,138554639351824),(219,8892339570255488204914),(221,1085496717980688557),(222,43433930784799),(223,213860313350159),(229,2170472861072396022579906656485386),(230,626463856499964041335279542331),(232,118211392356441),(234,23878351220444054044270614),(235,1042420474522404676952757035030),(236,75264155648675650097758323),(238,138554573168781),(249,1080966175754780784),(251,11437499269896189689875),(254,50183103494211076549645555246727299116),(255,614085966194351989665848565818),(256,3245579232649809877552921831727142),(257,15054128499941815541792),(259,16980353057),(260,5111721873477446746777490888572944),(262,9334597490184164933664),(263,136351656583200),(264,1139531115805270173),(268,5050854846392788943917650935169062),(269,37480943641132247355310118),(275,76473745587089785239273586),(276,66194370739048437453832234),(278,102816485367922),(279,623987673119901082126624677920),(280,100617327632498),(281,102816350888050),(283,465521978768795551508016021619),(284,704545),(290,1139543212648104124),(291,75259875432023017860251670),(292,131949784424480),(295,916146661986501892092209881143),(297,9298239963925561212958),(298,39050758172415139412712453092930568326),(299,104576326557677776622018591),(300,1035927979517337616),(307,1396163716932059143),(310,16644522142),(311,76166569652601759235055646),(312,6491138687271034112440052677541943),(313,7896026205545046663206),(314,8855446079352980561952),(315,9187518998982226788520),(316,6125438744705404007011740865937423),(324,12483543095),(325,9335174029561080242357),(326,9187460451637516664947),(328,136355549462560),(329,175925618802705),(332,61147003104703471177603275252591624232),(334,2268332881595202464728532426447414582028821019387863949345),(335,76473745578100173606625312),(337,8855419008822787964959),(339,76473745533056480751525920),(342,1139539913039519931),(343,106394622720074096650674208),(353,76473745627637570484445216),(354,11585118260682304167978),(356,1072104134504584120671309930519),(357,156547503022194906266844678020992598204422),(360,13356510121307381817403),(361,37478951172067865624117276),(363,1139547610023182369),(364,76473745609623726764548210),(369,6125540258509114407266811015200810),(370,52178487129277160108127187550456922150),(371,517972787932479526),(380,175925887434800),(381,175925887434784),(383,3144744031453077020537101868754269906988580874),(389,4868347825001033401583770371022880),(390,9298280541962410492019),(397,4169234409074412748826),(398,193520556769312),(405,1288108660412899354),(406,1058472919313989746),(410,1139547608681250930),(412,1139543212646965297),(419,9335174016915689930866),(422,1117005966950203407),(423,1121530462667980984),(429,123707272192023),(430,626472924366146531821647741042),(432,71032915243979706371031154),(439,9150666050928169631776),(457,1585335794821341216),(458,86867257516055),(462,183623744045070),(469,132506655056079),(471,123323420671536547729367072),(475,9298240000217968246816),(480,1135030262003892257),(484,1558296054712582170),(487,4243016879570600337430),(489,5111781309109910651151394085429335),(492,1843249),(499,120410953375858),(502,120410684416114),(504,8671010155020405497970),(507,8671010164368804855922),(509,921139219441970303187357696050),(512,9335110967620418527346),(518,1540279456911474710),(519,1540279456911376406),(520,1540278906820018198),(523,76473745654661374050680946),(537,14943222809884497272850),(542,76171477301774763587739703),(545,59485386977857125768418501220448157702),(547,1843286),(550,17594266599438),(551,995413179554685074),(559,1117025212631547920),(567,563013732679770189),(574,1441288232414609440),(578,8523409192380924551282),(582,113251845398550),(585,2066251526631850164238),(588,139104395829436),(589,9335038905074752634913),(596,846816880043695580120248672326),(601,43432857034778),(605,563016481593032760),(607,30790016974870),(608,391843406298734606),(615,129208120270962),(617,15436898419),(618,15705333875),(623,113652235457531251960594505),(627,1040445322906222615),(631,71032915262005098922950770),(639,76473708761182572748603507),(649,9335174030110903435433),(652,8855486620552029077654),(653,26599578134303431016497166),(661,58830449360938),(677,856757880895007686586643243027),(681,463918595677175822),(683,34457595853725325345423391),(695,1139534415279669281),(696,202317723697256),(697,1657386792527921200),(698,202317723697200),(700,2066251526631850197006),(702,9335169526510470766707),(709,134705409843314),(710,134705409581170),(711,76171182000650979570343951),(712,124808731189362),(714,134155586650226),(715,134154512908402),(716,6368825186185023938097789209231366),(721,20771520163811004558456401839370944518),(729,139104933027954),(730,14943150779228091572246),(734,138554908246131),(737,1062978720179241074),(741,1693419988130267192),(742,1693419988130136120),(743,1693419987324829752),(753,1711436585663037532),(754,1711436585663037500),(755,1711436585662906428),(757,69520835506141546326319119),(764,424),(767,563003285641101341),(769,9335174024612942643314),(770,76473450479741741410123921),(773,175929444237344),(774,69953138594112420575669741950050074664),(775,213856219643910),(776,1008919576832491553),(778,218254266155014),(779,213308745809960),(780,34456636623030742931537938),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,3449143),(785,508966138030817312),(786,1139547609016713330),(787,3547451),(788,183623744012302),(792,23575160390722379587903498),(794,71946777681972486200700469567958466566),(795,3186967),(797,3186971),(800,420),(801,3383583),(805,3514655),(807,856725237611053821546581344315),(809,32438948806682),(811,3187043),(815,3186987),(816,846853145309220565352855535686),(820,3383599),(821,56628540162062),(822,558506282278354993),(823,3547439),(824,3186995),(827,3383607),(829,5132063720829662211350192033341555),(830,17594266632214),(831,3547447),(832,8633787858466026315806),(834,3416379),(836,1612345298024710199),(844,3547457),(850,3318087),(856,3318099),(859,3481935),(860,3514703),(863,10551929453568162258970),(865,3383639),(866,3449175),(867,3514711),(869,616566985867709923647262515232),(870,1053965468711075873),(871,1896141890718720050),(872,3514715),(874,1085496717980950733),(878,542278793642921171429886263318),(880,1396172513092231190),(881,1058466323049701515),(886,3449191),(887,3481959),(889,33853797224871843798065196),(893,3416427),(898,10604478497),(900,563003285842886688),(903,175925887369248),(905,68723436568618),(907,15033679905),(908,3416435),(909,3449203),(910,503677388511116232134092336718140674596908),(916,138546049278000),(920,563016481593065532),(921,2332729673507765141262236626706442),(922,63779392733266),(923,1008926173902356513),(926,35364179619045444489150503),(928,16174424142),(981,9150593984536427307062),(990,8265105217604838694970),(1009,9298276029016866521177),(1038,8671014676762847412338),(1039,2332729673507765141262236626706454),(1040,8338914710249687531634),(1041,9150621011627119288416),(1045,770202407363797126),(1047,3449209),(1049,26296202859673312393682958),(1050,66524144861216),(1051,1058473471284658290),(1060,66528037576736),(1062,58827899101234),(1063,136354475982937),(1064,68727060520992),(1068,1777867),(1070,11142914413086481104910),(1071,1695889),(1072,3547423),(1075,1139547609688113266),(1076,1360143716006101034),(1078,175929444204576),(1079,76473229100791863598235762),(1081,15637291056),(1082,6490997545790706143291930548224032),(1084,15053047625036465766440),(1085,1360145915297792014),(1086,123155906691105),(1087,3221569574),(1091,842271545871089778),(1093,1396182408629731366),(1094,3758358545),(1095,14430052502),(1096,76473708761182570668073075),(1098,129207784546474),(1100,220455571390504),(1101,1013430877135569050),(1105,1035951071812124711),(1106,3514721),(1107,508960090112852000),(1109,76171477058551791911370810),(1115,8264992611671437213754),(1118,15772262570),(1119,139103322218696),(1120,1139531116141191322),(1122,3481903),(1123,508937546768842766),(1124,8523413693780991590534),(1125,8855491060922825105507),(1126,1843407),(1129,103372345069028722682322966),(1130,111834161457776018038775858),(1131,100954161428932486692036622),(1132,56628540211214),(1133,139103053766856),(1135,1117015865104793657),(1136,9335174015815440072885),(1137,1139547609419415666),(1138,1058470171944542378),(1143,1139547610090455154),(1149,139104395993309),(1150,3416411),(1151,1139547610493419634),(1153,9187460451637516640371),(1154,66528037232672),(1155,7583793184),(1156,15200626076826045120544),(1157,138550948626493),(1158,1035930179346415677),(1163,3481969),(1169,101716705247376),(1170,68723436552224),(1171,1035947773277192231),(1172,66527433523256),(1173,794657),(1176,3357699280767509741582),(1177,1918659564040838266886),(1178,3947837442596651810822),(1180,164380478373928),(1181,7626810007714714941075601494573086),(1182,1360145915297710094),(1183,1117021357562339383),(1184,16643465271),(1186,1117021362931564587),(1187,175929444237368),(1188,3800263490556664102922),(1189,1974479),(1191,129207784136843),(1193,8671005666816961405067),(1194,96723216208173269390852128),(1195,1139543212648317098),(1196,1139544862318485724),(1198,139100906021032),(1199,990912327095312498),(1202,7584153648),(1206,1058466323049865370),(1207,16107307057),(1211,8486430074260350001227),(1212,1013428127551529110),(1213,986406529451376754),(1214,1657393389933256752),(1215,9150666053128802877545),(1216,14430077078),(1218,1040449725315334286),(1221,1671367),(1223,136904298930380),(1226,1135044010866049139),(1232,9335151511563212128460),(1234,413),(1235,17833685210871661313736710),(1236,7969961798984629567622),(1237,1974497),(1239,1843345),(1242,15435489319),(1246,1139544861244612796),(1249,819734300642762767),(1251,120410617782426),(1253,1139543210299195549),(1254,76473745654669071705899190),(1255,265738768441663502),(1257,1761313),(1260,1441220603993653277),(1263,1139531116141150362),(1265,1040449725517127830),(1268,1139539913509298381),(1273,1058470170803519626),(1274,1288072926284996630),(1275,9663946783),(1276,1035951070201561121),(1280,1058459725509836934),(1281,1080977169931173903),(1284,75264635363109005894017224),(1287,1139547610761887858),(1289,1121523315976364201),(1290,1121520564311597170),(1291,1135043461243666545),(1294,1121530463808970968),(1300,1053962165612404779),(1302,7969961829223347151006),(1304,9298276035065322029170),(1309,1139544861982859464),(1311,98416425255046),(1313,75264155635160452833616006),(1314,13893034119),(1315,62127708831775),(1317,224858516987944),(1318,26297235985448724523532298),(1321,68312278770055771986509938),(1323,1099002568523825266),(1328,1441218405239021600),(1332,9187564045425673175154),(1336,8855364999162297057311),(1337,571990864304198780211976994847),(1339,9298240006267967471818),(1340,6510280736),(1342,1666466567536140370),(1361,1040445321497026649),(1365,4026990640),(1368,623997044324473768516387455091),(1369,9187491979034602586227),(1372,1139534962686836850),(1374,1771076599854733115406),(1375,9335043406478376927403),(1376,990912328638914717),(1382,198465338834984),(1388,127008761258150),(1389,71032915275520298536501362),(1393,28110587807869520008265734),(1394,14430126281),(1396,3758489632),(1397,1099002568590942322),(1400,1950085029078229006),(1401,9335174016363585175666),(1405,9335169523759611019379),(1406,626472622134709627167352127603),(1408,1139547610493157490),(1409,1121511768487010418),(1415,1139544862318362829),(1420,12618090908207934595091),(1421,1085496717980852429),(1422,136903762043084),(1423,1121523315976560841),(1425,1441220608355901472),(1428,1810649),(1431,1441220604195176480),(1434,1121528813870399704),(1437,108208048433055081739894822),(1446,4612203994514123972650),(1448,130306826453197),(1449,986406526230118514),(1450,123159866687693),(1451,66526963794007),(1453,1139534963089514610),(1460,9335038907277064642675),(1461,1062978719843999944),(1462,17044175241230),(1464,13651153627726985224245),(1465,1139547609687883890),(1467,12617969311018801094687),(1469,13208413748962376736809),(1472,8043748803866770071667),(1475,17531416866987303042629638),(1481,9335169526510470668403),(1484,9335174026812368273522),(1485,58827831918618),(1486,12618090910408166268950),(1490,202317723312173),(1496,12765664862997775466522),(1498,1288047087694594065),(1501,63779392602162),(1503,968387729405624455),(1504,37783396483989687744757812),(1505,9150638968851158327395),(1506,1823996883291488266),(1510,26038665265),(1511,1824007878944710662),(1512,43432857034774),(1513,27112407089),(1514,127558852591715),(1515,139102986346675),(1519,15638143180),(1520,1441182120080048145),(1522,10551947455322220896270),(1527,1008919579853389968),(1529,1058470170803470504),(1535,1040455772025569414),(1538,8523413693780588937350),(1539,1040450824827379878),(1544,9335151502766045102236),(1546,11437499272096421175334),(1551,10994750418568285085706),(1553,12987503185538090393632),(1554,113260302041103),(1555,9335174026808475754610),(1565,164378196393990),(1567,1139544861915750605),(1569,1058473471284396146),(1571,1139539913509134509),(1575,1139547610090717298),(1579,1139547610761625714),(1580,8634112154473641828406),(1581,9335174029561348718773),(1584,7969961829223346978962),(1586,517946396431958042),(1591,1121528814205984944),(1593,1139547610761617589),(1600,1630362445917470779),(1601,9298167939323516395550),(1602,11807033199946923212832),(1604,15053101674829869383732),(1607,132506251935759),(1608,76171514199766513923932342),(1610,9335137993614417010803),(1612,1013430325232271517),(1613,927841589400092687),(1614,16980320444),(1616,1058466322848104590),(1617,13872496536165609562167),(1620,9298276032309361516649),(1624,9298240006267967209642),(1625,481941791085092943),(1629,9150404784419448447030),(1633,1139531115805499549),(1634,4026990624),(1638,16711753912),(1641,96722330548270654896406560),(1643,8486430102296889712670),(1645,11437499272096421175318),(1646,13577884589029197217822),(1647,626464461073684928479320195186),(1653,1974350),(1655,9187564043226314096808),(1659,117659959279639),(1661,131951059501088),(1662,202317723697169),(1663,1139547609419292786),(1664,47834259308566),(1667,1117019163639873575),(1668,50031738830877),(1670,9298167939323515895838),(1671,1017931725836279922),(1673,11437373169657520111647),(1674,747734221765796387574675292166),(1677,11437373171306787553299),(1678,1288072926217846806),(1680,1008919576832638991),(1682,9187537018878160076914),(1683,819742001720664094),(1684,8855419042361449373723),(1686,34456525915544702910005271),(1688,91284894117785883143143462),(1690,1837537373954220104),(1691,517973337956999210),(1693,1058470171944542394),(1696,1121530463808970936),(1697,1139539912234213546),(1698,1085496717511073962),(1700,463914196288331787),(1701,1751930493697449994),(1703,7261399777570449922909246882938918),(1705,2147737617),(1706,9335174015265684258930),(1707,13872496542763753201720),(1708,24696987756),(1710,891425031574052344718489354278),(1712,121510397894811),(1713,767614100285683726121861111835),(1714,16624648679264642234662918),(1715,2029376059480547147786),(1716,16624648679265192862998538),(1721,61479310120983581885907971940762877992),(1722,58827899101210),(1723,8195009592078595304595239553302568),(1724,222653185146895),(1725,14316033520725496619046),(1727,7583760416),(1732,166033839407118),(1733,1974417),(1734,1414189110893436978),(1737,1139543212715114672),(1740,4132543606551738744881),(1745,4125806661722910735585412702219999988033052682),(1746,7261399777570449922909246547361830),(1747,60150082105389207237533856302507589672),(1752,234214120738668559),(1755,27504981055796855435386886),(1756,238046415151121),(1758,309521583996839002460630941736),(1759,4169450602750603288608),(1762,9187564043225575850098),(1765,16644489273),(1767,4026925088),(1768,1080966169043075104),(1769,563008781253271600),(1770,409868250168680467),(1772,13872514559911175979064),(1773,136351656050720),(1778,416),(1782,1121528813870317752),(1783,166033839439910),(1785,12027736552154121953286),(1787,4612122918723365871656),(1789,2029376062228789387274),(1790,9150593986729276547159),(1792,1058466322848489614),(1794,1117005969499996217),(1795,1139540462795194525),(1799,1824007880823758854),(1800,1139539913509298376),(1802,9298240006267967348906),(1803,13208386729564038815799),(1807,1080992565912535083),(1808,708177872841491411418101317646),(1809,1504245711217672223),(1812,8486322015906839584791),(1815,13824679951),(1816,9298240005716868702286),(1821,1360215734286155790),(1822,9298140900131283918875),(1823,9335137998015014060177),(1824,1135035761441079339),(1825,9150666051479267893455),(1827,1058470170803527819),(1828,896339319089276680710371368990),(1831,202318529044587),(1832,1819516375354712104),(1833,108203325485551235583762470),(1836,428),(1837,896339318646771018263444283420),(1839,886435798775119776134854410298),(1842,138554572242993),(1843,990463861641951598581708652594),(1844,131955220398129),(1856,11544100917),(1859,75264635367613152391233704),(1861,517972784979566618),(1862,1121528813870301368),(1864,11437526324480443850790),(1866,517963990832963606),(1868,175937967030304),(1869,75264524642109967430238414),(1870,32340684329751772506767375),(1877,130306021081230),(1881,68725987041312),(1882,7584186416),(1884,1116992773749678110),(1885,1117024661197946937),(1886,9335137998015014060238),(1887,7600896313666168094752),(1890,1080977170870697999),(1891,136343468826656),(1896,106394770294026689950515216),(1901,927827290380279867),(1904,981863889644036127),(1905,9150620967646654177296),(1910,1612345298024603689),(1911,1121528813870227632),(1916,8634112156672665083962),(1917,11142315362309506523184),(1919,15053083657681976754216),(1923,9187564045975429071030),(1924,108203325485551235583762487),(1927,563016480385097815),(1930,10604380193),(1933,8670987641972487307402),(1935,9298240000211928178720),(1936,9298240000217968279584),(1937,138546048884768),(1938,1932092624492707862),(1941,14563418144),(1943,432),(1946,1040449725315743886),(1950,1139543212648005808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536742 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a075c0290ef1 0x3ac3b5876d08d2 0x16c01580150eca 0xee40a740eb801a) (w 0x93c38d86408213 0x2ac43b2892b0fca 0x3ac4e982390212 0x3400a802b00b6)) (q (w 0x28c3e0402b8052 0x28c408405b8f8e 0x135c2e0805b0492 0x3c7c00a800d0052) (w 0x342e084d700b6 0x3a1a02dc029002a 0x3412d805b0b7a 0x5840b28029002a))) (q (q (w 0x15d2015c04f0056 0x2164559405b8a82 0x3ea051c4890986 0xaa075c02b1356) (w 0xa4075800d019a 0x48409b8764819b 0x5426b851f019a 0xac4d580eb0052)) (q (w 0xa8c11788108053 0x133c5cc81330eca 0xa43b0825b001a 0xae3b08013002a) (w 0xc448482bb0531 0x1a3c4088e65120e 0x282066c9a50e16 0x7c40fa827d0c3e)))) (q (q (q (w 0x3341c98925165e 0x269434786d9015e 0xac03987691e42 0x2e642e084d70a3e) (w 0x96c00a800d0052 0xdac56d82768057 0x4cc039c0a71a4a 0x2e64015819b01ae)) (q (w 0x96c00a800d099e 0x3c6c183402b8052 0xfbc1b040a18012 0x4cc58f80a1014f) (w 0x432057c4cf1732 0x11a066c377020e 0xc1c286881d02c2 0x2e6406689f306d6))) (q (q (w 0x2412a4047899e 0x1e26780a7000e 0x2bc003804705dd 0x54006802b13a6) (w 0x262a003c02904b6 0x1c28388370102 0x540068029099e 0x2646587fe800f)) (q (w 0x1d52006c0070ee1 0x563ce8147135e 0x24d444c82211ccd 0x37bc0e381050053) (w 0x13dc305827d10ba 0x1f1c6e8817309e6 0x1f0c77c8e5f0f8a 0x19bc4d2868f04b6))))) (q (q (q (q (w 0x190438d86ed1e5e 0xbc460a402b800e 0x87c42681731df6 0x383c7038926808f) (w 0x15d40af81710a82 0x24340fd80311bde 0xaec15e80470ffe 0x6cc745884d0572)) (q (w 0x96c015821f001a 0x19bc4d2870b0d1e 0x362ee8f2f0cfe 0x24d42c482410e69) (w 0x2fc05b8def0812 0x5e40b9868909ee 0x3be472f87c50f8e 0x3cbc337825b0f86))) (q (q (w 0x1c320871b0dda 0xa7414082708057 0x269434788070ffa 0x3cbc313867f0cde) (w 0x177400386410e36 0x29e00682390056 0xf3c06c82c91c51 0x29c0d98e8b008e)) (q (w 0x96c00682390056 0x36797867f0cde 0x1f143e38e4f0f99 0x3400389a50e16) (w 0x29e79188068057 0x2be015800d000e 0x87c0d980470089 0x5cc1728238808b)))) (q (q (q (w 0x1ff405781af0582 0xac10f8045101a 0x19bc33f8627001a 0xc1a006c0071e5e) (w 0x26bc3ae402b96d2 0x82022c7a5028e 0x2ec40640018002 0x15440340af90a2)) (q (w 0x87c12980af1022 0x35cc05d876080ab 0x21b4483827d057a 0x17044d2868f0062) (w 0x190438d821f0bba 0xaec15e8d66815f 0x21346b180e701c6 0x201c70f879f1d16))) (q (q (w 0x135c3b2821f015e 0x96c00680010cfe 0x60038f2f0cde 0x1c00080550ec9) (w 0x121c07789bc8003 0x201c0fd895480ab 0x2ee12d820e815f 0x20d413a801f12dd)) (q (w 0xafc05d878b101e 0x201a066c25b009a 0x87c4d2868f00fe 0x17c203fc6410e36) (w 0x150430780990246 0x185c2ba8171006e 0x7ec0188def10f6 0x19bc4d2870b0d1e)))))) (q (q (q (q (q (w 0xae474581b31e5e 0x87c42682bd0576 0x170403f877301af 0x3362ee84d7019a) (w 0x203c4d7896f1069 0x1a3c12d80af01ae 0x280c46b40e7934a 0x15446689af0fd6)) (q (w 0x6cc42680d70572 0x33407385c100fe 0x1ae400684d70bba 0x87c00080071cb2) (w 0x39940c240018eca 0x29c10f81b30e26 0x600387650002 0xaec15e80b71ac9))) (q (q (w 0x213401b83cf1bde 0x1dc471d81b31d16 0x19fc10f82670cde 0x7ec11c80071e5e) (w 0x4c4164879e801b 0x21341e780d905ea 0x344038e1f1d16 0x3cbc3378765043e)) (q (w 0x316a000c001000e 0x96c4778227049a 0x283a006c001000e 0x1a5c2a088a51846) (w 0x36fa02ac60b0c46 0x2dcc62b84630a82 0x3ad202ac0550572 0x148c1ce407f83f6)))) (q (q (q (w 0x1260248cfd00c6 0xa9c48382b90669 0xbe412e887e80c7 0xae46c682150cda) (w 0x32042a0838318ae 0x14ac34786270df6 0x6cc4d28f2f1bca 0x3b400684c50ee2)) (q (w 0x1d9400080070bba 0x2cbc1028208816f 0x10f450b8ae9198a 0x96c4d287730d1e) (w 0xc00380b70eca 0x2dc3bc40cd809e 0x17040a48770816f 0x33400380010ee6))) (q (q (w 0x1dc205bc765016e 0x5c413440cd9ba6 0x2de02780b681af 0x18941e88f251cb1) (w 0x1dc40a4877281cf 0x11f44d7896e81d7 0x2dc12d89a50d1e 0x26bc15c8cfa81db)) (q (w 0x180c21c88bf16e6 0x2dc000800d09a2 0x1d92077c00701da 0x204207dc0ef1e46) (w 0x17043b280fb01d6 0x3bc00380ed0002 0x49c1c785f481d7 0x12476d40ed892a))))) (q (q (q (q (w 0xae415f80ed0e8a 0x21ec1a68281128e 0x26bc3b888cd03f6 0x396435c813f0eca) (w 0x19bc4d2870b0d1e 0x1c07580b71e5e 0x10e42a08a3a8093 0x16cc26886031ab2)) (q (w 0x1c2c0008049001a 0x1dcc00380b7134a 0x3605f80d68003 0x1d940fd80cd0ef1) (w 0x63b980070002 0x29e431b842b0181 0xc76382bd0c2e 0x3cbc33f888b002e))) (q (q (w 0x3a4200bc21f097e 0x1263e182d302e6 0x1da405bc42b0419 0x30544518259003e) (w 0x9b42ee825b0092 0x19fc1408cc5111a 0x20d40fa81f11e5e 0x7fc53c40498222)) (q (w 0x84205fc7c10e96 0x1da41578b9306f6 0x183c019894b0cf6 0x57c63280911c1e) (w 0x30540b881df179a 0x12405f82bb19b6 0x3964452888d04da 0x7d40f88f2f0cfe)))) (q (q (q (w 0x466282b9106a 0xce00384d50502 0x5a024c08b0efd 0xaec66d8e8b0122) (w 0x29e43b884310092 0x3314003803319a6 0x1a3c72c88a50502 0x7c4797867f134a)) (q (w 0x83200bc83503ea 0xce3e0874b03fe 0x17d2045c94b0001 0x1d543a6874f05a2) (w 0x96c00f80a500ba 0x6fa05fc26d000e 0x1f445e6893d1a36 0x1da405b87f51146))) (q (q (w 0x96c268808b017e 0x19fc3378835000e 0xae46f286fb1e5e 0x223400b80330576) (w 0x2fe1408cc504da 0x1d541a18bd51901 0x272c2a08509078a 0x1c01980bf1b26)) (q (w 0x379437d888d04da 0x331415c883503de 0x24f2019c2810002 0x8fc5e680bf837e) (w 0x222c024864f0126 0x5cc75f83d104d2 0x2434045804b14a6 0x1b44662800709a2))))))) (q (q (q (q (q (q (w 0x19fc3378e59114a 0x20d40fa81f11e5e 0x1da410684310846 0x1a3c0198cd3016e) (w 0x96c0008281134a 0x73472d404b802e 0x150402482bf0f12 0x1da40258aa31b26)) (q (w 0x334c10680b70862 0x7d415c80170066 0x1a3c37d81ef03e2 0x379441a8cc5114a) (w 0x1c12d8e59134a 0x5e3bb82810002 0x2f3410e825d017d 0x3cbc3378dcf109a))) (q (q (w 0x362c0a7403384fa 0x213200bc0170002 0x1260cf821f05e6 0x5e00089ab002d) (w 0x93419a88e11aa9 0x12e47782270496 0x21a2045cacd0a09 0x3a3205bc1ad03e2)) (q (w 0x15842898199163a 0x141c2758f0719de 0x3060648416817f 0x19fc33780470ee1) (w 0x1d94003876f1e5e 0x96c268804b008f 0x1d42025c017000e 0x9ec4468a791b16)))) (q (q (q (w 0x135447f8b010846 0x96c0258507017e 0x32600b8001000e 0x1c12d84d5017d) (w 0x89a066c001002e 0x11c47d88ef17ae 0x4003825b09a2 0x273206bc0c9002e)) (q (w 0x35c28383bb131e 0x5c000825b0192 0x35e05b871c8193 0x2c3a066c0cd0095) (w 0x263c02740eb9652 0x3342d988ff01d6 0x5c064804b0a0e 0x55c76340178002))) (q (q (w 0x353a025c0170eca 0x1a3c17d8ae9059a 0x32632086ed134a 0x34b2066c27f1b49) (w 0x99413482cd03ea 0x269434782fb15d2 0x992075cf2f0cfe 0x1bc0df89a71af6)) (q (w 0x252c68d87dd1a92 0x134412d80a50ed2 0x5cc000867f008e 0x203477d81f5016e) (w 0x19ac797866f0eca 0x1c00b8e41100a 0x1da465987dc81db 0x34243c7801f0772))))) (q (q (q (q (w 0x7e43ae80ed0fe2 0x203472088051df6 0x1c00b8f2f0cde 0x7e00082890eca) (w 0x1b643fa861f0405 0x9f449281f503e2 0x3b64d2868f165e 0x1f442cd80c50bcd)) (q (w 0x84c30f80330b2a 0x1da44a580ed109a 0x1b64268825b014a 0x1cbc16080470002) (w 0x9f449281f503e2 0x2694347801f165e 0xbfa019c765000e 0x2f3449e863b006e))) (q (q (w 0x35d4426821d04ba 0xb04797866f0ee2 0x2cbc13e827b124a 0x7c01989a50d1e) (w 0x4843b280070096 0x26ac000401f8512 0x80200fc01f0067 0x29611c813f02e6)) (q (w 0xdc13481bf0c61 0xbdc10e8bcd01a2 0xb140b9866b1aea 0x2141608dd30e26) (w 0x19fc43e83c113f2 0xde0d98f2f0c4e 0x5cc17a82f70401 0x8e409f88051df6)))) (q (q (q (w 0x14ac4bb80f2810b 0x132c0a883b90236 0x195c31d87f30ea6 0x7e410e8bcd014a) (w 0x1c4c1628d7505ee 0x48404282c11ba6 0x1dc43b281b3006e 0x189c33780470002)) (q (w 0x7c00380171e5e 0x64c43f401f8066 0xce141816b1252 0x1bcc358833d0cc1) (w 0x21e201bc1f117a6 0x17845ab40479496 0x1b1c22080371556 0x169c2d48ca31cb2))) (q (q (w 0x269439282810b9a 0xdc78787be806f 0x1f343e087bd1156 0x7c26b856d04b6) (w 0x8e44e980170002 0xc0464440378096 0x8540f88d990c3e 0x16ba042c84d1556)) (q (w 0x1bdc39085010602 0x21415e82bb0c3e 0x1f8c65185cd0066 0xa044d287250ff6) (w 0x342cc40338366 0x1bac006c4cb0236 0x7c40fa8d750c3e 0xcc6e982c1058a)))))) (q (q (q (q (q (w 0xa0401b81b304de 0xc00f84d70ada 0x479786270cfe 0x1dc411c89d3002e) (w 0x32019c04b000e 0x7c40fa8d750cae 0xb140248bcd05ee 0x1e8c4a28dd30582)) (q (w 0x1dc401987cb102a 0x19fc001801f09ae 0x1c00b8f2f0c4e 0x44d5804b0472) (w 0x10a45f08df68007 0x1da43a585410bc6 0x37146c58c6f0b36 0x2ba421181ef143a))) (q (q (w 0x7c0008a79198a 0x2694397868f0006 0xbba006c0170f9a 0x1c243bf87bf1582) (w 0x108c594858b0bfe 0x3413d8ded1a82 0x324426a87cd0f82 0x96c00f80170002)) (q (w 0x6c2006c0070006 0x26943478b2f0526 0x203415e8da68067 0x3bbc0f789251b9e) (w 0x37b41a4830706fe 0xcc13d827d04fe 0x15b46f286fb001a 0x5c0008c91098a)))) (q (q (q (w 0x1c001825b003e 0x600089ab009e 0x3c41040038ec6 0x21c1828f34800f) (w 0x26943858188801b 0x9b200bc04d1afe 0xa00fc00305da 0xaec171403385da)) (q (w 0x3cbc4838d7f0cde 0x1260d9803783f6 0x12e00087f50fee 0x1c0427b85510ae1) (w 0x1ac032860f0c2e 0x23448482bb057a 0x2c0fd890700ea 0x1c2c12b87e70fd6))) (q (q (w 0xa6c029404f934a 0x2ec404682bb057a 0x1e5c00581fb120e 0x1f92029c79f0f36) (w 0xd4c0298257009e 0x254c6f289f311fa 0x17744f4828d0ed2 0x147c00f8003148a)) (q (w 0x13e3b284d31a76 0x388402f885f0eb9 0x34ec72c82a30c96 0x1d940278d0d09a6) (w 0xa7a027c4d31a76 0x14e00f82c30802 0x4943df40858f8e 0x1d2c02c83ad1d66))))) (q (q (q (q (w 0x1f1c3c98d5300ea 0x1b940cb40a58f9a 0x1f1c0fd805915e2 0x1f0404280a4818b) (w 0x3cac5794085809e 0x14c3fb81f3184e 0x7c001828b009e 0x14ec0d4831a80a7)) (q (w 0x3f4485849f16a2 0x2c1f6896d01b2 0x3c1b880430ee6 0xa8c3bc40a5948a) (w 0xc02780a504a6 0x20a027c053010a 0x10c46d8e010766 0x290c4154053801e))) (q (q (w 0x21c0ec83691a86 0x4a4165408380a6 0x1efc03a881f00d6 0xe5c3e387930f82) (w 0x1d8412b876a810b 0x6a42a0853b06a6 0x23f438580370aea 0x40fd8de5134a)) (q (w 0x20c3b4805309ae 0x1dcc00f8003148a 0x14c0418769010a 0x147c00f8003148a) (w 0xeda029c04f09ae 0xc522804308c6 0x3140ec404380a6 0x1e4c3e080850ed2)))) (q (q (q (w 0x13c26b851f003e 0x1fc2042c04300a6 0x13c1518f2114e6 0x94c042804300a6) (w 0x2fca021c053010a 0x2c7c50a80a11402 0x13c02184cf1426 0x233400f8003148a)) (q (w 0xfea021c8cd0e2e 0x1946bc8b870e3e 0x1c64121804f80d6 0x2346f2890700ea) (w 0x477c8dd10016 0x29143b980430b82 0x14e0078003003e 0x2c0d9808d0395))) (q (q (w 0x1940fe885f0eaa 0x19bc15d82bd00be 0x3cbc4838d7f139e 0x29143b981fb0002) (w 0x14c0218003001e 0x381c3bd40538bba 0x1e4c72482bf0a82 0x241c02986fb0572)) (q (w 0x14e3b980431bca 0x3bb45a6808d1d39 0x3be43e6800b00ea 0x190437687c50f86) (w 0x2166bf89070486 0x194720894910fd 0xaf442881fd011a 0x90c042800b139e)))))))) (q (q (q (q (q (q (q (w 0x3cbc4838d7f0cde 0x1e4a042c1fb0002 0x10c029808504a6 0x3c0018a450ee6) (w 0xf84049858880a7 0x1c64121804f01f2 0x1efc6f2890700ea 0x1f1c3c98ef91ba2)) (q (w 0x10c00f85c10002 0x57c27b8964810b 0x2e6c3b840a19af2 0x7f2052c22301c6) (w 0x273c12182bd0142 0x40fd89071afe 0xa92050cf2f0cde 0x34a4070819d02b2))) (q (q (w 0x1ffc70f88070012 0x1bec33780a50142 0x17046f28f2f0d0a 0x14c0428043003e) (w 0x368a052c5dd0143 0xaf40b6871906be 0x21fc6f2852b0486 0x7ec0d98ae91b9e)) (q (w 0x1e6c34087970f3a 0x177404280a50f3e 0x14c021801f0b82 0x1f1472787c6810b) (w 0x2694050870b0546 0x2140298d0d0086 0x1344522800680a7 0x1f1c14f801a800f)))) (q (q (q (w 0x34a4329401b803e 0x23bc109829f1c3e 0x7c003801b09a2 0x38f40ae80a6810b) (w 0x1c00d82a3010a 0xc02180530002 0x2c007829e800f 0x21443d288ef0462)) (q (w 0x14c00387930f3e 0x7c0018a4509a2 0x1ccc3df40078086 0x1da44be87cd0056) (w 0x1d402c8065001a 0x1f143e387c103f6 0x269438584d7072e 0x6e00f84d5163e))) (q (q (w 0xdc006802b1c81 0x7ec42889cf00b2 0x2c7c26b80010ee6 0xda029c01f09aa) (w 0x135c0008a731452 0x21453987ea810b 0x135c00d804b00a6 0x3403187cc8037)) (q (w 0x1d40fd805912fa 0x269438587c50f8e 0x18c720404b803e 0x273c02c8037001a) (w 0x135c00081fb10a2 0x6c0258773003e 0x1e7200dc043000e 0x6c3c9879f0092))))) (q (q (q (q (w 0x10c000800709ae 0x25e45044007919a 0x13446278a57003a 0x1c5c003401b8b66) (w 0x1d52003c94b119a 0xd2421d40438772 0x1e01980068093 0x1d82025c43b1bd9)) (q (w 0xcc0038003000a 0x7ec424809c800b 0x1c538879280a7 0x25bc61289ce80c7) (w 0x144d78063000e 0x362426d8628810b 0x7ec4d78c2519ba 0x2143cd87950f3e))) (q (q (w 0x17e448b88c50d6e 0xc1768007000a 0x7ac4d78c24810b 0x17e446280070316) (w 0x1d204ecd7f03f6 0x35cc3b08c570b1e 0xa5c2ba8541013a 0xae415d82bd0366)) (q (w 0x18c4838925006e 0x135c002800103f6 0x17e448b85c1010a 0x1c00f86410e36) (w 0x63b9800305da 0x2001c9af0e2e 0x601980031e2a 0xe054809f022d)))) (q (q (q (w 0x273a002c0070025 0x1d943b3807107b2 0x163b08005000e 0x400289ab0e2d) (w 0xa1433640018066 0x1e14a8000800b 0x4e4018b4d1029 0x20344bf893f1bb1)) (q (w 0x269439287b31016 0x4e009880e803f 0x2019c22d0001 0x221c000403785aa) (w 0x216085800080c7 0x204ec1030001 0xadc000409f8562 0x29616d80008143))) (q (q (w 0x892053c0070371 0xba400040a9800e 0x3461758000818b 0x2070c2b30001) (w 0xaa400040e3856a 0x3be155800081db 0x22da079c2330001 0xab400040fb800e)) (q (w 0x40e639800081fb 0x34c2083c6e30001 0x2c0c0004109800e 0x4365ad80008217) (w 0xb4a087c95f0001 0x1c07a4111800e 0x45e4ae800081eb 0x2090ce470001)))))) (q (q (q (q (q (w 0x6ec0004123988e 0x49e64c8000824b 0x2e1a098cd0f0001 0x1c60f4137800e) (w 0x4f616c80008277 0x18d20a4ccc30001 0x1c2ab414f800e 0x611b800082a3)) (q (w 0x18620a9c0070319 0x1c0954157800e 0x3ae00380ea8257 0x2afa003c007009d) (w 0x13e0528149091e 0x24c04a8c590b11 0x114c5b940938166 0x32ec2c1409f813e))) (q (q (w 0x200a0a4cc590f72 0x2d343dc41599786 0x20d43c8415d8f62 0x5dc378818e82c3) (w 0x5843d1416d9a96 0x53c0208e0482f3 0x10605e867f1a26 0x53e3d9815d0f69)) (q (w 0x349c3d289d90ef5 0x27c627415d8f46 0x49c382409f91de 0x4b4008867c824f) (w 0x3402008ce590c96 0x37f43d583db017a 0x396436387690952 0x61630e83ae82ff)))) (q (q (q (w 0x1d8a06ac0d50f5d 0x44c087418984d2 0x32a470b410f87da 0x44e3dc8805101a) (w 0x1ec20c5c6cf0c81 0x35fc6838281002e 0x5e2fc88c51bde 0x1dba0c6c7730352)) (q (w 0x6a40c7c1fb10d2 0x6463b185f9118a 0x1e7c07f8ebb1a25 0x8e43b18191032f) (w 0x6363208621031a 0x37bc0f488690bd5 0x5c3b9419183f6 0x4c03c814e802f))) (q (q (w 0x54c0964013803e 0x79413c4079889a 0x35fc0fd80750486 0x59c04681870ee6) (w 0x13415c80010246 0x17e401088c5002e 0x26d4463414f89a6 0x53e0c6814e82a7)) (q (w 0x57c0cec1950ae1 0x2bec0cfc1c30a82 0x194046861b15fa 0x90c03a800100d6) (w 0x1c2c0268d7f0572 0x53c0108773134a 0x372c138414f831a 0x231431087630ede))))) (q (q (q (q (w 0x26942fc86410d1e 0x29444d81448347 0x126c10380ad0142 0x15bc41140ad827e) (w 0x75c3b784231c2e 0x6ae11c80bd0296 0x6ac3cd8f090f45 0x1bbc31081970346)) (q (w 0x1d8c05685f90c82 0x2b60c6814f0472 0x53e29b819f1961 0x44c2a1819d1269) (w 0x35e40a7801f0026 0x2bc4000806b011a 0x35fc0fd82b90486 0x8438586ef009a))) (q (q (w 0x134c4d285f91e5e 0x863b980ad031a 0x2820a7ce150141 0x38540ee80010006) (w 0x84c05040038a6e 0x50c001875e833b 0x24ea001c13f09a6 0xbc3bb419f9d72)) (q (w 0x1c2c2a181fb0ede 0xc00f8113134a 0x8e43b18197033e 0x1c9437786210042) (w 0x2b44d285f90c82 0x23468a4003831a 0x6a40f280218002 0x1a3c018818f005f)))) (q (q (q (w 0x241c6bf82430572 0x23147978af100d6 0x2b64d281fb0bf2 0x40426d8b19000d) (w 0x7ec4d2870b0ae2 0x4062fc88c51bde 0x57c4a480b50b69 0x23146f78101039e)) (q (w 0x241c6bf82430bf2 0x7ec7978af100ca 0x59c3b48187005e 0x3284091828d0f5a) (w 0x2b43d887a913d2 0x6f4578805900d6 0x177400185c109a6 0x3964363864b1e5e))) (q (q (w 0x17e44628de50e32 0x241c6bf82430572 0x24e408440b583f6 0xc4089c1c70203) (w 0x1e6c3c8817310d2 0x2314347851f016a 0x241c6bf82430bf2 0x8a205ac9a503f6)) (q (w 0x19f43d681a9012e 0x23404980f90002 0x2b462c87b3000e 0x177400185c115e2) (w 0xae46f287191e5e 0x7ec4838d7f0486 0x4140104007816a 0x21a446c80310352))))))) (q (q (q (q (q (q (w 0x1e6c3c8879d02e6 0xae412180b5000e 0x23144838d7f03f6 0x1e4d285f90d1e) (w 0x860e489390275 0x1dca056cd151b9d 0x36dc3f34007800e 0x2014099867d059e)) (q (w 0x21fc4348191006a 0x9f43478031120e 0x7ec03a806b1afe 0x2d62fc88c5134a) (w 0x9f403a806b005e 0x241c6bf80310572 0x269434784d303f6 0xbe3b185f9118a))) (q (q (w 0x185c01c865f014d 0x37bc0f582cf059a 0x5cc0fd89070062 0xbc3cd87910f4a) (w 0x26942fc868f118a 0x25f4402402f8a3e 0x23400040f98ffa 0x5cc4348d150352)) (q (w 0xae413e806b01f2 0x241c6bf803115e2 0x1c2c3478f2f03f6 0x6362fc88c5134a) (w 0x6343dc8e4f0f65 0x1e920c6c9a50e16 0x6340c7c79d1c9e 0xbe01789a50e16)))) (q (q (q (w 0x63610b827d04c9 0x2f4c6e782cf0211 0x375430a8d790cc6 0xeb43f58a7706a6) (w 0x3b1403580650266 0x1d5c408851f00f2 0x17e4462879f1aa6 0x2dc06680c88323)) (q (w 0x644064c009100e 0x23143778621031a 0x39642fc86410c96 0x1ed43ff881101fe) (w 0x17042698007005e 0xb5c38b40078006 0x3360d4814e805f 0x53e12c89af1145))) (q (q (w 0x9ac6f782130199 0x2f40a58147029e 0x23143b1823909a6 0x1d8432086210bf2) (w 0x5436640cd8ee6 0x8840358935002b 0x37bc13581eb04fe 0x51c0a78d13031a)) (q (w 0x8e405e81fb0296 0x18842fc88c50ec6 0x3340c781478c82 0x1dcc4d2870b005e) (w 0x38fa001c003000e 0x1a3c0f78c8509fe 0xae426989a51b9e 0x1e001855515f6))))) (q (q (q (q (w 0x2f4c44582211af1 0x86c173414f9016 0x19ac434814f033f 0x18840c685f9118a) (w 0x7d449a414f8c82 0x236403c80930172 0x1c6c72c864b089a 0x6ae3208621031a)) (q (w 0x20d40e381590e39 0x6ac0f08ae91b9e 0x17e4377856d029e 0x10ca0a7c6410e36) (w 0x8845e980b9126a 0x222c41a818704d2 0x200c3fe81670502 0x23c4da818d029e))) (q (q (w 0x18842fc88c50bba 0x1417d41af8c82 0xe0c57d82b91b9e 0x177469b852b0a82) (w 0x2bc2002c9a50d1e 0x30a0d8c1e503be 0x1ea404980190622 0x1c6c0f083b9089a)) (q (w 0x6d46dc87490c82 0x3cbc0d884e50f66 0x1ec42fc86ef18b2 0x6f41dc87a88187) (w 0x36e43a480050186 0x1ec462c87b70f66 0x672002cf2f035e 0x143b040c38352)))) (q (q (q (w 0x452002c003000e 0x33ac18381bd03de 0x1f52003c0810ec2 0x67c08ac7550772) (w 0x5cc335807100be 0x2ba426380d6833b 0x1c402f81e1022a 0x15b40b9819d0356)) (q (w 0x17e437788c50b82 0x17743b786410e36 0x1400387610ec6 0x37ea002c00309a6) (w 0x1e40c6826900ca 0x192c40a8281106a 0x5cc32086211cb2 0x39643258078800f))) (q (q (w 0x1ac059814080f3 0x147c03c8dcb04d2 0x35e320862102e6 0x20d45e68d4b04d1) (w 0x19043108e05031a 0x1a08ac06500e2 0x35e28f800501ae 0x17c06b845f0fb5)) (q (w 0xc28f807900e2 0x11e19f804681af 0x29840c384bb0b96 0x20140b3859d0502) (w 0x1a3c39280d71006 0x494002856d134a 0x173206bc4d30006 0x1c9453085cb008e)))))) (q (q (q (q (q (w 0x1e52023c2810d1e 0x6a433583b9037e 0x222c10982210142 0xae416686210c2e) (w 0x61c32081f10e8e 0x5cc0b0888d198a 0x1e8c3d28d2702ce 0x49400280d70f36)) (q (w 0x381206bc4d30006 0x172c3d68e2312da 0x136426e8bcf007e 0x4963db81751292) (w 0x4940f6803d014d 0x2a45dd858507a2 0x2f4c5e6865f0ce2 0x4b4578809103e2))) (q (q (w 0x192c797851f089a 0x26943928e590d72 0x190438d85f9118a 0x2a41dc8c9a8153) (w 0x354c34787491646 0x1ee43db8cbb134a 0xc06b87b10f22 0x35a40bd40a9800a)) (q (w 0x2dec10d81b5035a 0x1bbc40684c705ce 0x18840b98e910bf2 0x2dec0af40d78c82) (w 0x6d40d684c70c36 0x19ac03c80930172 0x1c6c2fc86ef089a 0x190431081731d22)))) (q (q (q (w 0x64c0da8442824b 0x236433580930172 0x1384320871b089a 0x5862fc86ef02e6) (w 0x190438d80930281 0xa04134812500d6 0x5cc320862101ae 0x1c41dc87da81af)) (q (w 0x202c6a981610eb6 0x35e2b680d702b2 0x167441a81f5008d 0x15b406b8803100a) (w 0xec49940d7934a 0x34dc29581050a92 0x35c3b0403b8cd6 0x17941c28ae281af))) (q (q (w 0x26c09b823f0e62 0x5d400c82e6824b 0x1134096811b024a 0x16143978e590c96) (w 0x1bbc26f86410e36 0x4964d287250bf2 0x1ebc11f8d350e61 0x326c1da81370c3a)) (q (w 0x26c092806b00ca 0x32ec3d9858509be 0x5243dc8c590f6e 0x1c6c06b87b10f22) (w 0x17e432087250dde 0x1400180a9134a 0x1da458e82188137 0x994135827b017a))))) (q (q (q (q (w 0x2a6320862102e6 0xcf418c81951a25 0x5cc34484e11aba 0x16f41848b3a826f) (w 0x2f43b48b1d083e 0x3b420acc1730162 0x2b20bacc8f0772 0x1ac307827f179a)) (q (w 0x147c03c88c500ca 0x9a405482170442 0x18842fc86ef02b2 0x143b781730c82) (w 0x134c001809b0102 0x131c0b040818ec2 0x24d401d40ad80f2 0x9ac04b823d1dda))) (q (q (w 0xcf40b6867d04d2 0x1f742638e1705ce 0x1c4032894b0faa 0x15b40b980ad00d6) (w 0x18842fc86ef0b82 0x5663b7803b8c82 0x19ac0c981ad0115 0xefc186408b91b2)) (q (w 0x252c6128cd70ed2 0x1a2419e8b710116 0x1e743d286811c2e 0x1bbc38d81590f36) (w 0x15b404085f90c82 0xc04d85c1000a 0x64c30e8efe800b 0x1dc0f58019067a)))) (q (q (q (w 0x143b1407785ce 0x20617b88d8800b 0x33aa04dc939014d 0x9a4040815980e2) (w 0x8e43b180bd02e6 0xc3b786410c42 0x5a001c761000a 0x147c03c8ddb03c2)) (q (w 0x1ffc4828802800b 0x2c428c4005800a 0x2c7413d85d304d2 0x5e2dc816311c2) (w 0x9ec2ea8bdf0bad 0x5cc00b87691a26 0x1dbc2dc86410c42 0xc00281030ab6))) (q (q (w 0x5e0b28cb0800b 0x2060b581f510fd 0x642081c4d30169 0x1ffc72c864b02e6) (w 0x1400b81a90206 0x16001823b09a6 0x21b413f81131bdd 0x5cc00bc1fb120e)) (q (w 0x8ec002879b0f3e 0x23144d2868f0006 0x163b1851f0bf2 0x6d4081c33d02ed) (w 0xe5c0bd8e1705ce 0x21b413f80af1bde 0xdc62d836f0ee6 0x1bbc46289a50d1e))))))))) (q (q (q (q (q (q (q (q (w 0x5ea089c1730bf2 0x6d427b8a4702ee 0x17e43778e17067a 0x1dcc0b0c17305ce) (w 0x26a009c01f0026 0x6ac0e3816100ca 0x241c436827f1bde 0x17e446289a50d1e)) (q (w 0x324408401f82e6 0x44c00985c1003e 0x1bbc462823b02e6 0x316c40140138bf2) (w 0x21b414082b901f2 0x4c3ff81fb120e 0x4e4d2870b0d1e 0x88413580950b11))) (q (q (w 0x37bc46c8105126a 0x5cc70b84f703f6 0x1e6c3cf879d0d02 0x1bbc462823b0026) (w 0x190438d86210bf2 0x1600180050ec6 0x7a2009c17310fd 0x29a00fc5f9118a)) (q (w 0x1c3a04ac03d1876 0x2a410980a10572 0x134c00981a9112a 0x24ca04dc9a50d1e) (w 0x134c58d80a90442 0x19403580030476 0x147c03c81f103ea 0x2a6002876f0136)))) (q (q (q (w 0x35e46a5822102a9 0x26c0548bd3179a 0x190431080030476 0x147c3b7807900ca) (w 0x2a616781008137 0x5cc5748dcf04fe 0x147c00385f9118a 0x3e605981f68193)) (q (w 0x3240fa81f11266 0x1e403580650136 0x5cc28f80030476 0x1d843b786410c42) (w 0x6a40f780128137 0x26c01b89571e7a 0x1400184d30ede 0x32633281088137))) (q (q (w 0x1c3a04dc09b0ec5 0x4dc26380a7038e 0x187433186ab0dee 0x3e403580710c2a) (w 0xe42e081730ada 0x1a3c00988d90ec2 0x18842fc86ef134a 0x26c06b876f0c82)) (q (w 0x36c40564039800a 0x18842b6823b01f2 0x3692053c1730c82 0x29c34081f503e2) (w 0x8ec06b85c10072 0x1bbc002856d0006 0x1dbc0b9809b0bf2 0x1d840ac80ac8073))))) (q (q (q (q (w 0x1d82053c56d0b82 0xe42ee80a7029e 0x26c002876f02e6 0x6b404989488073) (w 0x7c0f5844d036a 0x190438d85f9118a 0x2b61dc89c2814f 0x4063c880d79936)) (q (w 0x170403b81f11291 0x49203bc56d0476 0x1dc3db81491976 0x4b405380930236) (w 0x8ec3dc8101089a 0x17e44628e590c96 0x1e443d886410e36 0x29a03bc7b318b2))) (q (q (w 0x1e443d8823b01ae 0x6427240a78f66 0x24c08d861b1292 0x3964325844d025a) (w 0x190438d85f90dde 0x78410d84e48033 0x7c45e9801903c6 0x1ecc03b85dd014e)) (q (w 0xe43d8879118b2 0x1404d85f90dde 0x1d02002c0030476 0x27dc3b788d900e2) (w 0x6600287630ec2 0x190431082f71a25 0x1d8c11c876f02e6 0xbdc1394039800a)))) (q (q (q (w 0x274c01c879b02e6 0x6600c80050ec6 0xe600c80cd0009 0x1d8c11c81a3032d) (w 0x190431080050a3e 0x1401c802f0032 0xbc0a38004805f 0x26943858773031e)) (q (w 0x186a01cc02f0032 0x57c18b87a301f2 0xb9c0da8e5309ee 0x68c6f78e17016e) (w 0x1dbc62d8173032e 0x1bbc3108039006e 0xbc2fc8641118a 0x1411c87630032))) (q (q (w 0x11a001c0030476 0x2efc4d440058b3a 0x5043ad4019963a 0x6400383b900be) (w 0x164008894f1636 0x2cc058851f00f2 0x12cc3b380d90cfa 0x19f405e876901b2)) (q (w 0x134c00180d90ede 0xf241da8c828033 0x14fc47283530f2e 0xbe269800301b2) (w 0x4c0fc83b90e8d 0x4e3cd802f0352 0x2743b4830d02b9 0x14fc1a983790aa6)))))) (q (q (q (q (q (w 0x253c33581a9112a 0x269434784d30006 0x396436880130f2a 0x1042017c0190f36) (w 0x335c1ca8039834a 0xc32023c7950f36 0x1de26980e3112a 0x2f4c13282210c35)) (q (w 0x1da403b81791d72 0xbc034806f008e 0x18840c680130f2a 0x190436386d10dde) (w 0x1e6c0b98e590bf2 0x1d22009c0030032 0x12cc6a987a90772 0xc06c80130f22))) (q (q (w 0xc416680208027 0x1ffc483807f016a 0x2694347851f100a 0xda47558b6a8033) (w 0x2c055841b163a 0x253c09989031702 0xb3c0fd80c88043 0x1c02687731af2)) (q (w 0x17e4462851f0042 0x16433e80b30162 0x192c35f8769025a 0x1e0b980d91cb2) (w 0x860fd80311a29 0x1c762818d0c16 0x2cc032801902e6 0x134c33e8011025a)))) (q (q (q (w 0x3964325800301b2 0x17e446289a50d1e 0x1e00986410c42 0x182c0fd80310151) (w 0x1e943cf8173031a 0x1a3c28f80070f36 0x18842fc88c5134a 0x1e3b180130c82)) (q (w 0x4e26980e312ad 0xc413e82611a29 0x21b430581fb0033 0x2efc005402f8ffe) (w 0x253c4f4828d010a 0x634010400b89a6 0x5cc0058773009a 0x26943478011005e))) (q (q (w 0x190431085f9118a 0x2f43b480b30162 0x192c09680590cfa 0x36400380131cb2) (w 0x36425987670006 0x1e3b187610006 0xb9c3ad84f902ed 0x5cc3b883b91c2e)) (q (w 0x2e2fc86ef0076 0x385c17384f502ed 0x1a2408184e08023 0x5cc2fc86ef0012) (w 0x5cc00887708013 0x17e4377800b0012 0x19433e8bb50966 0x36472c864b025a))))) (q (q (q (q (w 0x2e00180070ede 0x4e70b810305cd 0x5cc00580218faa 0x12cc2fc86ef0ede) (w 0x192c09680650cfa 0xc06c80071cb2 0x4c021400b8ec2 0x4e0b985f90dde)) (q (w 0x42010c1730041 0x63400b401182e6 0x8400980090022 0x4b4032876f02e6) (w 0x36433e8bb50966 0x218433789a50d1e 0x19043768f2f0cfe 0x2ba40ca80288013))) (q (q (w 0x1c6c08281e1106a 0x6b432086ed1c2e 0x19fc0b9818d033e 0x8845e240119e5e) (w 0x22c140888b04d2 0x440f581fb17a6 0x3cbc33f866f031a 0x385c19e819f036a)) (q (w 0x5cc17386410dda 0x243cd879d0d02 0x1c001800b0bba 0x6448340078ec6) (w 0x26143eb8e6910da 0x1afc05880b30ed2 0x1c403580590cfa 0x19bc43089a50d1e)))) (q (q (q (w 0x3472140099e5e 0x2840c381168017 0x9ac10981a902f6 0x79a008cf2f0cfe) (w 0x8f400880811ca2 0x3e413582691af2 0x46797866f0cfe 0x24cc10b827d097d)) (q (w 0x5ac094806b00ca 0xffc19d873c8027 0x2c6425f840d1776 0x151400980970132) (w 0x440f18eb50a8e 0x4a406c8e590d8e 0x135400587690ee6 0x46003800900b2))) (q (q (w 0x1e02009cba502bd 0x36c3e78001009e 0x4c6bc85b5011a 0xc413e82b918b6) (w 0x1f5c0c0886d120e 0x2694385868f00e2 0x4a406c8f2f10c2 0x1fa45e780128003)) (q (w 0xc458f802b04fa 0x201c057886d120e 0x24000800b0022 0x1ac02c84d5000e) (w 0x64d2870b0d1e 0x9fc49a8bd303cd 0x117a008c269031a 0x35e400881e3106a))))))) (q (q (q (q (q (q (w 0x19fc337805f00d6 0x4a426a80bf1e5e 0x25c4a084be8023 0x135405f81290022) (w 0x19f435f84e68023 0x4400bcf2f10c2 0x78c41a401180b2 0x6603887db022a)) (q (w 0x24fc010c1e304d1 0x5c008812912aa 0x19fc00080bf0032 0x1c4d28f2f0d1e) (w 0x2322000c05909aa 0x2f4a005c00b0046 0x7ac0da861b031a 0x2e4059867f03da))) (q (q (w 0x46797866f089a 0x1a3c00882611d31 0x201a008c44d134a 0x7aa008c01100ea) (w 0x3a044994017806a 0x364c2a08529007e 0x13ac17d850b0572 0x23c0b4826103be)) (q (w 0x660fa81f103de 0x640f6818d1269 0x1354008801703ea 0x1bec33f89a50d1e) (w 0x19bc05c80b31bca 0x11347978861025a 0x1d8400380010ee2 0x1a3c43a40018ec6)))) (q (q (q (w 0x460978bd10c86 0x665c9857d01b9 0x8e0de83391989 0x2f943c080a51121) (w 0x21d43e7868f0c86 0x9f412f860c8053 0x19040f881f50502 0x147c2ee81bd0046)) (q (w 0x1da400c84d70052 0x4600880b1017a 0x66249833905f5 0x43b08011000d) (w 0x91401b86048023 0x1c0088c25078a 0x22f2008c001011e 0x3254666830701de))) (q (q (w 0x31bc6c5820b1246 0x23c2aa8011017e 0x5a008c0070002 0x3cbc226866f0272) (w 0x44014c7610047 0x1da2008c7611c5e 0x3f408f402b8982 0xbe00680870106)) (q (w 0xf7c58c8df316ed 0x1c2c00986a51af2 0x269413f827d0d8e 0x1ac6bf89071cb2) (w 0xac018c7730027 0x135c01787691296 0xe5c3b080070002 0x2ec3b940018022))))) (q (q (q (q (w 0x400880070756 0xc43b0802b0003 0xe5c3b0800709ae 0x600087690022) (w 0x3cbc6ed867f0041 0x252c00040219282 0x2dc2000c7630022 0x2f3c3748bd30992)) (q (w 0x19bc06380168023 0xbe0158f2f089a 0x7ac0f681c50129 0x7b413185888063) (w 0x271c26281a907a2 0x3cbc33786d51a8a 0x1dda01ac6410e36 0x108c3bc89410976))) (q (q (w 0xd6058803501ba 0x298408882171aed 0x1fc440a80df179e 0x1400887ee8077) (w 0xec3ee401183ea 0x7c40fa80350022 0x1c6c096801701b2 0x2e432586990cde)) (q (w 0x396479789a50c82 0x15b428f84d7089a 0x4003802f0056 0x1d8471787610052) (w 0x8e71780228023 0x9f4130893503d9 0x7d400287768053 0x11344d284d7002e)))) (q (q (q (w 0x15b43bc8f2f0cde 0x8c71784d51922 0x1d840088001000e 0x162413180308003) (w 0x2c4f184c507a2 0x2f405c812d0ed2 0x19bc38d80b10166 0x3cbc320844d0c96)) (q (w 0xaa002c51f1cb2 0x1600284d50016 0x1c000800d0041 0xe5c009400b80b2) (w 0x4a400587690ee6 0x400284d70012 0x29f450e4005800e 0xf6c5ce8423166a))) (q (q (w 0x44a58004800f 0x606287630ec2 0x482002c03718b5 0x1143fd400986ea) (w 0xf7c46a8b188017 0x5a40b880f50442 0x347400f81eb007a 0x192c05e86111a42)) (q (w 0x3cbc3378e590d8e 0x3611c86410e36 0x110400680a30e09 0x7ec0a1814b027e) (w 0x30a008c0010ee6 0x3474123801f01b2 0x184439b80fb1a42 0x2f42ee82d7028a)))))) (q (q (q (q (q (w 0x4e11c8e590c96 0x1994278813b0ae5 0x5c4184861b09da 0x7ac0748d0102d2) (w 0x34741ed854b003e 0x2f430887371a42 0x396436886c70c96 0x26943858f2f0cde)) (q (w 0x26bc77040178472 0x234c43989948043 0x1b1c00980170042 0x52c0fd80111cb2) (w 0x8e43b180bd0ee6 0x49a008c51f0002 0x293200bc001027e 0x109c498402388de))) (q (q (w 0x1f7474a854b00e2 0x1b1c32587f1102a 0x1c5a015ce590da2 0x44200bc001002e) (w 0x85c0b5801f038e 0x35468981fb128e 0x15bc46f87f71a42 0x50c0a587630bba)) (q (w 0x8e4797867f0d32 0x152c0748022803f 0x1cdc2ce84271a3a 0x3c40bf86110ee6) (w 0x1b44363864b13a6 0x108c00f802b1cb2 0x1d8c05e864103ae 0x168c1ce40238472)))) (q (q (q (w 0x152c680833b0626 0x192c038802107b6 0x396436886c70d72 0x8e405e864103ae) (w 0x5ac5e08dbc8043 0x11bc2e58427042e 0x1f3c3ed84bf1a26 0x381473487d70196)) (q (w 0x7c01580230042 0x19fc39281d70846 0x5c79789a50c82 0x8e43b180bd0022) (w 0x1d8a008c4d70002 0x7ec0938441001a 0x50c0a5813f0ee6 0x393c005400d8002))) (q (q (w 0x1dcc00a81fb0026 0x40a589a50e16 0x38c42378dbc8017 0x8473487d70f9e) (w 0xa042ce8d1302d6 0x108c2b783d30056 0x3400581d70046 0x4479786410cfe)) (q (w 0x411c8763017a 0x109c3bb400b89ae 0x1c6c0728007034e 0x2db474a86b90d8e) (w 0x5c3b58e590c82 0x2f4005876700e2 0x1e00082390ec6 0x2db461289af1a41))))) (q (q (q (q (w 0x8e43b180bd0296 0x1c00180d90002 0x1c5c0004003818a 0x1e29980a08003) (w 0x1d8400088cd0005 0x14c46f400181a2 0xe1b784d71afe 0x2e3b186e10edd)) (q (w 0x282006c3110071 0xcc085852f1ac2 0x219c08b828f0be2 0x4642d988e319fe) (w 0x19c009c0490023 0x5600080c51732 0x5400bcc3f131d 0x3145cc80670022))) (q (q (w 0x1a00ac0010b66 0x33c51f8131021e 0xf9c4bd8b53020e 0x133c60240078002) (w 0x156c183836f0002 0x4c4067401f8bea 0x7a010c4cf004a 0x54000805d00fa)) (q (w 0x1e00a80070e2e 0x54003802706dd 0x15e2003c0010e2e 0x7ec3b3876100e2) (w 0x1dcc38b80151b96 0x4ba003c00701b2 0x1b2443080411936 0x2ffc0b48309081e)))) (q (q (q (w 0x4267876109de 0x3fc419401f8ed2 0x229c3cf8ec50f6a 0x8e38b8dcb0eda) (w 0x1c944fa85cf0fb5 0x103c36486c310c2 0x310c19684f10612 0x434091816702fa)) (q (w 0x8c2678761003e 0x1c3b48cf7109e 0x1c5c00a8dcb0002 0x14ec6c58bee800f) (w 0x17d42c580ef15ca 0x6dc75e805d12b2 0x8200fc0010aaa 0x1a3c00c4021804e))) (q (q (w 0x1d9c4fa80710c86 0x1c00f8cf70ec2 0x1e00a8dcb0e2e 0x40cd816f10dd) (w 0x7e0a680068033 0x1c40ea81350925 0x372c3b087670ec6 0x964d78f148047)) (q (w 0x33dc01289ab0045 0x540038019003e 0x16c2e14007818a 0x2af432481a9122e) (w 0x7ec000807113ea 0x33dc3b087670ee6 0x5638b80010042 0x133c00a8e9b14d1)))))))) (q (q (q (q (w 0x146a00ac0010042 0x213c51883d11c5e 0x1d840038717002a 0x40108cf70ed2) (w 0x66c2678072800f 0x2f440c040158002 0x47418340198ec2 0x5401280190daa)) (q (w 0x8467b80070336 0x1dba003c001099e 0x147c038876300f2 0x1c38b87610ece) (w 0x1884006876e802b 0x1d8c006c6ed0d8a 0x111a00cc9f50c8e 0x27d43238763001a))) (q (q (w 0x54003876706b6 0x31400a80250ec2 0x1dcc02a876c800f 0x1dca006c0010182) (w 0x327406e40038006 0x2f4415c80b10932 0x346e58003198a 0x16cc1a740038ece)) (q (w 0x7e67b848c802b 0x1d9a001c7170006 0x6143bb4021837a 0x2e4074876d0ef2) (w 0x2c45a987630ed6 0x2f4445280d90122 0x1dcc6e28e590966 0x1d9c0f7800103f6)))) (q (q (w 0x7c00187170042 0x8fc49a40038e2e 0x61c662866b0316 0x2e43b7877102ce) (w 0x1dcc0478bd10166 0xc268810d02a6 0x372c0388001000e 0x1d9c3b18717001a)) (w 0x1b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,8523404681632256606239),(2,1139547611030438069),(3,15772270750),(4,129207784562827),(5,1396242340536320022),(6,76472823200357498976714783),(7,14698537099),(8,76473745627638676707524722),(9,76473745627643074754035826),(10,9335174020763913486450),(11,9335174031760439386329),(12,69519949634540608260661270),(13,5132066196407620025691424876519538),(14,14161666199),(15,7896134305137088004127),(18,15100788769),(20,6125552636700433790924102777815046),(37,75264524642108867717169336),(40,127008090284239),(43,26390426804238),(48,69823546725036851175825522),(49,98415552807026),(54,9335174026811630346354),(67,1121523315238363340),(68,1121528813870309583),(79,9335174021863760420978),(80,103366039781530),(82,16980091037),(86,8892262988710051831823),(98,183),(104,159),(105,117659959279767),(112,1466539),(115,76473745370877414397894678),(117,37783137972837786142949408),(118,1548467),(119,1548459),(121,12013690994),(123,1040430481513177223),(134,139103388999794),(145,139103993348269),(149,130870426294833414276374550),(153,9298240006267967594703),(158,9335174024612271333490),(166,1843415),(168,4206249492763375829023),(171,4206132396423546994706),(173,571994494771501847447356047391),(186,7140032175111012165417513183739919),(193,126456253825191),(196,1396215943801389078),(197,126447595741234),(205,1058472921126355058),(222,43433930784799),(232,118211392356441),(263,136351656583200),(328,136355549462560),(335,76473745578100173606625312),(389,4868347825001033401583770371022880),(398,193520556769312),(405,1288108660412899354),(410,1139547608681250930),(419,9335174016915689930866),(430,626472924366146531821647741042),(504,8671010155020405497970),(507,8671010164368804855922),(512,9335110967620418527346),(550,17594266599438),(551,995413179554685074),(574,1441288232414609440),(578,8523409192380924551282),(615,129208120270962),(696,202317723697256),(710,134705409581170),(712,124808731189362),(714,134155586650226),(715,134154512908402),(729,139104933027954),(742,1693419988130136120),(769,9335174024612942643314),(786,1139547609016713330),(801,3383583),(820,3383599),(823,3547439),(827,3383607),(831,3547447),(878,542278793642921171429886263318),(907,15033679905),(916,138546049278000),(1047,3449209),(1071,1695889),(1078,175929444204576),(1094,3758358545),(1095,14430052502),(1106,3514721),(1120,1139531116141191322),(1126,1843407),(1143,1139547610090455154),(1155,7583793184),(1163,3481969),(1189,1974479),(1216,14430077078),(1223,136904298930380),(1232,9335151511563212128460),(1234,413),(1242,15435489319),(1263,1139531116141150362),(1302,7969961829223347151006),(1372,1139534962686836850),(1388,127008761258150),(1396,3758489632),(1397,1099002568590942322),(1428,1810649),(1450,123159866687693),(1512,43432857034774),(1535,1040455772025569414),(1539,1040450824827379878),(1544,9335151502766045102236),(1575,1139547610090717298),(1584,7969961829223346978962),(1634,4026990624),(1647,626464461073684928479320195186),(1659,117659959279639),(1662,202317723697169),(1663,1139547609419292786),(1674,747734221765796387574675292166),(1697,1139539912234213546),(1706,9335174015265684258930),(1707,13872496542763753201720),(1727,7583760416),(1765,16644489273),(1800,1139539913509298376),(1881,68725987041312),(1905,9150620967646654177296),(1943,432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536742 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x7c40fa802901d5 0x1dc479781bd0cde 0x2cc05c89b50ef2 0x1d8c038800117a2) (w 0x1c5c003800d0ece 0x643b440078006 0xc003876719ee 0x534001c7610e2e)) (q (w 0x1d840018025003e 0x5c0084003818a 0xa003c0010b66 0x2ca41ae400381a2) (w 0x1b406283f7003a 0xd1c516400d8002 0x314006862501da 0x355c0e8400d8002))) (q (q (w 0x350c4c040118b9a 0x165c608801d01de 0x10043bb80110b36 0x16466f40178002) (w 0x14bc29981e90bea 0x5c05280a10352 0x1dda00bc0010802 0x42ca859b0022)) (q (w 0x217c19587608023 0x1dcc008801701b2 0x2ca46304011801a 0x3142c685910be6) (w 0x15c200bc00101e6 0x150442f8cfd1dc6 0x3b407080170a6e 0x1a3c33486430022)))) (q (q (q (w 0x245c1fb8693105e 0x314006847d0d2a 0x372c000877303f6 0x53400180c5001a) (w 0x40628012801b 0x3dc5ff4011801a 0x48c708832115b2 0x406284cf1572)) (q (w 0x59c19783f08027 0x434004812300c6 0x2600084cf0026 0x4606280110521) (w 0x21b434786770015 0x2e3b98dcb19ee 0x3140068011000e 0xc4a580030012))) (q (q (w 0x21c09e8334800f 0x229418e40098002 0x1dcc436876d0d2e 0x3146e580510846) (w 0x24466800d8006 0x4ac79740098006 0x4e07683348023 0x16cc575801b053d)) (q (w 0x2426887730006 0x83a004c001000e 0x263b98009018a 0x3140ad80610ff1) (w 0xa00bc0010112 0xc1a004c0091296 0x66467f8c0716aa 0xc0628015051e))))) (q (q (q (q (w 0x39a00ac001000a 0x180c4c784230026 0x2467b8769002a 0x4e0038001018a) (w 0x1da43b181510ec1 0x31400480131b96 0x1b7418540138002 0x33fc016842300f6)) (q (w 0x113c0c1828f0342 0xc8c4d084871aaa 0x27c03188c113be 0x313c07983ef001e) (w 0x1da400285b311de 0x1c26880d319ee 0x400180c50026 0x24009800b0012))) (q (q (w 0x16001894b018a 0x1e3b1800102a1 0x14004c0250e2d 0x2e2678132800b) (w 0x1dc43b981fb0e51 0x14000800b001f 0x3acc3b5400b8006 0x2c0cd876d0ef2)) (q (w 0x140078001000a 0x11340a880ac8017 0x12c13d8001018a 0xec41da80890ed2) (w 0x2c0448cf70ec2 0x1dba005c003018a 0x3e3b180010022 0x26d4059827f1a29)))) (q (q (q (w 0x19bc03587630486 0x3cbc6bf890700ae 0x1d840fd80c5001e 0xc4a5800b0ee6) (w 0x121400b800c8017 0x3600080030016 0x372c00680070ed1 0x10fa003c0c50016)) (q (w 0x1134058888f076a 0x223436c877302ea 0x3602889a51afe 0x343b481510ec5) (w 0x2c6e58005000e 0x1d840008003018a 0x11340f181888007 0x314797867f15d2))) (q (w 0x2cc0ab818a800b 0x7d400287630002 0x372c5748cc503e2 0x1d84062800b0006) (w 0xd10012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h32 h55 h59 h61 h76 h95 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536742 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4155,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1199 32),(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z344,(R u32 Z1401 32),Z2354,Z3582⟩,⟨Z653,(R u34 Z1720 34),(R Z2670 u50 50),Z3810⟩,⟨(R (R Z964 u81 81) u87 87),(R u34 Z1910 34),Z2932,Z3949⟩⟩,⟨⟨(R u65 Z125 65),Z1251,(R (R Z2222 u111 111) u123 123),Z3333⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3639⟩,⟨Z724,Z1778,Z2706,Z3849⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),Z2969,Z3978⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),Z2276,Z3452⟩,⟨(R Z534 u12 12),(R u32 Z1504 32),(R u104 Z2472 104),Z3706⟩,⟨Z779,(R u34 Z1814 34),Z2753,Z3886⟩,⟨(R (R Z1070 u81 81) u87 87),(R u104 Z2054 104),Z3071,Z4056⟩⟩,⟨⟨Z309,Z1349,(R (R Z2328 u111 111) u125 125),Z3519⟩,⟨Z628,(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R u82 Z906 82),(R Z1874 u33 33),Z2793,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u23 Z1132 23),Z2083,Z3196,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1227,Z2185,(R u63 Z3272 63)⟩,⟨(R Z378 u40 40),(R Z1418 u12 12),Z2359,Z3596⟩,⟨Z660,Z1746,Z2679,Z3823⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z129 65),(R Z1260 u17 17),Z2228,Z3341⟩,⟨(R u65 Z449 65),(R u95 Z1474 95),(R u63 Z2394 63),Z3649⟩,⟨Z735,Z1782,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z1023,(R u104 Z2039 104),Z2978,Z4038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),(R Z2297 u61 61),Z3464⟩,⟨Z556,Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3724⟩,⟨Z786,(R u104 (R u98 Z1836 98) 104),Z2762,Z3901⟩,⟨(R u18 Z1083 18),(R u104 Z2058 104),(R Z3092 u59 59),Z4062⟩⟩,⟨⟨(R u23 Z316 23),(R (R Z1366 u31 31) u59 59),Z2332,Z3536⟩,⟨Z633,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨Z917,Z1881,(R Z2804 u114 114),(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2103,(R Z3201 u61 61),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4164,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1233 u87 87) u96 96),(R Z2196 u59 59),Z3318⟩,⟨(R u1 Z417 1),(R (R Z1443 u76 76) u96 96),Z2369,Z3615⟩,⟨Z671,Z1763,Z2690,Z3830⟩,⟨(R u18 Z981 18),(R u104 (R u98 Z1944 98) 104),Z2958,Z3964⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1277,Z2240,Z3385⟩,⟨Z512,Z1479,(R u63 Z2401 63),Z3668⟩,⟨(R Z750 u31 31),Z1792,Z2736,Z3874⟩,⟨(R u23 Z1037 23),(R u104 Z2043 104),(R Z2991 u50 50),Z4044⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1325 82),Z2307,Z3489⟩,⟨(R Z560 u76 76),(R u32 Z1516 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),(R Z2778 u50 50),Z3909⟩,⟨(R u82 Z1103 82),Z2064,Z3111,Z4105⟩⟩,⟨⟨(R u23 Z320 23),(R u95 Z1372 95),Z2339,Z3553⟩,⟨Z639,(R u32 Z1617 32),Z2647,Z3793⟩,⟨(R u23 Z934 23),Z1892,(R (R Z2880 u40 40) u55 55),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z2114 u97 97) u106 106),(R (R Z3225 u125 125) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1242,(R (R Z2217 u111 111) u123 123),Z3324⟩,⟨(R u1 Z424 1),Z1453,(R Z2376 u106 106),Z3619⟩,⟨Z719,(R Z1768 u33 33),(R Z2696 u114 114),Z3835⟩,⟨(R u82 Z998 82),Z1971,(R (R Z2964 u123 123) u125 125),Z3972⟩⟩,⟨⟨(R u1 Z206 1),(R Z1286 u81 81),Z2266,Z3427⟩,⟨Z529,Z1500,(R Z2456 u40 40),Z3686⟩,⟨(R u95 Z758 95),Z1799,(R Z2749 u119 119),Z3882⟩,⟨(R Z1048 u17 17),(R u104 Z2047 104),Z3004,Z4049⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R Z2324 u111 111),Z3496⟩,⟨Z618,Z1535,Z2598,Z3758⟩,⟨Z812,Z1866,Z2783,Z3915⟩,⟨(R u82 Z1115 82),Z2074,(R Z3121 u123 123),Z4111⟩⟩,⟨⟨Z331,(R Z1391 u123 123),Z2344,Z3574⟩,⟨Z646,(R u32 (R Z1628 u31 31) 32),Z2655,Z3801⟩,⟨(R Z941 u17 17),(R Z1900 u97 97),(R u104 Z2897 104),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u32 Z1200 32),Z2170,(R u63 Z3269 63)⟩,⟨(R Z347 u87 87),Z1403,Z2355,Z3589⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2671 u50 50),Z3813⟩,⟨(R (R Z965 u81 81) u87 87),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R u65 Z126 65),Z1254,Z2223,Z3335⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3641⟩,⟨Z725,Z1779,Z2710,Z3854⟩,⟨(R u82 Z1011 82),(R u104 Z1985 104),Z2971,Z3979⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),Z2281,Z3460⟩,⟨(R Z536 u12 12),Z1506,(R (R Z2484 u111 111) u128 128),Z3716⟩,⟨(R u32 Z780 32),(R u104 (R u98 Z1826 98) 104),Z2755,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1076,(R u104 Z2055 104),Z3085,Z4059⟩⟩,⟨⟨(R u23 Z310 23),Z1355,Z2329,Z3521⟩,⟨Z630,(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u82 Z907 82),(R Z1875 u33 33),Z2794,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u23 Z1135 23),(R Z2086 u33 33),(R Z3198 u61 61),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4160,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1229 u87 87) u96 96),(R Z2191 u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z400,Z1424,Z2363,Z3602⟩,⟨Z663,Z1751,Z2680,Z3826⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z2946,Z3957⟩⟩,⟨⟨(R u65 Z130 65),Z1265,Z2229,Z3352⟩,⟨(R u65 Z450 65),(R u95 Z1475 95),(R u63 Z2396 63),Z3651⟩,⟨(R Z747 u31 31),Z1789,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u23 Z1025 23),(R u104 Z2040 104),Z2981,Z4039⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R Z2299 u61 61),Z3465⟩,⟨Z557,(R u32 Z1512 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u32 Z787 32),(R u104 (R u98 Z1837 98) 104),Z2767,Z3902⟩,⟨(R u18 Z1087 18),(R u104 Z2059 104),(R Z3093 u59 59),Z4063⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z1367 u31 31) u59 59),Z2333,Z3540⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R u23 Z922 23),Z1886,(R Z2805 u114 114),(R (R Z3930 u12 12) u76 76)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2106,Z3222,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,Z2198,Z3319⟩,⟨(R u1 Z420 1),(R (R Z1445 u76 76) u96 96),Z2370,Z3616⟩,⟨Z680,Z1764,Z2691,Z3831⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z3965⟩⟩,⟨⟨Z194,Z1280,Z2254,Z3397⟩,⟨Z524,(R u95 Z1484 95),(R u63 Z2402 63),Z3670⟩,⟨Z751,(R Z1794 u97 97),Z2745,Z3875⟩,⟨(R u23 Z1038 23),(R u104 Z2044 104),Z2992,Z4045⟩⟩,⟨⟨Z275,(R u82 Z1328 82),Z2309,Z3491⟩,⟨(R Z561 u76 76),Z1525,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3742⟩,⟨(R u32 Z797 32),Z1852,(R Z2779 u50 50),Z3912⟩,⟨(R u82 Z1107 82),Z2065,(R (R Z3118 u123 123) u128 128),Z4108⟩⟩,⟨⟨Z322,(R u95 Z1378 95),Z2341,Z3559⟩,⟨Z640,(R u32 Z1618 32),Z2652,Z3794⟩,⟨(R u23 Z935 23),Z1893,(R Z2881 u55 55),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u23 Z1186 23),(R (R Z2115 u97 97) u106 106),(R (R Z3226 u125 125) u128 128),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1245,(R (R Z2219 u111 111) u123 123),Z3325⟩,⟨(R u1 Z426 1),Z1455,(R Z2377 u106 106),Z3620⟩,⟨Z720,(R Z1769 u33 33),(R Z2697 u114 114),Z3837⟩,⟨(R u82 Z1000 82),(R (R Z1979 u40 40) u55 55),Z2965,Z3975⟩⟩,⟨⟨(R u1 Z207 1),Z1288,(R (R Z2271 u76 76) u106 106),Z3441⟩,⟨Z530,(R u32 Z1501 32),Z2458,Z3688⟩,⟨(R u95 Z762 95),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨Z1058,(R u104 Z2051 104),(R (R Z3015 u106 106) u114 114),Z4053⟩⟩,⟨⟨Z305,Z1341,(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨Z619,Z1536,Z2604,Z3759⟩,⟨Z818,Z1867,Z2787,Z3916⟩,⟨(R u82 Z1120 82),Z2076,(R (R Z3122 u123 123) u128 128),Z4112⟩⟩,⟨⟨Z333,Z1394,Z2345,Z3575⟩,⟨Z648,(R u32 (R Z1629 u31 31) 32),Z2656,Z3803⟩,⟨Z952,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),Z3940⟩,⟨(R u32 (R u23 Z1191 23) 32),(R u34 Z2125 34),(R u63 Z3265 63),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1202 32),Z2174,(R u63 Z3270 63)⟩,⟨Z353,(R u32 Z1407 32),Z2357,Z3591⟩,⟨Z657,(R u98 Z1735 98),(R Z2673 u50 50),Z3816⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3952⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2224,Z3337⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3642⟩,⟨Z726,Z1780,(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1012 82),Z1997,Z2972,Z3980⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1302 18),Z2285,Z3462⟩,⟨Z551,Z1507,Z2488,Z3719⟩,⟨Z781,(R u98 Z1827 98),Z2756,Z3896⟩,⟨(R u18 Z1077 18),(R u104 Z2056 104),Z3087,Z4060⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1363 u31 31) u59 59),Z2330,Z3524⟩,⟨Z631,(R Z1549 u96 96),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u82 Z910 82),(R Z1877 u33 33),Z2799,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u23 Z1141 23),(R Z2089 u33 33),(R Z3199 u61 61),Z4124⟩⟩⟩,⟨⟨⟨⟨Z88,Z4161,Z88,Z88⟩,(R (R Z1230 u87 87) u96 96),(R Z2193 u59 59),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z406,Z1429,Z2364,Z3613⟩,⟨Z664,Z1752,Z2681,Z3828⟩,⟨(R u18 Z973 18),(R u104 (R u98 Z1942 98) 104),Z2947,Z3959⟩⟩,⟨⟨Z139,Z1268,Z2231,Z3380⟩,⟨(R u65 Z452 65),(R u95 Z1476 95),(R u63 Z2398 63),Z3661⟩,⟨(R Z748 u31 31),Z1790,Z2732,Z3868⟩,⟨(R u23 Z1027 23),(R u104 Z2041 104),(R Z2989 u50 50),Z4040⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R Z2300 u61 61),Z3467⟩,⟨Z558,(R u32 Z1513 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u32 Z791 32),(R u104 (R u98 Z1838 98) 104),Z2768,Z3906⟩,⟨(R u18 Z1089 18),(R u104 Z2060 104),(R Z3094 u59 59),Z4064⟩⟩,⟨⟨Z318,(R u95 Z1368 95),Z2335,Z3542⟩,⟨Z637,(R u127 (R u95 Z1598 95) 127),(R (R Z2645 u119 119) u123 123),Z3787⟩,⟨(R u23 Z924 23),Z1887,Z2859,(R (R Z3931 u12 12) u76 76)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2109,Z3223,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,Z2200,Z3321⟩,⟨(R u1 Z421 1),Z1447,Z2371,Z3617⟩,⟨Z694,Z1765,Z2692,Z3832⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z3969⟩⟩,⟨⟨(R u1 Z199 1),(R Z1282 u81 81),Z2255,Z3399⟩,⟨Z525,(R u95 Z1487 95),Z2435,Z3680⟩,⟨(R u95 Z753 95),(R Z1795 u97 97),(R (R Z2747 u119 119) u125 125),Z3880⟩,⟨(R u23 Z1039 23),(R u104 Z2045 104),Z2995,Z4046⟩⟩,⟨⟨Z276,(R u82 Z1329 82),Z2320,Z3493⟩,⟨(R Z562 u76 76),Z1533,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3745⟩,⟨Z805,Z1854,Z2781,Z3913⟩,⟨(R u82 Z1109 82),Z2067,(R (R Z3119 u123 123) u128 128),Z4109⟩⟩,⟨⟨Z328,Z1381,Z2342,Z3560⟩,⟨Z643,(R u32 Z1620 32),Z2653,Z3799⟩,⟨(R u23 Z936 23),Z1894,(R (R Z2883 u40 40) u55 55),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1247,(R Z2220 u123 123),Z3327⟩,⟨(R u65 Z437 65),Z1464,(R Z2380 u106 106),Z3632⟩,⟨Z721,(R Z1770 u33 33),(R Z2699 u114 114),Z3847⟩,⟨(R u82 Z1007 82),(R (R Z1982 u40 40) u55 55),Z2966,Z3976⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R (R Z2273 u76 76) u106 106),Z3445⟩,⟨Z531,(R u32 Z1502 32),(R Z2459 u40 40),Z3697⟩,⟨(R Z772 u111 111),(R u34 Z1802 34),(R Z2751 u125 125),Z3884⟩,⟨Z1059,(R u104 Z2052 104),(R (R Z3016 u106 106) u114 114),Z4054⟩⟩,⟨⟨Z307,Z1343,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z621,Z1545,Z2610,Z3760⟩,⟨(R (R Z828 u76 76) u96 96),Z1868,Z2788,Z3917⟩,⟨(R u82 Z1121 82),Z2077,Z3177,Z4113⟩⟩,⟨⟨Z335,(R u32 Z1395 32),Z2348,Z3578⟩,⟨Z651,(R u32 (R Z1630 u31 31) 32),Z2664,Z3806⟩,⟨Z953,(R Z1903 u97 97),Z2912,Z3944⟩,⟨(R u23 Z1192 23),(R u34 Z2128 34),(R u63 Z3266 63),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2179,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z377 u40 40),(R u32 Z1412 32),Z2358,Z3595⟩,⟨Z659,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z2678,Z3817⟩,⟨Z970,(R u104 (R u98 Z1932 98) 104),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R u65 Z128 65),(R Z1259 u17 17),Z2226,Z3339⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2392 63),Z3644⟩,⟨Z729,Z1781,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨Z1021,(R (R Z2010 u111 111) u119 119),Z2977,Z4034⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),Z2294,Z3463⟩,⟨Z554,Z1509,Z2499,Z3722⟩,⟨(R u32 Z785 32),(R u98 Z1828 98),Z2757,Z3897⟩,⟨(R u18 Z1081 18),(R u104 Z2057 104),Z3091,Z4061⟩⟩,⟨⟨Z315,(R (R Z1364 u31 31) u59 59),Z2331,Z3525⟩,⟨Z632,(R Z1550 u96 96),Z2623,Z3765⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R Z2802 u114 114),(R (R Z3928 u12 12) u76 76)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2102,(R Z3200 u61 61),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1232 u87 87) u96 96),(R Z2195 u59 59),Z3317⟩,⟨(R u1 Z415 1),(R (R Z1441 u76 76) u96 96),Z2365,Z3614⟩,⟨Z665,Z1754,Z2682,Z3829⟩,⟨(R u18 Z974 18),(R u104 (R u98 Z1943 98) 104),Z2948,Z3960⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1271,Z2235,Z3382⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1478,(R u63 Z2399 63),Z3665⟩,⟨(R Z749 u31 31),Z1791,Z2733,Z3873⟩,⟨Z1032,(R u104 Z2042 104),(R Z2990 u50 50),Z4041⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R Z2302 u61 61),Z3488⟩,⟨(R Z559 u76 76),(R u32 Z1515 32),Z2525,Z3738⟩,⟨Z792,(R u98 Z1839 98),(R Z2776 u50 50),Z3908⟩,⟨(R u18 Z1094 18),(R u104 Z2063 104),(R Z3096 u59 59),Z4104⟩⟩,⟨⟨(R u23 Z319 23),Z1370,Z2337,Z3543⟩,⟨Z638,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2646 u119 119) u123 123),Z3789⟩,⟨Z926,Z1888,Z2872,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1182,(R (R Z2112 u97 97) u106 106),(R (R Z3224 u125 125) u128 128),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,Z2211,Z3323⟩,⟨(R u1 Z423 1),Z1452,Z2375,Z3618⟩,⟨Z718,Z1766,Z2693,Z3833⟩,⟨(R u82 Z997 82),Z1958,(R (R Z2961 u123 123) u125 125),Z3971⟩⟩,⟨⟨(R u1 Z205 1),(R Z1285 u81 81),Z2257,Z3422⟩,⟨Z528,(R Z1498 u125 125),Z2448,Z3684⟩,⟨(R u95 Z756 95),(R Z1796 u97 97),(R (R Z2748 u119 119) u125 125),Z3881⟩,⟨Z1043,(R u104 Z2046 104),Z2998,Z4048⟩⟩,⟨⟨Z288,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨(R Z563 u76 76),Z1534,Z2594,Z3756⟩,⟨Z807,Z1855,Z2782,Z3914⟩,⟨(R u82 Z1113 82),Z2070,(R (R Z3120 u123 123) u128 128),Z4110⟩⟩,⟨⟨Z330,(R u95 Z1384 95),Z2343,Z3572⟩,⟨Z645,(R u32 Z1623 32),Z2654,Z3800⟩,⟨Z937,Z1898,(R (R Z2884 u40 40) u55 55),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u23 Z1189 23),(R u34 Z2119 34),(R u63 Z3235 63),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1248,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨(R u65 Z440 65),(R Z1468 u31 31),(R Z2381 u106 106),Z3635⟩,⟨Z723,Z1777,Z2700,Z3848⟩,⟨(R u82 Z1009 82),(R (R Z1983 u40 40) u55 55),Z2968,Z3977⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R (R Z2275 u76 76) u106 106),Z3447⟩,⟨Z532,(R u32 Z1503 32),(R Z2460 u40 40),Z3704⟩,⟨Z777,(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨Z1069,(R u104 Z2053 104),(R (R Z3017 u106 106) u114 114),Z4055⟩⟩,⟨⟨(R u23 Z308 23),Z1344,(R Z2327 u125 125),Z3517⟩,⟨Z622,Z1546,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,Z2789,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u23 Z1130 23),Z2080,Z3194,Z4114⟩⟩,⟨⟨Z341,(R u32 Z1399 32),Z2351,Z3579⟩,⟨Z652,(R u32 (R Z1631 u31 31) 32),Z2665,Z3808⟩,⟨Z963,Z1905,Z2922,Z3945⟩,⟨(R u32 Z1197 32),(R u34 Z2131 34),(R u63 Z3267 63),Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
