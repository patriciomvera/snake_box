import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859250413626) (lf 90119) (lf 90119)) (lf 15906218125) (lf 8929206032956583854226) (lf 3195139)) (node (node (lf 9731956871) (lf 16643981413) (lf 9731956871) (lf 9731956871)) (lf 100617327796375) (lf 139103053766813) (lf 3195205)) (node (lf 32437539397651) (lf 811075) (lf 59930565173291) (lf 3424633)) (node (lf 1026919682631073954) (lf 7315497035) (lf 134156727894226) (lf 128653330300956))) (node (node (node (lf 1543626759) (lf 1876163) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 7674638256168252850316) (lf 136355683172466) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136901614297269) (lf 1859683) (lf 3424599)) (node (lf 14698373275) (lf 1026937276964864194) (lf 68726792478765) (lf 3473791)) (node (lf 127005875364007) (lf 52232238784527) (lf 136905641320629) (lf 14362632278))) (node (node (node (lf 9740205152083657170950) (lf 15369617486) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816619602099) (lf 1646745) (lf 3309867)) (node (lf 954862087250813074) (lf 103916399583387) (lf 1892455) (lf 3359079)) (node (lf 87971266216078) (lf 8486430125394151096454) (lf 1974503) (lf 131951059927056)) (node (lf 12416524425) (lf 62127843434569) (lf 16712114409) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 990912328639266970) (lf 3473719)) (node (lf 14429642899) (lf 516155) (lf 62129454243913) (lf 3375473)) (node (lf 811043) (lf 99739700883462732043010058) (lf 1657395039200673872) (lf 131951596797976)) (node (lf 129205167055019) (lf 1728595) (lf 139104597409980) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360121175480811558) (lf 16443416787) (lf 3326211)) (node (node (lf 13892706443) (lf 128658296356966) (lf 13892706443) (lf 13892706443)) (lf 101167352037526) (lf 14832738461) (lf 3342663)) (node (lf 50031738724379) (lf 1859779) (lf 1630361895557480490) (lf 3187075)) (node (lf 56628540153895) (lf 100344827939109294114947084) (lf 1099011914909499570) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 15705071722) (lf 10134560903) (lf 10134560903)) (lf 1080961229026295952) (lf 118211594469526) (lf 3178789)) (node (lf 10134659219) (lf 833265998702641304) (lf 133606435250403) (lf 3359067)) (node (lf 51129237069845) (lf 56630687948871) (lf 62129722466349) (lf 10939924496)) (node (lf 1384489) (lf 12322848423588720623686) (lf 139104933028021) (lf 1876131))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 102816619585683) (lf 52233044189259) (lf 3440943)) (node (lf 47830433718291) (lf 103366643826842) (lf 1612345848116297798) (lf 3506535)) (node (lf 10335993998) (lf 7047028745) (lf 1925327) (lf 10939990040)) (node (lf 32438747504683) (lf 62127843385361) (lf 136905574121656) (lf 113261375242286))) (node (node (node (lf 24740957921293) (lf 131956025983066) (lf 24740957921293) (lf 24740957921293)) (lf 16443187381) (lf 1810525) (lf 3473723)) (node (lf 14429905047) (lf 4228341807) (lf 66528037642313) (lf 3482023)) (node (lf 1859747) (lf 129207314784459) (lf 132507057660081) (lf 10469269532)) (node (lf 8633859947400709554314) (lf 63227757748243) (lf 1056863) (lf 119858981978166)))) (node (node (node (node (lf 1597575) (lf 13825065027) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 16443482325) (lf 3482023)) (node (node (lf 7600842263877932630150) (lf 138553901154406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825655833) (lf 6376087631) (lf 3359055)) (node (lf 14698127515) (lf 1679555) (lf 15772442827) (lf 3416479)) (node (lf 56628540137479) (lf 14832771277) (lf 66528306159701) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 16241942642) (lf 13355835527) (lf 13355835527)) (lf 32439150206995) (lf 1761481) (lf 3326245)) (node (lf 12013756563) (lf 1531963) (lf 827491) (lf 3490139)) (node (lf 88521223397517) (lf 118211393167559) (lf 139104127639757) (lf 9664225296)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 9298276040562678857908) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3162419)) (node (lf 47832446984199) (lf 139100906021045) (lf 15638257891) (lf 3391851)) (node (lf 1319065) (lf 1908937) (lf 1695919) (lf 10201096216)) (node (lf 58827831894059) (lf 14027448465) (lf 1711438235534524524) (lf 15369355310))) (node (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 34638441930791) (lf 68725718556701) (lf 3375425)) (node (lf 31337759301653) (lf 175930450886712) (lf 136904835915977) (lf 3424627)) (node (lf 1417379) (lf 129207314768011) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 1351139264859291660) (lf 133605361361107) (lf 8658067577) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 1540282755446358086) (lf 3227913)) (node (node (lf 44531361882121) (lf 138554169589866) (lf 44531361882121) (lf 44531361882121)) (lf 3825541145) (lf 1810593) (lf 3490127)) (node (lf 12550627475) (lf 1876169) (lf 1941613) (lf 3359103)) (node (lf 96218610196615) (lf 14832738445) (lf 68727597867061) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 16913031292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 14430052505) (lf 3326247)) (node (lf 15944596496403) (lf 1414164371814563866) (lf 1876195) (lf 3514795)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 139104127393965) (lf 119856431841296)) (node (lf 15637749927) (lf 13893197967) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 121510733439131) (lf 3424565)) (node (lf 14429659287) (lf 851282596235411612) (lf 15503777959) (lf 3539307)) (node (lf 1335331) (lf 58829979639883) (lf 13577380161132188991568) (lf 119856968712216)) (node (lf 102816082665643) (lf 16174948553) (lf 139104664527037) (lf 133052584837166))) (node (node (node (lf 43431850270727) (lf 16107044965) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579116744491030) (lf 16980353243) (lf 3506497)) (node (lf 101715631349911) (lf 1597507) (lf 8855486620552901755048) (lf 3309941)) (node (lf 1876137) (lf 8634058124478159274122) (lf 134706483716307) (lf 117658213859356)) (node (lf 12685025453) (lf 133605092909203) (lf 1056889) (lf 12482797626))))) (node (node (node (node (node (lf 548871) (lf 15369453626) (lf 548871) (lf 548871)) (lf 8707709976289488486540) (lf 7852499029) (lf 3227907)) (node (node (lf 11745239183) (lf 16644874360) (lf 11745239183) (lf 11745239183)) (lf 828762948696850582) (lf 16980353237) (lf 3227973)) (node (lf 50029725442067) (lf 1630403) (lf 1630362445917470794) (lf 3449251)) (node (lf 1368103) (lf 6241787981) (lf 134156727894194) (lf 131951865233436))) (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 14430134471) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 138554706460786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107875993) (lf 63229100089443) (lf 3473751)) (node (lf 120409073868947) (lf 1630279) (lf 59930564993069) (lf 3506559)) (node (lf 127005875298439) (lf 52232104534087) (lf 139104664576213) (lf 14630469667))) (node (node (node (lf 900803498022609030) (lf 126457662455886) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617462112403) (lf 2039961) (lf 3391789)) (node (lf 954862087519273109) (lf 102816351084699) (lf 57731273482279) (lf 3408231)) (node (lf 10738679958) (lf 8486466154191170060422) (lf 1974479) (lf 133050571571216)) (node (lf 15637881001) (lf 44535523123217) (lf 136905641238713) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 120960977617050) (lf 3522871)) (node (lf 118209782145171) (lf 516151) (lf 62129454243881) (lf 3408241)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 16175177937) (lf 133051108442136)) (node (lf 129205167022219) (lf 50033618231379) (lf 139104597278908) (lf 13087719478)))) (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 1360121175480811534) (lf 1810645) (lf 3350935)) (node (node (lf 11745222791) (lf 131956831289446) (lf 11745222791) (lf 11745222791)) (lf 100617260679318) (lf 16980353181) (lf 3244363)) (node (lf 10537361555) (lf 598083) (lf 15906726115) (lf 3219847)) (node (lf 30239724199943) (lf 14027432139) (lf 133605831098546) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 1761493) (lf 3195173)) (node (lf 10403111059) (lf 1116994424628740248) (lf 8634112179769926238370) (lf 3391835)) (node (lf 1279038238836817932) (lf 47834057990151) (lf 110016824881924623227781164) (lf 95667175669776)) (node (lf 3825541159) (lf 12322785372643846045710) (lf 9298276040563618513076) (lf 15435874339))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 133603213631667) (lf 51133398278219) (lf 3457327)) (node (lf 30238247673863) (lf 103366643761306) (lf 1612345848116297766) (lf 3539303)) (node (lf 10805813401) (lf 1646791) (lf 1925295) (lf 95667712540696)) (node (lf 58827026571307) (lf 14027448525) (lf 2072701) (lf 117659421818926))) (node (node (node (lf 112710479126669) (lf 133055537627226) (lf 112710479126669) (lf 112710479126669)) (lf 12685058197) (lf 51133398294557) (lf 3506491)) (node (lf 118209782145159) (lf 4228309039) (lf 66528037642281) (lf 3539313)) (node (lf 434217) (lf 120410282221707) (lf 1085497268139327664) (lf 10940022812)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 1056831) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 1761367) (lf 3514795)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 8120639543) (lf 6376054863) (lf 3408207)) (node (lf 102814874558611) (lf 1745091) (lf 15772442795) (lf 3441021)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 66528306159669) (lf 548899))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 63225878454323) (lf 2040023) (lf 3211559)) (node (lf 14161240211) (lf 32439015923739) (lf 860261) (lf 3539291)) (node (lf 103914654638235) (lf 113812943986823) (lf 139104127639725) (lf 13087408144)) (node (lf 10920940896786378440712) (lf 14027448523) (lf 2039929) (lf 16107044899))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 8929043885775664726162) (lf 12765570287955624935450) (lf 3195187)) (node (lf 10268893331) (lf 103916399599773) (lf 15504007367) (lf 3441003)) (node (lf 1319057) (lf 1646729) (lf 1080992568866095278) (lf 13087473688)) (node (lf 58827026554891) (lf 16174948557) (lf 1711438235534524508) (lf 126455514972206))) (node (node (node (lf 25839664226315) (lf 15436914790) (lf 25839664226315) (lf 25839664226315)) (lf 11437260579666835947558) (lf 68725718491165) (lf 3408193)) (node (lf 1261038683667218452) (lf 21475885118) (lf 136904835915945) (lf 3473779)) (node (lf 1482915) (lf 8043708269824413548682) (lf 1666395641519816754) (lf 10469531676)) (node (lf 12684992683) (lf 120410819158163) (lf 8658067569) (lf 133053121708086)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 1540282755446358038) (lf 3293455)) (node (node (lf 1225023080250851340) (lf 133057014022256) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 8120639513) (lf 14832771233) (lf 3539279)) (node (lf 14698111123) (lf 1745101) (lf 68727060930667) (lf 3383707)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 68727329169461) (lf 13825064995))) (node (node (node (lf 13745036271623) (lf 117661569302606) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 2040021) (lf 3424553)) (node (lf 29139004497941) (lf 11584834533905444192282) (lf 1908965) (lf 3162467)) (node (lf 10805797015) (lf 127008023044231) (lf 9298240007368016167084) (lf 15369109520)) (node (lf 12416589993) (lf 13893165199) (lf 1693423836756607032) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 7852171285) (lf 121510733373595) (lf 3359031)) (node (lf 100615582834823) (lf 1135011022429913244) (lf 1044962122311188646) (lf 3178861)) (node (lf 319523) (lf 50033081278475) (lf 1657395039200706664) (lf 15369175064)) (node (lf 102815948431499) (lf 14027399313) (lf 139104664395965) (lf 136351119769646))) (node (node (node (lf 43433863553039) (lf 16108003440) (lf 43433863553039) (lf 43433863553039)) (lf 101717107957927) (lf 14832853149) (lf 3522881)) (node (lf 10268893321) (lf 581699) (lf 9150634525732254580904) (lf 3252619)) (node (lf 1482925) (lf 1679437) (lf 134706483716275) (lf 119857237147676)) (node (lf 15906250925) (lf 133605361344659) (lf 1056881) (lf 13087752250))))) (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (lf 1433647) (lf 1745107) (lf 3260675)) (node (node (lf 13892722831) (lf 16912449637) (lf 13892722831) (lf 13892722831)) (lf 101167352135846) (lf 14832803997) (lf 3293509)) (node (lf 32437539397643) (lf 1663171) (lf 1630362445917470762) (lf 3506553)) (node (lf 30239724216359) (lf 7315529805) (lf 134156727763122) (lf 133051376877596))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 797232803100295312) (lf 14430134423) (lf 3391773)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 136901614297257) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 120409073868939) (lf 56630151028807) (lf 68727060930637) (lf 3539327)) (node (lf 8486285992611741450374) (lf 52232104534031) (lf 139104664576181) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 128656685744206) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945179827) (lf 1117010369560772760) (lf 3359023)) (node (lf 1237015) (lf 846779546229620890) (lf 57731273252903) (lf 3424615)) (node (lf 10738679950) (lf 1646665) (lf 1974447) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 16712114361) (lf 11677491246))) (node (node (node (lf 15944059559947) (lf 126458467762266) (lf 15944059559947) (lf 15944059559947)) (lf 12685090997) (lf 120960977551514) (lf 3359035)) (node (lf 12282159239) (lf 516143) (lf 66527500754985) (lf 3441009)) (node (lf 1400995) (lf 120410416455883) (lf 16175177905) (lf 136349643374616)) (node (lf 6862972516324592599178) (lf 63228026216531) (lf 139104060407996) (lf 113261912113206)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 1360121175480778766) (lf 2007253) (lf 3416479)) (node (node (lf 13892706439) (lf 133056342933606) (lf 13892706439) (lf 13892706439)) (lf 1515577) (lf 9298154428528259072156) (lf 3342667)) (node (lf 10537361547) (lf 630851) (lf 15906726091) (lf 3375485)) (node (lf 56628540203047) (lf 14832738507) (lf 2007157) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 16711868629) (lf 3227941)) (node (lf 12013723795) (lf 1116994424628641944) (lf 8929260084949279064226) (lf 3440987)) (node (lf 1279072873654468628) (lf 56630151012359) (lf 139104396091627) (lf 100065222246416)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 9150688575524852891828) (lf 15436374118))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 133602945163411) (lf 52232909840411) (lf 3506479)) (node (lf 47830433718279) (lf 102816283967642) (lf 1612345848116068390) (lf 3342697)) (node (lf 10805813393) (lf 13490512009) (lf 1892559) (lf 100065759117336)) (node (lf 32438613270539) (lf 14027448521) (lf 68727329366109) (lf 119858445107246))) (node (node (node (lf 774704907479523466) (lf 136354072559706) (lf 774704907479523466) (lf 774704907479523466)) (lf 16443220149) (lf 51133398229021) (lf 3522875)) (node (lf 7896026202252887867526) (lf 21475344440) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 1990771) (lf 95667980976156)) (node (lf 1417261) (lf 120410953392339) (lf 778303) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 11745452199) (lf 52232641470487) (lf 3547567)) (node (node (lf 9346855575561) (lf 133056611369066) (lf 9346855575561) (lf 9346855575561)) (lf 66524279136281) (lf 1576312102422495310) (lf 3440975)) (node (lf 120407060603027) (lf 1679561) (lf 15772246187) (lf 3473789)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 68727329415221) (lf 1597475))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 1761433) (lf 3260711)) (node (lf 14161436819) (lf 1414164371814629418) (lf 893029) (lf 3244383)) (node (lf 121508719763613) (lf 127007083520135) (lf 139104396091597) (lf 113259361976336)) (node (lf 11879653543) (lf 114912858300559) (lf 66528306077753) (lf 16107462768))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 12765570287405265141786) (lf 3277107)) (node (lf 10268893319) (lf 139100906021037) (lf 15504007335) (lf 3457387)) (node (lf 10805813393) (lf 1663051) (lf 1974385) (lf 113259898847256)) (node (lf 90067113590792198824411146) (lf 14027432081) (lf 1711438235534458972) (lf 128654538260526))) (node (node (node (lf 43431850270731) (lf 15704342629) (lf 43431850270731) (lf 43431850270731)) (lf 11437260579666835947542) (lf 14832853205) (lf 3440961)) (node (lf 1261038683667218440) (lf 175930450886712) (lf 136905372803273) (lf 3506547)) (node (lf 1417385) (lf 8634004080183119200394) (lf 1666395641519685682) (lf 13087506460)) (node (lf 11611234445) (lf 133605361377491) (lf 1056893) (lf 136351656640566)))) (node (node (node (node (lf 873787397950750854) (lf 827459) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524526737) (lf 1540278906820018198) (lf 3457297)) (node (node (lf 1225023080250851336) (lf 136355548954736) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 66524279021593) (lf 1712289) (lf 3359063)) (node (lf 12550627467) (lf 1876173) (lf 62129722712141) (lf 3408255)) (node (lf 127005875314855) (lf 1695823) (lf 112434528969722038816768052) (lf 13825761358))) (node (node (node (lf 22541666230281) (lf 119860592590926) (lf 22541666230281) (lf 22541666230281)) (lf 92487031301390908245950482) (lf 1745049) (lf 3162411)) (node (lf 46731190542357) (lf 103916399648939) (lf 1941733) (lf 3309923)) (node (lf 10805797007) (lf 8486466157489772093634) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 11879653513) (lf 936862535504150670) (lf 1693419988130267192) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 11363716797751741530132) (lf 120410684874907) (lf 3408183)) (node (lf 118209782161559) (lf 1135011022429847708) (lf 1908841) (lf 3342701)) (node (lf 352291) (lf 58829174300683) (lf 1657386792527921232) (lf 126454038577176)) (node (lf 129205167038635) (lf 16174948497) (lf 139104127525053) (lf 138550143057966))) (node (node (node (lf 9961448974183116652550) (lf 16241279077) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101717107957911) (lf 139103053766869) (lf 3547567)) (node (lf 12416458905) (lf 614467) (lf 9150666052578913616040) (lf 3375481)) (node (lf 1876141) (lf 5436448843) (lf 134706483585203) (lf 15369207836)) (node (lf 12684992653) (lf 8043744303020015894674) (lf 3162371) (lf 113262180548666))))) (node (node (node (node (node (lf 548883) (lf 128655343566906) (lf 548883) (lf 548883)) (lf 25841409253391) (lf 14832804051) (lf 3293443)) (node (node (lf 11745222795) (lf 16913309820) (lf 11745222795) (lf 11745222795)) (lf 101167352135830) (lf 16980353229) (lf 3342661)) (node (lf 50029725442059) (lf 1728707) (lf 1630362445917274154) (lf 3539321)) (node (lf 56628003282983) (lf 7315496973) (lf 1099011914909499570) (lf 136349911810076))) (node (node (node (lf 9597689991) (lf 15704342595) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328720) (lf 14430036119) (lf 3522845)) (node (lf 3422773267) (lf 136901614297241) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 8043618171440365453450) (lf 56630687899719) (lf 68727060930605) (lf 83572547584016)) (node (lf 8486322021408760414342) (lf 52232104501263) (lf 139104933028053) (lf 1335397))) (node (node (node (lf 900812294652559497) (lf 131955220676686) (lf 900812294652559497) (lf 900812294652559497)) (lf 133603213615283) (lf 1794139) (lf 3408175)) (node (lf 30238247673875) (lf 103366643826858) (lf 56631493189671) (lf 3457383)) (node (lf 10738647182) (lf 7047094345) (lf 1925351) (lf 138548129792016)) (node (lf 1400875) (lf 62127843418129) (lf 16712016057) (lf 13087653934))) (node (node (node (lf 24740957888523) (lf 128657491050586) (lf 24740957888523) (lf 24740957888523)) (lf 12416622741) (lf 120410617757850) (lf 3391803)) (node (lf 14429642887) (lf 4228341815) (lf 57731273269289) (lf 3457393)) (node (lf 1466531) (lf 113813212455051) (lf 16175145137) (lf 138548666662936)) (node (lf 8633913991695816810658) (lf 50033618214931) (lf 1139544861982818492) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 11142112669538808283150) (lf 1745045) (lf 3449251)) (node (node (lf 13892968591) (lf 136354877866086) (lf 13892968591) (lf 13892968591)) (lf 31339772813337) (lf 6376087639) (lf 3440973)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 15906726059) (lf 3391869)) (node (lf 56628003266567) (lf 15906480331) (lf 68727597867123) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 14430150809) (lf 3309861)) (node (lf 14161207443) (lf 1116994424494424216) (lf 8929278099347788546210) (lf 3473755)) (node (lf 1279072873654468620) (lf 98530627489893313900199942) (lf 132507057873101) (lf 102264245534736)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 9298262528114529304756) (lf 15704342563))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3522863)) (node (lf 47832447000599) (lf 103916399665309) (lf 1612345298024710182) (lf 3359083)) (node (lf 1319069) (lf 1712329) (lf 1892527) (lf 102264782405656)) (node (lf 32438747488267) (lf 16174948559) (lf 14020102025498824900700) (lf 11677769774))) (node (node (node (lf 918820095555379338) (lf 138553095848026) (lf 918820095555379338) (lf 918820095555379338)) (lf 1499191) (lf 68725718605853) (lf 3350935)) (node (lf 1253401) (lf 175930450886712) (lf 136905372803303) (lf 3391859)) (node (lf 1384611) (lf 120410416439435) (lf 64329148555315) (lf 100066027552796)) (node (lf 7315234859) (lf 133605092925651) (lf 210015311609918) (lf 128655075131446)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 11745452175) (lf 52232641372183) (lf 3383707)) (node (node (lf 44531361898509) (lf 136355146301546) (lf 44531361898509) (lf 44531361898509)) (lf 3825639449) (lf 1810641) (lf 3457359)) (node (lf 102814874558603) (lf 1745097) (lf 1062978719843958954) (lf 3539325)) (node (lf 100617059377319) (lf 15906611405) (lf 68727597867093) (lf 1335363))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 16711868617) (lf 3309863)) (node (lf 7748434236364146507923) (lf 1414164371814629402) (lf 958565) (lf 3318163)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 139104396091565) (lf 117657408552976)) (node (lf 12416524455) (lf 113813078204559) (lf 1693423836756607080) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 121510733439179) (lf 3309875)) (node (lf 12282175639) (lf 139100906021021) (lf 127008828350631) (lf 3506539)) (node (lf 10805780625) (lf 50033081294923) (lf 62129722695761) (lf 117657945423896)) (node (lf 90068884478223274941366282) (lf 132505178579089) (lf 139104664527069) (lf 131953073193006))) (node (node (node (lf 25839664226311) (lf 15705350250) (lf 25839664226311) (lf 25839664226311)) (lf 11437260579666835849238) (lf 14832853197) (lf 3473729)) (node (lf 1261038683667202056) (lf 21475885112) (lf 136905372803241) (lf 3539315)) (node (lf 1482921) (lf 8634058123378647646346) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 15906218155) (lf 120410953375891) (lf 8658034801) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 1597541) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 1540282755446259734) (lf 3424537)) (node (node (lf 7674566190327676371080) (lf 138554572243056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107974297) (lf 14765654176) (lf 3408215)) (node (lf 14698111115) (lf 1876181) (lf 62129722712109) (lf 3441023)) (node (lf 100617059360903) (lf 52232238784583) (lf 139104933028083) (lf 14362001443))) (node (node (node (lf 40133852274697) (lf 13825253454) (lf 40133852274697) (lf 40133852274697)) (lf 92487031319405306755432466) (lf 2040009) (lf 3244331)) (node (lf 46732801155093) (lf 103916399648923) (lf 2007269) (lf 3342691)) (node (lf 10403111055) (lf 7896134315035445444742) (lf 1974507) (lf 128652524994576)) (node (lf 15637815465) (lf 1712209) (lf 1693423836756508728) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 120960977617098) (lf 3424567)) (node (lf 12282159251) (lf 1135011022027194524) (lf 66528037642343) (lf 3285391)) (node (lf 417827) (lf 58829979607051) (lf 1657395039200706640) (lf 128653061865496)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 139104597410012) (lf 102266795671606))) (node (node (node (lf 9731956875) (lf 16242221170) (lf 9731956875) (lf 9731956875)) (lf 101717107859607) (lf 139103053766861) (lf 3178821)) (node (lf 1269787) (lf 680003) (lf 1925227) (lf 3408249)) (node (lf 1876149) (lf 6241755211) (lf 133605898215603) (lf 126454307012636)) (node (lf 15906349229) (lf 8929188018558074372242) (lf 3187075) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229e17d83010991 0x1b02454c34f0641 0x22b633888ab8e36 0xb22457c71b0ce1) (w 0x185433d48b18156 0x22d638187009167 0x1c0c37248b78cea 0xc8245dc7011173)) (q (w 0x1c6c32244398872 0xb9417187c0917b 0x230626f85b6917f 0x17ba461c7230bdd) (w 0x231e30b88c58e32 0x1c6c37e48c98dfa 0x233645586fc9197 0x233e26f88c10992))) (q (q (w 0xbd2468c71b0cc9 0x23562dd88d3916e 0x133c46bc6110d8d 0x232646488c091b3) (w 0xbd446dc8af0c89 0x232e465865a91bb 0xa1a46fc36d08bd 0xe2c45448e1851a)) (q (w 0x239638d86e091c7 0x9342c584d70515 0x185c17088c491cf 0x23a633882f2918b) (w 0x23ae2f787190c2e 0x22f447448ed85c2 0x1b82478c20b11df 0x92c16348f3917a)))) (q (q (q (w 0x23de46e820891eb 0x51a47cc67505e9 0xb8c3ef48fb81aa 0x74410548fd85c2) (w 0x240617087c291ff 0x93c00e490385ca 0x54c0a3490582ce 0x19463848650920f)) (q (w 0x24260b6823d0c52 0x9ca485c0e90291 0x9a42d8490d8526 0x1b0647286c0921f) (w 0x24462df88bb0ab5 0x244e2f8851b09be 0x185c48ac67105e1 0x246612f8250922f))) (q (q (w 0x246e0f981f70bc1 0xad448ec8d10ce1 0x19c4176491f85e2 0x248610686450c2e) (w 0x118c24f840511c5 0x3640a3492388ca 0x205c3d0801c924b 0x72494c087124f)) (q (w 0x1f043f1878f010e 0x24b630b870c9257 0xbca322c6450419 0x1834339892f85c2) (w 0x1ba434b49318e1e 0x19c430b86449267 0x1a6249ac92f0c8b 0x24de32686998d72))))) (q (q (q (q (w 0x197a49cc28d05d9 0x1c44339493b8c1e 0x24fe179893d8e1e 0x19aa4a0c71b0d51) (w 0x1c4433346138c26 0x184e30986b09287 0x1e9640d87a50039 0xbca4a2c9410e19)) (q (w 0x123c42f494785ca 0x20e400e494990de 0x1e4400e47bf8f7e 0x182c34347918ff6) (w 0xc82343c631061e 0x17ba4a5c477079a 0x253e307894d8e3e 0xc8424383cb093d))) (q (q (w 0xc824a8c441087a 0x10e24a9c4870906 0x124c427442f885e 0x1c3c2e944398922) (w 0x25464a8883a92ab 0x123c2488853102e 0x1e94044883c92af 0x192e308864a92b3)) (q (w 0x12f425f82d90bc1 0xc824adc17d02fe 0x123c3f4495d8796 0x123c431495f8fce) (w 0x1ea400e496190a6 0x46c08f801c8f53 0x124c40b87a1109e 0xc1c22f49638922)))) (q (q (q (w 0x1c6c32d4965860a 0x9dc4b4c67112cf 0x25b611582b692d7 0x25be25e84bf0bbd) (w 0x11e424f845f11c6 0x25ce38186a092e3 0x1bf44bac71b0d39 0x158430a86ea92ef)) (q (w 0x231c338467b8cf6 0x1f8c3c7801c92f3 0x25ee37487208f1f 0x834327c6150c9d) (w 0x25cc34a497d8d4e 0x21724c0c41f12ff 0x26163f389838526 0xc824c3c1a10515))) (q (q (w 0x1c44387498988fe 0x185c33282b69317 0x263e497898d8ce2 0x522457c8af0d39) (w 0x1e840c04991811e 0x19fc18747a190a6 0x12f425f85e09327 0x265e33982f2932b)) (q (w 0x182e0b6860b0c61 0x50a318c0870289 0x266e08c899981a6 0xb324cec4bf0b05) (w 0x19e4179499f80b6 0x268e09081489343 0x269604480870f91 0x269e0b181670515)))))) (q (q (q (q (q (w 0x48408e81190f49 0x26ae04381489353 0xc1c21449ad823a 0xb8c3c749af8606) (w 0x26ce08e81191363 0x26d608e81190039 0x19724b5c96b05ed 0x160a32ec2b71286)) (q (w 0x191417949b78b3e 0x26ee08d81429373 0x1aaa4dec71b0d21 0x270634f89bf8e22) (w 0x17e442e49c388a2 0x21341e7889e938b 0x272646b86a2938f 0xe3424f49cb899a))) (q (q (w 0xd0e1818342939b 0x117a4e7c7030d29 0xf9443249d186de 0x137c26649d3911a) (w 0x1e343e3801c93ab 0x269e4d3801c93af 0x1e7400e49d9935e 0x12fc2c0479d9026)) (q (w 0x58c0d249db8972 0x277e35c872293bb 0x278625d84bf0b91 0x1b9a4f1c249050d) (w 0x1c6c36749e58c22 0xae24f3c6fd0d9f 0xae24f4c6170cca 0x5dc15549eb83a2)))) (q (q (q (w 0x18344aa42ab855a 0xbd2156c5bb0dfe 0x17b42f486458c8a 0x1bc24f6c18d12ab) (w 0x17a417749ef8e06 0x1c6c37649f18bda 0x50a4fac67113e7 0x8924fbc0d90296)) (q (w 0x24f417849f98376 0x1c324fec5d313f7 0x1b824ffc5030d9e 0x24b43764a0193e6) (w 0x280e37e85be925b 0x281612f82650591 0x51237fc98b0dfd 0x26341784a078242))) (q (q (w 0x21544f687e6931b 0xb340f981e89413 0x1c242fe4a0b8592 0x5b40048629141b) (w 0x28460e581d3141f 0x25522c8c5910b75 0x1c443774a1380e2 0x285e4f986fc942b)) (q (w 0x1bb430b86fd0b75 0x232c2dd46ed8bd2 0x1bb42ba841504ea 0x2452376c5ed0bd2) (w 0x1b0a465c5ed0bd2 0x133c377c6ef0e22 0x17a447849158aee 0x2250cc1d10bda))))) (q (q (q (q (w 0x722fec5ff0bfa 0x1b8a2ffc0e501be 0x16342e84a1b9316 0x287e2c78574943b) (w 0x232a510c64b0411 0x232e13b865b0c2e 0x196a511c5ed0522 0x1c443234a25922e)) (q (w 0x9d2514c667144f 0xa4c3b24a25944a 0x247415c4a2b8522 0x17b42f482f1123b) (w 0x20340e887da945b 0x28c614987c0945f 0x174a519c12108c5 0x18543364a3588d2))) (q (q (w 0x19b62c785d28c2b 0x52251bc5190ba1 0x12e42564a39818a 0x2340a344ad82d2) (w 0x8dc2c786ec9477 0x28fe26f85be947b 0x19da348c8e50d21 0x16342ef48e58c22)) (q (w 0x17b42f4898c9483 0x239647286e6931b 0x1ff4521c2371319 0x291e29685de948b) (w 0x1844524c67705e5 0xa4c41a46e78dce 0x237646e820a9497 0x117c23ec47d1311)))) (q (q (q (w 0x293605781429313 0x9d2527c40d0b59 0x1464520496992d2 0xb2a528c5711483) (w 0x48c2314a5388b2 0x295e37486d494ab 0x29662f2826d0bbd 0x17942ef826d0b59)) (q (w 0x297611b82b694b7 0x1b4252fc5190bbd 0x19741394a618e22 0x298e20483fe8cbb) (w 0x14f2532c5190abd 0x1c0c36945698ad2 0x1bc62b885030de2 0x1b42479c8f30415))) (q (q (w 0x6341394a27944e 0x29a620885e494cf 0x29ae182830708cd 0x2132536c58d0b75) (w 0x11d44a54a6f8b1e 0x23404789d69297 0x23ee04688fa94e3 0x28a539c49b08c9)) (q (w 0x17a451f4a7586a6 0x29e628d85d494ef 0xb2253dc9750dc1 0xcc0a44a7d85be) (w 0x103c0614a7f811a 0xc8205bc0b704ce 0x30e21483310856 0x1b1428483a3099d))))))) (q (q (q (q (q (q (w 0x1924306860f0da2 0x128c0e8820f0c8e 0xfd4233420f8bda 0xcc628d855e84cf) (w 0xc821d1c7030d89 0xdc214440f88ee 0x102c19046d18066 0xbc01b83bc9503)) (q (w 0x132c280855a9507 0xd4c19045018412 0x10c41904a85881a 0xce42144a878856) (w 0x2a2e0a7849e9513 0xaba546c43f0641 0x285c2ba4a8f82ea 0x2a1a50bc58f0b76))) (q (q (w 0x132a548c3bd0796 0x130c2824a93919a 0x191c36a855b0412 0x185c30686110dc2) (w 0xae433286670cd2 0x7442f685e90a36 0x199613082d88c1b 0x89a207c475081d)) (q (w 0x140a113c22902ea 0x1b1c280422994a2 0x183c30886e10c92 0x196c32f86610c2e) (w 0x17a414a84df04ee 0x1752280c18d0bda 0x156a307c5e913fe 0xf344ae46118986)))) (q (q (q (w 0xef409f84668cb7 0x1f1c30688288ccf 0x15342a88549104a 0x48423c87fb1072) (w 0x20b4233845f01fe 0x199e1818667079e 0x146c0e888f30abd 0x192e325820a91e7)) (q (w 0x2161e880850779 0x1f8c3a985011069 0x31407480d90866 0x15244d788251052) (w 0x275c2a1882d0a9a 0x206c24788170aa2 0x140600880170036 0x25763d2848f124d))) (q (q (w 0x27fe14381b713b9 0x1d2400e4a518516 0x124443147498ea6 0x1c342ea4a959082) (w 0x1b842af4a978c2e 0x283433f46178c2e 0xec33fc30f0012 0x3d405e80b9007e)) (q (w 0x152c2554a0d81e6 0x8d45074a998a9e 0x9b42d84a9b845a 0x12444364a9d8bb6) (w 0x5bc00e4a9f9096 0x1e94248879c82df 0x2a8e1ec83209543 0x2a963f484910fc9))))) (q (q (q (q (w 0x2a9e3aa84910eb1 0xa2a554c4a10b05 0xc6c2224aab8496 0x20ea557c315155b) (w 0x2ac621c883d091e 0xc84206853d0bbd 0xddc1d989cc9567 0x124c42049cd8a92)) (q (w 0x238c24f4ab590a6 0x1e742498926956f 0x2aee0a1802d1573 0x5b255ec24b0599) (w 0xd3c24f46878d0e 0x2b0620685de957f 0x158e1e985630642 0x2b0e40b84931025))) (q (q (w 0x2b1623a84770642 0x2b1e422849310ad 0x2b2639b84930e69 0x2b2e3e484930f95) (w 0x2b3642c8493108d 0x2002567c615056d 0x1de2568c7ff091e 0x1402569c84f0212)) (q (w 0x140618283070cce 0x199e42a848f10c9 0x2b563e5848f0f99 0x2b5e3ab848f0eb1) (w 0x25c224844d025d 0x25e2f4855f0a0e 0x2b663e082910e95 0x146c56dc46f0ba9)))) (q (q (q (w 0x123c4344add8bd2 0x54c0a24adf90b2 0x282a571c07f15c3 0xb7a505c5490aa2) (w 0x12aa572c5db04da 0x2bc07644ab8972 0x2ba6233826715cf 0x51a19fc34b067d)) (q (w 0x6dc0c04aeb8112 0xa1c145826503ba 0x2bb612582c9059a 0x2bbe23f836908c9) (w 0x118c578c4110b01 0x5444cd4af387e2 0x2bd623c85e29337 0x2bde233838d08c5))) (q (q (w 0xa1a57cc24b0b15 0x282c1bc4afb8486 0x282e16680630a2a 0x113c57ec9bf0e39) (w 0xd6c33f4aff8bde 0x1841ba4b0186ae 0xbc2581c46308be 0x15f42d64b058bea)) (q (w 0x17e446a4b0784c6 0x2c2e09082c89613 0x2c3645f85fb0bdd 0xace28482b30aed) (w 0x113c354ca970d51 0x2c3e28d8502952f 0xae015834d0089 0xd361f383e30cfd)))))) (q (q (q (q (q (w 0x2c46220843d0641 0x2a32589c29b05e9 0xf4c5514a8d8876 0x1b5437486ae9547) (w 0x2c56284844f0dab 0x2c5e131826d058d 0x28c05080270089 0x11619b8428804f)) (q (w 0x1c62051c71d0bdd 0x16fa19bc5ef122e 0x92c2c149178536 0x2c6e08881449633) (w 0x197a58ec22b0b09 0x17ba32fc275129e 0x14b43ee4b1f8e42 0x2c862fb85f10fae))) (q (q (w 0x1a92591c1e31579 0x28a4efc5ef13be 0x1b1a387c70f0e22 0x137c26485ef12f6) (w 0x23342df497b8fae 0x1f4c3eb84df0992 0x2c9e0448148964b 0x1f4a49ec93d0ba9)) (q (w 0x185c38c497b92f6 0x1ae435246178bde 0x2b3e56787249653 0x1034595c50b0b01) (w 0xaec30a8724965b 0x10342c042bb8bde 0x2cc64598b04965f 0x512331c67d0cc5)))) (q (q (q (w 0x142c2c54b3380ba 0x2cde19487c8966b 0x16fa59cc1510285 0x5443a548d391a6) (w 0x1ae43918b0c9677 0x1f04067841f0d4a 0x11bc0a7876c967b 0x1c6438d870d0b9e)) (q (w 0x2cf412589030bde 0x1f2c22183290e96 0x98c2d88433093e 0x1f742f987d10b1a) (w 0x1f4c3eb8b2b0922 0xe5c1c985490f92 0x1f1c19085310a5e 0x2cae28c8b2d0fa2))) (q (q (w 0xa1c59fc03313b9 0x2cac59a4b41850a 0xa1c0bb8b3e9657 0x117c3e64b35850a) (w 0xc841cb838f1656 0x151c3e887c7165a 0x2cb612589029657 0x17bc0598abd1205)) (q (w 0x1f1c22383fd167a 0x1a9435c87230be6 0x2cfe1f087cb0832 0x240c1258a1d0b05) (w 0x2d0e2f98b3d0bde 0x2d0a5a2c1210f85 0x1c6c35c870d0e46 0x10643a5869d0d4a))))) (q (q (q (q (w 0x146429887dd0886 0x2b2c28587cb07c2 0x1f2c2a48b370a92 0x2d0e4ef8418966f) (w 0x2cdc5464b478652 0x1f1c59584330fae 0x2a3259bc7d30fa2 0x1f1c3e88b370a5e)) (q (w 0x1c04481894e8a5f 0x16342d888c1162e 0x2c324a7c7db0fa2 0x16fc38087030e3e) (w 0x245a59bc7c1052a 0x17bc38c871b0dfa 0x2cdc1258903122f 0x1d2c248894f0b06))) (q (q (w 0x137c1fa84350f9a 0x15725a4c31b0fb6 0x1cac35083c51172 0x111419481570832) (w 0x1f245a487cb1596 0x142c2a4850f093e 0x2c8459583e10a32 0x14c418d87db09be)) (q (w 0x26d22aec393072e 0x15743eb48b98102 0xc82297c7d30a5e 0x1f1c3e8852f080a) (w 0x1322297c53f1656 0x2bc143455d89be 0x168412285829643 0x1a0e341830e9657)))) (q (q (q (w 0x14ba5a5c26d0591 0x167c2ef452f8a8e 0x2d161738b44969b 0xa1a5a7caab1205) (w 0x254c5a64b518b8a 0x1f1c3e885f30fba 0x50c07f845296a7 0x31406881531602)) (q (w 0x106420f83e707c6 0x1aac3e7878b0f8a 0x1c0c350871d0e22 0xf043e983290e3e) (w 0x3463eb83c50e56 0x11bc1cd806b0ed9 0xf1439580d108d2 0x51a035c7d7077e))) (q (q (w 0x107c06280cf1676 0x1a8419483af00e2 0x1ba434b871f0e06 0x2cee3e985ef0e42) (w 0x11bc55b81550ed9 0x344035872b08d2 0xc842f78b3b078a 0x1ae3eb87d10f8e)) (q (w 0x3460a188b9028d 0x51404f80291369 0x144c2c5402981a2 0x4fc03f8905059a) (w 0xe640688029005a 0xefc1e2849f0e56 0x1aa014c7c70f1a 0x1f243e087cb117e)))))))) (q (q (q (q (q (q (q (w 0x2d4c21985491596 0x117a068c52f0fae 0x1f341ccc36908ee 0x1f1c19080d11173) (w 0x121c5a640d18fa2 0xc8406889b58fba 0x34629787d10f8e 0x240a55bc1b909f1)) (q (w 0x2c042294b3b8242 0xf9c1f180cd0212 0x106420f874b0eda 0x127c3e184430912) (w 0xf0439581530052 0x1e2c3e283bf078a 0x1c7438886ab0f9e 0xa638f87030d42))) (q (q (w 0x8458084e10ac1 0x106420f83e707c6 0x1a8438c871b0dc2 0xebc1d4871f0e06) (w 0xca439086e90d2e 0x1f3c3c587c50052 0x2d4c3e985ef0652 0x1caa014c52f0fae)) (q (w 0xefc1e2849f02aa 0xea4225841882ab 0x11a4237876d02aa 0x1ba435086970052) (w 0x17bc38f87210e06 0xca429787d716a6 0x17fc14340298fa6 0x161416685c5023a)))) (q (q (q (w 0x240c57c824b0a26 0xc8401487c70f1a 0x15243e48acb01a2 0x10cc3e587d10f8e) (w 0x1f443e383211172 0x1f443e38321136a 0x1a1418740298a5e 0x1634250858081a3)) (q (w 0x1bf436288c10992 0x1c6438f871b0e06 0x16c2225c4df0bee 0x17fe2c0858b04c6) (w 0x1f6c2fb829b1649 0x172c2ff84a10fae 0x3a459b46978fa2 0x124434b83230852))) (q (q (w 0x1f5c3ed84df0bee 0x10d43a588b90fa6 0x1f1c19085490f92 0x69234bc0290fa2) (w 0xa1c142817701ca 0x92c2c2890f0b62 0x1c842f788bf1206 0xca426486c70dd2)) (q (w 0x1e3424785490f92 0x1f5c3ed84df0bee 0x172c2ff84a10fa6 0x1a5c3e587d10052) (w 0x1f443e383211172 0xd0401b8b4e8d2f 0x17bc58680e90852 0x1c04381871f0f8e))))) (q (q (q (q (w 0x15243e484910b6e 0x14bc4a985df0b1a 0x137c2fb87d10f8e 0x1f4c3eb80290fb6) (w 0x2622350c6970fba 0x2be4481472186d2 0x233c2f78b0d0942 0x16343ed85f70896)) (q (w 0x254c3e485df0652 0x1a843e58ad50a92 0x1a5c3ee87210f9a 0x1f1c19087d30a5e) (w 0xa63eb80290fa2 0xa234bca3105e1 0x1ae435840298a7e 0x1c8659688be8d43))) (q (q (w 0xc6c3e387d11519 0x49423348b98052 0x262656785ee919f 0x23263e988c90fad) (w 0xa24dac29b1611 0x10ac0144acf881a 0xa5459687c0961b 0x112c21e85ef0e96)) (q (w 0x1f243eb8329164a 0x16143e985490a7e 0x2c343e585810942 0x2b3c45c87db0052) (w 0x2b3e24185de8897 0x112c2a4842b1595 0x3a445f444b8052 0x1f4c2ae87d6961b)))) (q (q (q (w 0x273e4e786c4964b 0x1d2c596c29b066d 0x2b5423a88de96ab 0x1f742d18ace96af) (w 0x22e43ed844b0be2 0x1582014c52f0052 0x2bf4228444b877e 0x102c24f48b98bde)) (q (w 0x16fc13884ca95fb 0x177a138c6c90e0a 0xca41d4470592a6 0xa62a3802896b3) (w 0xb344814b5b880a 0xff419480b312f6 0x14fc3e987c70f96 0x15243e487cd0922))) (q (q (w 0xa2c13887c096bb 0x51c358802f0d72 0x743e680ff08a2 0x137c0a1878d0f8e) (w 0x1f34248853f0fae 0x50a138c5490f92 0x1c44355845101fe 0x126413885ef0e3a)) (q (w 0x11a43e983e1084a 0xfe42a487c90922 0xc8423b87cd16ba 0x1c143ee85f316b6) (w 0x1f443e3852f0af2 0x15fc289853f0fae 0xb32138c0290942 0x2c02358c903023a)))))) (q (q (q (q (q (w 0x113c22885970206 0x1c4438686ab0ba6 0xcb438c871d0e36 0x1f144bd85ef064a) (w 0x1f5c2f987cf0f16 0x51a196c4910fa6 0xcb25afc14300b2 0x1f343b682710d62)) (q (w 0xf8423484770912 0x15fc25085490f92 0x15e438287dd0a26 0xc8429f852f0052) (w 0x9c63e887c716b6 0x51c017828b117d 0xcb63c687c7003a 0xe6c16381fd00d9))) (q (q (w 0x12744818153029e 0x144c288857f065a 0xa421283f90a5e 0xa5431b819283fb) (w 0x16fc26586b7053a 0xc3c37e86c50d0a 0x1c7c2cb871b0e06 0x17bc46483250e32)) (q (w 0x10d43a581fd12f6 0x1e2c3e2801d003e 0x1f4c26f87cf0f1a 0x1244138832106f6) (w 0x2d741fc85490f92 0x1f742f98b5b0f9a 0x1f1c29785790e0a 0x144c29f87d70fa2)))) (q (q (q (w 0x7f601484a10afe 0x2cdc481811d15d9 0x14fc3eb87d10f1a 0xa5414387c084e3) (w 0x1c6c37e85bf051a 0x1d2c13885ef0e32 0x2d740fe8425086a 0x15243e487cd0922)) (q (w 0x17cc289857f0942 0xa42bc87050fba 0x14fc3eb84df0a5e 0x1f443e38b5b0fa6) (w 0x1ba4351841883fb 0x2b2c1948b250d8e 0xf840fe83f50f96 0x12842a487c90fa6))) (q (q (w 0x1f320fec53f0052 0x2b2c29f87d7167e 0x2cec2f742718a92 0x1c8c138847708ca) (w 0xca420c86a50d72 0x110c3e58acb0e96 0x1f6c2198a8d080a 0x1c143ee85f303fa)) (q (w 0x1f442bc85110a26 0xa41f0852f0f8e 0x1f5c2a487c90fa6 0x110c3a541fd8a7e) (w 0x2d42c1894f167e 0x1f1c2e58b5b07fa 0x124429f87d70052 0x1f243e583290f9a))))) (q (q (q (q (w 0x240c46442718a92 0x1f6c1fe80b31416 0x2d342c684090afa 0x9c43ee89530e0a) (w 0x1f1c3e8878d0a2e 0x14fc3e980290a5e 0x1f243e6849103fa 0x2b9416442718a92)) (q (w 0xa76244890303ba 0xa1c14581b70349 0x14bc14e806a834b 0x15243e484910a7e) (w 0x1f443e38b5b0642 0x522035c1fd0b06 0x1d2a14ec3d50122 0x7d459e81e51336))) (q (q (w 0x1f04035829d0736 0x2bc05980b5034a 0xc841fe800d0026 0x1f1c3e8878d16b6) (w 0x14fc3eb80290a5e 0x1f2c19487cd0922 0x14543e985490f92 0x25dc20c406b84e2)) (q (w 0x69451885bf03eb 0xff426f800d015e 0x2d34204857d0fb6 0x1ac3ee89530e0a) (w 0x1f443c687cb0652 0xa41f0852f0f8e 0x124429f87d70fa6 0x1ae2a487c90f9a)))) (q (q (q (w 0x1f4c3eb85cb1691 0x115407f82cc834b 0x1c0c35688c91206 0x16342be88c10e02) (w 0x1f6c0d287dd0e0a 0x14bc28b83550866 0x14fc3eb87d307c2 0x1f243e6849103fa)) (q (w 0x1ac1f783210a92 0x6963e887c70052 0x4243e1824b0d2d 0x1c4433886ab08a2) (w 0x17bc38c871d0e36 0x12243b684690e42 0xc841f084330fb6 0x1f343e887c707de))) (q (q (w 0x232414388be84e3 0x109421987db121e 0x121c13885830b1a 0x1f3424881fd0a7e) (w 0xfbc19085490f92 0x1f443e3802900d6 0x1d2c390891684e3 0x10cc3ed84df086a)) (q (w 0x1f3424887d70fa6 0x137c225849e853b 0xc963e987d70fb6 0x2bb4098815300d9) (w 0x2cdc1cd81dd03c6 0x1e34192849d1206 0x1f243e684910fa2 0x10d43a585150a92))))))) (q (q (q (q (q (q (w 0x1c0438186e509be 0x1f5c21987db1182 0x23243e9858d0a7e 0x163421284330fb6) (w 0x694138829d0b06 0x124403583ef0642 0x14bc3e387d10f9a 0x15243e4853f0052)) (q (w 0x1c8415d406b83fa 0x71c11582c30f86 0xcc142413181fe 0x23043ed85c5050e) (w 0x106434e871b0dfa 0x16341948b450f82 0x7409885831686 0x11dc28b846500be))) (q (q (w 0x2b2c190832906d2 0xfd41f883fb0f96 0x1f1c3e8878d00d6 0x1f4c01483e10a5e) (w 0x14fc3eb85490f92 0x17dc3ed402983fa 0x14fc3eb802916a6 0xc2425640298a5e)) (q (w 0x4c60b484aa80d7 0xff20d2c16704a9 0x12fc2d641fd860e 0x9c625f85ae84ab) (w 0xcf214ec169095d 0x59c12942bb8606 0xc96183840084a7 0x79a0f2c16503c9)))) (q (q (q (w 0x5940f541e782ca 0x7a60b281e883d7 0xffa196c30506e5 0x58c0d3433d860e) (w 0xd061818340834f 0x9421b9c4bf0b55 0x12fc487425182ce 0xffe25f85b087fb)) (q (w 0x14f21bbc30506ed 0xc141ba4401897a 0xde6182837886eb 0x13e2225c30511c5) (w 0x12ec27e44ab8976 0x12be25e853a895b 0x246227cc4bb09f5 0x22453844fb82ce))) (q (q (w 0x14be25f8a8489fb 0x293a29dc30714c5 0x5a454c453d897e 0xc0e181833e8b57) (w 0x2a7219fc4bf160d 0x5740eb45ad8822 0x16be2fb88c083af 0xd821b1c2fd06c5)) (q (w 0x12cc276436185fa 0x167625b859c89db 0x8f211fc15f047d 0x57c11d423d82be) (w 0x64e0ad81928477 0x752295c4b50a55 0x56c0ca41d582ba 0xcbe17d832e832b))))) (q (q (q (q (w 0x129a252c1610949 0x12f42b444a782c2 0x16c617082ee8ad3 0x2422342c2e31219) (w 0x26bc061469782be 0x1a760ae8a108187 0x158a352c2fd1601 0xbfc1a64563892e)) (q (w 0x1aae2fa88ea869b 0x22303c6070011 0x180400446098c12 0x180e30180088c03) (w 0x5b2004c6050011 0x18ac0b646058c52 0x18ae316816c8c53 0x6ca0b6c62f02d9))) (q (q (w 0x190c0f841b38c76 0x97632c825c83e3 0xe22187c681061d 0x1ad424a43898d1e) (w 0x17be39285ee892b 0x7c2312c7110c49 0x1c0c30f41f18e22 0x6ce38181b28c3f)) (q (w 0x187212ec70304b9 0x1ae4310461d8dd2 0x188e33e86228c43 0x1aea313c67d0c4d) (w 0x1c2431e462d8e12 0x18ee38586528c5f 0x18a2300c70b0c01 0x1c2c18746298e16)))) (q (q (q (w 0x186637d8618861f 0x18aa301c6fb0c05 0x1bec341462b8df6 0x18d636f86348c7b) (w 0x186a004c6df0011 0x1adc303461b8d6e 0x34635b80d08c0f 0x182231cc66f0c71)) (q (w 0x58c00e46098cde 0x5ce0b9801c82c7 0x720b4c1690039 0x59400e415982b2) (w 0x59e0b3801c82cb 0x720b8c1710039 0x1e9c00e46438f2e 0x19663d6801c8ca7))) (q (q (w 0x72337c7b70039 0x1dac00e467d8f6a 0x1a0e3dd801c8d03 0x72347c7b10039) (w 0x3c0c0401d8e52 0x5600a8180801f 0x60200cc0190301 0xc0425241818f32)) (q (w 0x129e18084a6894b 0x129a252c4b10949 0x20843d444a78962 0x1ad618481308d63) (w 0x16aa14ec4b90539 0x102419f45ab8972 0x16b625f85ac867f 0x5620b4c30902d1)))))) (q (q (q (q (q (w 0xbe432141598f2a 0x194e40f86528c87 0x15a20c0c8210301 0x209432c45698726) (w 0x19be418866e8cb3 0x1a0233ec82d0cf9 0x20d434146818eea 0x1a3e414868e8d07)) (q (w 0x16c200ec7330039 0xba44f545b18bea 0x1ae618289cc8d6f 0x1f722b1c3d90ac5) (w 0x7d42d746bb8bea 0x1b162fc87da83eb 0x2d62014c5470051 0x1b7e3e486c786b2))) (q (q (w 0xa43e38131165d 0x146c38287dc8dd3 0x1f1c26f85590a32 0x1bee01487d50fa2) (w 0x1f4419084050dd1 0x26fc34946e98f8e 0xefc1e786de8e03 0x1c2608482b68e07)) (q (w 0xa43e381310b01 0x1c464f2855a8e17 0x160a38cc7210b0d 0x1c6e3e381310e42) (w 0x1c6a38ec02f0515 0x3c0b3471b8052 0x1bec3eb471f802a 0x122424f83bf07a6)))) (q (q (q (w 0x27944a187090eda 0x127a37dcb1f0146 0x3fc1e9845108d2 0x16fc26f81430fae) (w 0x230c46386a10dfa 0x1ae45484723852a 0x12443e48aeb09fa 0x1ae63e687d10f8e)) (q (w 0x1c8e12587230f81 0x1ae439186fb0f85 0x108c21a84250e96 0x7f411583e10f9a) (w 0x1f7237dc31b016a 0x1c1414d87d71226 0x13f41de838f0a86 0x1d2c59684910f92))) (q (q (w 0x1bec2118435093a 0x1f442c180b503fa 0xa43ea87c70262 0x1c6c3e686e90636) (w 0x111237dc70b0fa6 0x1bec3ed472382a2 0xefc1e586de8df7 0x1db4244814f093e)) (q (w 0x28c49989430e12 0xd6457f46df963e 0x1c962a187c88e13 0x29443e047298922) (w 0x230c594841b019e 0x1d2c00680af016a 0x110c3e58ad503fa 0x1bec38583e10866))))) (q (q (q (q (w 0x1bee38d86e90636 0x1f743eb85350e09 0x1f1c2f885f70e17 0x2d42c1471b8fa2) (w 0x1f6c219873383fa 0x4c437d85810e36 0xa4374831b0f8e 0xf4c1e585528df7)) (q (w 0x232424887c88e37 0x1d2a3b5c3d30796 0x1c1c21a88b31626 0x1f5c46485af15aa) (w 0x22cc17947078fa6 0x1f2424888ea8eeb 0x162c39087070a86 0x163401487c70262))) (q (q (w 0x1e363e686fb0fb6 0x17423cac6ff0b5d 0xb407647979316 0xd7c29085028f33) (w 0xc9c068834d02da 0x6ac1478191098e 0x197c13c841f07c6 0x92c3e080cf0836)) (q (w 0x1f0c5308b290cc6 0x1b7c05188c30bde 0x110c3e58ad50e96 0x162c11587210866) (w 0x4c43c587c50f9e 0x1ba41bd87d30f8e 0x1f7401487d50f9a 0x64637d878d0b3e)))) (q (q (q (w 0x5ec13cc05f03d1 0x16b41ff82c9058e 0x2bc528428f92a6 0x7cc16f4327801a) (w 0x1f1c147890286bf 0x6dc157428f8fa2 0x1094143828b04d2 0x127c45f8151088a)) (q (w 0x7cc0f4428f851e 0xb3432fc2c907c7 0x1b7e00980b30cc7 0xa3c21981fd1206) (w 0x1ba418d80290e36 0xa3e37d81910afa 0x1ae23c6c8e50abd 0x2b541fc8423084a))) (q (q (w 0x1f7451a870d118e 0x1f443e3849912a6 0x28c421282868d73 0x1bf42dd8723051a) (w 0x1c1c39487db118e 0x1f6c3b586b9093e 0x16343e686e90636 0xa3c37d81910afa)) (q (w 0x33c19387c08d73 0x1d2c4618b290836 0x110c3e58ad503fa 0x15f414786b90866) (w 0x1ba418d819107c2 0x167c35d41918df6 0x1bec0c886c5051f 0x5444da874a8323))))))))) (q (q (q (q (q (q (q (q (w 0x1ae62c0858d0fb6 0x250c09082b70f85 0x1ae42198acb0146 0x1c841b2838b093e) (w 0x162c22f80ff0456 0x11dc3e3813115ee 0x1aee1b584648d73 0xcc4eb86fb8242)) (q (w 0x11142e28285050e 0x127c48188bf02a2 0x4c439085830e36 0x11dc18d80290f8e) (w 0x6441fd83f50dd2 0x1c1e391849e8263 0xfd423b831b0e36 0x64401486e90d72))) (q (q (w 0xf2c5a387c88e37 0xd9427e83bc8e47 0x106419183290f92 0x1f02391c72313be) (w 0x107411580cf0516 0x19c44688975056e 0xd0c3e18a83125e 0x3fc090813b0646)) (q (w 0x13f424f8465077a 0x1c8c56583cb06ca 0x4c438d84430e96 0xf841fa83fb0f96) (w 0x11dc01487d30d72 0x1b14098c6e90322 0x17ec2fa870a8323 0x64414787d10f8e)))) (q (q (q (w 0xf8a098c6e90262 0x119416682c906d6 0x64659d87211206 0x2bc2147c97f0761) (w 0x10242c543e3880e 0x1b7c0fe46b98b06 0x1c2e4e084548dd3 0x1c6e03880ff0289)) (q (w 0x1f5a391c54d0f91 0x1dae58787298a82 0xc84390840d0b09 0x1f723d3c7c70fa2) (w 0x140c28c8acf0ed6 0xd642508b1f14ae 0x2c0c3e687a7081a 0xc8420587d5073a))) (q (q (w 0xa409887c70fa2 0x2c3c52b8b1e8ed7 0x185a3d3c7d50fae 0x1c8a30bc7d70a36) (w 0xc8459781310ed6 0x10023b5c7c70fa2 0x2b3c3d4c5e303fe 0xc84202876a8f5b)) (q (w 0x1f323b5c7c70fa2 0x2b2c24883ef1606 0x1dac2a687c70f92 0xc8409880290816) (w 0x16121f7c7c70fa2 0x295c3908715143a 0x1f7428d8b0f0f4e 0x1b8a3b5c7d70faa))))) (q (q (q (q (w 0x251422946e38f2e 0x1e5e23781090baa 0x1e9e07280df02d1 0x157a3d8c8e5125d) (w 0x140a3dac3c513ca 0x1c342ff86cf0942 0x11a454b85d507c2 0x1ede2e5831b0fa2)) (q (w 0x7f23ddc93f0ba9 0x146c3db481f815e 0x12842c687189183 0x29844c58b0f0b9e) (w 0xcac1a647198a36 0x1a4c1d683b10782 0x41c0a280710e32 0x113c22983e101fe))) (q (q (w 0x1aa41ac878b0f9e 0x11a428d837b0f96 0xf06244876d0932 0xfbc1e084330f6d) (w 0x1f241ac87d70a36 0xa43ea81310a9a 0x17fc250876a8783 0x1f44222899b03fa)) (q (w 0x172c1f7831b0052 0x1dac250858a8d27 0x172c227872107c2 0x1aa423787d506b2) (w 0x4c42a687c908de 0xa43ea87d70a36 0x1a4e34989028d53 0x4e4054826b0181)))) (q (q (q (w 0x240a054c143026e 0x110c060c0a9021e 0x10d40604137829e 0x127c1ca81370d26) (w 0xf04354876d029e 0x1f542a687c906b2 0x111c1f7831b0262 0x182435f40c18052)) (q (w 0x16c0f44137894a 0x3fc0e38abc8273 0x2c14229850715b2 0x1c3445989410d9e) (w 0x230422185d50e2e 0x146c3cb87c308de 0x1e34179426b8faa 0x146c24f83bf072b))) (q (q (w 0xf141ca43c18faa 0xf02349c1530e56 0x1f5c06083ef04d6 0x1f5c28d86930052) (w 0xa406087d506b2 0xa430b87d484d7 0x1b8c2af40c18182 0x12240aa80c08783)) (q (w 0x1f5c1f7826b0eda 0x1c8a060c1310e46 0x1504098415586b2 0x3c4eb40c18182) (w 0x1612135c0150032 0x1a4e115861787c2 0x2d3a354c7750db1 0x51c5af80910346)))))) (q (q (q (q (q (w 0x127c1ea88bf01ae 0x1b8e2a6848702a2 0x1c6609883ef155a 0x240c39086e90b09) (w 0xc6c01487190b3e 0x3043ee88eb07de 0x14e413c46e9888e 0x121c2f282c9058e)) (q (w 0xa1c0ce82ae8e33 0x1c6416880e91556 0x1b8c45f89030e42 0x49a371c1310052) (w 0x1b8c4754719801a 0xfbc06087dd0dd2 0x2aa2060c6e90866 0x37c14346e38456))) (q (q (w 0x146c3dd46e9849a 0x1e3611588e08ed7 0x23ac23b80290321 0xa61f780c10f9a) (w 0x1c14060c58d1611 0x141402883608323 0x1e5e0da828480a3 0x118a1cac51b0729)) (q (w 0x197c55e47b787c2 0xe2c22f465f8496 0x1f3424887228f77 0x23062a68aca8e47) (w 0x39c461c33b0851 0x117c1b5811b13ae 0x11dc46083f515ee 0x4c41f780290e46)))) (q (q (q (w 0xa609887290bf6 0x4c62b889ef0d29 0x2a5a1f7c701089d 0x2a02391c51b06b2) (w 0xbda394c7c70fa2 0x232638b88c19166 0x238607280df13ad 0x27942ef85190ab1)) (q (w 0x10642c786a30fba 0x7d626f832903ea 0xa2c08c802f02c5 0x8ac0a3814316be) (w 0x27cc20d8575018a 0x15662dd86fd12ea 0x15243e981f50f91 0x177c0ff8ab30a8e))) (q (q (w 0x15642c787dd0bc6 0xefc14d88bf1206 0x10343eb8729093e 0x1f2c1f2843d0e96) (w 0x1f1c3e883210856 0x2d520fac0290fb2 0x1f1c3e88321087a 0xab20fac7db03ea)) (q (w 0x1f4a156c58f08de 0x19d42a388b5147e 0x177c0ff82f70802 0xa6c15687dd0bc6) (w 0x7d43eb814f0eda 0xc8421e840d0e96 0x1f6c39487c70fa2 0x15c20fac0290fb2))))) (q (q (q (q (w 0x163c0984559942a 0x1f4c3ee87030946 0x14fc2a085630faa 0xf943e887c7093e) (w 0xc8421587cb0e52 0xa43ec87c70fa2 0x1c0e2c78b088263 0x4c43ed48e38536)) (q (w 0xab43b6413183ea 0x1d2c14d814f1213 0x295c351490d82a2 0xca425184190a06) (w 0x1c94487c3e506b2 0x14b43ea85410fa6 0x24343ee85df0a32 0x103401487d90e52))) (q (q (w 0x1f44190842b0f96 0x1f6c0fa81310f8e 0x7d604081468263 0x128c2d789e7161d) (w 0x2cec23147258b1e 0x1f1c3e88321080a 0x4c609887cd0e52 0x23aa486c12108c9)) (q (w 0xefc24f41318262 0x24660a88924922f 0x140a492c0e5028d 0x163c36787dd14be) (w 0xbc4584856f0ce2 0x1f643ed829b131a 0x1f0c1aa85ed0052 0x1d2c07f81210faa)))) (q (q (q (w 0x2b2c22f846316ae 0x101421e840d15aa 0x1f4419081310856 0x51a098c7290f8e) (w 0x1494343456f818a 0x10ec09845258a4e 0x4c63e387d10642 0x169c394c7a90bbd)) (q (w 0xd5407f84648f53 0x19ee33d82f49287 0x25162f6893f15b9 0x253e11b896913e1) (w 0x952193c0b5064d 0x27bc356496984da 0x25ee018842892ef 0x25a62ef89690bc9))) (q (q (w 0x1a6a135c7d104d5 0x182c36e49cd9166 0x25a42058ac08c17 0x277e28d85ce8dbb) (w 0xec24f3c3590fa9 0xcae195841f0042 0xea24f5c5a50b05 0x230a1bfc38306fe)) (q (w 0x163c4ef48c381d6 0x282e0d1828a93bf 0x284616682d503d1 0x28761ff83fd1669) (w 0xb2c518c26104a5 0x2cc19e4a35859a 0xda41cc8a4f88ca 0xa1a52fc31b08ee))))))) (q (q (q (q (q (q (w 0x2a8c24f4a638162 0x2a1628d85d094e3 0x118c2c280ff12d9 0x146449885d492db) (w 0x2a4619484189263 0xcf436fc0b50dbd 0x2a7631684a49533 0x15d2554c42b14e1)) (q (w 0xdd42324aad87c2 0xcf400980b31567 0xf142b04ac19606 0x2bb6125828495b3) (w 0x1722578c2d504d5 0x14d42ef4aff8b1a 0xf841aa82289603 0x692114c46308ca))) (q (q (w 0x2c1e145828904be 0x1722589c0e50346 0x10b41904b1f851a 0x17c0f2442d886e) (w 0x10de527845e83cb 0x172208ac11508c5 0x1792527c5a90542 0x178a592c53305aa)) (q (w 0x145a596c5a905a2 0x2bbc29885e50582 0x151c03542c186d2 0x181431781d495df) (w 0x2cbe1f08af68c5f 0x4c259ac2490515 0x158259bc3170636 0xd418147b18f62)))) (q (q (q (w 0x2a461f28a90967b 0x19fe083846b0cfd 0x162a59fcb510b05 0x11f45a64b4387f6) (w 0x2d1e0ff85e2968b 0x2d261cb838f08bd 0x10b25a7c47f1699 0xb225a8c3f51692)) (q (w 0x2d445a74b538496 0x14dc2f04b4f885a 0x2bc61328af096a3 0x2d02399c7330b01) (w 0x29cc0a24b558496 0x129c316860494e7 0x237c20284368c5b 0x237e20288de96af))) (q (q (w 0x10da5acc38f0bbd 0x1ea41904b5b86ca 0xc8429889688f53 0x237e20588de96bb) (w 0x62627281890995 0x167212bc2570d2d 0x2a02272c0d10df2 0x144587459d871a)) (q (w 0x1a5e030814480a3 0x8ea37cc58d0b09 0x8ac2c14b618caa 0x10a41db846096c7) (w 0xfce1f9846296cb 0xc9208ac3fb0229 0x2ac0224b67880a 0x2ca437a4b698166))))) (q (q (q (q (w 0x2db63ba86f696d7 0x14d44b44b6f8ae2 0xc6c20049698636 0x2dce1f2841a96e3) (w 0x50a5bac3e50831 0x27042104b7781be 0x184c15c4b79889e 0x10cc23b84368c27)) (q (w 0x254c5ae4b7b951a 0x2df6115828496bb 0x2dfe24f843f12a5 0x1b5a5c0c5fb0fad) (w 0x156434f4b838d32 0x2a44251858d0ab3 0x14d43e987d50bbe 0x17ec3eb85410a7e))) (q (q (w 0xa43e587d907ca 0x10fc54684330932 0x23ac3e887c716fe 0x23ac36286ab0fba) (w 0x23aa5c2c7cd0f92 0x158c5c04b878bf6 0x1f7447587d10f8e 0x177a5c0cb850d56)) (q (w 0x150c3eb4b858b82 0x2e0447585fb1713 0xc842028b029703 0xcf25c5c5350a5a) (w 0x48423182cd016a 0x7e40f4814f05b2 0x17042fd87d70ad6 0xdac2f285df0b52)))) (q (q (q (w 0xa452f8437071e 0x10fc54684330876 0x11e424f87d10f8e 0x23ac5c085f50fba) (w 0xa45c586dc971b 0x2e2e23c87d10f8e 0x2e364758b8d0d89 0x10cc21d838b086d)) (q (w 0x17dc3eb4b8f951a 0xa45c787db1716 0x1f7423c8b8d069e 0x23ac3e887c70bea) (w 0x17cc5c44b8b9702 0x11e40148b5a9713 0x10fc54684330876 0x1f443e38b890fba))) (q (q (w 0x2e065c58b8111d6 0x1b125c4c3cb1519 0x9c2362c8eb1702 0x2e2e2e48b81881a) (w 0x51a1e0c5eb0781 0x165c2924b8d81ae 0x4242284b8f8b32 0xcc05781629723)) (q (w 0x2e560ef82ca9727 0x119a5cbc14f0285 0xede1fb8429076e 0x157a5ccc29b0fe9) (w 0x7841664b9b878a 0x2e7e460869a973b 0xbda4bcc9790b61 0x13ac2924ba18536)))))) (q (q (q (q (q (w 0x78c1664ba389d2 0x2e9e4728330974b 0xc8248ec91d125d 0x14aa5d4c489090a) (w 0x4842334bab870a 0xb2c13082cc975b 0x6400a878e975f 0x16025d8c00f0fd6)) (q (w 0x7f25d9c40d080a 0x9842f14bb5880a 0x2dd41f289c2976f 0xdb61b68b569387) (w 0x2d5e23280b308bd 0x43c5dcc14f0289 0x207e202881e9777 0x2a42501c9751405))) (q (q (w 0x2a42147c329051e 0x1062385c3e50e16 0x1e3a5dec4551382 0x132a5dfc11d0232) (w 0x1fac5d848ad915a 0x2840de802a9763 0x137c469402b813e 0x16fc46684cc813f)) (q (w 0x233614d84df0143 0x234e16580b1058d 0x19a20e0c1c1008d 0x192e0e886b70c96) (w 0x118a23ec47d08c5 0xe6a5e0c3210816 0x1bbc2b84bc38a32 0x2b401681668ddf)))) (q (q (q (w 0x2f1e45989f0978b 0x1c4638a85e90e21 0x263a38ac11b0291 0x28925e4c5ed0bd2) (w 0x28962f685e90522 0x98416f4bcb846e 0xb325e7c1f9179b 0x2d9c5444bd18502)) (q (w 0x2f56056816697a7 0x162c2c0826304a1 0x25ae148896a97af 0xd024ddc0e11375) (w 0x2f6e2148bd98696 0x162a5eec3f50b15 0x2f7e1fa858104c6 0x2f0251ac1df1469))) (q (q (w 0x2e9c4974bc195ee 0x2f861158bc8974f 0x24d25f1c1d10411 0x249249ac5ed0bd2) (w 0x7445104be5811a 0x2f9e0678a229443 0x2fa61058a290569 0x119a513ca270a0d)) (q (w 0x3840a143b98772 0x1d5c070874897d7 0x2fbe19184ce97db 0x15da5f8c11f0289) (w 0x6941434bf387c2 0x2c1c4ee8177036e 0x63c0c38a0e97eb 0x2fe614d809e97ef))))) (q (q (q (q (w 0x82410680770d39 0x17b44654bfb8bda 0x2ff64f088829197 0x9ca5ffc5190a2d) (w 0x15344394c01846e 0x236e46d82089807 0x9ca602c1d111ed 0x1ad2603c67112ce)) (q (w 0x17b45f444d389a6 0x10a40188bd897d3 0x2fd40178b0697b3 0x17b42f48bf89813) (w 0x46c057814897f3 0x44424084649817 0x39406f89268903 0x284650882c8981b))) (q (q (w 0x303e19e840708c9 0x4c0764c11919e 0x30340a44c138016 0xad40c18b7c982b) (w 0x2df632786150412 0xa2414280e517a9 0xb9c11682b4982f 0x5445f38ad685cf)) (q (w 0x34c06a87a49833 0x83403881469837 0x306c1798671117a 0x17b42f48be70eb2) (w 0x199a60ccc19091e 0x306460ec18d0a9a 0x1c44dc4c199562 0x37c14380b10292)))) (q (q (q (w 0x179260fc5ed0bd2 0x2a341388c218a72 0x21b42e484990876 0x308e40d84dd09be) (w 0xa6414b83e917f5 0x193c50a89f10aee 0x132c36586c31166 0x219c56f84a31846)) (q (w 0x21ac00785490a86 0x2b5c5aa82bf0482 0x54411581270e72 0x199c143814f02a6) (w 0xcc53f819b028e 0x307c3d2808d0346 0x30643f48c170306 0x20644308ab112c2))) (q (q (w 0xfa6102848f1036 0x2572365cb8916fd 0x21ba4aec0e501be 0x24d253fc86b0b1e) (w 0x60c4d48ad100e2 0x25640a180b10516 0x51c046848f0872 0x219a21ccab112ba)) (q (w 0x2b4447881d10a92 0x50c038808d1352 0x2ac42f685e9028e 0x25662a48ab0926b) (w 0x306c56b8c1d17cd 0x257c2478ab1126a 0x2e2424f44398872 0x2fee2a68ab0926b)))))))) (q (q (q (q (q (q (q (w 0x2574145824915a1 0x63443387e903a2 0x60c5fd86670a92 0x22f4558820d0416) (w 0xa342f482f50ce2 0x306624785ed07d2 0x2c4145854d13b9 0x33c3f482a50292)) (q (w 0x1c40398a0d018a 0x2184558800d1832 0x1dec10288190f46 0x187c0a88ad7029e) (w 0x54c39c82f50cea 0x17b41f4828d0bd2 0x2584546837b0872 0x8ea60cc48f1036))) (q (q (w 0x128c2bb857104b2 0x49c1588af910d6 0x1fa430386570292 0x31420a80cf0192) (w 0x20643d18861141a 0x123c3d2801f0ef6 0x1cc0e9820a882b 0x152435a8867082a)) (q (w 0x2ed4046854d0cce 0x2a341bd8c190f4a 0x53c40d8ab112c2 0x27cc45e815115ae) (w 0xbd433a861f0ce2 0x17a424781530e72 0x10e42f683e9051a 0x27c5fd866683a7)))) (q (q (q (w 0x74c436854315be 0x17b42f483e9051a 0x18120e9c48f1562 0x2e42af85fd0a52) (w 0x3cc1e3803b0176 0xee2f48a0d01ea 0x72c034851f03e1 0xd9c1a183bc83e3)) (q (w 0x2584546843f06cf 0xfa655880890016 0x10562cf8acf0e65 0x2b7a21cc49d07d1) (w 0x17a42df45298a86 0x153440d8438959f 0x10e655881d3091e 0x153433384df0a51))) (q (q (w 0x19d445a8acf1562 0xa6c2f685e905ea 0x2b5c247843910da 0x19e44f8443982a2) (w 0x1e8c430803b0c42 0x10e42b780491032 0x123c55881d30112 0x2b3e5e386ea8077)) (q (w 0x2e241f4403b8076 0xfa655889610a9a 0xec1f4829b10d9 0xee0e9848f1036) (w 0xa6433a861f01e9 0x2b442b785e9125e 0xf400581451352 0x10e42a18adf0076))))) (q (q (q (q (w 0x2ac424781d30112 0xf4401580848077 0x18402a803b0e72 0x22424780ef028a) (w 0xae21c8ab103a6 0x153401dc34b0685 0x2ac40448696810b 0x206c1e58b1087a3)) (q (w 0xef21f4c9611562 0x1d641e883e9010a 0x224005848f0056 0xae21c8ab103a6) (w 0xac3bd810d0289 0x2ac40e980890872 0x22dc53b402b891e 0x154456a408585ea))) (q (q (w 0x283a015cab10056 0x4b2032c06500d2 0x15ca034c1030172 0xaf412841d38946) (w 0x17841c682610a2e 0x145a1e8c5310bbe 0x177c2f08457057a 0x10e62ee8a5287d3)) (q (w 0x10e42f182bf08c9 0x13ec1f4850d0a1e 0x10b41a887330b92 0x2d41e883070642) (w 0x2ecc2cf85830b02 0x1ccc21a82a887a3 0x12f45fe825107d2 0x2ecc1e8817f02f2)))) (q (q (q (w 0x160c2c080b50b66 0x11dc23243d18b3e 0x299c362436986d2 0x17d42fd889e87d3) (w 0x222c19483b0885b 0x181c3204439908e 0x3c33741d583aa 0x1e42287c87f002a)) (q (w 0x15be4018015001e 0x51a2eec1210599 0x2662320c0d50116 0x153c0d346978236) (w 0x1c041d641a78436 0x22de2f684530e03 0xb2a4ccc0190add 0x232453c4a0f823a))) (q (q (w 0x104412a48c988de 0x294e2f284118bc2 0x299e2c186b907f9 0x2b46043808b02e5) (w 0x2e26017808f13b9 0x2c925e3c265058d 0x104616a85330822 0x1aba5fec8b514d9)) (q (w 0x29a412a48d991b2 0x2d1e5a385de94d3 0x1b7a60cc0b10515 0x52260dc2cd03ba) (w 0x11a42324c1d8116 0x3e44958144983f 0x2ce406b80d501a6 0x2f1a07cc2e305ca)))))) (q (q (q (q (q (w 0x6dc10d4b3984be 0x5443204bc78376 0xb8445f87df177e 0xdca611c0f905c6) (w 0x5440a3437394d2 0x309661180d714d3 0x137c613c5451011 0xec434a83a3099a)) (q (w 0x20145ec87ff0652 0x35c2f681830342 0x308c153880d00e2 0xa2c170808f0ffa) (w 0x20042a5880706b2 0x2c408d80b30ffa 0x308c06b808f0232 0x133617080f9184a))) (q (q (w 0xd6445b83c50cf9 0x178434784690a6e 0x20e416a84110bc6 0x9543408831055a) (w 0xc4c4d4810f15f2 0x1a0c3c8879d060e 0x13340b4801d02e2 0x22c0438083011e)) (q (w 0xa342f58c2500e2 0xa7c07c80ff05c2 0x1782208cc23054e 0xab43ee8af10a72) (w 0xa3459b82551622 0x1db43ed87c702fa 0x230c5ec44cd8fb2 0xbc55584cc916f)))) (q (q (q (w 0x35c151829f0bd6 0x2cec3e68c23054e 0x43c08c811d13ae 0x104417280f91206) (w 0x104661180d714d2 0x133608c88030031 0x29a259dc08b13b1 0xb9413580d70116)) (q (w 0x13342b7811d134e 0x3e417084110302 0x308c06b82a3053e 0xa7e1fa812681f3) (w 0xd02208c433055d 0x2c414581a10aa2 0x3a405984290696 0x133648180e913b2))) (q (q (w 0x269e5ec81a10121 0x160a022c0451711 0x10441348b898b56 0x3e45ed8405064a) (w 0x133408f8013135e 0x240c0d081b701d2 0x308e481855104f6 0x7ec2f088c9101d)) (q (w 0x15bc403880903f2 0x15f417087711002 0x153c2a2855117b6 0x240c5e3854b0436) (w 0x308c1458b0704be 0x16402f810d023e 0xa342f584cd0026 0x86414544cd81d2))))) (q (q (q (q (w 0x27640478bd9016a 0x133448580e9010e 0xa2a266c9030a9e 0x240c157819f04be) (w 0x152c0f5456f81f2 0x6dc481808b0436 0x7ae00581750376 0x13340f580e90add)) (q (w 0x15be2e2858083d7 0x15bc1fa814f024d 0x2c1c0a481470b56 0x7ac481819f0116) (w 0x26bc266800b001a 0x153c5ed41eb81d2 0x15be0658a0c899b 0x23f2611c3590751))) (q (q (w 0x39c4d941eb83d6 0x7ac612c147028a 0x2fae08c8bea9853 0x22c04180870039) (w 0x51c0748c289857 0x30a60f58beb1856 0xaa412f82650589 0x26c40ef82c5978e)) (q (w 0x3e407380e90276 0x26c66158c2903d6 0x1cb2616cb670da1 0x30a4617c2e302a6) (w 0x30c65e384109853 0x67c145825f0586 0x52408e8c2913b2 0x7ac07c8c2b1362)))) (q (q (q (w 0xa2c10982cc9363 0x2bdc1ba4c298492 0xb8c3964c3388ce 0x5240418c29186b) (w 0x7ac4d8811901c2 0x30a60738c1c9363 0x59407082170291 0x30de0f581df1852)) (q (w 0x276261cc2e30fdd 0xb8c3f18c3b81d2 0x77c6148c370036 0x27644d94c3783d6) (w 0x10cc15549b38232 0xa2a61ec0f90557 0x26cc61e8c3f833e 0x30dc161813b03be))) (q (q (w 0xb8c4954c3783d6 0x3094495c2050116 0x2cec0a34c2597d6 0x30dc5f58c2501d2) (w 0xb1259dc1eb03be 0xb1608e80871216 0x24ac5e38b390551 0x30de07c81eb1676)) (q (w 0x27640458b391861 0x2cec1628c3701d2 0x1fa2618c0f903d6 0x269c59a4c3785c6) (w 0x26c404982ab001a 0x5240478b3b058a 0x30c407081eb0232 0x2d4166409381f2))))))) (q (q (q (q (q (q (w 0x30c408c80930557 0x9aa049c1eb1676 0x2ce420842c585ca 0x26c607c81eb036e) (w 0x7ac59a8aab16cd 0x2cee04988bf01d2 0x119452d838f150d 0x5d40bc82df08f2)) (q (w 0x26bc0a78433055e 0xa2c15f825f1556 0x2762618c8bf01f2 0x30f6074807f0102) (w 0x50c59d83ed1861 0x7ac074828b057e 0xec259dc093117e 0xbdc0aa8671137a))) (q (q (w 0xb943ea87cd0f92 0xd042a385ed0bd6 0x276402e8089119e 0x10a4191834b0062) (w 0xafc0a480711676 0xa2c0f58b35051a 0x55604988bf01d2 0x27640468b67116d)) (q (w 0x55409e82ca8683 0xd0245bc1eb1362 0x22dc0a1811d0242 0x3a44d88b351556) (w 0xd060f58093117e 0x1f743e689090fb1 0x178c2f582e50fb6 0x48421984990a7a)))) (q (q (q (w 0xd040a3890b1776 0x97c0f58aab051a 0x24c45f80e90516 0xb2a0aac9b102aa) (w 0xc44ec43418242 0x1b4414548b780b6 0x242c08e82c313b2 0x22de0748429116e)) (q (w 0x6dc022814d134d 0x92459a80b70292 0x34009811917d6 0xb12022c0e9116e) (w 0x22fc1248c1b140a 0x3a408c8b35036e 0x24c45f8155008a 0x104205bc0f903d6))) (q (q (w 0xda4543414d81f2 0x5340ba817903d2 0x2aac145832504be 0x16c4ec802f080a) (w 0x11407489af0292 0x7ac04988bf02aa 0x160a0a6c0b701f2 0x5ec13481e90a26)) (q (w 0x1ad245bc0f9055e 0xa8459f82c503ba 0x6dc2028325116e 0xb0c4ec828b0346) (w 0x2dc0a6811d0242 0x22fc0748155008a 0x11604981eb01f2 0x24e2f683ef0761))))) (q (q (q (q (w 0x225205bca6f1091 0x163c3a1414d8b1e 0x16c16541558e8e 0x1ad20f5c11d028a) (w 0x22de29f83ef8a82 0x233e0a28bc50591 0x1fb2484c59f0bc1 0x7ac46749a78946)) (q (w 0x233e1cb840083d7 0x26c645f892b0289 0x2ec2537c2e30fd9 0xb8c3b74b3b85c6) (w 0x1ab44b9841e8edf 0x1f94194835908a6 0x17b42a7855114de 0x51c2a58c39018a))) (q (q (w 0x30943f381210fd2 0x1b1a59fc8bf01fe 0x1f9453783291302 0x127c1df85510a9e) (w 0x152c61c8b3f08d2 0x1f9c3f48147018a 0x22fc61281210bda 0x26c445f892b05c6)) (q (w 0x185e2c686169303 0x5124d8c2e30fed 0x30ca59fc9810232 0xb32526c013149a) (w 0x260408c8bc5842e 0x123259fc8bf167e 0x50a246c315062e 0x260408c8b3f015a)))) (q (q (q (w 0x178446785e29303 0x2cfe60382ee919f 0xf6e1ea83db0641 0x2ade2e48351156d) (w 0x137c2ad4c079702 0x15ac2a084f89837 0x30c613285c8984b 0x179a620c5351519)) (q (w 0x114a2d4c5a91862 0x1bbc2644c3186b2 0x310e4a987a88ddf 0x171c0e183510959) (w 0x6540b5823c988b 0x29c30386370cae 0x82c15a82b90046 0x19c445e88d10412))) (q (q (w 0xae20b5c1d105de 0x22f4468820b0096 0xbbc0b58671047b 0x74411e416b83a2) (w 0x14160e88504847b 0x1a1a328c6510c09 0xb7201fc03f007a 0x2de216dc2db02f6)) (q (w 0x67c01c42dd87ca 0x2dda32bc08b01ca 0x69260cc0df1832 0x146c1e04c47816a) (w 0xc5c18d83de8783 0x46c08f81629893 0x31364ec89269897 0x1182496c92d0ba1)))))) (q (q (q (q (q (w 0x692627c47706d6 0x31461448285015a 0xf945b98b6b0aed 0x47408c8c4c98a7) (w 0x278a62ac0e91216 0xb8c3f249e381be 0x128c46c845498af 0x20a246cc5ed06b2)) (q (w 0xf9419488d90a96 0x2be40d088310cb2 0xc1c2a88813177e 0x58c0b4892705c6) (w 0x4744d481191366 0x5244d9c18301fe 0x315e2a88c5698b3 0xb2416581df17a9))) (q (q (w 0x317617187e698b7 0x2a943f38431081d 0x1fac3f1839d0926 0x31860a9849e98bf) (w 0x16aa14ec3090539 0x104c01545ab8612 0x15a60fd85688057 0x207a5c9c3071725)) (q (w 0x3a4606481f884a 0x1676182859c981b 0xcc2631c5f5125d 0x6438f43318be6) (w 0x19b62f8866c8e3f 0x2dca53cc5f314f1 0x24ac45f4b73891e 0x30fe0758c3e9257)))) (q (q (q (w 0x2a42363c4910d8d 0x242c60a4a918922 0x31962fb8c1a982b 0x17fa633c9651605) (w 0x17c415645ff93b6 0x2c4e0068b12855b 0x2472272c4b709c9 0x17ec5d3491d85c2)) (q (w 0x7560ae81d4974f 0x293255bc9e1156d 0x124c1954a4d8236 0x25162f989448657) (w 0x1ec24fec5f513f9 0x12d429247b18be6 0x1c2e248870a8a4b 0x2de25dec48f1779))) (q (q (w 0x12cc5d14b79891e 0x2e3e25a8b8e9747 0x25aa478c2e511e1 0x56c5fb496b85c6) (w 0x23362fc88cc97ef 0x1042464c5fb1191 0x259456040fd81fa 0x2b0621d8b7a8823)) (q (w 0x27a5bdca6b1781 0xba45be4bc185ca 0x1c7e0c0871e85d3 0x13325bac48f16e9) (w 0x17dc4ef44cd8aa2 0xb0623f82c093bf 0x28d223fc5f51239 0x1244384491d8026))))) (q (q (w 0x270e24789c28e13 0x23b2147c493051d 0x123c16e4a358bea 0x243e249890e85bb) (w 0x23ca5bec5fb1781 0x116c1bb48f38be6 0x200c4cc4bc180c2 0x1ae41ff85829333)) (w 0x25ee016897a98d3 0x28e2635c19f160d 0x2c38c4a3980e2 0x7198292)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,515043509127709532471063355532),(20,133604085973038),(21,14630510679),(29,126458200121478),(31,16617053857904990317674203731435069449),(34,14429921343),(40,60154260313955814260865013033078472780),(50,16616688715103144019930474951534026758),(52,10478165015062468829203),(53,16242229475),(66,38690090848697360419635256),(73,227808473316528056540720521230),(75,4103829892586822207014784012049971768048361487),(79,4722911480553876734008),(80,38690090808164962095530022),(81,228707009282110),(84,66498742218954119836795020),(91,9298248997517256466510),(96,134698295083064),(97,8412683686994054316182),(104,14942313105852063088706),(124,12416393279),(126,968375636791197857),(138,1094495670428213395),(152,918844286824349742),(155,282281160218219458583758716934),(156,1053937981860438159),(166,8929278042715825545322),(170,9298248963432396005392),(172,80273610948643),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,174243515532930815652743316843798959874082),(182,14905419600110310195234),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(192,107214464712872),(196,13208413748962376736809),(200,626468994914375806418042732600),(201,10846928735012546469894),(202,10847144912192706764806),(210,1089973376486105234),(211,55012618834602977764950150),(217,15532626915213766344712),(224,900821640501395593),(233,13651113095330943262770),(234,163425616307353245215308726278),(235,10994736874783114616842),(242,837765199746654363),(243,1053944579064430763),(244,1053937981860438154),(245,7158183480144327557271),(248,126034686140896751493816337),(250,87970997739655),(254,981902380739747986),(263,2332742054721694262400277683683342),(275,131953275027600),(276,7505387898412236316570225952514146),(285,11289668611578937106450),(286,15237492524133038546955),(287,11289920815357093109778),(296,837769598330101906),(297,1089971177462849682),(298,1117027414004367540),(299,282280554205729115229634494482),(302,15532680958410100195348),(307,1094495120404332698),(309,810743601982406702),(312,1135041812513849524),(316,1053937981860438171),(327,34760417753075173089165326),(334,16242262243),(335,601703846640862854327546560650),(341,950362337122140307),(342,4612231017210325696541),(345,7505387856700126030729720984199195),(349,1035945575865450695),(352,9335110971468977643707),(354,810743601982406719),(365,138551150198940),(366,34760011924705551143452694),(371,1414162722278776874),(372,15975709130773181620266),(385,117661570228358),(391,14499591248083033849922),(402,1089990970819895442),(403,1035943925054292115),(405,12619077196526933065735),(406,981897982156300426),(407,12027664488512367419398),(408,1657393389933256784),(411,70375052918840),(414,1089988771796639890),(415,136355885244595),(416,120409141239978),(417,1035945575462789254),(422,2028466291749516060052333485178886),(431,1135011022027186332),(432,12175256455500821782538),(433,12175328519691929477130),(435,4665484110048478835620641764368518),(436,129207314784410),(438,8929282598548832698575),(441,9150688575525389566132),(442,1053955576194228362),(443,1053962173263995018),(444,1053962173398212746),(447,12322848430735546228806),(452,126941195970631135958482956),(458,4722929494952654798910),(460,129207314825421),(465,3449191),(475,66196621656182437750923407),(476,986403781007851663),(480,4612208498113751154751),(488,9335174031210683580598),(493,1026937277300359313),(497,133605831188693),(500,767575416430541658444316205106),(503,16175153379),(505,990912328840200339),(510,1135043461982617785),(511,1135043461982617780),(512,1080994218401956012),(519,1026942225773822146),(520,599233709292125307270466224332),(522,76473745663678469648367830),(534,16913399937),(535,1026938926232256665),(539,8929215044004330766538),(540,6774919088359350094984720541106190),(549,125358554357963),(574,76472970792326687394119834),(575,68723436503066),(576,139102919409821),(582,1135028616763613340),(586,1783477685281538126),(594,194621209362531),(595,194621209395299),(597,1080992019110232232),(598,1117024664621220008),(599,1135039063399415980),(614,968389380350853254),(617,15705333959),(626,297140974714950986839901093940),(630,13282196226605859799080),(636,1117020816129196200),(637,837771247731761298),(638,113809252540462),(640,113812540940383),(642,13355929156955920621615),(647,8929034874177625145458),(658,2535581007851665260734022372622370),(660,981902380403392607),(661,13429788193594314162220),(663,134703866200201),(669,1103514963975757970),(670,136355885498548),(684,1544798451580813394),(686,13208413754460270772294),(689,1139543212178415810),(692,130307833077937),(695,3122240453370060352856836095339397995703648263),(712,13872528070710057934904),(718,125359158288584),(724,9335174027362191507637),(725,1859759),(726,136355885326525),(727,1693419988130340967),(728,175930249535544),(750,120409074057386),(759,237503102304318),(766,14351864145614343323654),(767,9298276039463033012434),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,13466573562360965169186),(774,309519165923816336765191839770),(775,37782916841616125547216970),(776,111225898279994892151971879),(777,1562783159517790234),(778,3547451),(779,133602609111123),(780,3252489),(781,3318031),(782,3481873),(783,3449113),(784,3514649),(785,3547417),(786,3416349),(787,3547421),(788,14499591230488700059682),(789,14647165183078376472610),(790,282282369181081190045405478946),(791,2028384577127457100133599765872650),(792,96218006110347),(794,3285287),(796,3350823),(797,3219763),(798,14647165200672710262850),(800,96218006102151),(801,80273610948675),(802,4722645736836022190094),(805,3947882487389488365582),(807,3547439),(808,11326751249810657181730),(809,80273610948709),(811,891813343278465159),(812,1035908187906162790),(813,1026937277300465858),(814,18740527172059268993302554),(815,73450877460088965743984778),(817,8633918497494601515146),(818,851282596168302748),(819,1035947775424774239),(822,1711436585998639196),(823,1089951383434608754),(829,4722875446807511941176),(830,1080944184179867760),(831,136128400889713847613745612530154444308486),(832,702641815480746012),(833,1116972981198831736),(834,1396182408629731366),(835,2028448957264014187371642338213922),(839,1053922586415644778),(840,3023183),(841,134156726722611),(843,120407261913235),(844,3514703),(846,2170465435547780508135207559380998),(848,3514715),(850,2028466290842674116885172300431366),(852,24361566270),(853,8389378110),(856,125903880405126),(858,15705358563),(859,1414189110826229786),(860,133605831123122),(861,990912328303329419),(864,3023207),(866,95663820357678),(867,100949254004974105169363023),(869,9335174022962467061920),(871,3383659),(872,118211594215559),(874,2974043),(878,1139547061408858332),(879,1053958323832209555),(881,134156726853683),(883,24764219454),(884,133603012305043),(886,299616552599009877521965965362),(887,35063091988392191936053318),(888,35063092006408789468790858),(892,133604757094517),(893,990912328303599755),(895,3121529),(896,12802463769505168965646),(897,563016481592819768),(898,9335151509363786055874),(899,9150575970139932065992),(900,38689574245281106435366974),(901,34760417753075173089165338),(903,209465555796030),(904,1715933587683737695),(906,120406590775438),(908,8043618171440029876359),(909,10737639439),(910,824256598411174023),(911,1026919683100868776),(912,133602676686911),(913,2596457948433337590067969590444111),(914,37783396492999086157127754),(916,9335151511563212128460),(921,9003105606939157643476),(932,684627416971264024),(949,4722929494952654897214),(951,100066027626524),(954,29059186750),(966,100615380738099),(967,819735405792378934),(968,837749804301860922),(970,1715937986267193447),(971,828762948696940713),(972,7896026202252887867535),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(979,124806851911818),(980,5132066196407620016681475903127746),(982,76473561182725833756418252),(984,563012082808258619),(986,15680308985535077670929),(987,120960977158227),(989,990912328639324365),(991,1134987379708313724),(1039,14631461015),(1107,196819561537603),(1108,1026937277300441282),(1109,3383655),(1110,1445712661903589414),(1111,2810177),(1112,846779546229465235),(1113,3547457),(1114,3449209),(1115,1974499),(1116,38689094629935189986885658),(1117,3088753),(1118,3383599),(1119,12215238719),(1120,29059186744),(1121,1040449725516931207),(1122,227057741840443),(1123,227057741840446),(1124,4612194984015260221469),(1125,427872754617073686),(1126,4464621029225151119385),(1127,9335151511563211866284),(1128,3383611),(1129,103366643761299),(1130,576527280542040120),(1131,3481959),(1132,19109822912278910582534009236425588762),(1133,1445689568400850982),(1134,4722645736836022222862),(1135,129207314849999),(1136,824254399454986286),(1137,563016481592819737),(1138,3023169),(1139,73450766883216111613165715),(1140,27649900606),(1141,8590704702),(1142,8590704699),(1143,20335034430),(1144,70371898638350),(1145,309519165923712735831820460046),(1146,1094478076094898346),(1147,4722645736836022222886),(1148,230906032275512),(1149,113810192146567),(1150,12483739711),(1151,11142315339769518088206),(1152,102266258841646),(1153,12483674175),(1154,8965991420966902775942),(1155,10067517582),(1156,1139547611231781052),(1157,118209782169742),(1158,120960977551547),(1159,34760602292582301121044559),(1160,4722911480554212622392),(1161,4612231016111888195640),(1162,34760417784597621097512998),(1163,14765260881),(1164,14429659278),(1165,139104596893867),(1166,8929066404873044705419),(1167,4722645738485893709866),(1168,279253966376976398),(1169,8412706209939120717978),(1170,100616052523143),(1171,963850593868234838),(1172,7895994673756424421462),(1173,100065357193279),(1174,1670905838888190060),(1175,21475885115),(1176,1067423488820346939),(1177,3481935),(1178,9187505490382569357472),(1179,2744623),(1180,21476352062),(1181,3449143),(1182,1445725857519599708),(1183,25569525822),(1184,3383643),(1185,120960976511003),(1186,4612194984015528943645),(1187,21475885103),(1188,1135026967227105375),(1189,8412710713539755106498),(1190,230906032537662),(1191,34760122474550209836146710),(1192,626466576546200702808511660110),(1193,1139536064882999490),(1194,427872754080202766),(1195,9335016359588489060443),(1196,129207247749215),(1197,139103590367388),(1198,8043744287073070301279),(1199,981902378725531702),(1200,125908712865887),(1201,963855541401804879),(1202,14765744323),(1203,3383607),(1204,9335169527061703000269),(1205,576490991423528982),(1206,777500098112323837167787294779),(1207,16980418780),(1208,9335038906177754251424),(1209,3449175),(1210,3383639),(1211,3039579),(1212,4722929484504274264120),(1213,118211594018951),(1214,1544768760202969102),(1215,2810191),(1216,102816552321087),(1217,1117010361103884343),(1218,1117010367546572857),(1219,1040432131183337622),(1220,4722789855323438333978),(1221,3416445),(1222,427874403951722522),(1223,576494841123717146),(1224,113811198787734),(1225,14315123807345938333762),(1226,16980418748),(1227,27918336062),(1228,837768498281513018),(1229,12550611091),(1230,133606032556210),(1231,842270997189091467),(1232,28723642430),(1233,120409073827982),(1234,78624410157102),(1235,8486321992267675230262),(1236,102814740168794),(1237,96217603424395),(1238,102816082477195),(1239,14430003350),(1240,138550679928895),(1241,56523739179596072250032191),(1242,66528238616601),(1243,1139547611231699122),(1244,576494840318312462),(1245,120410952958099),(1246,3383631),(1247,3416411),(1248,2842967),(1249,4243165518152533065754),(1250,136353804197974),(1251,1135022013384884302),(1252,2941271),(1253,1544791853705510950),(1254,2744641),(1255,2941263),(1256,990912328639307915),(1257,8929260079443331440723),(1258,13208413754460270542886),(1259,783706608773414958),(1260,7932924192900087103622),(1261,16309330130),(1262,1035923583082487942),(1263,114852565094406983399596124),(1264,16711983288),(1265,102816686727315),(1266,3481969),(1267,8633859902864313901102),(1268,1860020734924242970),(1269,1139544311555596466),(1270,3800457151938784780302),(1271,3449203),(1272,21475614776),(1273,3383667),(1274,3039553),(1275,118208037339289),(1276,833263249520951440),(1277,209465555533880),(1278,563013731270246456),(1279,69519986937908557633470598),(1280,3039601),(1281,1544805049053282360),(1282,102816753819802),(1283,120409073909902),(1284,569517102317667041192079384590),(1285,1040432131183132807),(1286,381132867843024945416319464148066944294922),(1287,103366643761291),(1288,76473192009122789901680778),(1289,644066977274781734),(1290,3416435),(1291,38690238458685343312314418),(1292,481937390890770446),(1293,3121521),(1294,623996742240588306150480822446),(1295,13651153631026661179442),(1296,15680214381902067785766),(1297,427872203720302614),(1298,427872204525608982),(1299,1364650067902414890),(1300,2580783),(1301,136349642858551),(1302,427874403951656986),(1303,9150422825756194070571),(1304,1089975025887764626),(1305,120960977617083),(1306,8389378107),(1307,1711498159119638644),(1308,10334953487),(1309,113810192121991),(1310,309521584070567438007828676663),(1311,13872528070709923864632),(1312,139102985822317),(1313,4243179011357148635162),(1314,510087515479367775317572116506),(1315,1139544862318485724),(1316,28455206974),(1317,136352528539703),(1318,1053962723153674387),(1319,1139547610493149365),(1320,8486326530506415587462),(1321,9335169527061367193780),(1322,990912328639144083),(1323,3481963),(1324,139104060407989),(1325,76473708765686722736128212),(1326,11585073226335566356506),(1327,1090000317138518221),(1328,3416427),(1329,828762947153215635),(1330,1657454963591094352),(1331,9298276039463032791218),(1332,10268885134),(1333,14698438810),(1334,1693488158656634936),(1335,126456051843135),(1336,8892357585203552075936),(1337,986403230916493454),(1338,7674750854956036792460),(1339,13872496541113814605880),(1340,1711436585461702748),(1341,3023191),(1342,76169226528751006384357530),(1343,9298249004114326233178),(1344,1026942224767189186),(1345,936862535503896711),(1346,14020102025498824941675),(1347,125358755643586),(1348,968389382498336903),(1349,14765654173),(1350,136904500150466),(1351,1116994424494465176),(1352,12618090917005437362255),(1353,1697914241036337190),(1354,125908712800351),(1355,316950432973840416405763801162),(1356,73148646126798443791212718),(1357,16616688732438838669006218255830958086),(1358,213862662848611),(1359,1117012568180719711),(1360,8043708237934213775455),(1361,1085492868750647490),(1362,981897980679020598),(1363,981897978665754648),(1364,8892357585203753402528),(1365,1094477526070509718),(1366,1666447868389384242),(1367,136353804820632),(1368,119861130412127),(1369,70730278001249820706291850),(1370,125908444364895),(1371,9187577558973266985127),(1372,7896134285344537362527),(1373,529900602397504649262940635231),(1374,1094477526070542490),(1375,14765596832),(1376,9187568545176204427458),(1377,117661570195551),(1378,68916926165320422544441439),(1379,1053959974374162527),(1380,963883579619401744),(1381,963883581632667694),(1382,1080981572138434655),(1383,24763949112),(1384,873797845257437327),(1385,8043744272225300602907),(1386,981902378188660782),(1387,981902376712265752),(1388,13577380161131920351249),(1389,14020102025498287890461),(1390,114852565058373787126030365),(1391,1080983771698561119),(1392,10335953038),(1393,10335953035),(1394,1103503417425625244),(1395,7896156823134823178374),(1396,601705055234623060131726942342),(1397,113810192121995),(1398,1094477526137757862),(1399,16242270435),(1400,76471531802160004332847150),(1401,1094498968963555482),(1402,139104597270716),(1403,120410617782426),(1404,1094498968359362743),(1405,828762948898046099),(1406,14295892128),(1407,136904768422005),(1408,1139544862318362829),(1409,70730278001252019864174786),(1410,175930249560120),(1411,8929061901822569136274),(1412,66528238616632),(1413,120409141239986),(1414,118209178165311),(1415,13356005721448725102666),(1416,125358017364121),(1417,1089998115900416135),(1418,264948790558054204299589271594),(1419,134702725243050),(1420,1099011914909311159),(1421,120407261945998),(1422,134156727762995),(1423,136905574121529),(1424,950360688727310483),(1425,8966176068551893532811),(1426,1139539913106481325),(1427,113809789468811),(1428,3514711),(1429,1121529913046130869),(1430,1139547609687875765),(1431,120410281820243),(1432,238052656529464),(1433,111611168899211),(1434,842273746773524627),(1435,117109666349102),(1436,102816753819818),(1437,819754099772031039),(1438,117661570228375),(1439,4722645736836559159334),(1440,8486331036855090659496),(1441,1094498968963268755),(1442,626472924476854024459007885506),(1443,139104597278893),(1444,130306826453197),(1445,1103484725191131290),(1446,1139547611231781084),(1447,76473745663674071132070082),(1448,1139544862318100653),(1449,1094478076094898330),(1450,73450729886136926427529384),(1451,120960977551507),(1452,1139544860908953803),(1453,73148129640483477639520461),(1454,626472622208501129054197973186),(1455,10738647179),(1456,14757656497436332810258),(1457,134156727894067),(1458,544759813907237043329574289551),(1459,133055538421906),(1460,1040449725315375251),(1461,3039575),(1462,24898437182),(1463,4722888963654916128830),(1464,1080994218402029740),(1465,1540294300586926102),(1466,1540294300586926150),(1467,100616052621459),(1468,27808651550416138681237526),(1469,1026941125658214554),(1470,544997684231471151),(1471,9335174022962534170784),(1472,138554908754100),(1473,2974031),(1474,1139547610761994460),(1475,7584071742),(1476,1099011912761753775),(1477,9298280542513306992820),(1478,100616052613262),(1479,2535600817311215543840439949131810),(1480,104575551798932480008347677),(1481,116009685147786),(1482,846779546028163211),(1483,10537353366),(1484,1116992766971658265),(1485,13577380161132188786705),(1486,1058448728716075162),(1487,22482518072),(1488,175930451370009),(1489,2535600816102142132265419658395682),(1490,1058448728715903115),(1491,563012083009585211),(1492,1026942224498704541),(1493,13429788193594314203180),(1494,120410617757883),(1495,102816485294234),(1496,819754099772031030),(1497,16309305557),(1498,119861130453138),(1499,1139544860908757171),(1500,10537353358),(1501,12550643854),(1502,3357699279667662995482),(1503,842273196279382070),(1504,1053963822531436699),(1505,8117504253868194758765),(1506,842270998598467727),(1507,833262149740863630),(1508,52230762151962),(1509,4243179011357081280534),(1510,1135011021960085660),(1511,1135011021960126620),(1512,6899906535768877908119),(1513,73148055835488931839885447),(1514,873796744135131270),(1515,8966135548799832473746),(1516,8486470663288824971407),(1517,8486470663288824971398),(1518,1094498968963571890),(1519,1094498968963571893),(1520,98412666511386),(1521,11142315339769518088230),(1522,113811735707783),(1523,427889797047304217),(1524,3505147113873774821390),(1525,118210050654355),(1526,5608490317826732245016),(1527,1612398074918617126),(1528,120407261823115),(1529,1666447868322136114),(1530,599232499111764944048062873734),(1531,2089335797133173826439968242941962),(1532,544997684231790617),(1533,127008224493663),(1534,1896150141888307256),(1535,1058470170803388525),(1536,93695994050526330485137446),(1537,15369625702),(1538,38689574110155523683115046),(1539,5111783787408652626005323712725159),(1540,599232499111764944048062873743),(1541,120410684416142),(1542,100615448510550),(1543,73148092724475682144600210),(1544,599229175598864247485581377675),(1545,963870386017198219),(1546,824243403734728790),(1547,873799495061913738),(1548,100616455323795),(1549,13577380165530571079783),(1550,96217603424391),(1551,120410080493661),(1552,1139531665762648237),(1553,100949253964441708053258310),(1554,74962293209714411527602344),(1555,102266326351930),(1556,118209245298823),(1557,96217066496016),(1558,8929206034602898112647),(1559,100066363170832),(1560,104576031423286146071388186),(1561,8634062630277010899082),(1562,100065222320144),(1563,119858981978175),(1564,128655075131455),(1565,968374534997622918),(1566,968374534997680271),(1567,968374537145409671),(1568,9335174030111306186946),(1569,626472924366164552816489201858),(1570,16108036281),(1571,1089987120784113843),(1572,1080981022584717456),(1573,986394982230483078),(1574,6752183951195412414550),(1575,986403780873633931),(1576,8929061902373466046630),(1577,34760233299147434435690518),(1578,7932942225440269975638),(1579,100067302817855),(1580,56523739179593322934091839),(1581,58639839069350577686372486),(1582,117659958689855),(1583,995395579582996534),(1584,14765654161),(1585,21475860539),(1586,1657391190910009447),(1587,8634067138824709456076),(1588,9298276039463032750258),(1589,73146875099735434166681735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147628f851d0d0d 0x129a57dc0df15f5 0xd6414746bf8d7e 0x69605881a498db) (w 0x31be42683291121 0x2dda638c261050d 0x68455b4c738216 0x37c126828a98eb)) (q (w 0xa1c13181a498ef 0x31d414441a58292 0x31e6045867c98eb 0x107a63dc05f0435) (w 0x17ac19484df1406 0x11a448b4a038bda 0x31f657d8018922f 0x31fe44884df1149))) (q (q (w 0x298e06f8a6316ed 0x160a640c0d70285 0x27741444c8389aa 0x305c0cf8162990b) (w 0x32261f28bbc990f 0x1a0a483c083120d 0x220c00780150032 0x249c60689ae9917)) (q (w 0x163c42f4c8d8022 0xd642844c8f90b6 0x324e02282869923 0x15c264ac24b14cd) (w 0xdcc5a84c9787ca 0x122454343738a6e 0x2d540da8aec8a6f 0x21fc2c788869933)))) (q (q (q (w 0x163c2874c9b9106 0x5400c86830f7e 0xb1a64ecc9b001e 0x5a264fc21b04f6) (w 0x12e400780150032 0x328e120871e9943 0x2122652c01902c5 0x226a653c743078a)) (q (w 0x2a32654c89f0b1e 0x163c3fa4cab86ca 0x153c35a4cad8fe6 0x16e2658c589195f) (w 0x2ec0324cb389be 0x196097812d0172 0xb2a097c3f50b01 0xcc265acca305a6))) (q (q (w 0xb3250dca791436 0x2bbc28b4cb5996a 0x2bb4019828695df 0x328c1434cb78496) (w 0x12aa019c0330336 0xd2c54044ab86a2 0x952540c429135e 0x2dc64678a5316e2)) (q (w 0xa22500ca010ae5 0x15d265cc02f005a 0x9041384cbb96d6 0x2ac16642718496) (w 0x32f650a85728157 0x32fe5b881fb14a5 0xa1a660c67105ed 0x6841424cc381c6))))) (q (q (q (q (w 0x331e4ba8b72998b 0xa1c144819d1945 0x114430b85d29993 0x332e2cc816c8c2f) (w 0x163c26f87110ba1 0x9d2388c51b0be6 0x24b42b94ccd846e 0xa841528ca0925b)) (q (w 0x334616882c8999f 0x99a5a5cb4b1631 0x1d7a669c05f00c6 0x150c2a487610ed6) (w 0x1dae2f685e908d2 0x2b5a66ac4790ece 0x1dac3b389530862 0x1dae3a9875b19aa))) (q (q (w 0x124c23b8a870ead 0x1d6c3b58755154e 0x39c5f647538ea6 0x3943a4476b8826) (w 0x3c0b24bed81be 0x3c3ce4cd58032 0x335e4208019002a 0x3366421818d0fc9)) (q (w 0x23fa480c9010d89 0x289e17081d1144e 0x172257fc4dd15fd 0x31b43ff4cdb8b3e) (w 0x201c40588051002 0x9cc510866098db 0x1986175818d046e 0x2122510c237100d)))) (q (q (q (w 0xb846004cdd80f6 0x337e49d86949803 0x5400c800f0cb1 0x642874ce190e6) (w 0x82c49b83ac8a1f 0x63c0c3869c926f 0x1fd40c6888e99c7 0x99c1a8859c99cb)) (q (w 0x2622133c3f508c6 0x22b4177498985c2 0x132c2c686e2915b 0x24ec1d185b90d0a) (w 0x91c4f546e3916a 0x33a60ee88f499cf 0x2222675c40d07f9 0xebc1d6832906b2))) (q (q (w 0x16c42fa893c99db 0x25e62fa8978927b 0x33be2fd85f91139 0xcda678c51b0a09) (w 0xc4c2ff4cf38526 0x79267ac309060e 0x79628b82c10a96 0x7a2160c24b0b09)) (q (w 0xeba67bc5ab0a26 0x5ec5474cf98652 0x114e3098452951f 0x184e2c785990c59) (w 0x184a316ca350ffd 0x27942d7855b0a4e 0x137c33a8677116a 0x7ae0f581428a4f)))))) (q (q (q (q (q (w 0x3142309c58d16c5 0x194411d4cfb8ada 0x29561fd8a548ca3 0x142267ec0830289) (w 0x234436782b91286 0x303459a89269287 0x34060178aaa99ff 0x2a3a681c21318b1)) (q (w 0x13bc2e44d0581f2 0x341e2a2885889df 0x2e9a4fdc9fb0ba1 0x110c3ab4d09877e) (w 0x34364c28d0b8522 0x343e07f8bb915a5 0xadc06280ff1321 0xb844b388d1199a))) (q (q (w 0x3fc0a44d11846e 0x21642c68a849a27 0x19cc2a28b891316 0x17d4170881705e2) (w 0x34342a588570ffe 0x1ae40fe4a858fce 0x128c5f94d158b16 0x152c5f9c8571866)) (q (w 0x31407f8149010e 0x344466682b71562 0x259c46889f3118e 0x17d417082f10ce2) (w 0x21543f3885b046e 0x153c3ff87e71a1a 0x26fc30b4a85950a 0x11dc5ad46179316)))) (q (q (q (w 0x21c5ea4b5b8636 0x345e3208143028a 0x54468b80ff131d 0x2a1411582e1102e) (w 0x75a4c7c7ff0bea 0x11a427f85d503de 0x249c05a84631866 0x264431f808b010e)) (q (w 0x9406286030292 0x2b4c080827304ea 0xb843cf88150ef2 0x13c07f822b040a) (w 0x2b404580ec804b 0x940a78143028a 0x262c15b82b501fe 0x19c4339896711a2))) (q (q (w 0x263c3ab829105e2 0x2a1411587e705c2 0x1ffa012c7ff0bea 0x1ffc4978671118a) (w 0x75e17085ee81db 0x2a8a31fc54f10a9 0x17e4679498f8b46 0x16e4520855a950b)) (q (w 0x17ec6834a4189be 0x341e1c98b1099e7 0x199231fc4a30c7d 0x1634556466583fe) (w 0x249a556caf508c6 0x1a5c58d864100ba 0x1ffa58dc14b0902 0x2c6c427895703ae))))) (q (q (q (q (w 0x1dd4012885f0296 0x2e220ebc7ff05c2 0x291c42c4b1b8b3e 0x168c20284df1962) (w 0x215442e84450b7e 0x53c55f854f1636 0xa441788675116a 0x8dc42d81d70eae)) (q (w 0x1ffc17088170456 0x32c6012885f0fce 0x50c0a280d31251 0xadc07f8b9681a7) (w 0xb8413a80c505c2 0x259c46887e70ffe 0x1d5c14882f10ce2 0x1ffc1708cb103ae))) (q (q (w 0x10ec53841d78fce 0x17ec42e8859029e 0x75c40b88530bf2 0x24a61708a5c83af) (w 0x10f624f843d07b5 0x514231802d15cd 0x297607f8ad30286 0x199658d86651699)) (q (w 0x151442c8a4110ba 0x217c40b854f10aa 0x279433a88b5004a 0x1d5c14882f10cee) (w 0x75c17087e702a2 0x2fcc42a4a418ffe 0x524043854f0a96 0x24a406280ff15a6)))) (q (q (q (w 0x216c11b8d11199a 0x259c46889f31482 0x1d5c14882f10ce2 0x75c3f382e102a2) (w 0x22d42df4a418ffe 0x261404f4ad38cea 0x151442c866510ba 0xb8440b854f10aa)) (q (w 0x1ffc0eb802510be 0x26244b18950813f 0x214c32080d301fe 0x290c4c440d3902e) (w 0x34c3ab8a5d0522 0x290404f885b046e 0x75c012885f0fce 0x2614584409f8ffe))) (q (q (w 0x178c2c6859f10ba 0x1ffc012885f05c2 0x3fc55641d7813e 0x231c68889291562) (w 0xbc433888d113e6 0x34a332c23705c2 0x1994148875702a2 0x27c0eb885b046e)) (q (w 0x1ffc012885f0fce 0x34e2cf85e2813f 0x23aa04fccf3013d 0xb8423c85511562) (w 0x27c012885f0ffe 0x28d442f402599e6 0x2f8c42b409f8ffe 0x1af4253818883af))))))) (q (q (q (q (q (q (w 0x842fe86070c0a 0x82413b81cf0392 0x8d445e89671156 0x19143388237045a) (w 0x17d417085b1167e 0x151c42a4665831a 0x21443cf86651253 0x21744c284ff102a)) (q (w 0x1f9c01287cb10be 0x236c2d846658ffe 0x217c0c688db85c2 0x14124a8c85703a2) (w 0x181435e8521094a 0x8dc11a85fd0c0e 0x1b3c11e82b505ce 0x19c40c5818511a2))) (q (q (w 0x74417085b111b6 0x199442b895105cf 0x1e7c4288815130a 0x9442f87cb0fce) (w 0xe9c19746658ffe 0x132c26784e7065f 0x181435e8689094e 0x842fe86070c12)) (q (w 0x8d44b388ab04ee 0x73c0e48237045a 0x236c59f86450ce2 0x17d417089790b62) (w 0x214440a8d0b031a 0x24a427f885f0f3e 0x342c46d422d8fce 0x63468582e6874f)))) (q (q (q (w 0x8b442b81d1074e 0x1e7c42888150cca 0x217c01287cb0fce 0x11dc546422d8ffe) (w 0x62c0c28a9a85cf 0x19721d3c1c9039e 0x1afc0c444a785c2 0x62611a8a9b0c12)) (q (w 0x127c244c4891519 0x1976010820c8c0b 0x75e17084a903ad 0x9da1e8c4a907a1) (w 0x259c45581890cba 0x19c40e781c9117a 0x214440a82ef11ee 0x6342fc82e10f3e))) (q (q (w 0x6342fc82e1180a 0x19761708b3e8313 0x17e432e82370311 0xf7424f4189831a) (w 0x301442b465d82a6 0x21542fc82e10a8e 0x1f2c42e89850312 0x19963ff87e7004a)) (q (w 0x148c22683a506c1 0x1a3425285050a12 0x2a6c30386090d7a 0x1b3c11e88c70572) (w 0xbbc46e867111a2 0x8f611a823705c2 0x6141d3854710ae 0x214440a86650316))))) (q (q (q (q (w 0x62442a85f90f3e 0x943e5885d130a 0x215a1b0c7ff0fce 0x6241d2c8550a8e) (w 0x6240e8891e8313 0x26142fc82e106c2 0x1f9c01287cb10ba 0x341c36e41898ffe)) (q (w 0x1f9a1b0c479093e 0xf4442b46659a1a 0x61442a823d07a3 0x205447b818d0316) (w 0x1f9c170879f10a2 0x139c344832e830b 0x2a6c30484cb099e 0x9dc0eb80cb10aa))) (q (q (w 0x73c0e483a70c8a 0x8d44db84a1030a 0x1e7c42888150456 0x22ac4b388bd0fce) (w 0xb841778671118e 0x7441e888548197 0x2cfc15a8185831a 0x19c446887e70196)) (q (w 0x26da065c2e105de 0x62e42c822b116e 0x62c15a818504e5 0xbb4338896711a2) (w 0x110c3ab80cb0bf6 0x1f9c3ff82e10cca 0x943e58189045a 0x6340e883a48197)))) (q (q (q (w 0x259c4688c01056a 0x1f2c17082ed0ce2 0x216c68587e7046e 0x943f387ff0196) (w 0xa7426d40258312 0x299c14340cb8a8e 0xa8415287a0830b 0x62e0e882b48313)) (q (w 0x75e11182210f41 0xae415a80a704ad 0x9942f0422d85c2 0x128c2bb423584d2) (w 0x95e2558a4e847b 0x82213bc24513d5 0x182c29542b591de 0x9841328284865f))) (q (q (w 0x318c4728c64874b 0x31ac49343d18a36 0x9408d811f181a 0x14ae2fc892e89cf) (w 0x21742fc88c50ce2 0x214c62046098ffe 0xfbc20a460b902e 0x65c62843ef8a7e)) (q (w 0x19c468789e8882b 0xb84478892f00e2 0x255a322c1d10bd2 0x191442b466582a2) (w 0x306c472852a8c8b 0x2d345ad8a8c8d13 0x1a3623c881710a6 0x15442a486450f95)))))) (q (q (q (q (q (w 0x54c39b46459562 0x1c403d81450d7f 0x17d423f88f101fe 0x20ec42b81d108ff) (w 0x15142a1853f0f96 0xf4442b48c590be 0x15342a483d190aa 0x153c2a583d091b7)) (q (w 0x61c29343d18ffe 0xe841cf820d0aba 0x151c42a84df0f62 0x19c442b88bd1156) (w 0x1f2c23f8c6303a2 0x216446d883b07a2 0x214442e862d118a 0x17d43ff82e10f3e))) (q (q (w 0xb9c24f439f90be 0xe841ea8a8c8743 0xe821e8c73702a6 0xcc41df83c50d7e) (w 0x15442a5883b10ae 0x9721d0c81710a6 0xa5c2cd80bf0462 0x18ac31e86030082)) (q (w 0xeac1b1868b0c32 0x138c0c784c5070e 0x27404d855f09c2 0x1ec1e28ad9041a) (w 0x22f433a85f505c2 0x18744f28671137a 0x7241e88c630cee 0x20ec42a847f039e)))) (q (q (q (w 0x205442b85490a8e 0x205c3cf885310a2 0x27941d087cb088e 0x1063228c630cee) (w 0xe0c23f863d0929 0x17442ad8403068e 0x146c53c833103a2 0x27941d087cb0082)) (q (w 0x318c33986771316 0x111c2fa8851102a 0x27c46288590c8a 0x1063ff885f073e) (w 0xb842a28b8710b1 0x1c468782b88137 0x1b64327861511fe 0x74442d84a30a12))) (q (q (w 0x215442b83ef06b2 0x150429f860b1076 0x213c02082e10a86 0x17ec476409d8ffe) (w 0x26c3e5809d10b2 0x10f204dc7ff0c12 0x1b64284409d82ae 0x10dc2e2835505d2)) (q (w 0x74442d85a70946 0x215442b8b4d0bbe 0x150429f860b0f96 0x11e401287ff0a8a) (w 0x21642fd80ec813f 0x10404d8609013e 0x214c03d83d08137 0x1ec478409f902e))))) (q (q (q (q (w 0x74432e8737017f 0x20ec558885708f2 0x15142a1853f0f96 0x318439b40ed8bd2) (w 0x55e2b08ad9077e 0x215433b84df13ca 0x15242a3852b1076 0x11e407688590bd2)) (q (w 0x1b9c0ab418f8c8a 0x154442a883b09be 0x8c62f482e10a9e 0x128c2dc81870459) (w 0x23444a188b50412 0x24bc3388675117a 0x146428f85df0b1a 0x153442a84df0d12))) (q (q (w 0x9413782e110a2 0x8c43e581d10bd2 0x3b442c864508f2 0x10404d818f10ae) (w 0x3fc49141878ffe 0x234439b82b902a6 0x24bc478867100f6 0x20ec170881710a6)) (q (w 0x8c43e581d1030e 0x21642f4818f10ae 0x26c322847901da 0x8220c3c0410ffe) (w 0x22f44a189e50c22 0xb8449786710cee 0x215442b851903a2 0x15342a4868d0f96)))) (q (q (q (w 0x8a20c7c4790aa2 0x8a642d84e70c7e 0x167c66d8b470311 0x152c11488568313) (w 0x8b652f8a8c8453 0x1f2c04f88ff10ae 0x55c26e81890452 0x22f436789f313ca)) (q (w 0x20ec49786710cee 0x11e40c3885d031e 0x214c07688590c8a 0x943ff82e1102e) (w 0x10604d85e90082 0x26e3c2858f0f11 0xb3204fc07b0415 0x15d2076c2c906be))) (q (q (w 0x61e1f2815796da 0x62617d82ff0841 0x63e5158b990e99 0x3352114c2e50e95) (w 0x1cca118c181002a 0x88c38f425d8b3e 0xc8c5ba42218442 0xd7e43f850e85d3)) (q (w 0x2fa1b1c3e50e11 0xa1205fc2cd038e 0xb944eb438782c6 0x1f6454887d2873f) (w 0x209a1d0c7cd0f92 0xeae17f88190e12 0xf4625b84b30b6d 0xa221f7c5351709)))))))) (q (q (q (q (q (q (q (w 0x83417a8183051a 0x11fe0e388f0887b 0x125600a8ca319a1 0x225a1c3c167070d) (w 0x1c3453c44c5945e 0x1ad40d1816889cf 0x149e19484ce8a1f 0x14ae00b801b0cb1)) (q (w 0x211a2cdc2e5170d 0x322a2d3c8450a36 0x26e2301cbb10526 0x6433e460985ca) (w 0x1a1a00cc015001e 0x182e43087a31032 0x2452308c38d0bc9 0x172230cc3290946))) (q (q (w 0x1984406457b8af6 0x225a30ec8971142 0x18ae44488931966 0x2112316c26d0b05) (w 0x224a31fc7fd11fe 0x62322c80903a2 0x1ec39c401990f6 0x1a261068687907a)) (q (w 0x1752346c3a518a1 0x174a35fc84d0b4e 0x1b9e42f885d191e 0x2f6a3d8c02d1555) (w 0xde1448429006e 0x22622bdc4d10af5 0x29423ffc80f03a2 0x3292462c71f001e)))) (q (q (q (w 0x60600a8181001e 0x236e2cf881f0b01 0xc0a46ec59f156d 0x3142213c035084e) (w 0x532472c9e1180e 0xdbc1c3414d8a36 0x29e443448ed860a 0x23de03f8bf091df)) (q (w 0x24561c381a3182d 0x51a48fc0e503e9 0x136a494cc3d01d2 0x2da44ec49518afe) (w 0x49a4abc0590122 0x46c5bb496380b2 0x261602e809092f3 0x3a40a18957028d))) (q (q (w 0x1d1403d884a9313 0x27a666e87429373 0x324a517c38d1781 0x315c45f4a4181d2) (w 0x1dae06c876a949f 0x99a52ec0d717d9 0xb8415b42678976 0xae617082b8856f)) (q (w 0x23fa25dc0171919 0x104c62a48ff85c2 0x2a6e2498cf894cf 0x2b62556c4911845) (w 0x2b44584ae78bf6 0x2c6e1208b4a9163 0xbd2325c2e10c95 0x120c3d64b3f85ca))))) (q (q (q (q (w 0x2d2e1328c708f5b 0x18ba1b9c17b06e5 0xb84479462f82ba 0x114e170845291e7) (w 0x2a120afc15f074d 0x12d419742eb85d6 0xe9e2478cec865f 0xbca4b6c2e112d9)) (q (w 0xb940b54a858bf6 0x12ee00d84ba82d7 0x62a5b4c4911861 0x168c3d6418b85c2) (w 0x123e2478c528b47 0x250a0f2c53103c9 0x17460847ad85c2 0x39406f81649287))) (q (q (w 0x210c05b85ae96db 0xc6c5594b85908e 0x2ace619833d080e 0xbec4178b751029) (w 0x227465485ba970f 0x4846168a669733 0x2d9c4bd4bb1827a 0x2f8e25186589783)) (q (w 0x1c665ec871917b5 0x2f661438c47006d 0x1645318cb913b1 0x2fb60748143028e) (w 0x1ff25f8c0131285 0x16025f9c72f078a 0x128c2474c05860e 0x306e57e8444980f)))) (q (q (q (w 0xcb657785490659 0x1dc2611c1090f11 0x1182616c80108de 0x30c608f814500ba) (w 0x2dcc623c32910c9 0xf144794c51883e 0x314e0c4881491e7 0x16ba013ca75004d)) (q (w 0x59a2d7cc651176 0x245b04a758492 0xf261e480d096c3 0x2b6437288b50b6d) (w 0x67c0438a668b6f 0x1141248289190e 0x104c25d80e91482 0x163c251892c8dcb))) (q (q (w 0x16e426f8ce0925b 0xf222dcc019193a 0xfd423143c7878e 0xadc3498b908793) (w 0x2a1a349c8d11282 0x31561fa8b918732 0x10a220ac1770829 0x24a460c80b309b2)) (q (w 0x2c4c07481431312 0x3414f897a89b3 0x33ac2c3429f80b2 0x3064126842909ae) (w 0x16414f8c4d07f2 0x104c0748143028e 0x31144a8828a853f 0x25ec0d1833b09af)))))) (q (q (q (q (q (w 0x50c0868147189a 0x104c0748bed18e6 0x20f214fcbed053e 0x1e5c5a0458788de) (w 0x25461248cc28f2f 0x2df24bdc04517d9 0x47c2324b138536 0x37c59a4c5786de)) (q (w 0x2bb410a8b1698c3 0x16ac5c48c9518d2 0x31a210accf50496 0x92c59186b51636) (w 0x92c4ff8aaa98c7 0x31c608e8c6298cb 0x32361b8836f0aa5 0x38e12480e314a1))) (q (q (w 0x1492649c2e50fad 0xe1a292c7af104e 0x327667a8169192a 0x329614580b5160d) (w 0x27fe12489ff1669 0x2c6468a85db08c9 0xb2416686b500c6 0xb5424a4cb19646)) (q (w 0x92c6584cb38596 0x32cc0ed84949963 0x32c60098cb0892b 0xb32659c10f03d5) (w 0x9240b2447f88fe 0x3452661c2cb0592 0x43c3404ccd8496 0x30344ec4cd58232)))) (q (q (q (w 0x21c4854cdd8236 0x33b606f899099d7 0x1a0a5a1c24d1685 0x3202679c119023a) (w 0xca4424414b8296 0x8f61f2823c9903 0x32044464cf98cb2 0x2f6a640cb73083e)) (q (w 0xc9c2c54d0796ce 0x4c6084d0b849a 0x29ac1a08cc300c6 0x2e565ca8cc29a1b) (w 0x343e00983711821 0x2c82688c1671421 0x98c5db4b21816a 0x2ede6318c9c84c7))) (q (q (w 0xb241fd85ad0581 0x32c21fdc24b176e 0x2af429f8a1119a6 0xfec52a4c638496) (w 0x22ac5f743fb976e 0x2ede2a28a5094ab 0x2fbe209811f19b9 0x327605880b30b15)) (q (w 0x34341a0805b1215 0xfee63183fa99a7 0x19ac178878d056d 0x10cc5fd42b78cf2) (w 0x124c4c687fc8f1b 0xa2c020822b17f7 0x24540728c63851a 0x10cc3c681210a9a))))) (q (q (q (q (w 0x44006800b0346 0x44546478d81fe 0x221c306880299bb 0x21cc43b82d90bc2) (w 0x5f425e87d110f6 0x2d6c66e817f097e 0x15443c680ff0a86 0x2a0a306c5490222)) (q (w 0xa2c35c845d0cb6 0x152435a80110b16 0x2640954cdd8f1a 0x1394146825b01ee) (w 0x163426e84e10b92 0x156c19883830806 0x187c4f28a790ba2 0x19d433b86251316))) (q (q (w 0x17a428d82f30ce6 0x178a04cc5b30bda 0x11e412dcb4705b2 0x12fc66e43838b3e) (w 0x1e342a486b50b06 0x1cbc04c880e89c3 0x201440387710e9e 0x8ac5e488090ff2)) (q (w 0x2cac2a1838309c2 0x54c35a860d0ada 0x23451d854914d2 0x1e3407f80e50222) (w 0x6cc2718acc8133 0xa340b6803d0a7e 0x7241438607158e 0x8cc11c81d1039e)))) (q (q (q (w 0x2f2415a86750456 0x1e6c424873505e6 0x20fc40888430ffa 0x51c249875502a6) (w 0x3024020818314d2 0x342f685e9160e 0x3943c680ff003e 0x247a01ec0991596)) (q (w 0x28dc28b41b382a6 0x162c2c1845d0b1a 0xdec50642338bd2 0x133c101841700de) (w 0x89c11984a10a16 0xb6c4268ac70a7e 0xe0c0e381d1039e 0xa8415c8cd70eaa))) (q (q (w 0x60c0cd828d054e 0xa1c46888ab1316 0x19c433986210516 0x2f2449782b70456) (w 0x1ddc3fe879b0e6a 0x124c41f88111086 0x17a4565803d0082 0x1e3407f800b0bda)) (q (w 0x2640d9811101ca 0x124c5e487fc807b 0x67c145822b0082 0x3fc04c80e5007a) (w 0x2a0a01ec4330242 0xa1c14585c516b2 0x14e40198c168133 0xafc2f185e50b8a))))))) (q (q (q (q (q (q (w 0x127424c8a8d0132 0x150c56f894510be 0x1de442789610022 0x152442b8a3b029e) (w 0x2ac4005895d0082 0x51a01ec03d0056 0x2c09381cf829e 0x10cc01e4127801a)) (q (w 0x143460f85d4807b 0x1bc11382030a32 0x71c31f83690a7e 0x19cc5f488bd1316) (w 0x1ff416d884d0ce2 0xe0c007822b167e 0xa2c5658ab50926 0xa3415082a5160e))) (q (q (w 0xbc045808d0082 0x5240a780711972 0x17a407281b30286 0xf4006800b0bda) (w 0x2344115818a844f 0xbcc0c186710516 0x7442f685e9056a 0x8e665584648467)) (q (w 0x2ad4153c3691519 0x340058ab2856f 0xbc0468aab056e 0xf400880e50292) (w 0x3052113c433044e 0xf40058ab1011a 0xf621982270056 0x1d54115871d14d1)))) (q (q (q (w 0x14fc5668bf91792 0xf4249884b01ca 0x2fe45348754844f 0x210c56685530116) (w 0x8cc56542b78926 0x89c56382b70a8a 0x124c42587fd1086 0x89e072803d0082)) (q (w 0x245215bcbfb0081 0x3fc11381a318c6 0x394008800d0016 0x181c665884c844f) (w 0x4040e481a915ea 0xabc16c858d009e 0x91458482b717d2 0xa2c5838acb0456))) (q (q (w 0x22c5478777051a 0x53c0388cb9005e 0x89c0a1814902a2 0x20fc40887fd0f36) (w 0x17b402084931096 0x39401e801f001a 0x726202833c809f 0xb7c23c822788c6)) (q (w 0x22f410581c70682 0x2aac5658b3f0ce2 0x22c1468a05151e 0x53c0388cb9005e) (w 0x4840a1814902a2 0x342f685e9009e 0x612027c0e5007a 0x2fe444942db97c2))))) (q (q (q (q (w 0x105e44b88890ebe 0x20244028bf90e9d 0x150c20b8233101a 0x13860a4812114d2) (w 0x1d2c2a18bf90fad 0x152427087db0fa6 0x13c0468a69007a 0x13c2a8854d01ca)) (q (w 0x22945fc8766809f 0x128c3d6867089c3 0x142e2f488a1125e 0xb62306cc95196d) (w 0x25c40998c17151e 0xffc6198b490bca 0x10ac2188a87081e 0x2be44ed86d1086a))) (q (q (w 0xfd45ef812f1512 0x3ac01e80110016 0x4454343ff809e 0x1ff45d3884c8c43) (w 0x127422e83bc8f1b 0x2a240468a3b1216 0xce602780eb0672 0x22c58381211215)) (q (w 0x247e075800d033e 0xffc02783390aa6 0xabc5ec4a378d6a 0x1d7c49687669477) (w 0x202a496c5e90ec6 0x26344074a89931a 0x17a45448a1716b3 0xa6c496875c942f)))) (q (q (q (w 0x1314285492d942e 0x142e406888f112e 0x202c44a89e91431 0x1d1c03d820e9513) (w 0x1c0c4078899109a 0x1f72107c5ed1512 0x28b25efc7d90e06 0x83c402888903a2)) (q (w 0x8ac143828d17be 0x25a428c850b125a 0x5fc1128621184a 0x12742188a3b02f6) (w 0x51c1f080ff08b2 0x66c368890b14d2 0x17b45838c090306 0xffc075803d001a))) (q (q (w 0x15140d985430d6a 0x15aa1ffc04f146e 0x11940e18375071e 0x281424c849d055e) (w 0x54465c8a8f13f2 0xffc09081430292 0x28dc2a185450366 0x13c075803d0016)) (q (w 0x1504622828887ff 0xcec1fa829d09b6 0x3ac1ff81a31186 0x276c31043ff809e) (w 0x10f2496c3f50732 0x1bac21ec8b30c9e 0x210426f807b15ce 0x1f44439887b0e76)))))) (q (q (q (q (q (w 0xf42f685e91106 0xffc496891f0672 0x28de0d9804f01d6 0x20343a7829b142d) (w 0x1ec0aa4a179792 0x2f7c5c285bb041a 0x19d445a8671117a 0x28ee2f685e905ea)) (q (w 0x212c3ed807b12a9 0xa1c1468a3b0e8a 0x10d40c18a170456 0x3fc09083e1160e) (w 0xc6c1b4839916ba 0x247c51b8621062a 0x4400681b30672 0x3ac1ff892d007a))) (q (q (w 0x151c1ff853f009e 0x2b4c4f8404f87fe 0x14a219cc5e909be 0xf442e866717f2) (w 0x2ac40468a6915ae 0x13c015800b12ba 0xffe0278ab10a9a 0x2a3c4f5819b1189)) (q (w 0x32dc125860d1556 0x154421a890b024e 0x3ac027803d011a 0x49c485491f87fe) (w 0xffc075804f024f 0x21942488842925b 0x22c555812692ab 0x13c48f8553033e)))) (q (q (q (w 0x49e35a83ff01d6 0x154c48fc00d17a5 0x257602783ff01d6 0x3a4f5c00d1781) (w 0x2a3c12082c3178e 0x24b44ae8c87187e 0x49c4f5890b14d2 0xf4008800d0016)) (q (w 0x49e1ff80eb009e 0x23448f8b191259 0x1ad409384bf152a 0x49e1ff80eb009e) (w 0x257618a85310e09 0x285e4348491108d 0x3ac5348b13154d 0x13c01e8a9f07fe))) (q (q (w 0x32e41468b7c946f 0x2a7c18a8029146e 0x18842a48a17007a 0x24b251bc04f07fe) (w 0x28dc0cf808b1556 0x3ac027854912aa 0x2a5251bc12707fe 0x49c0278a370a92)) (q (w 0x305c1468084824f 0x242c0a3892d1762 0x27ac54f8955142e 0x17b42f48127123e) (w 0xf4008800d0016 0x2161ff80eb009e 0x2a3c0cd85a5001d 0x32dc5558b190c1a))))) (q (q (q (q (w 0x3ac01e892d14d2 0x1414400412787fe 0x16fc24884c310ce 0x1b3c45a863f041a) (w 0xbd43388675117a 0x1ce2261c5ed0bd2 0x146426145058922 0x23144fc81c30ad6)) (q (w 0x255454f83150052 0x2aac14680710366 0x32e421a8a8f048a 0x1ad4093802f0516) (w 0x3ac31083d30a86 0x2141ff804f007a 0x49e35a81270116 0x29fa0d9c5431529))) (q (q (w 0x287a122c0b70922 0x91446a45a593ea 0x18841e9856b0a6a 0x90438f81c30376) (w 0x305c1458a8f051a 0x51c4968bb102a2 0x247c4f58a9f1216 0x17b42f481b3024e)) (q (w 0xf4008800d0016 0x2141ff80eb009e 0x245201ec0850a7e 0x3ac008800b09ae) (w 0x10ac192833b0346 0xf4461800d009e 0xf601e854107fe 0xd2c1b780890779)))) (q (q (q (w 0x1714157844502de 0x35c06f803d04d2 0x160c28086b90cb6 0x12640a2404f8d6a) (w 0x49e0448465010b 0xa141c388ed1896 0x37c280803d009e 0xbd4457841c809f)) (q (w 0x6ce2f685e90536 0x59c08f836f024d 0x37c280803d009e 0x22453983bc809f) (w 0x1ac41a1811f06de 0x37c02781278632 0xec1de404f807a 0x29ac07f8bc884d3))) (q (q (w 0xcee115879102ce 0x29421a1c11f164d 0xd0c01e8c650676 0x1ad45a1804f0aa2) (w 0x3034249879c809f 0x169c2e8433b807a 0x2cac1c1898b109a 0x2fe4497884b0ce6)) (q (w 0x124c42187550ffa 0x18c40a785e90082 0xcec08f80d70aa6 0x13c56686b51686) (w 0x135e0ef82cc87ff 0x154c2c1858d07fe 0x1ad45a1833b023e 0x1aec54643ff809e))))))))) (q (q (q (q (q (q (q (q (w 0x1d545fc884b0932 0x92c02084931086 0x5c08f863107fe 0x2d0c06b85530676) (w 0x13c5668ab50d6a 0x1836027855287ff 0x183455c811f1355 0x1ad45a1804f07fe)) (q (w 0xffe2a4804f807a 0x210c5fc8a8d1095 0x2c8c3a980410926 0xdc408f836908ca) (w 0x37c06b833b002e 0x152c528433b956a 0x2132306c03d049a 0x124c28b87fd1262))) (q (q (w 0x11a423c80410afe 0x1194591805b14a2 0x47c0a489ab08ce 0xcec3068ab906e2) (w 0x17a402783ff159a 0x11dc4e8404f807a 0x3a44d780c302ce 0x162c5a189db007a)) (q (w 0x3a45ed433b87ea 0xcee1fa803d0676 0xcec1848b910d69 0x13e02783f513b6) (w 0x1ad406f8ccd0081 0xcee0158ab10a92 0xf42a88c650081 0xcee0158ab10676)))) (q (q (q (w 0xffe543881f13b5 0x10cc215881f0bfd 0x137c14d867a8aff 0x18862a486b48c1b) (w 0x1ae602780e90675 0x18362f685e90c19 0x162a1fec42b07f9 0x233a457c24d07f2)) (q (w 0x23164a9817d05b2 0x242c03084230779 0xcec4578c4d0112 0x1ae401e804f0056) (w 0x2034119889691ab 0x201414d816a91db 0x1eac411875d1112 0x20241198892925b))) (q (q (w 0x1464476892d0b5e 0x163421984990736 0xa44ed85810186 0x12742a8854911aa) (w 0x51c534806100aa 0x3134044890b14ce 0xf413785e9115e 0x1ae4218802b0ada)) (q (w 0x1612061c04f0676 0x9341fc86e907fa 0x30e31080c2849b 0x10d454f8bf9154d) (w 0xcec50b89550866 0x2842027c04f0186 0x14ec39440c38492 0x4c0928c108677))))) (q (q (q (q (w 0x1ae62a88bf487fb 0x117a457cc0f08cd 0x154419348d5884a 0x119409286b891db) (w 0x4c01e836f11aa 0xdac22f48d588f2 0x225c5d3880c925b 0x7fc29e8af49263)) (q (w 0x27d623c86dd02f6 0x1b744fa836d0801 0xfca1b6cb5b08f2 0x13c1b643f38236) (w 0x30541db89d893f3 0x104c0748bef11aa 0x27e41dbc04f007a 0x13c1db8b5b151a))) (q (q (w 0xede23c896f12ca 0x235618d838f086d 0x2d5c457811f1571 0x28465fc875493f3) (w 0x27d446a850d0801 0x11e41db89f90dba 0x212a286c03d009e 0x276246ac85d0926)) (q (w 0x52423283f700ba 0x27d60748bef17b6 0x171408d8b211865 0xe3c1b585df1572) (w 0x25bc4b28a8d14be 0x28de01e847913f2 0x2ae404880df0e29 0x27d451b850c8e2b)))) (q (q (q (w 0x13c01e8479076e 0xa2c06b82ae876f 0x5bc0b18167070e 0xc9c23142af82e6) (w 0xf4157811b19da 0x173a1c3cc5712ca 0x19bc2c7851b0f2a 0x19f4341868f0cb2)) (q (w 0xee2286c5e90f7e 0x46c6768149064e 0xdbc45743b981be 0xee428685cf823e) (w 0x13c1db8549007a 0x2d921c3c38708d2 0x31340a183270932 0x2fbc1a189910292))) (q (q (w 0xf41c3841301d2 0x47c02782268687 0xe1e01e83431572 0x212a3cac3150889) (w 0x28de24988431422 0x20ec26f8c8f0b6d 0x2b2451b885510ba 0x17a44bc815102a6)) (q (w 0xd0c56683b7009e 0xe1c08f80848b6f 0xd0c01e85b71572 0xe1e02e88ae810b) (w 0x16dc55c811f010a 0x2161a1804f007a 0x2f340ba8a8f1909 0x33ac5fa8a5119a6)))))) (q (q (q (q (q (w 0xfdc0a8814f055e 0x2fbc25d8bdb0286 0xd0c042841301d2 0x2161db804f007a) (w 0x2d6c1a1c9651519 0x214027803d0d62 0x4843c845b798ae 0xd5436788af19e2)) (q (w 0x275c53c860f0e1a 0x1524347851b0aa2 0x1a3c32c866f0946 0x11a42a487bf0cfa) (w 0xf42db85cf0c1f 0x10cc1dc83b7009e 0x313c54643b7810a 0x2ae400b811f0392))) (q (q (w 0x2cd465243b9956a 0x2442a582191866 0x46c4bc814902a6 0xf41dc801301be) (w 0x10cc1db8085009e 0x2fe456f4085810a 0x199456b885d0cce 0xede042802b109e)) (q (w 0x216c56f87110ccd 0x21742a48857009e 0x2141db89490056 0x10fc24e8366876f) (w 0x10408e8145151a 0x22440b8961007a 0xd9e1db80850056 0x10408c8ced13fd)))) (q (q (q (w 0xd9c606803d124e 0x242a1b3c0850056 0x10a452883bb0162 0x3a401e88ed0aa2) (w 0x2244381888c876f 0xf41db89d88773 0x1ae21dbc36701d2 0xedc009808914ce)) (q (w 0x13c01e836701d2 0xa2c10c890a86cf 0x341c05a83270166 0xd9c55880e917b6) (w 0x13e01e804f010a 0xa6c15640858a86 0xad426387ac855b 0x6cc49781d10ce2))) (q (q (w 0x210c42587550ffa 0x1040a48493018a 0x47c23283fb00ba 0x101419384111572) (w 0x17b42f48b0307c2 0x2b1c5588965007a 0x13c2a28acb0a7e 0x127c0a88aaf010a)) (q (w 0x124c50c87fc8367 0x16c4578abd0082 0x47c0a2807100ba 0xf424c89791572) (w 0x2b2c29f8ac71562 0xad6042804f0a8a 0x1c541b3c11f0d75 0x25940d98a8d076f))))) (q (q (q (q (w 0xf42a282b50cba 0x21455a8ab1009e 0x5c00d8ab88367 0x25e46188ab8856b) (w 0x11d401e849d080a 0x2ad40d98aa31562 0x214027803d056a 0xeee2f688e28367)) (q (w 0x2fbc0a1849913e9 0x2140d9803d01d2 0x14c5e184c287f7 0x2002261c07100ba) (w 0x3fc16d87fd0922 0xa458084c31216 0xcfc5508d071632 0x151445b8bb7064e))) (q (q (w 0xf40748bdb0a7e 0x2a54543843112aa 0x2a9c14d84130976 0x6cc2198a9f086a) (w 0xb6e027808507f6 0x130e43784911099 0x131e41e8adb0eed 0x2d7a2dbc2451611)) (q (w 0x15141938aa10932 0xf40748bdb009e 0xb6c1fd80850366 0x125c4fa8a9485b7) (w 0xb6c1e984bb150e 0x13c04281b30826 0xc14655404f807a 0x6ce2a6804e810b)))) (q (q (q (w 0x37c09d856d044d 0x1ff414d823302d6 0x20443cd87551096 0x9bc2f480410926) (w 0x2b2c0a88ab10982 0x13c2a38ac70a9e 0x18c55e81c882d7 0x101436f879506ea)) (q (w 0x5ac090846308ca 0x2ac4027854f0a8e 0x153c1db416b82a2 0x2a34558804f007a) (w 0x2ad424f815302d6 0x5ae0d9803d056a 0x213414d85a71279 0x104249884b0ffa))) (q (q (w 0x2b9464183a4844f 0x2af416481db05be 0x151c2a7824b0cbe 0x124c35f42338242) (w 0x11e423485e90dce 0x89c119893f1562 0x13c2f685e90a8e 0x2ac423d847908d2)) (q (w 0x11d419084410ea6 0xad45588477156a 0x10fc0b5803d0366 0x5ac23b84750642) (w 0x6cc15a8ab51562 0x1294028416b807a 0xf1c31e86bd0d16 0x279435f833108e6))))))) (q (q (q (q (q (q (w 0x13a42cb86cf1316 0x2c2433886730cee 0xa6c4f887031222 0x54c3aa87771592) (w 0x17b42f48151029e 0x20fc5668ab1088e 0x21342d38ac71022 0x2ccc23240518926)) (q (w 0x25e455c8227823e 0x5aa137cab1007a 0x319a0b5c04f0a82 0x261423242b5925a) (w 0x50c0a982db8a9e 0x5ac5f7890b01d2 0x126401e804f0366 0xf40748bef0286))) (q (q (w 0x255c23f432782d6 0x17a4533824b00e2 0x54c074804f007a 0x14e45a582d8876f) (w 0x182a1e3c5df0bc6 0xe6c24884af03da 0x1c402e80530c7e 0x182a1fdc37b0bda)) (q (w 0x12bc26381ed0922 0x18402a839b0a32 0x166455083fb1216 0xf1c261824d0b2e) (w 0x3a401e8029076e 0x2a1c1bd814f0862 0x151c54a84130976 0x19cc4c58671117a)))) (q (q (q (w 0x13a427585bb0b1a 0xbd433a88b50b7e 0x17a42f6804f0a9e 0x127c21a8aa70536) (w 0x5ac2198a9f142e 0x5b202ac1b3064e 0x204442280d10396 0x12441e2873880c3)) (q (w 0x1f24030820a849b 0x16442c9824d0f36 0x299c2af8071194e 0x91436e83c70a32) (w 0x163427584e900aa 0x27942dd85bf07a2 0x19d433b88bd116a 0x153c2a382f50ce2))) (q (q (w 0x285c01e85ed0bd2 0xdec0a9814f01d2 0x13c20984bb150e 0x10d4553829b152a) (w 0x127c0b58433153e 0x18202ac1b3064e 0x57424885910b26 0x834104868913d2)) (q (w 0x13ac1e885bb0bda 0x285c2f485bf09d2 0x1f2424887cc848b 0xf1e2828734876f) (w 0x299c125811d133d 0x11ce24c805487f7 0x30645f581a109b1 0x50c0a3805913b2))))) (q (q (q (q (w 0x5ac074803d08e6 0x2fac14f447f809e 0x10c402c895313b2 0x11cc0a181470866) (w 0x3a454a803d08fe 0x104c0d983270976 0x15602a804f02d6 0x5ae3bb84910ef5)) (q (w 0x1540d9c541009d 0xa7e2f689b480ab 0x10cc54383930db9 0x11dc23a88a8864f) (w 0x2fbc24e814288e7 0x11fe0748055007a 0x1640d08c191541 0xf6c0a181471312))) (q (q (w 0x15401e842b093a 0x13c20984bb01d2 0x11fe23f8059952a 0x11fc1e58c03150d) (w 0x13c26084130976 0x151c208447f80aa 0x9bc1c581531892 0x13c01e81b313f2)) (q (w 0x129623f8ab100aa 0x2ae408f83870289 0x2ac4252849b12f2 0x153423f8055007a) (w 0x2fbc1e44387809e 0xf2424e826e8793 0x9be1c38055007a 0x1e321e4c9291311)))) (q (q (q (w 0x2b3456380410926 0x151c2a782330792 0x126c23c847b12f2 0x1541df803d04de) (w 0x153402783870366 0x164558403d809e 0xf6027854d007a 0x27ea027c5ed129d)) (q (w 0x163c02ac5ed0bd2 0x6ce3dd8b0280b3 0xa4c11b85a50b61 0xc141b28a868467) (w 0xdbe1b783fc84df 0xefc1c3cacf0661 0xfd44ed8b9088ff 0x20d419044a592ca))) (q (q (w 0x12be21984311106 0x17a43ed8ce50c11 0x1bfc4ef44c7807a 0x21fc44188770b72) (w 0x5e40be887b110e 0x10cc67a44d982fe 0x169621889528a0b 0x17b42f4818d1159)) (q (w 0x1f7a2d3c29309be 0xee444745b19432 0x18740c6820e8b73 0x2f7c3ed420f82a6) (w 0x1fbc2d887c08b9f 0x1cb43e0807b007a 0x16c60a9803d0fca 0x28ac2dc820f17bd)))))) (q (q (q (q (q (w 0x83e2f6850b0b62 0x1fd43a68cad1369 0x182e01e85ed0fee 0x18762f689ed0771) (w 0x173c30e89ed111d 0x524038860b1456 0x48457b84250bda 0x25a42a28541041e)) (q (w 0x83e24f8435150e 0xc144d7813b08c1 0x15141124461860e 0x5e40be84bd184a) (w 0x127c2308153041e 0x1efc3928658841f 0x19f4341868f0cde 0x2e9a112c35506d6))) (q (q (w 0x1fbc39687df078a 0x173e3f887f70fca 0x17b430ecca91611 0x18fe03d88f28c7b) (w 0x2a242c78237101d 0x17b42f48bdf0b76 0x227232fc5b102a6 0x1d143ed880d0c7e)) (q (w 0x18fe42588a5112e 0x197c544858f16b1 0x22d431f8bdf0b76 0x16c451582f50cea) (w 0x17b42f480ff0242 0x16fc31f45b182a6 0x94c33a82c9116a 0x5dc0ba82f505be)))) (q (q (q (w 0x182c26e84ad1456 0x108c16d802f09b6 0x16c457b814907ee 0xf42f685e90aa6) (w 0xa740a9814f086a 0xce619c863c85b7 0x12b64508a431019 0x173c51585b90672)) (q (w 0xf42f680ff0242 0x22c11245b182a6 0x2bdc0a4846507ee 0x10d416d854f0b62) (w 0x109409d8b7a844b 0x1f7c03d864a85b7 0x1f943f7872d0f82 0x30045f9855e8b63))) (q (q (w 0x83410489e90c8a 0x1f0a2e7c5ed0bd2 0x173e2e787d91802 0x13742df855b1139) (w 0x27942e7818309b6 0x19dc45e8967116a 0x28ac17a86710cea 0x17b42f485530b62)) (q (w 0x16c614e8153007a 0x1cb43a683c50c19 0x1fc43f287f50fda 0x20222e7c153007a) (w 0x2012305c89b1486 0x12b2306c88d1486 0x19d445a860d14ee 0x173c515860b13e2))))) (q (q (q (q (w 0x3fc09085b10a9e 0xe3c5a484650846 0xb6c1128a5b0a32 0x11842158435150e) (w 0x16ec4b78c9a844b 0x180c4f88675116a 0x5fc0bc817d1106 0xf42f4820f044a)) (q (w 0x134c5eb420f893e 0xb6c090811b0852 0x83c1fa89db16f6 0x16da107c49f007a) (w 0x6c55042258bda 0x296a16dc011002e 0x25c10544618a6a 0x164c41e884500c2))) (q (q (w 0x329c126815b0b22 0x14641db855f048a 0x13ac2748a5b0a9e 0x16fc2dd83d112aa) (w 0x189445a89e514ee 0x19d433b88bd0d9e 0x285c4f886710ce6 0x17b42f4822508c2)) (q (w 0x53c0b58a9f0856 0x2a945158153078e 0xdec24f8435007a 0x83c54a82db150e) (w 0x25e0c6868480c3 0x160c01489550456 0x259c2a28541116e 0x2c1458486710b1a)))) (q (q (q (w 0xf455285ed0986 0x9140608b00848b 0x9342c344618bda 0x134e2f4855f0baa) (w 0x1664269851b0a49 0x2a7428144d38b2e 0x100e20184491326 0x140a000c0010add)) (q (w 0x1942268107026e 0x211420180690002 0x934408879b107a 0x130c38285190abe) (w 0x13ac274858d09a6 0x29dc2df85bb07a2 0x262c45a861f13ca 0x19d433b86cf0c4a))) (q (q (w 0x285c4f886710ce6 0xdec030856d08c2 0xf1c51582db150e 0x2a5454f816b154e) (w 0x53c0a9820f154a 0x10d401e85e9093e 0x4de09081ea80c3 0x2dc0aa87b50ced)) (q (w 0x17b42f48b0905e2 0x55607381f4816f 0xc7462a83390771 0x2df4439416b8bda) (w 0x5ac543813110f6 0x25942f485470a96 0x25bc62a8b5c82d7 0x14fc0b541eb8856)))))))) (q (q (q (q (q (q (w 0x3fc09084ac82d7 0x1fd41cc836907ea 0x10ac0f5816b095e 0x10d4030818f12ca) (w 0x151c4aa416b807a 0x7ae33a88b514ee 0x7d629f8a1713e2 0x10d4553829500c2)) (q (w 0x5ac54f803d154a 0x17b40f58b0480c3 0x2a9421a8aa7052a 0x5ae2618a9f007a) (w 0x317c3f241eb942e 0x326c584420f807a 0x1c0c41c424d8bda 0x17b4126840f1062))) (q (q (w 0x276c207439988f2 0xe6423c83f519ea 0x12bc21a8753052a 0x219a1ccc42b08ee) (w 0xeac40843c78922 0x1eba201c5ed0bd2 0x285a224cba314f2 0x8942018449048a)) (q (w 0x175458485990b2e 0x16fc23486731316 0x17b45828675116a 0x2a5416d89530986) (w 0xe6454f82950bd2 0x18410784350ea6 0x5ac29f8a16848b 0x2a5416d8953048a)))) (q (q (q (w 0x186030820f0732 0x2da0b5c3c71089 0x54c2f68b09029a 0x157c2c9851c816f) (w 0x13ac27485bb0b22 0x19dc33d88b513ca 0x21344f883c50cea 0x1ef441b88850e8e)) (q (w 0x18f405b88a31132 0x5360a985ed0bd2 0x1ac202cc51b00b1 0x12a45b1420f9376) (w 0xc6c1f88c66848b 0x100e2078706878f 0x18455a8ab11586 0x54450880508893))) (q (q (w 0xada226c493159a 0x63c07f8121163a 0x5441f8840d08c6 0x103c01e849f0892) (w 0x1845588ab51586 0x28dc2c68244856f 0x1d540678b09144a 0xa4c24985ed02a2)) (q (w 0x11860678a24848b 0x319a248c4931099 0x103c224831b080a 0x18455a8ab11586) (w 0x212452287e48893 0x4840c780250926 0x2c44202846301fe 0x2b0c5588ab5007a))))) (q (q (q (q (w 0xadc2248a5f0642 0x2ad45588ac3081e 0x17a42e9406180c2 0x59c0b98c68856f) (w 0x108c57583bd011a 0x1ad42bf85ff07f2 0x502224ccf50a9a 0x28bc1bb83ff0112)) (q (w 0x2bf467a8449071a 0x26ba0a0c0610932 0x63c58243778a02 0x112601e85ed02a2) (w 0x233c15f83ff0285 0x12642a18583118a 0x5fc25c84bf02fa 0x504243848b12a6))) (q (q (w 0x1820a0c06106ee 0x25c44543ff8a86 0x2b743bf40978fe2 0x25c5be88651112) (w 0x16ec2c685830456 0x19d44b3898b116a 0xa417a86710ce6 0xffc2a686b50aa2)) (q (w 0x53c03085ed0bd2 0x50421a849f031e 0x153463f44ad807a 0x27c433a88b50b7e) (w 0x17a42568543113e 0xf421a818f00c2 0x134e2a1887a895b 0x21dc443877d1192)))) (q (q (q (w 0x150c44e450190c6 0x225c3c3851d9192 0x184256886d114a 0x10d424f818f029e) (w 0x3442256c03d0282 0xef415f808d0112 0x9841fc842304a2 0x178c2c08583071e)) (q (w 0xddc543803d0e0a 0x15444b7854d0d6a 0x3dc04a812a84a3 0x52411f80ff0176) (w 0x2940e880090caa 0x8240388073018a 0x44f688cb04e6 0x1d943a2888f19ca))) (q (q (w 0x1ee441988810f0e 0x16342dd862b0fea 0x189445a861f04a2 0x19cc33a88bd12ce) (w 0x154401482f50ce2 0x15342a18a8706f6 0x54c0c784ad12de 0x50424f8435029e)) (q (w 0x17b42f4856d06ee 0x21aa004c061007a 0x163c65488951192 0x2562f689fd0136) (w 0x15341dc83ff0671 0xf42f68151031e 0x25204dc00900c2 0x2df43ee409588d2)))))) (q (q (q (q (w 0x63c04a889f1122 0x150c5d48551007a 0x26c24f84350a9a 0x256004806106ee) (w 0x5443c38a2b0a39 0x1fd44368061029e 0x25444b88a5007a 0x22744a287868137)) (q (w 0x26c24f85431752 0x25443688a5112e 0x140204ac06106ee 0x1fac0a781511456) (w 0x150c26c409b807a 0x10d42348753052a 0x1fac2a6809b093e 0xf42f480951106))) (q (q (w 0xef204ac00900c2 0x2cfc038867114aa 0x15443eb818d13da 0x26e01e87f10bd2) (w 0x128c04d838f0db9 0x26e44d88931116 0x164c06881f102d9 0x1f4c27484eb0b22)) (q (w 0x208c3d5873d111a 0x29dc1e885bf0efe 0x19cc33a88b50b76 0x3462f685e905ea) (w 0x1d7c4448b130fa9 0x138c34e40d181a2 0x9cc26580c7045e 0x4251896b0412)))) (q (q (q (w 0x1e1c3a2888f19ca 0x220444b88a10eca 0x187c3fa87b91066 0x1f6c45e89671156) (w 0xbd4338867501a2 0x150c0c7809b0aa2 0x53c0a9854d06f6 0x254c24f8435150e)) (q (w 0xddc01e85ed0bd2 0x604a800900c2 0x54404acbf90eb5 0x63454985be8137) (w 0x15443a987d1052a 0x137c04d849f086a 0x150c439887b0946 0x1fac43b887f0a9a))) (w 0x17a400480011106 0xc061007a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962034874236435128975455),(7,1026919682631073927),(10,1026919682631073931),(12,1080962878159519856),(14,657604719695413264),(18,117660227911766),(19,62870636630567371377090700),(20,133604085973038),(21,14630510679),(25,68915671629080378624761991),(27,69521167673662056447795350),(29,126458200121478),(30,1499231),(31,16617053857904990317674203731435069449),(32,14362820694),(34,14429921343),(39,4243179011357148635158),(40,41875550224950349915062725488417693783),(42,563013732344258616),(44,37783396492999086157062200),(48,1117007070623236191),(50,386577386038278509654456906192164514570246),(52,10478165015062468829203),(53,16242229475),(66,1121521666239357131),(73,227808473316528056540720521230),(74,8449293399430372581471),(75,767595368392434643754484645935),(76,42041886231445762812581127876261363847),(77,8449333931827018915935),(78,1026941674339901585),(79,11142189238979146366993),(80,38690090808164962095530022),(81,228707009282110),(84,66498742218954119836795020),(85,842270998262898835),(91,41875590789767137706395247904864067640),(95,56523849801498871179108369),(96,134698295083064),(97,626468388938756412872705859722),(101,1089998668676251814),(105,1139547611231649980),(113,69521167570066619963170950),(118,9298001285247925452954),(124,12416393279),(126,968375636791197857),(138,1094495670428213395),(147,69521684223032916551286918),(151,1099011914909573335),(152,918844286824349742),(155,986394983640031392),(156,1053937981860438159),(165,100615851294873),(166,5111766455643418251822047098036280),(170,118208238592135),(171,4722888963653842223154),(172,80273610948643),(175,247607957310063223079140941863),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,1053962173397418079),(182,14905419600110310195234),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(192,1026919682631073959),(194,76171477315281164491440278),(195,38689906390257224972222514),(196,1540282755446235158),(197,1414189110826254383),(199,136351656902713),(200,626468994914375806418042732600),(201,10846928735012546469894),(202,10847144912192706764806),(210,74055635513298410416554126),(211,55012618834602977764950150),(217,70730278001252020065517762),(224,900821640501395593),(228,133055269986450),(231,10537320590),(233,13651113095330943262770),(234,163425616307353245215308726278),(235,8892294512816187121750),(242,626468692609219500911581560987),(243,1053944579064430763),(244,1053937981860438154),(245,623996742056143386712204755039),(250,8670951612620074639416),(254,981902380739747986),(263,8449595192285607313542),(266,9298276039460415529135),(272,8892357563211104788625),(274,76171255841751290014851128),(275,120960977207435),(276,95667712679960),(278,75264561553613613004669122),(280,1026919682631098536),(281,4612231017209721741367),(282,139104060121269),(284,75264044977220606118871194),(285,11289668611578937106450),(286,111829881547431942942285874),(290,41210997076760163500166510074009411639),(294,76171477310779209970081848),(297,1089971177462849682),(298,1117027414004367540),(299,76473745650164369345388712),(301,9335151500564874297500),(302,76473745663672971553325268),(305,139102986346675),(307,1094502817254269082),(308,69521130771167260737388678),(309,810743601982406702),(311,1026941125993816267),(312,9298262511619103187123),(315,1139544311555612853),(316,1053937981860438171),(327,34760417753075173089165326),(334,16242262243),(335,66528238886937),(339,9187537019978812768410),(341,950362337122140307),(342,4612231017210325475353),(343,9150458859502760444038),(345,7505387856700126030729720984199195),(346,8634067138824709456011),(347,1711436585662931036),(348,172627285327898),(349,1035945575865450695),(352,1099011913835569335),(354,810743601982406719),(365,119860593451103),(366,34760011924705551143452694),(371,1121521666373673154),(372,1540340481685938263),(373,66526762164271),(385,117661570228358),(391,14499591248083033849922),(402,1089990970819895442),(403,76473487341698646472794306),(405,12619077196526933065735),(406,73148720008353628869181578),(407,307042983687456028022492430370),(408,1657393389933256784),(411,70375052918840),(412,76171255940783751364862008),(413,5132048865247069985325532231336082),(414,1089988771796639890),(415,136355885244595),(416,120409141239978),(417,1121521666306564300),(422,2028466291749516060052333485178886),(431,1089970077414260850),(432,626472622208469598907795767449),(433,316947410622388883936128917566),(435,120960977576075),(436,129207314784410),(438,76473708765688921155354831),(439,8929210537655454359691),(441,9335169527061702738093),(442,1053955576194228362),(443,118211393118303),(444,1053962173398212746),(447,12322848430735546228806),(449,76473745663669121114865820),(451,4612194984015528853560),(452,126941195970631135958482956),(458,4722929494952654798910),(460,74961555263394117770272823),(463,783706608773414975),(464,846824135369770964982606520366),(465,3449191),(466,103916131229862),(467,827014676888993628745944915982),(469,70730203804383279225266238),(475,981897980142149678),(476,76171255895747755023777848),(477,563016481593090073),(480,4612208498113751154751),(483,8966171583096624423118),(484,69823399006950930005508230),(493,1026937277300359313),(497,133605831188693),(500,767575416430541658444316205106),(503,9335174030111037685965),(505,120960977641619),(509,8966085996559346000006),(510,8929210537655118815371),(512,1080994218401956012),(513,614087176337904441380157587650),(519,1026942225773822146),(520,599233709292125307270466224332),(522,8929061902373466005673),(523,74962256307231156259864671),(531,13826056343),(534,16913399937),(535,1026938926232256665),(539,8929215044004330766538),(540,6774919088359350094984720541106190),(542,130872972157224902868721678),(548,1441288231005954143),(549,125358554357963),(550,5111761502069134511116055357415511),(553,28413151371721600143802394),(560,427889797047402521),(569,1026942225773895874),(574,76472970792326687394119834),(575,7711302034893602283576),(576,139102919409821),(580,1121521666373468317),(582,1135028616763613340),(583,4243192539750297124886),(584,1135020364117303383),(586,76472970648196653763477643),(594,1094503916833038551),(595,2176968032516785356826),(597,131957033582760),(599,118211728736376),(605,13087727702),(609,1135026966690234463),(610,9150639005139001606187),(611,9150620984139798274062),(614,968389380350853254),(617,15369625712),(619,842270998598467723),(624,76171476905397518609473631),(626,297140974714950986839901093940),(627,1855551773537558620),(630,13282196226605859799080),(631,1121530463808970936),(636,1117020816129196200),(637,837771247731761298),(638,113809252540462),(642,138554774315203),(645,41210976791881935502000206950693797983),(646,343045836833112709596349454768411444502620),(647,8634098644228005576842),(659,13208332681419566997542),(660,981902380403392607),(661,126456924520550),(663,134703866200201),(667,1026942225505337501),(669,1103514963975757970),(670,136355885498548),(684,1544798451580813394),(686,13208413754460270772294),(689,1139543212178415810),(692,130307833077937),(701,9187573050425635963059),(717,7584071727),(718,125359158288584),(721,9335147007963584700620),(722,1139536064883122370),(723,36574175471427834958241839),(724,9335174027362191507637),(725,1859759),(726,136355885326525),(727,544999334170427495),(732,76171477310779758450556984),(743,614090803521155598050967412790),(750,120409074057386),(759,237503102304318),(766,14351864145614343323654),(767,9298276039463033012434),(768,14499438098204019736582),(769,9150404814659709632569),(770,9187505483784626897053),(771,14942159955973048975366),(772,70371898605582),(775,2810223328227543359258143069186178574481145951),(776,1139540461855793340),(777,133605830336563),(778,3547451),(779,8458366497383761163935109322858522),(780,284758551601733291994249576486),(781,3318031),(782,76171255940783751968571448),(783,3449113),(784,15436898511),(785,3547417),(787,3547421),(788,14499591230488700059682),(790,1094498966950027442),(791,247605539200129040543652315146),(792,96218006110347),(794,3285287),(796,3350823),(797,3219763),(798,76171255940783751968841784),(800,96218006102151),(801,80273610948675),(802,8855491099955487432747),(805,481917598875992078),(807,3547439),(808,2028384577732141402395546015252498),(809,80273610948709),(811,891813343278465159),(812,1035908187906162790),(813,1026937277300465858),(814,16175038609),(816,34760565381055563587575855),(817,8633918497494601515146),(819,1035947775424774239),(822,1711436585998639196),(823,1089951383434608754),(829,4722875446807511941176),(830,1080944184179867760),(831,136128400889713847613745612530154444308486),(832,702641815480746012),(833,1116972981198831736),(834,1396182408629731366),(835,8043708236831480209423),(838,8929075414271926919334),(839,1053922586415644778),(840,3023183),(841,8377239354493023094520142769659930),(843,120407261913235),(844,3514703),(848,3514715),(850,2028466290842674116885172300431366),(852,24361566270),(853,8389378110),(858,15705358563),(859,1414189110826229786),(863,940910601039015841513018720334),(864,3023207),(866,95663820357678),(867,100949254004974105169363023),(869,9335174022962467061920),(871,3383659),(872,118211594215559),(874,2974043),(878,1139547061408858332),(879,1053958323832209555),(881,8539496120686536751460354921783334),(882,968376736504209471),(884,133603012305043),(886,299616552599009877521965965362),(887,35063091988392191936053318),(888,35063092006408789468790858),(892,133604757094517),(893,990912328303599755),(896,12802463769505168965646),(897,563016481592819768),(900,38689574245281106435366974),(901,34760417753075173089165338),(903,209465555796030),(908,569518312461489744622654816406),(909,10737639439),(910,824256598411174023),(911,1026919683100868776),(912,133602676686911),(913,2596457948433337590067969590444111),(916,9335151511563212128460),(921,9003105606939157643476),(932,684627416971264024),(937,121506236194840),(949,118207634554904),(951,100066027626524),(954,29059186750),(967,819735405792378934),(968,837749804301860922),(970,1117010369560813720),(971,8486331036855090684078),(972,7896026202252887867535),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(979,124806851911818),(980,5132066196407620016681475903127746),(984,8965959893569615552647),(987,120960977158227),(991,1134987379708313724),(1023,9298212957725321977899),(1039,14631461015),(1107,196819561537603),(1109,3383655),(1112,103366643605651),(1113,3547457),(1114,3449209),(1115,1974499),(1116,38689094629935189986885658),(1117,3088753),(1118,3383599),(1119,12215238719),(1120,29059186744),(1121,1040449725516931207),(1123,227057741840446),(1124,4612194984015260221469),(1125,427872754617073686),(1126,4464621029225151119385),(1127,9335151511563211866284),(1128,3383611),(1129,103366643761299),(1130,1117010369157464159),(1131,3481959),(1132,19109822912278910582534009236425588762),(1133,9335174031210079535255),(1134,76473745663680668939780263),(1135,129207314849999),(1136,824254399454986286),(1138,5111783787408652625982233968566452),(1139,73450766883216111613165715),(1140,27649900606),(1141,8590704702),(1143,114856808282398597606768730),(1144,70371898638350),(1146,1094478076094898346),(1147,120407261847691),(1148,230906032275512),(1149,113810192146567),(1150,12483739711),(1151,1360145915297783822),(1152,102266259095598),(1153,12483674175),(1154,8965991420966902775942),(1155,11745280145),(1156,1139547611231781052),(1157,118209782169742),(1158,120960977551547),(1159,34760602292582301121044559),(1161,4612231016111888195640),(1162,8523269561548874596490),(1163,10738180177),(1164,14429659278),(1165,139104596893867),(1166,8929066404873044705419),(1167,8929206034605582499975),(1168,279253966376976398),(1169,8412706209939120717978),(1170,100616052523143),(1171,963850593868234838),(1173,100065357193279),(1175,21475885115),(1176,74962034730071763123576912),(1177,3481935),(1178,9187505490382569357472),(1179,232756908816962648371078971406),(1180,21476352062),(1181,3449143),(1184,3383643),(1185,599229175598796675348692066443),(1186,4612194984015528943645),(1187,21475885103),(1188,1135026967227105375),(1189,8412710713539755106498),(1190,230906032537662),(1192,968376736571383955),(1193,1139536064882999490),(1194,1035947774887903327),(1196,129207247749215),(1197,139103590367388),(1198,9335151508814030282946),(1199,981902378725531702),(1200,125908712865887),(1201,8043618171440365453455),(1202,14765744323),(1203,3383607),(1204,9335169527061703000269),(1205,576490991423528982),(1206,94909679945352030904270907),(1207,16980418780),(1208,9335038906177754251424),(1209,3449175),(1210,3383639),(1211,3039579),(1213,118209782218815),(1214,1544768760202969102),(1215,2810191),(1216,102816552321087),(1217,1117010361103884343),(1219,1040432131183337622),(1221,3416445),(1222,427874403951722522),(1223,76473598089728628885168322),(1224,113811198787734),(1226,16980418748),(1227,27918336062),(1228,837768498281513018),(1229,12550611091),(1230,133606032556210),(1232,28723642430),(1233,120409073827982),(1234,78624410157102),(1235,8486321992267675230262),(1236,102814740168794),(1237,96217603424395),(1238,102816082477195),(1239,14430003350),(1240,138550679928895),(1241,56523739179596072250032191),(1243,1139547611231699122),(1244,9150512881256066572303),(1246,3383631),(1247,3416411),(1248,2842967),(1249,4243165518152533065754),(1250,136353804197974),(1251,1135022013384884302),(1252,2941271),(1253,1544791853705510950),(1254,2744641),(1255,2941263),(1256,990912328639307915),(1257,8929260079443331440723),(1258,13208413754460270542886),(1259,783706608773414958),(1261,16309330130),(1262,1035923583082487942),(1264,16711983288),(1265,102816686727315),(1266,3481969),(1267,8633859902864313901102),(1268,8929151952371149299727),(1269,1089990971020664967),(1270,3800457151938784780302),(1271,3449203),(1272,21475614776),(1273,3383667),(1274,69521352181640139468365958),(1275,118208037339289),(1278,563013731270246456),(1279,69520134534379144305860742),(1280,1661892041892446258),(1281,299615645461887275586459992086),(1282,102816753819802),(1283,120409073909902),(1284,569517102317667041192079384590),(1285,1040432131183132807),(1286,381132867843024945416319464148066944294922),(1287,103366643761291),(1289,644066977274781734),(1290,3416435),(1291,1080983771161690207),(1293,563012083009683536),(1294,623996742240588306150480822446),(1295,13651153631026661179442),(1296,8633913959255793655859),(1297,427872203720302614),(1298,427872204525608982),(1299,3984978645767281827854),(1300,2580783),(1301,136349642858551),(1302,427874403951656986),(1303,128657693171867),(1304,1089975025887764626),(1305,120960977617083),(1306,8389378107),(1307,74961887246206008931639383),(1308,10334953487),(1310,309521584070567438007828676663),(1311,13872528070709923864632),(1312,118209782366271),(1313,4243179011357148635162),(1315,1139544862318485724),(1316,28455206974),(1317,136352528539703),(1318,1053962723153674387),(1319,12214452287),(1320,8486326530506415587462),(1321,9335169527061367193780),(1323,3481963),(1324,139104060407989),(1325,76473708765686722736128212),(1326,100615448510488),(1327,1090000317138518221),(1328,3416427),(1329,101167351988371),(1330,1657454963591094352),(1332,10268885134),(1333,14698438810),(1334,1693488158656634936),(1335,126456051843135),(1336,8892357585203552075936),(1338,7158178974346951868550),(1339,13872496541113814605880),(1340,1711436585461702748),(1341,3023191),(1342,76169226528751006384357530),(1344,8412710711340798935190),(1345,936862535503896711),(1346,21475762238),(1347,125358755643586),(1349,14765654173),(1350,136904500150466),(1351,136351858401432),(1352,12618090917005437362255),(1354,125908712800351),(1355,316950432973840416405763801162),(1356,73148646126798443791212718),(1357,12322888959833724805134),(1359,1117012568180719711),(1361,1085492868750647490),(1362,981897980679020598),(1363,981897978665754648),(1364,8892357585203753402528),(1365,1094477526070509718),(1366,12322906976431257542726),(1367,136353804820632),(1368,119861130412127),(1369,599233709255209296722970951818),(1370,125908444364895),(1371,9187577558973266985127),(1372,7896134285344537362527),(1373,529900602397504649262940635231),(1374,1094477526070542490),(1375,14765596832),(1376,9187568545176204427458),(1377,117661570195551),(1378,68916926165320422544441439),(1379,1053959974374162527),(1380,963883579619401744),(1381,963883581632667694),(1382,1080981572138434655),(1384,873797845257437327),(1386,981902378188660782),(1387,981902376712265752),(1388,13577380161131920351249),(1391,1080983771698561119),(1392,10335953038),(1393,10335953035),(1394,1103503417425625244),(1395,1657386792259280913),(1396,601705055234623060131726942342),(1398,1094477526137757862),(1399,1090000867967975594),(1400,76471531802160004332847150),(1401,1094498968963555482),(1402,139104597270716),(1403,120410617782426),(1404,1094498968359362743),(1405,101167352160403),(1407,136901546647657),(1408,1139544862318362829),(1409,70730278001252019864174786),(1410,175930249560120),(1411,8929061901822569136274),(1412,66528238616632),(1413,120409141239986),(1414,118209178165311),(1415,13356005721448725102666),(1416,125358017364121),(1417,544997684231397401),(1418,264948790558054204299589271594),(1419,134702725243050),(1420,1099011914909311159),(1421,8966135536155247419546),(1423,136905574121529),(1424,116010826260627),(1425,8966176068551893532811),(1426,1139539913106481325),(1427,113809789468811),(1428,3514711),(1430,1139547609687875765),(1431,120410281820243),(1432,238052656529464),(1434,842273746773524627),(1435,117109666349102),(1436,102816753819818),(1437,819754099772031039),(1438,117661570228375),(1439,175930450837551),(1440,8486331036855090659496),(1441,1094498968963309715),(1442,626472924476854024459007885506),(1443,139104597278893),(1445,103916131229846),(1446,1139547611231781084),(1447,76473745663674071132070082),(1448,1139544862318100653),(1449,1094478076094898330),(1450,73450729886136926427529384),(1452,76169189383015642314457114),(1453,1089991520709894349),(1454,626472622208501129054197973186),(1456,1338782651207984607975840436797446),(1459,133055538421906),(1460,12765628834750780792858),(1461,3039575),(1462,873798944500670602),(1463,4722888963654916128830),(1464,626472622208523650349258932396),(1465,1540294300586926102),(1466,1540294300586926150),(1467,100616052621459),(1468,27808651550416138681237526),(1469,1026941125658214554),(1470,544997684231471151),(1471,9335174022962534170784),(1472,138554908754100),(1473,2974031),(1475,1540364127829712963),(1476,1099011912761753775),(1477,9298280542513306992820),(1478,100616052613262),(1479,2535600817311215543840439949131810),(1481,116009685147786),(1482,58639839069354977142194310),(1483,10537353366),(1484,931007081019916751981895352376),(1485,13577380161132188786705),(1486,1058448728716075162),(1487,22482518072),(1488,175930451370009),(1490,1058448728715903115),(1491,563012083009585211),(1492,1026942224498704541),(1493,13429788193594314203180),(1494,120410617757883),(1495,102816485294234),(1496,599227965676834873488524402834),(1497,16309305557),(1498,119861130453138),(1500,10537353358),(1501,12550643854),(1502,3357699279667662995482),(1503,842273196279382070),(1506,842270998598467727),(1507,833262149740863630),(1508,52230762151962),(1509,4243179011357081280534),(1510,1135011021960085660),(1511,1135011021960126620),(1512,6899906535768877908119),(1514,873796744135131270),(1515,8966135548799832473746),(1516,4908912641489139218137072927146134),(1518,1094498968963571890),(1519,76171255643546173206626350),(1521,69518621698681124309262435),(1522,113811735707783),(1523,427889797047304217),(1525,118210050654355),(1526,118209849516192),(1527,986406528176316550),(1528,73148092724462484783751307),(1531,2089335797133173826439968242941962),(1532,544997684231790617),(1534,1896150141888307256),(1535,1058470170803388525),(1537,15369625702),(1538,134156727894211),(1539,34760565381073157853954070),(1541,120410684416142),(1542,100615448510550),(1545,963870386017198219),(1547,873799495061913738),(1548,100616455323795),(1549,9150548945242827260056),(1550,96217603424391),(1552,1139531665762648237),(1553,9297861642867312123931),(1555,102266326351930),(1556,118209245298823),(1557,96217066496016),(1558,8043618171438351753274),(1559,100066363170832),(1561,8634062630277010899082),(1562,100065222320144),(1563,119858981978175),(1564,128655075131455),(1565,968374534997622918),(1566,968374534997680271),(1567,968374537145409671),(1568,9335174030111306186946),(1569,626472924366164552816489201858),(1571,8486484108109022879815),(1572,1080981022584717456),(1573,986394982230483078),(1574,6752183951195412414550),(1575,986403780873633931),(1576,846820508149126330985944309782),(1577,1540348726613663766),(1578,8966176091094298321090),(1579,120960977592459),(1580,56523739179593322934091839),(1581,58639839069350577686372486),(1582,117659958689855),(1584,102816619479187),(1586,73450729886136376067539078),(1587,8634067138824709456076),(1588,9298276039463032750258),(1589,73146875099735434166681735),(1590,4908922549543368172693782652207118),(1591,9298194954321929101383),(1592,76171477315283363783172235),(1593,100616052646035),(1594,75264635363083714307678358),(1595,133602945056915),(1596,8855225365589321138288),(1597,6494042135150420148363),(1598,8412544060559849750675),(1599,9298276032309361516649),(1600,846824135369716860208856883222),(1601,1099011915244781735),(1603,7158165463547801387146),(1604,4243161012353010024474),(1605,1116991675178483832),(1606,8855473103705027756171),(1608,13355924648408021327914),(1609,131953073193023),(1611,13651113095330339184727),(1612,73450729886136926427553966),(1614,133605830647955),(1615,465521978879489530049099808910),(1616,124806650757288),(1617,8412557571359201657000),(1619,8929151952371149840465),(1623,15705333935),(1624,626471110608410154864590667915),(1625,873801694353555613),(1626,68915671624569631903293594),(1627,1094477526137757831),(1628,101167351849095),(1629,1544798451580682290),(1630,1878064824006230066),(1631,626472622208523650349258932401),(1632,27649900600),(1633,58639839069354975732777094),(1634,1040432681274720431),(1635,1860049874130231318),(1636,69823878640316744065187990),(1639,1121521114201645228),(1640,1139513522210095258),(1641,599229174639565999459250823302),(1642,842258351731556380),(1643,927840490828922958),(1644,8486430115490425069607),(1645,1139547611231748280),(1647,2744631),(1648,1035926881885814886),(1649,2170472873464402218495466168180754),(1650,9150620988537844391975),(1651,1139544311555645621),(1652,8966176069101918019757),(1653,968374536943911051),(1655,16644964481),(1657,1116995522328051832),(1658,138555110088899),(1659,124806113878154),(1660,61481460120781403362351713924120502322),(1661,6863017558368784269427),(1662,96218006110353),(1663,64684431255916228755112022),(1664,8965959893568541810823),(1665,56523739197617067829280831),(1666,136351858401343),(1667,599232500292500697545736077446),(1668,941321049181347899),(1669,8966153571994233585811),(1670,599229175598801197092744413318),(1671,73148683042805687247913099),(1672,5132029044302060292531397067882630),(1673,10067492891),(1674,8966135553199758000274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c3b389130eb9 0x42a480608013 0x2f7c589861c8003 0xef2068c5ed0772) (w 0x117c2328423027a 0xddc137840f093e 0x134a07bc00100c2 0x127c2a688730136)) (q (w 0x3dc44187eb0732 0x60008061007a 0x19d445a8a770a51 0x1534333898305e2) (w 0x257c03085ed0bd2 0xf4000802b10ba 0x33d45d984028137 0x153435a809b0002))) (q (q (w 0x142a07bc0610a92 0x118c09085b90672 0x1264222818f080a 0x4ae01e85ed02a2) (w 0x11a400880170a19 0x306c24f8b110d2e 0x154407b8b5b0256 0x1842a1854d0a92)) (q (w 0x1ca207bc09b0002 0xc6c46f840d0a86 0x11e424f8151088a 0x26c000806101ee) (w 0x1a5c47d812681ef 0xc7c22281510a9a 0x4030809b01ee 0x1862a686b48003)))) (q (q (q (w 0x2bcc04dc12117ad 0x2ac207bc03d07e2 0x232a093c0010862 0xf43fa87db19ca) (w 0x50621880008257 0x2b7c3338b7d15a9 0x11040c7814110ba 0x49c2a1854d0aa2)) (q (w 0x49e000803d0056 0x27b20f8c3c51435 0x17b44fe423f80f6 0x20ec0f8885e84a3) (w 0x54c5648acd089a 0x124442f426f958e 0x1de424987768673 0x216c24988488733))) (q (q (w 0x9424987fc87a3 0x1f9466c827287ff 0x2822201c03d0bda 0x8ac201849300f6) (w 0x150445b8acb0b06 0x2152201c03d0a8a 0x173c565883b047e 0x9bc2a3854b146e)) (q (w 0x27f42c68403159a 0x235401e818f0bda 0x19c44b381531592 0x14211fc3390892) (w 0xf143f2883b048a 0x100c5668a770abe 0x8fc584858d0b9a 0x11040c785ed0bd2))))) (q (q (q (q (w 0x2b2446a803d0002 0x22d4338896702a6 0x112433b89e50cea 0xf42028c1410672) (w 0x17b419c80510e06 0xf40008441031e 0x100a028c14111aa 0x19d44b388b514da)) (q (w 0x15145658b3f0ce2 0x28dc42a423f8bd2 0x1ca4224c54704df 0x22d42dd8a770b1a) (w 0x17a456689f10cea 0x113646a803d031e 0x113429f823f0821 0x2354564805108f2))) (q (q (w 0xc5c18a81530282 0x4220818f024e 0x2aec0a24051807a 0x2b2422c88f7089b) (w 0x22dc11f8a4d0bfe 0x8fe46a84790a7e 0x29e453b8449158d 0x262c45a823f159a)) (q (w 0x1c0c339867507a2 0x11e446a8339160a 0x14455f843108d2 0xf42f68441031e) (w 0x1460938001062e 0x54444884e1113d 0x25e04b87d6847f 0x163453c85830456)))) (q (q (q (w 0x8fc35a803d056e 0x1fb211fc46908f2 0x29dc004885508c2 0x160c394822b012e) (w 0xc5411f85bb0b1a 0x259c35a81270002 0x22d4339898b0ce2 0xf40c782f50cea)) (q (w 0x154420b85ed0bd2 0x1442a1854d0a92 0x4aa004c14102a2 0x21743fa8765019e) (w 0xee204bc03d031e 0x22d42a18b9914ee 0xf40c782f50cea 0x25c00485ed0bd2))) (q (q (w 0x544028854d0aa2 0x25c004836d0282 0x5442a1854d0aa2 0x260a08051024e) (w 0x14204bc54d00a1 0x234574412b8a86 0x116422b81450286 0x2afc35a84790bfe)) (q (w 0xc5c01e85490882 0x49c00480510002 0x116c1de4097812e 0x2afc0288127028a) (w 0x8fe00080090696 0x8fc03880d1098d 0x154455f8753031e 0x144000803d0a9a)))))) (q (q (q (q (q (w 0x2604b812b0012 0x504028836d024d 0x22028c0970256 0x600080510882) (w 0x4004c4331561 0x25e05d80f280a3 0x20ec27280cf0522 0xf1440887e50eaa)) (q (w 0xcc42ad8471068e 0x187c4f285d50ba2 0x19cc33a86771316 0x2b3456382f30a36) (w 0x17b42f485410a8e 0x54c5648151007a 0xffa068c14f0732 0xf407f81210d6e))) (q (q (w 0x20ec05f8024824f 0x54c564803d0bd2 0x3d405d803e817f 0x1f94067803f81e6) (w 0x2fc24988110f36 0x15423884b50a42 0x100c2c6857d13fa 0x259c5658ac9007a)) (q (w 0xbcc33a861f0ce2 0x53c1cc81530a8a 0x1f9202ac5ed0bd2 0x2fe01e87e70926) (w 0x4ae3aa84930ead 0x2b2c093805516f5 0x19c44688ab50a8a 0x5440958291160a)))) (q (q (q (w 0x25a02ac5ed017e 0x204441d84e5019e 0x156c2388347078a 0x146c53c83310ba2) (w 0x15b42f48055159a 0x19cc4c581531592 0x19dc4f286750c3e 0x5440958291160a)) (q (w 0x53c1cc85ed017e 0x124c66c8be680ab 0x152c0908acb004a 0x4ac02a8ac706d2) (w 0x10fc1bd80d1017e 0x259455a8339151a 0xf402884990866 0x42b681510b66))) (q (q (w 0x150c4648ade80a3 0x1de4148854910ae 0x257c4278ad71292 0x53c01e802b0866) (w 0x156028800102a2 0x5fc0bc82a913c1 0x1fbc35b87de812f 0x1d7c35b874e81a3)) (q (w 0x25d420e80d1019e 0x23a40a8803d11a2 0xf8419185ed0bd2 0x4f422f8025077a) (w 0x8e404280ff0242 0x10cc4b2843f0052 0x1542a485510932 0x40a8809700a2))))) (q (q (q (q (w 0x137466d4051807a 0xe0c4f282650ab6 0x119417881210cee 0x14d41c78291159a) (w 0x2fc0958a8d0a32 0x2d340698ab11586 0x17b42f484990866 0x40a88097029e)) (q (w 0x18202ac051007a 0x26da068c7330a92 0x484030838304c2 0x3442a489650472) (w 0x126421980d30876 0x25c028859f00aa 0x5440a78001007a 0x1cb457387f080a3))) (q (q (w 0x2f2c3fe40558fca 0xf40128493019e 0x2f1436f40d1817e 0x118c19e80b51816) (w 0x2a3452f80d10242 0x2b0c09583d10876 0x12642198ab51562 0x49e02881510002)) (q (w 0x201c4048a79101d 0x8bc271816c8283 0x9cc26586070396 0x259c45580c70412) (w 0x1dc03988cb117a 0x27b40c684a30ce2 0x2b543338adf05ea 0x17a42a8854d0a86)))) (q (q (q (w 0x214440a879f0bda 0xac4af82910e6e 0x2b5c42d8857007a 0x1440a981510056) (w 0x1ce0008433024e 0xf404b8085086d 0x10ec219812702a2 0x1cc02880010932)) (q (w 0x2b7a028c1270a92 0x213c5588543128a 0x12244a487790056 0x258440b88570d96) (w 0x127c219802b1562 0x2b12039c00100a2 0x10fc219849f156a 0x103a03bc00100a2))) (q (q (w 0x10fc24f803d012e 0x1cc00080510886 0x29ac04d860e810b 0x5c00d85430a9a) (w 0x2141848011060e 0x127c23c8433007a 0x1cc03b800100a2 0x4219895880a3)) (q (w 0x152403b400180a2 0x125c000c0510002 0x1ce1e98a8680a3 0xb6c54a8ab10002) (w 0x544515838680ef 0x2042c001077e 0x2a9414a809b88fe 0x1dc50b8a9f007a))))))) (q (q (q (q (q (q (w 0x10d4553407782d6 0x130c5588077018f 0x49e24e800080ef 0x17b454383930321) (w 0xb6c54a8ab10002 0x2a7c01e8aa5052a 0x10cc55880c700ee 0x1de000834f1562)) (q (w 0x26c44b8bf91111 0x17b42f4867b18fe 0x3bc0c78001077e 0x196a063c54d007a) (w 0xf3c1e585a312de 0x25443d40ef8002 0x10ac54384af1806 0xddc00083cf0796))) (q (q (w 0x199a04ac43500ee 0x17a433d854d09be 0x257c14983bf0bda 0x41e78adf007a) (w 0xac04a885d00ee 0x46408e867c82d7 0x646149809a82db 0xefc2f685e90729)) (q (w 0x2ea449a42098002 0x8be00083cd029e 0x2b7c42b8945109d 0x8bc3bc8001079e) (w 0x1dc0b58961102e 0x217a117c0950056 0x258440b822f1886 0xf3c1e6816b012a)))) (q (q (q (w 0x401580770796 0x1de12688828057 0xfd467a840f0365 0x2560158001069e) (w 0x41ec840f1551 0x226c149870282d7 0x17b40b587f1113a 0xeec3b5416b807a)) (q (w 0x5c41a89af1062 0x49c015809502d6 0x4bc381835e82d7 0x12fc0be88830c06) (w 0x5ac0bf84b902f2 0x5ae015803d0bda 0x20e44438073113d 0x202a039c00102d6))) (q (q (w 0x225a0b5c895174e 0xf40c780b70412 0x225205bc07302a2 0x63c04d422f8136) (w 0x163c44b4239807a 0x63c11782510136 0xf42348391085e 0x8fe04a80730002)) (q (w 0x1fcc4508293045d 0x8cc403424d807a 0x63a119c03d0fde 0x8ca128c03d086a) (w 0xdd202cc25100b2 0x423282270716 0x16449842278056 0xf8412682270242))))) (q (q (q (q (w 0x41df823f0366 0x1cc04a80b70056 0x16424b896480b3 0x202cc02b0002) (w 0x2de41c802b08e6 0x1fdc14985550299 0x3fc5ac414d807a 0x228c4078237044e)) (q (w 0x2dc01e87f70526 0x25402c88a5029a 0x484113423380e6 0xac05b814d0466) (w 0x164452809500e6 0x23dc0aa820e80b3 0xc6418e83df02a6 0x4039855500b2))) (q (q (w 0xfd419340598056 0x11e44b2896f0366 0x166015800100b2 0x41e58377150d) (w 0x15443e8407380b2 0x153443984a30b4e 0x21dc43d812f06be 0x12fc0be88830fd6)) (q (w 0x1cc0bf84b902f2 0x401e8059079e 0x2b3202cc4330056 0x2ad419c8aa31436) (w 0x1641df8ac3158e 0x11d423c800108d2 0x20b419040738056 0x286c414409590f6)))) (q (q (q (w 0x11e423483bf1072 0x1cc1e783cd012a 0x41c8802b08ea 0x21dc50d8886816f) (w 0x11a41df80b71296 0xf3c1e6809508f2 0xe44015847500e6 0x1740a440738002)) (q (w 0x53651e87fc816f 0x2b0c55184050365 0xac0398001156a 0x28ac04d415580b2) (w 0x21604280be841f 0x1645638d090001 0x48401284930ffa 0xac01e8085044e))) (q (q (w 0x5545668ac700e6 0x3042ef408580b2 0x19dc4f2855f0a32 0x17a40a88a2b13e2) (w 0x235405f83bf0bda 0x21419c8155159a 0x21603980590002 0xae446882931981)) (q (w 0x19043fe8acb03a2 0x47c0128ab90926 0x111407f81210236 0x21455f8923080a) (w 0x2b1c46a8ab50366 0xf42f48ac3017e 0x1cc02c802b0002 0x8ac1f886f8810b)))))) (q (q (q (q (q (w 0x33c512863d1612 0x17b40a887611456 0x227402c88590056 0xf3c04a803d0fe2) (w 0x21400083cb079a 0x7442a880288183 0x3da0aac001079a 0x19a452b85090942)) (q (w 0x48440481550572 0x117c231835501fe 0x2541f9889307e2 0xac03983cb079a) (w 0x3de0008085079e 0x41e782930fe1 0x281c4044155807a 0x3dc44d8155147a))) (q (q (w 0x315c1f9867d011a 0x1cc01589c70182 0x227402c8859073a 0xf3c04a803d0fe2) (w 0x404283cb079a 0x8dc09088088183 0x163420486ed08fa 0x3bc39481551136)) (q (w 0x20b43f880950182 0xf442c887b113a 0xf2c03980590056 0x404283cd079e) (w 0x3be51e88068183 0x94060822f0472 0x3de149803d00b2 0x55600083bf0661)))) (q (q (q (w 0x16ec1f8858d12d9 0x55443b88070cb6 0x19dc46888b513ca 0x17a44f886710cea) (w 0x25940608001010a 0x55614980730056 0x63c0aa809b0fdd 0x29a20aac0c1007a)) (q (w 0x2f5c1da816901aa 0x196c1f983f108be 0x259462b8001007a 0x21dc0c887ea844f) (w 0xac01e8155044e 0x556060808500e6 0x220c44b8227041d 0xac01e81550fea))) (q (q (w 0x556060808500e6 0xf407b82390fdd 0x225207bc1550182 0x304149819101de) (w 0x3be01e8059004a 0x3dc07787eb1621 0x404283cb007a 0x554039802b12ca)) (q (w 0x1fd410780c081df 0x3de0778897007a 0x3dc0aac15111f5 0x220c32d83f30d06) (w 0x21462b800101de 0x3be039802b12ca 0x1d9c04280c70181 0xfcc3df815501de))))) (q (q (q (q (w 0x407788870cb6 0xac4b2808518ae 0xecc23240c180e6 0xac0608121018f) (w 0x306000808500e6 0x2594394840d0cb5 0xf2c1e780c112de 0xac0008073010a)) (q (w 0x2160678bca80e7 0x1fc43b088091136 0x8243af40c1807a 0x824510846081df) (w 0xf402c802501de 0x1fbc5d387de81df 0xefc01e816b01de 0x21445140ef8002))) (q (q (w 0x3bc3fb8767101e 0xf402c80250182 0x2a8c20783c6810b 0x2b0c015800107b2) (w 0x2b32060c059156a 0xa4456380c10136 0xf4204dc059017e 0x33c148809b009e)) (q (w 0x2fc09583390ffa 0xf402c80250926 0xc1c00d8bd6809f 0x252c49a409b8612) (w 0xf404b81270136 0x306039802b0002 0x30400083cf0109 0x29343cc404f809e)))) (q (q (q (w 0x16401e81450286 0x2da042c02b0242 0x11941c583751826 0x401e80850936) (w 0x166015812100b2 0x48402c8051018d 0x13e0158001009e 0x2a3456083931699)) (q (w 0x6cc093892308ba 0x2594039896f0002 0x166015804f08f2 0xf2c1e783cd0f51) (w 0x2594039896f0002 0x13c02c802b08f2 0xf42015c0730886 0xa540a6404f81a2))) (q (q (w 0x9446a83d10926 0x16601e80bf0672 0xac0938aa903d5 0x1ce55882db152a) (w 0x1ca042c2950449 0x1ce558843300a2 0x2b3205bc4a50055 0x25b412283f11546)) (q (w 0x2fc01589650002 0x1622060c8d5156a 0xc841f8845f0a22 0x25940608aaf157e) (w 0x16344688ab50056 0x289414f86710456 0xa5406785ed160a 0x1132060c8d5017e)))))))) (q (q (q (q (q (q (q (w 0x53c08a846506e2 0xce2063c02b0222 0x9424987fd0182 0xf40288073016e) (w 0x1cc02880b70256 0x2034381880a8183 0x228a068c5ed145a 0x3443fb880f1486)) (q (w 0x112c1c98aef038e 0x248c07f842b150e 0xac4b28001024e 0x30402c805100e6) (w 0x63c03b803d031e 0x287a02cc0c1007a 0x26344f980ff0f6e 0x17a40c782f10ce2))) (q (q (w 0x1d3411b87650bda 0x1d9c3a78763007a 0x14403980c100b2 0x28340e6803e80b3) (w 0xdec51680bd1592 0x2a3407f80f307b6 0x187c09389230876 0x33c1488b050cea)) (q (w 0x2fc4b280010bda 0x124c3cd8811107e 0x4ac21980c70732 0xce401284930ffa) (w 0x14401e80970866 0x13a01fc05900e6 0x12bc55a40778866 0x3062d9831d063e)))) (q (q (q (w 0xfc21980770255 0x7d4015403f80b2 0x2a7c01e8aa5052a 0x2fe41374059954e) (w 0xfc45518acd0a8e 0x118c55a812b11aa 0x4845358051016e 0xac01f800100b2)) (q (w 0x2a940428a9e80a3 0x166028803d154e 0x28c416681e302c9 0x24203bc02b007a) (w 0x2ad416683db03c2 0x1dc00980e1015a 0x4dc0a18145005a 0x29ac000849b08ea))) (q (q (w 0x2016c02b0242 0x29f203bc321069e 0x1dc0bf817d04a6 0xda4535803d029e) (w 0xfdc1f6802b0242 0x1dc212814280ef 0x2c2203bc12108c6 0x163c05f82950bda)) (q (w 0x4ac19c83d111aa 0x14402c802d00ee 0x26004802d807e 0x240908a6b054d) (w 0xac01f802d0182 0xb62a4802a8013 0x10d455840098012 0x14621a8008807f))))) (q (q (q (q (w 0x2b2c0388cd90c11 0x47c31881450a8e 0x240a8803d0bd2 0x16603980510056) (w 0x2f24478815f0c11 0x50c565807101fe 0x17a406a864114d2 0x20fc05f800902a2)) (q (w 0x9424987fd1022 0x1e7203bc051007a 0x94249807700b2 0x54434b803d00a2) (w 0x2c4202cc0730012 0x2ad402c812106d2 0xac03980511586 0x2601585490012))) (q (q (w 0x51a028c0c512d5 0x2a9c14881271426 0x2a942a583b7031a 0xac2a38955007a) (w 0x25541db818d00a2 0xac2f485470a96 0x146553803d154a 0x16600483270001)) (q (w 0x315201fc03f00a1 0xfc23c896f12ca 0x291a028c0090056 0x25bc4b28001131e) (w 0x1ce004802b08f2 0x152c5658cd91445 0x33c05f802b007a 0x248c09080250926)))) (q (q (q (w 0x14405f812b024e 0x25bc4b2803d0a8e 0x24015803f08f2 0x25bc4b28058804b) (w 0x94004803f08f2 0x145415581c8807b 0x3124090843708c6 0x11e40008153009e)) (q (w 0xac004853f007e 0x248c090804e80a3 0x11e44b7896500a2 0xf40958009007e) (w 0x7cc28b403d804a 0x25742f2857903ca 0xf7c4b8844b0726 0x27455f89231892))) (q (q (w 0x4039802502a2 0xfc23c896f12ca 0xd82000c0090056 0xf40a88435045a) (w 0x11e44b2896f0002 0xb40158009007e 0x17dc2f8889e8003 0x21345b4886e8013)) (q (w 0x308c43740259132 0xb647788668057 0x262c4df802508a2 0x451a40258002) (w 0x17c42f9889c807b 0x13e1f08708807f 0x1465b4894109cd 0x2cc202cc5f510dd)))))) (q (q (q (q (q (w 0x114a039c5ef0526 0x4391407786b2 0x24630985d2810b 0x2b60bf84b918d1) (w 0x2de38485471131 0x1afa004c0091149 0xd6458740bf8e1e 0x19d45fe86928183)) (q (w 0x17e414d82f10ce2 0x1e2443782e108d2 0x22943b380010056 0x221c21984350a6e) (w 0x13c2ff403d807a 0x212a063c8990d6a 0x42403b40d18bf2 0x17e43c38897098a))) (q (q (w 0x21b203bc0010562 0x63c17740d58bf2 0x3de00088ea81df 0x21da088c95b0b49) (w 0x13e42089db009e 0x122c01e82b10221 0x104c25d403d807a 0xac401e809b0223)) (q (w 0x17d42fc88a4807b 0x45648187088137 0x2872093c3e10a8a 0x17fa095cb190496) (w 0x201c2a086b5024e 0x49e04d84690ffa 0x4de2f788b301dd 0x1ad42a2812b117e)))) (q (q (q (w 0x102c21a81270a82 0x49e000809b007a 0x1b3c2ff84a10181 0x504042870d07c2) (w 0x1ff4403880f1012 0x409b40c18136 0x22fc0a0c09b026f 0xf240748a0a829b)) (q (w 0x153c0a6824b17d6 0x1264234803d0182 0x2143f8414d824e 0x293c61c82e31362) (w 0x854234809b026e 0x85409541558aa6 0x17fc1f0815482bf 0x49c060814d0d6a))) (q (q (w 0x502060c469007a 0x405f41279302 0x10ac21a80c0817f 0x23f403987de8183) (w 0xfe44b141418002 0x3a40a387190286 0x126401e880f0282 0x151c04d803d101a)) (q (w 0x340415741418182 0x49c0748c71028e 0x151c0a08beb086a 0x1ca060c4990182) (w 0x10ac0af87e9186e 0x21bc04d85410d6a 0x304436803d1002 0x30dc05140738002))))) (q (q (q (q (w 0x12344a38029042a 0x262c45980010136 0x11a4039802d0e2e 0x304437803d1002) (w 0x49e000859a80e7 0x21a42a5859b0051 0x123406080730a7e 0xfc00440738002)) (q (w 0xfe2a289028013 0x104c07483fb1899 0x1ce21980728183 0x2aaa0a0c9050cc5) (w 0x592075c1a301d6 0x23d45a9805f0226 0x1ff408a8806829b 0x22fc0278536822b))) (q (q (w 0x151408a807302be 0x1ad41f185ff07c2 0x11a401e85410136 0x24434241158866) (w 0x25340c6898b1276 0x4ac17287e90146 0x11a443685450f9a 0x2194400886f07c6)) (q (w 0x27da048c00100b2 0x10cc048412b821e 0xf42a086b5022a 0x45640185368123) (w 0x55643b808510f5 0x442582eb0fc9 0x5ae25c853682bf 0x57c05b81550a6d)))) (q (q (q (w 0x26c23488bf0d8a 0x5ac2ff83e10a9e 0x53205bc001090a 0x2dc0758b190b5a) (w 0x44c0b440b782d6 0xf405b811481d7 0x3aa05bc09100e6 0x10cc05b40eb822e)) (q (w 0x2dc4318536816f 0x21440440b780e6 0x11a43fe8807101e 0x53c65941138012) (w 0x225c5c78892822b 0x6a42ea85d30f5e 0x1c7c4c58709068a 0x2fc06383ab1752))) (q (q (w 0x2c644c0804f0146 0xb4c09a85ad18d2 0xf840048469059e 0x435a83e30bfe) (w 0x17fc1f08113022a 0x24405b86b507c6 0x30a2051c073007a 0x30dc46340bf821e)) (q (w 0x16b40168b190e1a 0x1ad408a800108d2 0x28c400886f0012 0x2dc0488073007a) (w 0x2460ef8164805b 0xb32016c4330059 0x152c01640918122 0x200c29b80728147))))))) (q (q (q (q (q (q (w 0x14fc01640b7807a 0x31e14986e2805b 0x231c338812b01dd 0x2dc45f80010012) (w 0x2603980a3005a 0x2412580ad0a6d 0x2621980b700e6 0x23e2016c8030b49)) (q (w 0x22039c4df018e 0x13a016c03d005a 0x13e43188830bf2 0x1692051c0011299) (w 0x1692027c469009e 0x13c00440ad8fd6 0x13c24c8980809f 0x634039404f805a))) (q (q (w 0x5f443988830c06 0x254c04a817f02f2 0x33bc2188483090e 0x151c29f854b0d8a) (w 0x2b40008009009e 0x13c2a588bf0012 0x1ce00088b8809f 0x1692027c433009d)) (q (w 0x113a056cb19097e 0x2de00083590e02 0x2405684b90b49 0x23d2016c02d009e) (w 0x33a2027cb5300be 0xb8c584405f85aa 0x6c57c878f1496 0x16042c68011002e)))) (q (q (q (w 0x167c41a8309060e 0xc1c3fd85050b02 0xb601e802d0612 0x114201ec0010831) (w 0x422740ad8002 0x3be000841e818f 0x106a089c0010841 0x422a41158002)) (q (w 0x4ae00083ac822f 0xea20a6c001075d 0x41d841558002 0x5ae00086aa82bf) (w 0x231a0c8c001152d 0x42f741b38002 0x796000837e839b 0x2c520f5c0010d89))) (q (q (w 0x421c41f58002 0x83e00083e88413 0x240210ac001126d 0x422942258002) (w 0x8b60008616844f 0x31420c4c0010311 0x4629422f8002 0x8e60008c808467)) (q (w 0x45a000c001066d 0x22cc176423f81fe 0x9362b18b7e848b 0x20c42fa88a30932) (w 0x72c5fb425190fe 0x83414b8ce284a7 0x22cc32782ed0416 0x2ef40af83e70d36))))) (q (q (q (q (w 0x98619485eb06b2 0x82c106829704a5 0x1a6c459864f05da 0x9840af8103020e) (w 0x2a64519886b06b2 0x27a40a7878505b2 0x1d8c194835f0446 0x10ec221885b03f2)) (q (w 0x159421985a90bca 0x20bc43e85eb0ace 0x14fc44a85431092 0x15143ec8541111a) (w 0x20c42fa88a3049a 0x15aa126c25110fe 0x2a32129caa31882 0x93421d825307de))) (q (q (w 0x20c42fa88a304a2 0xc24602424d90fe 0x167c29a832104a3 0x3ba130c96f169a) (w 0x22dc2c0426f9652 0xa4e2fa885e84e7 0x33c13a8cdf0299 0x21043f5807b0652)) (q (w 0x1cec43988530eb6 0x17ac1df83dd1546 0x15ac1c7890c84eb 0x25c54682a90376) (w 0x171c12f84fb04ea 0x150c1158443051a 0x17d43fb40978866 0xa562fa876684eb)))) (q (q (q (w 0xf214fc5f51121 0x17d463742a79396 0x9d414f818d054e 0x25c2e484dd0526) (w 0x62a04bc5430866 0x203c01e86a70c2a 0xa4c2fa889918de 0x151401480971632)) (q (w 0x2d42a085430a7e 0x22dc2c187330456 0x10cc128827307c2 0x221a04bc43f04c2) (w 0x17d441c42518bea 0xa9e1ac8a2684e7 0x33c0c6897d01dd 0x28a40c542a98bd6))) (q (q (w 0x2cbc01e418b91fe 0x192c4b980ff0056 0x1ffc407820b0c92 0x3b2015c8990bd6) (w 0x9c465b8bb51896 0x342c0158af915da 0x17d463782a90fee 0x9c614f82930d6a)) (q (w 0x17d4426807b0e8d 0x29c40a78271055f 0x29c40a98295097e 0x15140148273151a) (w 0x110c21985410a86 0x168425f843f04c2 0xa629f80970b8a 0x44a04bc5f51099)))))) (q (q (q (q (q (w 0x10ec014426187c2 0x326413a4029849a 0x7ac14f82a90056 0x162a138c5f50bd6) (w 0x51c3a3881f0442 0x17d4138807100f6 0xca42f581eb04a2 0x17142b5829f012e)) (q (w 0x151439985a10b82 0xa4c2a1853f116e 0x2ea414a83970a82 0x10fc24c8443151a) (w 0x9cc014824d0876 0x150c004422184a2 0x93401482730442 0x2421d8aa28013))) (q (q (w 0x944173825104e6 0x1cca004c02904e6 0x167c2418479116e 0x93401480090866) (w 0xd641d388568053 0x13cc18184da8443 0x4945e8821a84e3 0x4745d2427583be)) (q (w 0xa7e2fc8000852b 0xb9407b42b78536 0xb6e09387d8859f 0x2ec2173c71d14a1) (w 0xf8416042eb996e 0x2ae12480aa85df 0xbc623c847b01d9 0xbd609180af1865)))) (q (q (q (w 0xc0e2bb8977022d 0x58a18ac46f1435 0xa24143819f0492 0xc9e46b855c8633) (w 0x86a19bc47b05bd 0x4d42324339979e 0x1ad46588d1505be 0x31a1a3cb530496)) (q (w 0xad21a5c69f137e 0x53c16f84790676 0xd3e348812a8677 0xd7e35a8b1b068d) (w 0x15dc2b882590ca1 0x250c0b3436185c2 0x34340f982cd0492 0x14ec51943698242))) (q (q (w 0x2a421b6c47915ea 0x3b21b8ca9b12fe 0xdd61248cc31696 0x16ea1bbc3590125) (w 0x1524517437f8b1e 0xbac1444387877a 0x1142a888bf05d7 0x18ba1c8c0e70232)) (q (w 0xbaa1cac1ef04b2 0x2ab2175c0e70232 0xe5e1e2855d139e 0x69a1ccc97b1301) (w 0x69e5e68bcf02ea 0x1ca1d3cb4f11b5 0xf9408b407387ca 0xeae5b581128753))))) (q (q (q (q (w 0xeb60208b2d0f41 0x2a341e9814f0c09 0x10b4128809b04e6 0xec62a1842c875f) (w 0x3fc0388ae1055d 0xd641f28bbd051e 0x2244637889900b2 0x150429f8ac103d6)) (q (w 0x94413985eb0a8a 0xa4c21680090ada 0xec404b809b0866 0xed654c8a328767) (w 0xabc147802b00b2 0x17ac2a281eb0cba 0xebc21d80090ada 0x10fc2ce8355012e))) (q (q (w 0xecc2a08c6f1122 0x10b41288273151a 0xec404d84330526 0xcf2004c42d0a7e) (w 0x17d4004402b9816 0x10cc2a18cee8013 0x25e2fc880c80b3 0x25204dc5f91141)) (q (w 0x17ec44d40958bf6 0x2022139c25d04a3 0x89e2fd8869044e 0x21a43c181091011) (w 0x62113c5fb044e 0xb5416542938bf6 0xebe21f8cee855f 0x17e444b43b18a86)))) (q (q (q (w 0xede2fc8c8a8767 0x33bc23c896f1519 0x2418283650a86 0xb64131858286cb) (w 0x4cc29c890d00c2 0x2d142cf80d312ba 0x196c21b8321093e 0x10ec232896512de)) (q (w 0xec402c8cef08f2 0x1862a183650012 0xba21b2c3cb0129 0x1c433583bd1652) (w 0x1e0c084864b0572 0x224c4048645029e 0x8ac04c87f08213 0x28542678577031a))) (q (q (w 0xd4351869f11ae 0x222c191803b16ea 0x123a01ac85907ca 0x30c11587f1019e) (w 0x4f40448d110cc6 0x42401a83bd011a 0x7ac12e82510946 0x222c2a886b51126)) (q (w 0x21a43b0854d0a92 0x121c5bf85fb10b2 0xd9404a831d0622 0x150c677843b0886) (w 0xec402c80090bd6 0x72c197403580c2 0xbb42848299052e 0x1bdc37988b314ae))))))))) (q (q (q (q (q (q (q (q (w 0xf9425186f10ae2 0x21a43b0888b1126 0x17ac2fd88590f66 0xe3c1c685df0b1a) (w 0x97404a825106f6 0x33bc35a843b0886 0x15442a1854903d6 0x16400485cb0bd6)) (q (w 0xd41aa80610762 0xee2fd8808806b 0x21a202cc5fb0f05 0x153401a40618bf6) (w 0x2262fd8760806b 0x94204cc5fb10b1 0x45a061cb4d07ca 0x18c1fe410987d6))) (q (q (w 0x2a341d941cb83d2 0x2a3406841e99052 0x26a15cc0351026 0x2094546409b849a) (w 0x20d2126c5f9111e 0xc4c2b142e98bf2 0x206a189c009063e 0x1504126837112ca)) (q (w 0x6c40b801d00f6 0xae45518011002e 0x15140f583dd077e 0x17e41e984af0bd6) (w 0x25bc004401d892e 0x26c189801c86cb 0x158a00ec49706ca 0x742b6802905d2)))) (q (q (q (w 0x76004849706ca 0x1fd2189c8b71765 0xd962fc8765019e 0x243c1c6c5410499) (w 0x7a415c86dd0a32 0x10ac4e283130136 0xc7c29f8c6701aa 0xd4205831b080a)) (q (w 0x1042189c43b0012 0x11a406343b188f2 0x1a7c28c89bf0dba 0xd64548890f07ca) (w 0x9344e283b101aa 0xd40688009150e 0xeda126c3b305d2 0xee60bf817902fa))) (q (q (w 0x1fd21ddc48712d1 0x150412643bd8bf2 0x241dc83bb0a7e 0x3242126c09b0626) (w 0x295c0f584cf040e 0x128c351854511ae 0xd64548828f0652 0x205c2a0881b0a56)) (q (w 0xae454681e90022 0x934219809b0bd6 0x31c4e08a90840f 0x11a41ac83e510e6) (w 0x214c43b88630a82 0xec4103884112de 0x26c18980350012 0xbb2103c24d0866))))) (q (q (q (q (w 0x1d743f682b98522 0x1d7c15c87ee8763 0x8ac3cb83b10946 0x22cc50a85710aea) (w 0xae62f586a70d3e 0x6d406782890fc9 0xec60628cd70eaa 0x6d406782890fd9)) (q (w 0xec45488ce10eba 0xf9415c8239018a 0x248215cc545006a 0x6362f58291031a) (w 0x140c14b81ef065d 0x193c52b82ed0416 0x15cc37b86f31166 0x6343f387970456))) (q (q (w 0xd640d484a300f6 0x75c39b88570f3e 0x20ec1d6875710aa 0xd400485cb0572) (w 0x17ac2a281eb0aaa 0x128c65e869e83af 0x20f44278867045e 0x2a6415f80c515ee)) (q (w 0x1c7c0da868d0512 0x7e418e87970456 0x1a1c15487e8836b 0x2a2c16c42b98eb2) (w 0xae41d6c3b5065f 0x75c0da85eb03d6 0x94c221837b03f2 0x171418e83110b82)))) (q (q (q (w 0x742a28b010b1a 0x14d42438a590bca 0x10cc10380090a82 0xd4189809b049a) (w 0x81c24383290cba 0x19843fe42b98012 0x1d543f28291076a 0x7ac01a883d108a)) (q (w 0xed442743b18bd6 0xae41d843bb8082 0x75c1dd8035036a 0x15042c685c503f2) (w 0x1704129809b06f6 0x29642f285451602 0x121c18e83110a6a 0x10cc2218009040e))) (q (q (w 0x21920dac313049a 0x7e40eb81b5075a 0x16342e085c504a6 0x2c0452c85e50a8a) (w 0xdec2a084870a6a 0x24103831d0622 0x10cc04d8313003a 0x26e29f824d0886)) (q (w 0x24ec2de820f0fe9 0x19d417641b5916a 0x242ef858d036a 0x15b4014818f0bd6) (w 0x18c1cd41b58136 0x3fc33182cd00ae 0x8ac2c583e1022e 0xc8426e86a1036a)))))) (q (q (q (q (q (w 0xd406883590d6a 0xcbc0dc81c315da 0xee417483130a8a 0xd4426084f902ea) (w 0x15b401483b314b2 0x2404d85e5003a 0x15c33c82ec80af 0x29641978aed031e)) (q (w 0x6e40e181750bca 0xd4400e84c109f2 0x2404d856d0052 0x4cc16c40578bd6) (w 0x3545ee8267057e 0x127c189844500ae 0x242f28a59003a 0x130427c81750d6a))) (q (q (w 0xd4404d856d0052 0x15e00e849f02a2 0x1504099c5f9111d 0x26c2b6802900ae) (w 0x8ac0c5809680af 0x17ac0f587971932 0x6340a887648317 0x17e44dc818b077a)) (q (w 0x7ac1db82230376 0x15042a281f90266 0x29642f280570ad6 0x127c00480350bd6) (w 0x15b401483b3003a 0xca4154401d8136 0xef401a80d1071a 0xba41dc8a87138a)))) (q (q (q (w 0x15e04d856d0052 0x62e01a865d1371 0xee458880570ec9 0x15b4014818b05d2) (w 0x243406a40578136 0x57c04b835506b2 0x1a8c327893311fe 0x63601a80d10d4e)) (q (w 0x2c0c04b82a701a9 0x63401e83e115f2 0x150445b81330652 0xd4068818b00ae) (w 0x2a1c4e285190766 0xee4004801d0a6a 0x26c2b6802905d2 0x15142fc85eb03d6))) (q (q (w 0x1c6c5b4401d8a7e 0x1a7c49989bf02be 0x34419483590d46 0x1dc04b4057806a) (w 0x3bc1f0836515f2 0xca42a28057007a 0x27142a086b50266 0x110429f80d503d2)) (q (w 0x121c24585a50932 0x74234895308f2 0xa406882e90772 0xd4004809b0ada) (w 0xe4c06180b6803b 0x121c2198099077e 0xebc677843b012a 0x15ea014c009003a))))) (q (q (q (q (w 0x31c1f085851272 0x1b6436b88b30d42 0x146425086b50a06 0x17ac5a6859f04ba) (w 0x10ec04a84870866 0x2400e83af19de 0x15e1ac844709fe 0xb540ca81a90525)) (q (w 0x71c30382cb0c6e 0x1c4106820b02b6 0x17ac07f81070292 0x3c417640778012) (w 0x110c04485eb025a 0x2cb403b801d19de 0xebc21d8095090e 0x189c32788b30012))) (q (q (w 0x33c06480c50d66 0x31c356897316e6 0x264221808907ca 0x1de00e8cef0866) (w 0x1dc01d81d1044d 0x25cc1958b871522 0x31c35786ad1266 0x16402b825107ca)) (q (w 0x33bc2198099029e 0x15e00e8359088e 0xa403d85fb0e81 0x121c02b849f07aa) (w 0xebc677843b012a 0x222a014c009003a 0x2a4402bc5fb0a9e 0xf9406386ad12e6)))) (q (q (q (w 0x33bc219809904a2 0x32bc12e4077803a 0xa40f58077012f 0x33bc21d84330bd6) (w 0x111c27f8009003a 0x10cc04b402986b2 0x2400e8cef0876 0x222a03bc44709fe)) (q (w 0x29c0ea40978bf6 0x142415981ef0046 0x243c267804b091e 0x222c10484a30652) (w 0x295c46b89331056 0x26fc08b8a150d46 0xd641f281150d3e 0xd42a785fb0047))) (q (q (w 0x26403b8251040a 0x12e00e8cef0866 0xa3c38580711a25 0x12c06280570137) (w 0x10cc04c807704a2 0x12e1ac801d19de 0x15e0a983db093d 0xb5465182a51991)) (q (w 0x136a03bc2cb059a 0x68c48a83230b8e 0x5b408c811d177a 0x71c322807701fe) (w 0x1de2b6829d07ca 0x26fc02c867f022d 0xefc1e186471516 0xdec2f582150416))))))) (q (q (q (q (q (q (w 0xebc04a8009090e 0x1ec00e8cef0876 0x21e43f8874100ee 0x15c2fd87b31056) (w 0x31406480cd019e 0xc4418e84430112 0xebc21d8095090e 0xa41ac84ff0012)) (q (w 0xf942f5804b03d6 0x7467784330132 0x13cc58f80f280ef 0x164149858d0252) (w 0x8ac16b82d50aea 0x110c04482cd0596 0x1a7c50a86a70c46 0x3fc2198099022a))) (q (q (w 0x10ec04a8487165a 0x2400e83af19de 0xa40e381d10076 0x45c2f5804b03d6) (w 0x1dc08a869f137e 0x33bc219809907ca 0x1d02014c359003a 0xa42fd8057013e)) (q (w 0x1dc08a86a70c9e 0xc74219809907ca 0x10ec04a84870622 0x2400e83af19de) (w 0xa62f5804b03d6 0xbb414684d10b91 0x33bc004859f0bd6 0x140c36c88b3003a)))) (q (q (q (w 0x2d3412e85190942 0x121c219802904a2 0xebc677843b012a 0xd642238009003a) (w 0x1ec14782728053 0x25c2fd80570e82 0x12c0f580290d6a 0x2642f5844706b2)) (q (w 0x121c188831d0866 0xebc677843b012a 0xa627f8009003a 0x119401d80ff0c95) (w 0x2540048487121a 0x74677843b075e 0x1b6c19585fc8097 0x19345d589730d32))) (q (q (w 0x7b408081050c92 0x192c51388ff042a 0x17ac01d864505b2 0x10cc04c80090b96) (w 0x20ac3d984ff19de 0x17941da801d00b2 0xe3c5458b4d14b2 0x1ec02583550716)) (q (w 0x18427f8433040a 0x121c02b87410052 0x25418e83110012 0x74677843b075e) (w 0xac05a8bc48097 0x4841c78b4d067a 0xf2015c90d1466 0x8dc25340598ab2))))) (q (q (q (q (w 0x86c3f881830522 0x3fc08d813d190e 0x128c02c83e115ee 0x7e42a780970652) (w 0xb642c685c503e6 0x29642ef85e504a2 0xe3c5bf8a8b169a 0x110c04480990716)) (q (w 0xec1b38311063a 0x17ec02581eb0056 0x121c01480610bd6 0x10cc21d83af012a) (w 0xee00e800919de 0x167c1c182631711 0xac01d84370902 0x10cc2f5804b03d6))) (q (q (w 0x10ec04a84870622 0xa403083af19de 0xa62fd8009003a 0xae01a85fb108d) (w 0x60c11582850fe1 0xbb410685750522 0x1a7c459864f142a 0xd62fd85eb0d4e)) (q (w 0xd45488547012d 0x15c0f5874100f6 0x171403083e50a96 0x177c1288a5f0b1a) (w 0x17ec4498531169a 0x22421980990bd6 0x121c188831d0886 0xebc677843b012a)))) (q (q (q (w 0x7401580290012 0x7612286d88013 0x1252014c1cb03cd 0xa34000402b823a) (w 0x2400040358012 0x12e1f281128077 0x7aa02cc00901ed 0x3945834061917e)) (q (w 0xb8c02c4077801a 0x25600489a08113 0x44a04bc46f0459 0x245b740999652) (w 0x29e5948094813f 0x4aa05bc009132d 0x61c41840c38442 0x5ac42f40cd902e))) (q (q (w 0x3463ba869a819f 0x3da06acb3d0511 0x1792078c00918ba 0x40624f83bf14ca) (w 0x27604e844112a5 0x9e2082cb8109dd 0x8d459c8a050a5a 0xb2413c82c6820f)) (q (w 0x116405981fc8253 0x18b4094412d880e 0x91c0bd853f116e 0xb844c087de8267) (w 0x17dc51f87ec827b 0x54409e418b8fea 0xbdc14c8064831b 0x9bc4d0406588de)))))) (q (q (q (q (q (w 0x230437b41958652 0x72e1a6803c836b 0x67c416816d1729 0xb4416a801883af) (w 0xa1a0ebc19703ae 0x21ec651801904ca 0x67c0b641e7832e 0x7b60b5889e83d3)) (q (w 0xca423783e506ed 0x1c41b4884710d2 0x1b940a4899110b2 0x226c2a5889303da) (w 0xb4c3c181e9157a 0x67c41681e703e6 0x75c44f81a11116 0x67c4168b948343))) (q (q (w 0x6860cf816d0342 0x86c0ebcb3518f1 0x68400c81f903e6 0x2f1a00cc265135a) (w 0x75e4d681a103ae 0xa2a04dc3590135 0x68400c81d7057a 0xc0a00cc1a10512)) (q (w 0x3fc44983590946 0x5242a588471116 0x19f404585510a9e 0xf944d6822b0492) (w 0x216400c834110d2 0x684555889b0dca 0x19f200cc1a10516 0x26b412482c3183a)))) (q (q (q (w 0x3dc0d080190516 0x5b426b40198012 0x6406f80e50cfa 0x68600c827d02db) (w 0x75e1fe836b0675 0x86c01181f910d2 0x305c42c80870c62 0x152c423889301d2)) (q (w 0x81441685510a9e 0x90405581a1018a 0x226c15f80190502 0x321a011c16d0496) (w 0x20b40558023141e 0x2db2011c1a10032 0x64416802303be 0x2dd41f2834a8033))) (q (q (w 0x5b635485088047 0xbf41808503104d 0x79e1a7855e8343 0x4c09186df1865) (w 0xb5c08782ca8247 0x7b60f18a0e83d3 0x90412584ab1715 0x7f613e85450a9e)) (q (w 0x25cc5358b730f49 0x19bc0b380c50146 0x24606824b0492 0x153c5f1868e840f) (w 0x11a408042098a96 0x5ac37080731072 0x3fc4d482bf0276 0x59c1cf82070366))))) (q (q (q (q (w 0x92c124866f181a 0xe7c0ca41018012 0x20b42a086590012 0x30340b380c50202) (w 0xe7c4cb41018492 0x8ac1f28577142a 0x206c4d484668277 0x1a3c25180090276)) (q (w 0x204c2a685490cb2 0xc1c125866f0202 0x30341248167060a 0xf941d585768203) (w 0x19641948bad0f4a 0x314115854f0412 0x30340b38305060e 0x92433785510f3a))) (q (q (w 0x40607281010496 0x2114421823d1075 0x12a09dc83d1092 0xb54610404b8652) (w 0x3c4a987a902d7 0x4406584f309e2 0x5ae243816a8367 0x10c29a83d70ad5)) (q (w 0x7141a980fb0a5e 0x21ac0e988668087 0x1f4c60387cc81f7 0x7163ec87cb0faa) (w 0x74e39e81950e6d 0x33c0ca89d30229 0x28c4b989ef0276 0x313c2a181c505ca)))) (q (q (q (w 0x10ec00480170642 0x72408e80c50456 0x3a42a284f50492 0x27845c581010a7e) (w 0x92c13e8241020a 0x2416781c4819f 0x32c29f8a33020b 0x7a45728543084e)) (q (w 0x7a607480c50596 0x4ea0e9c07b03a5 0x193c10581d30a86 0xb9405181cd13de) (w 0x78c2a08d0d038a 0x88c0f481c7057a 0x242e480430a76 0x33c015817509ee))) (q (q (w 0x27842a280e9023a 0x314124824b0456 0x5c005828104fa 0x3a408240438202) (w 0x8ac12580c50aa2 0x2417289a0819f 0x33e2a680ce820b 0x2dcc0e9ca7b15cd)) (q (w 0x223443288430e7a 0x1324251873e83d3 0x1a8c4f288d715ce 0x2112103c22f0652) (w 0x81e103883d180e 0x21ac3a181d30471 0x74e0f482071092 0x1cdc2518a0115cd)))))))) (q (q (q (q (q (w 0x216c42b88551076 0x147c317420983a6 0xbdc2af8c91052e 0x1bcc45989e514ae) (w 0x128c1e285730dee 0x215441d884f0e6e 0x243ab885b10ae 0x15d41f280fa8417)) (q (w 0x8e4117883c81f7 0x3ee07d86f51652 0x329c11c897f0d8d 0x3ec44a884910d6) (w 0x274c65d8b7281f7 0x82c07d888d10ca 0x81400c82090966 0xac06581a90aa6))) (q (q (w 0x17245c580d50b1a 0x47457180490562 0x7a444540d593c2 0x6fc01581fc81f7) (w 0x40414081df0436 0x74a0d4c27d13c2 0x3a406b80d509ba 0x47457182410502)) (q (w 0x9f402180cf0202 0x6fe115824b018a 0x1f5c42382e50329 0x3ec00481bf0032) (w 0x3a406b80d509ba 0x47457182410502 0x9f402180cf0202 0x3ee115824b018a)))) (q (q (q (w 0xc520cac2db1135 0x1f343ee876d078a 0x6fe093872b0faa 0x74e00482cf0fad) (w 0x74c0df81270f91 0xac38f81db196a 0x2c07d82710a9e 0x278408e8ae3053a)) (q (w 0x40402180e9019e 0x92c120827d0502 0x1ec0d487ca81f7 0x1b844de812b00e2) (w 0x1cdc1ac8ae7078a 0x215c42c883b109e 0x2b8c06a84dd01f6 0x904125822b019e))) (q (q (w 0x10c140827d018a 0x40408e80d701d2 0x158457f8574819f 0x1a8c34f89e5142a) (w 0x151c3e983290226 0xf94004872b078a 0x1f342a48ae30f92 0x49c08e87d90f96)) (q (w 0x8ac067854b03a6 0x10c13e80c50496 0x28ca067c10101d2 0x2e2c0e484f1081e) (w 0x278464682710056 0xa0413e82410492 0xa7402180170016 0xdbc1fe811d1a1e))))) (q (q (w 0x404067824b01d2 0x9d40fc833a81ab 0x5141b7836b01aa 0x343c686894307fa) (w 0x92c074811d019e 0x40400582410492 0xf140a640438086 0x6dc5028230819f)) (w 0x9ac0cd828a81ab 0x1f0c16882d5057e 0xfb85c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8590442552),(4,129),(7,1026919682631073927),(10,1026919682631073931),(12,1080966727188471920),(14,24361025592),(17,4243165518152533098566),(18,8458388799046729633446774136520730),(19,62870636630567371377090700),(20,73148646149317538956542123),(21,9335079424828693086347),(22,1094496220117393614),(25,68915671629080378624761991),(26,1515582),(27,69521167673662056447795350),(29,507960),(30,188022327492678),(31,16174759999),(32,14362820694),(33,1121499123834839191),(34,14429921343),(37,103367400792108542871592982),(39,1094478076094898315),(40,37783101309053563839307802),(42,111230030769542853118722102),(43,1026941675548197009),(44,62),(47,9335147005211651268781),(48,12215238702),(50,29233199626681592791980712730929811912669628866566),(52,10478165015062468829203),(53,16242229475),(57,38689869393186286123597850),(59,1089973376687325319),(66,316950433158366403938015133775),(68,55),(72,58639802135330033620893830),(73,227808473316528056540720521230),(74,3506238),(75,1032515441575166157706720682010),(76,1932092074401251350),(77,45338961468627338333446223),(78,1139536063070675089),(79,522480785270915134),(80,38690090808164962095530022),(81,28186771518),(83,2809918),(84,66498742218954119836795020),(85,842273747041968275),(86,1558296054712647706),(91,3407934),(95,968376735967191175),(96,8966085996559346057350),(97,827014676889547573699134742542),(99,1558296054712647754),(101,1089998668676251814),(102,599227663740280148988833284146),(103,12322933991431280402446),(104,22482518078),(105,1139547611231649980),(106,68915671633577930871070874),(113,69521167570066619963170950),(117,1022419930287661190),(118,9298001285247925452954),(119,188022327394326),(120,14362787926),(123,1048638),(124,12416393279),(125,5131917626373498903449916785811502),(126,968375636791197857),(130,3506223),(131,76473450263543670596026540),(132,12765664862996902658067),(136,14430003383),(137,1540278906820018198),(138,188022327492630),(139,1558295504352788506),(145,8634062628076712738963),(147,925743),(148,8633923006042299809964),(150,121510397894811),(151,1099011914909573335),(152,918844286824349742),(153,1094507213153018030),(155,1116992773347606590),(156,1053937981860438159),(157,7505090787060779112545627602010162),(158,100066296062006),(160,601709588411321238805166506118),(165,100615851294873),(166,1504246261309030414),(170,1504246261309063238),(171,4722888963653842223154),(172,80273610948643),(175,1504245711217672206),(177,873790146729820294),(178,873792345753075846),(179,873796743799586950),(180,124804368777350),(181,139101979762861),(182,4722848421910810181674),(183,873791246241448070),(184,873793445264703622),(185,873797843311214726),(192,1026919682631073959),(194,76171477315281164491440278),(195,38689906390257224972222514),(196,188022327369750),(197,113648177664763679797084214),(198,100065826299958),(199,136351656902713),(200,38690238400125904376971338),(201,10846928735012546469894),(202,133057014513778),(208,199027308986435),(210,74055635513298410416554126),(211,5111635216467800335646038409986182),(217,2821383229065592312338221703088757327256666247),(218,24898437176),(224,900821640501395593),(226,4908922549543368172687183636185110),(229,56826525286096902824425371630515077126),(230,28992077886),(231,10537320590),(234,163425616307353245215308726278),(235,22107888672594417707936474861053789965354741678219),(242,1504253408134668358),(243,38689795678261537472593934),(245,11677450286),(246,129205234262155),(248,4612194984015327518737),(250,32342381650910976496189482),(259,2609500284231291589024867224210802459372044310),(274,12483674158),(276,95667712679960),(279,103371644061172647355605014),(280,1026919682631098536),(281,188030850195478),(285,11289668611578937106450),(286,111829881547431942942285874),(287,1558330689328922698),(298,1117027414004367540),(299,76473745650164369345388712),(301,9335151500564874297500),(302,76473745663672971553325268),(304,1540347076876484630),(308,69521130771167260737388678),(309,810743601982406702),(315,1139544311555612853),(330,129205167079563),(335,8120680504),(341,950362337122140307),(342,4612231017210325475353),(343,1139513521673158810),(346,8634067138824709456011),(347,8120680473),(349,1035945575865450695),(352,1099011913835569335),(354,810743601982406719),(366,34760011924705551143452694),(371,8486326530506415587471),(373,64986662715332833068671111),(375,1099011912292032595),(376,8154447271714434203802),(378,70730241049204429214081162),(391,14499591248083033849922),(396,58639802162356030840946826),(402,1089990970819895442),(403,15680277460337350688838),(406,73148720008353628869181578),(408,1657393389933256784),(411,9298154429076471185580),(412,623978908149531051570102501518),(414,1089988771796639890),(415,136355885244595),(416,120409141239978),(417,1121521666306564300),(419,22199165617246654666786440789149271699044072308875),(431,2709859084136554524754204197858163360646971531),(432,503637012723911955489638223225871143288850),(433,316947410622388883936128917566),(435,120960977576075),(438,76473487301162949479456914),(439,8929210537655454359691),(440,34760417753075173156315150),(441,9335169527061702738093),(442,41874617117732847225589548075828985990),(444,1053962173398212746),(447,13872528072909484089400),(451,8154397743114857177230),(452,126941195970631135958482956),(456,64987400598594485302124607),(458,2373311824781095194888908734529546),(459,2454451368833296762613055762251793),(460,118210050654271),(463,783706608773414975),(464,846824135369770964982606520366),(465,3449191),(466,103916131229862),(467,626472924476817994562208809111),(468,12765664862997775466522),(480,4612208498113751154751),(512,1080994218401956012),(520,599233709292125307270466224332),(522,8929061902373466005673),(539,8929215044004330766538),(542,130872972157224902868721678),(583,4243192539750297124886),(605,13087727702),(614,968389380350853254),(619,842270998598467723),(630,13282196226605859799080),(638,113809252540462),(647,8634098644228005576842),(659,13208332681419566997542),(670,136355885498548),(686,13208413754460270772294),(692,130307833077937),(721,9335147007963584700620),(725,1859759),(727,544999334170427495),(750,120409074057386),(768,14499438098204019736582),(776,1139540461855793340),(780,284758551601733291994249576486),(781,3318031),(784,15436898511),(785,3547417),(787,3547421),(788,14499591230488700059682),(792,96218006110347),(794,3285287),(796,3350823),(797,3219763),(800,96218006102151),(801,80273610948675),(809,80273610948709),(811,891813343278465159),(812,1035908187906162790),(813,1026937277300465858),(817,8633918497494601515146),(822,1711436585998639196),(823,1089951383434608754),(832,702641815480746012),(833,1116972981198831736),(839,1053922586415644778),(840,3023183),(844,3514703),(848,3514715),(850,2028466290842674116885172300431366),(858,15705358563),(864,3023207),(871,3383659),(872,118211594215559),(874,2974043),(882,968376736504209471),(884,133603012305043),(887,35063091988392191936053318),(893,990912328303599755),(901,34760417753075173089165338),(911,1026919683100868776),(912,133602676686911),(916,9335151511563212128460),(932,684627416971264024),(949,118207634554904),(951,100066027626524),(967,819735405792378934),(968,837749804301860922),(970,1117010369560813720),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(979,124806851911818),(984,8965959893569615552647),(991,1134987379708313724),(1039,14631461015),(1107,196819561537603),(1109,3383655),(1112,103366643605651),(1113,3547457),(1114,3449209),(1115,1974499),(1117,3088753),(1119,12215238719),(1121,1040449725516931207),(1126,4464621029225151119385),(1127,9335151511563211866284),(1129,103366643761299),(1131,3481959),(1132,19109822912278910582534009236425588762),(1133,9335174031210079535255),(1134,76473745663680668939780263),(1136,824254399454986286),(1138,5111783787408652625982233968566452),(1139,73450766883216111613165715),(1146,1094478076094898346),(1150,12483739711),(1153,12483674175),(1155,11745280145),(1156,1139547611231781052),(1157,118209782169742),(1158,120960977551547),(1159,34760602292582301121044559),(1162,8523269561548874596490),(1163,10738180177),(1164,14429659278),(1165,139104596893867),(1166,8929066404873044705419),(1167,8929206034605582499975),(1170,100616052523143),(1171,963850593868234838),(1173,100065357193279),(1175,21475885115),(1177,3481935),(1192,968376736571383955),(1193,1139536064882999490),(1207,16980418780),(1209,3449175),(1210,3383639),(1213,118209782218815),(1216,102816552321087),(1219,1040432131183337622),(1221,3416445),(1226,16980418748),(1228,837768498281513018),(1229,12550611091),(1230,133606032556210),(1233,120409073827982),(1234,78624410157102),(1235,8486321992267675230262),(1236,102814740168794),(1237,96217603424395),(1238,102816082477195),(1239,14430003350),(1240,138550679928895),(1241,56523739179596072250032191),(1243,1139547611231699122),(1246,3383631),(1247,3416411),(1248,2842967),(1249,4243165518152533065754),(1252,2941271),(1254,2744641),(1255,2941263),(1256,990912328639307915),(1257,8929260079443331440723),(1258,13208413754460270542886),(1259,783706608773414958),(1262,1035923583082487942),(1265,102816686727315),(1266,3481969),(1267,8633859902864313901102),(1269,1089990971020664967),(1271,3449203),(1274,69521352181640139468365958),(1279,69520134534379144305860742),(1281,299615645461887275586459992086),(1282,102816753819802),(1286,381132867843024945416319464148066944294922),(1290,3416435),(1304,1089975025887764626),(1305,120960977617083),(1308,10334953487),(1312,118209782366271),(1316,28455206974),(1319,12214452287),(1320,8486326530506415587462),(1321,9335169527061367193780),(1323,3481963),(1325,76473708765686722736128212),(1326,100615448510488),(1328,3416427),(1329,101167351988371),(1332,10268885134),(1335,126456051843135),(1338,7158178974346951868550),(1340,1711436585461702748),(1344,8412710711340798935190),(1345,936862535503896711),(1346,21475762238),(1347,125358755643586),(1350,136904500150466),(1351,136351858401432),(1352,12618090917005437362255),(1357,12322888959833724805134),(1361,1085492868750647490),(1365,1094477526070509718),(1366,12322906976431257542726),(1369,599233709255209296722970951818),(1371,9187577558973266985127),(1374,1094477526070542490),(1384,873797845257437327),(1388,13577380161131920351249),(1394,1103503417425625244),(1395,1657386792259280913),(1398,1094477526137757862),(1399,1090000867967975594),(1400,76471531802160004332847150),(1403,120410617782426),(1404,1094498968359362743),(1405,101167352160403),(1411,8929061901822569136274),(1413,120409141239986),(1414,118209178165311),(1415,13356005721448725102666),(1419,134702725243050),(1420,1099011914909311159),(1424,116010826260627),(1425,8966176068551893532811),(1426,1139539913106481325),(1427,113809789468811),(1428,3514711),(1434,842273746773524627),(1435,117109666349102),(1437,819754099772031039),(1440,8486331036855090659496),(1441,1094498968963309715),(1443,139104597278893),(1445,103916131229846),(1446,1139547611231781084),(1448,1139544862318100653),(1449,1094478076094898330),(1450,73450729886136926427529384),(1454,626472622208501129054197973186),(1456,1338782651207984607975840436797446),(1459,133055538421906),(1460,12765628834750780792858),(1461,3039575),(1462,873798944500670602),(1464,626472622208523650349258932396),(1465,1540294300586926102),(1467,100616052621459),(1468,27808651550416138681237526),(1471,9335174022962534170784),(1473,2974031),(1476,1099011912761753775),(1478,100616052613262),(1481,116009685147786),(1482,58639839069354977142194310),(1483,10537353366),(1485,13577380161132188786705),(1486,1058448728716075162),(1487,22482518072),(1488,175930451370009),(1494,120410617757883),(1495,102816485294234),(1496,599227965676834873488524402834),(1498,119861130453138),(1500,10537353358),(1501,12550643854),(1503,842273196279382070),(1506,842270998598467727),(1507,833262149740863630),(1510,1135011021960085660),(1511,1135011021960126620),(1512,6899906535768877908119),(1514,873796744135131270),(1516,4908912641489139218137072927146134),(1522,113811735707783),(1526,118209849516192),(1527,986406528176316550),(1528,73148092724462484783751307),(1535,1058470170803388525),(1542,100615448510550),(1545,963870386017198219),(1547,873799495061913738),(1548,100616455323795),(1555,102266326351930),(1556,118209245298823),(1557,96217066496016),(1558,8043618171438351753274),(1559,100066363170832),(1561,8634062630277010899082),(1562,100065222320144),(1563,119858981978175),(1564,128655075131455),(1565,968374534997622918),(1566,968374534997680271),(1567,968374537145409671),(1571,8486484108109022879815),(1580,56523739179593322934091839),(1581,58639839069350577686372486),(1584,102816619479187),(1586,73450729886136376067539078),(1588,9298276039463032750258),(1589,73146875099735434166681735),(1590,4908922549543368172693782652207118),(1593,100616052646035),(1594,75264635363083714307678358),(1595,133602945056915),(1597,6494042135150420148363),(1598,8412544060559849750675),(1601,1099011915244781735),(1603,7158165463547801387146),(1604,4243161012353010024474),(1608,13355924648408021327914),(1609,131953073193023),(1611,13651113095330339184727),(1614,133605830647955),(1615,465521978879489530049099808910),(1616,124806650757288),(1617,8412557571359201657000),(1619,8929151952371149840465),(1627,1094477526137757831),(1628,101167351849095),(1631,626472622208523650349258932401),(1633,58639839069354975732777094),(1634,1040432681274720431),(1635,1860049874130231318),(1636,69823878640316744065187990),(1639,1121521114201645228),(1640,1139513522210095258),(1641,599229174639565999459250823302),(1642,842258351731556380),(1645,1139547611231748280),(1648,1035926881885814886),(1651,1139544311555645621),(1653,968374536943911051),(1657,1116995522328051832),(1659,124806113878154),(1660,61481460120781403362351713924120502322),(1661,6863017558368784269427),(1662,96218006110353),(1663,64684431255916228755112022),(1665,56523739197617067829280831),(1666,136351858401343),(1667,599232500292500697545736077446),(1669,8966153571994233585811),(1671,73148683042805687247913099),(1674,8966135553199758000274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17940988333070d 0xb1c09481f702d6 0x2cdc32d82e10f86 0x4063e887c70bd6) (w 0x9542e28a830511 0x45c23483550bc6 0x15dc37a86a1015a 0x128c080822b0482)) (q (w 0xf9407d85490faa 0x275c0a383910f96 0x4643e688e109fa 0x1f6407f8121023a) (w 0x1f1c2f58b370cb6 0x1f0c2a687d30fa2 0x15240e240fb85c2 0x52448580c506da))) (q (q (w 0xb24115824909fa 0x3ec17087c30a9a 0x15241b781c48203 0x52448580c511c2) (w 0x1f0c115824909fa 0x9a2094c54d05c2 0x52407288e100c6 0x152409c412b8a9a)) (q (w 0x4a452082cd0256 0x196c07d810105aa 0x1f443e485eb166e 0x3ee17087c30f8e) (w 0x342c03183470289 0x153435a86630272 0x7cc1258cd10a92 0x92c5208b53157a)))) (q (q (q (w 0x3ec3e482e10f86 0x4a60d186208203 0x345447089d71556 0x404090811d0232) (w 0x1f0c07d824b1482 0x345207dc7c905c2 0x92c5558a410252 0xa1c14682f68203)) (q (w 0x1f52094c7c10bd6 0x8ac2bb84a30a92 0x1ab445989ef0252 0x1f2c1f280ad0d66) (w 0x1f643ee846f123e 0x43c3b681010fa6 0x1f3408e88e113ae 0x1f0407f81210232))) (q (q (w 0x2b62a682e10f86 0x15341468ab70509 0x1f6c50680430a86 0x19b42ea83810b1a) (w 0x26fc4c580c70ba6 0x2dcc353869f0c46 0x1f1417087c30f16 0x17ac1f280c50f9e)) (q (w 0x53c395876d08de 0x15b41b787cd02a6 0x1d2c3ee82e10f86 0x238402480e90f96) (w 0x1f0406f84fd028a 0x18c2a6835e8093 0x2af45a98b2303e6 0x13f40a280490fb2))))) (q (q (q (q (w 0x1f0c06f80e911c2 0x3b2024c7c105c2 0x330c1248b4b029e 0x2c9c0a4808d09fa) (w 0xb843e180490286 0x13f2024c7c10f8e 0x2c9c0a4808d06ea 0x2b4024814b01ae)) (q (w 0x1f043e487c701f6 0x12617182e10f86 0x2b62a8808d85ca 0x22c10c8b350f39) (w 0x8ac0da813a81f7 0x1e740cf8aab0516 0x3ec0a481210232 0x152c2a78319051a))) (q (q (w 0x1ff437288130bd6 0x2b4527808d05c2 0x2b43fe808d135a 0x75c103410185c2) (w 0x328c425821f09be 0xe940fc822b0086 0x18c45ca82cd108e 0x204c2a5821b0a8a)) (q (w 0x314372883b1082 0x210c08e8abd1092 0xb843fe81df0a9e 0x39406f879d134a) (w 0x2341028a4f0202 0x4740ef8bd1015a 0x40407280df0f3a 0x23452780ad0ffa)))) (q (q (q (w 0x10c144408d85c2 0x40601787b0815b 0x4a605581f31161 0x354095cca11339) (w 0x6dc1258abd03e6 0xc1c57c413984ca 0x22c409dc16502d2 0x33dc57c41a991ea)) (q (w 0x4c05580af0252 0xa2c09c8b528157 0x3192094c24b050e 0x4a464e85ab09aa) (w 0x92c00680ab0516 0x1ca419f82cc8157 0x118c23286fb00c6 0xa1209cc12508f2))) (q (q (w 0x3940a440ad815a 0x4840dfc08b036b 0x72615280ac838b 0x4ac118419b8336) (w 0x12602481ea8257 0x16020e9c11d19a9 0x151409941d78b3e 0x7a618d85a28267)) (q (w 0x38a0fecaf10449 0x11dc1b340e3801a 0x6a602781a8840f 0x27fa049c0930119) (w 0x274415a4209801a 0x8360908d0e8417 0xbd2107c5f106fd 0x280c04640138026)))))) (q (q (q (q (q (w 0x2162f98084842b 0x232083c17b020d 0x474669422191b2 0x3ee2a880fa8447) (w 0x2fb2113c2e50879 0x4945f8422d85d6 0x8de08c8bb0846b 0x1ad207dc08701f5)) (q (w 0xb44650423989e6 0x49426b424585aa 0x21fc01685de824b 0x213a123c4bf097a) (w 0x30e061814d188e 0x9363a7829b1019 0x9461fc824f0b15 0x34c5a681ff0e3d))) (q (q (w 0x2409b4253936e 0x34c0ff8b4c826f 0x98e4598a8481a7 0x9966488b8302bd) (w 0x5360a689cf13a9 0x1a8a133c07102bd 0x32dc6324269864e 0x9c62e285e684df)) (q (w 0x292207bc08d01ed 0x26fc05b42738012 0xca4251855c84eb 0x30e06880c284f3) (w 0x20ec41e81871091 0x2a34066881a81a3 0x153c1cf40cd811a 0x26c1f2882502ae)))) (q (q (q (w 0x206c40b88291062 0xac0668a8d0022 0x240be81750866 0x2c945a3858d02d6) (w 0xb1c021822b11a6 0xd0c16a85e503ee 0x5ec29e816b02fa 0x33e433740cd968e)) (q (w 0x2f9434787a5124e 0x5f40ba802b0932 0x153423c80a313de 0x241ce808d019a) (w 0xb5446982c70456 0x3a4540415783ee 0xc940b5817d02ae 0x7dc16a88d30906))) (q (q (w 0x2b20abc0cd08f2 0x2a342e2801113ba 0x15440c3c17d02ea 0x5ec0ab8a530bc2) (w 0x15242a682d502d6 0x7740f6832c82af 0x11e416a816b0a66 0x5c546428f819a)) (q (w 0x2b2149c16b02fa 0x1bc10182110b8a 0xb1c0218293120e 0x294c2f0855303b2) (w 0x122c16a816b02f6 0x1be0ab828f019a 0x1a3c3d2835903cd 0x3ec615808b078a))))) (q (q (q (q (w 0x6463a8c9f00e2 0xb1c00480430aa6 0xf1406141e791a6 0x3e403880fb1856) (w 0x30e0048a8f193e 0x20a44188363102d 0x86462c881b1026 0x30c1448c87033e)) (q (w 0x11a4004817d1502 0xa0409f821a8187 0x79c2a980190186 0xac16582c711a6) (w 0x7ec0fb88d3064a 0x5d403785190bae 0x120c16a816b02fa 0x55c14780cd08f2))) (q (q (w 0x8ac2c680d080df 0x3fc16582c91236 0x204c543883b00e6 0x5f4046883d1092) (w 0x11e423482d502d6 0x5ec54682548187 0x3340be848302d6 0xb9413186b281a3)) (q (w 0x216442b87cb16d2 0xcd40d98a8e81f7 0x24540b3827b01f2 0x3fc07d80730056) (w 0x246c16388d30596 0xb540ba817b01a2 0x1bc061854f08d2 0x254c0048157051e)))) (q (q (q (w 0x153c0ca80cd02fa 0x2a34529407380de 0x5f416a816b02f6 0x2740a9802681a3) (w 0x2e6c2af8739077e 0x34428c81fb0402 0x1f341728a4913ca 0x5f40ba807310d2)) (q (w 0x1bc061854f08f2 0x9e00480cd02ae 0x20c440b839f06c5 0x5c00d881b1052) (w 0x11e423480270022 0xa3c03780c30a9e 0x6e00480cd02ae 0x5f400d8111150d))) (q (q (w 0x15140c3401b82d6 0x6c1b98b510a82 0x29a200dc2d502d6 0x32dc0808a8f01b6) (w 0x2ac0fb813b1212 0xb5400d88f5009e 0xdf41c285028037 0x6bc0d584ca804f)) (q (w 0x201c251880480df 0x2ae4d387ee80e7 0x145a061c6cd09d9 0x2e82066cbcd03fe) (w 0x1962068c6790012 0x35c320899b135a 0x22c32c40db82a2 0x50c0a3811901f7))))))) (q (q (q (q (q (q (w 0x9245e24101935a 0xb943e981190292 0x1964170880514de 0x201417287d3135a) (w 0x3443ae411185c2 0x3fc08b86a101b6 0x67c55589d30292 0x21941ac86e510aa)) (q (w 0x152c444808d038a 0xb943e981110116 0x34653782e1100a 0x2b41528ca30515) (w 0x21cc00d80d1111e 0x4440cf82e1100a 0x224453782e50fa6 0x1acc459862700ca))) (q (q (w 0x222407f8359022e 0x152c0a4886513a6 0x67c04581c51556 0x53c3bf8111003e) (w 0x21c448381010e7a 0x23400487ab1046 0x36c3ae86e510aa 0xb8440282e50fa6)) (q (w 0x2407b406594de 0x155c26440d1873a 0x325c42840db8a06 0x12dc258886110fa) (w 0x2960528b6081ef 0x331c338410184b2 0x55e0068c6a8223 0x345405980af0251)))) (q (q (q (w 0x10a2057c24b15f2 0x1a02059c3f911ce 0x1f6a0c3c0df01ca 0x6ae3b6874b055a) (w 0x22fa0d7c66d0fb5 0xe9407641b38a9e 0x39447081a9023a 0x240c12582e51556)) (q (w 0x9b417781f483cf 0x47455e80ed038e 0x2341ac824b009e 0x275c08c814083ef) (w 0x1f540f381a303ee 0x240c3ec846f0952 0xc24250854f0eda 0x5060d982e50b96))) (q (q (w 0x1f641258a41015d 0x153c0f3c2e51206 0x50622381b30282 0x15043ea80850fad) (w 0x2343e583e50a8e 0x5042a7876d08de 0x10d40d5408585ca 0x153c04282e50866)) (q (w 0x53c4c040858282 0x6ae04288fd0283 0x2af4331805b1775 0x7de481810f0e42) (w 0x53c0a180c50229 0x31c3568973021e 0xb9448187cb07ca 0xe6208ac08d06b2))))) (q (q (q (q (w 0x7dc3ec8115029e 0x240c17285470faa 0x43c5cb41158a9e 0x2120fdc90303ef) (w 0x238208ac1ab022a 0x52c0a180a900a6 0x43c0a78b371776 0x14e17285eb1206)) (q (w 0x514318808b0f21 0x52e04589248153 0x454234854f00a5 0x73a042c0850356) (w 0x4343c880e50116 0x1e42085c10b05c2 0x37c0a4410d836a 0x43608582e1021a))) (q (q (w 0x22c3c8814f18e5 0x43647e82e1021a 0x42c08680871771 0x21c5dd410b91fa) (w 0x4560fb810a821b 0x1a8c49982671775 0x19bc1ac83e50226 0x152c05783290d1e)) (q (w 0x37c07287a7181a 0x1b940468115018a 0x456223810b021a 0x42a0d5cd030599) (w 0x31cc07d41418282 0x43408a814f1776 0x3ee042810b0282 0x24e0498a3916f1)))) (q (q (q (w 0x1a41b0806f05ed 0x22cc31388d713de 0x7bc35986af0d5a 0x17ac0fa80c70322) (w 0xd64251846f05c6 0x54c67e4069811a 0x42e04d808c80df 0x436145819f1365)) (q (w 0x1a208ac32905b9 0x2bc347866f07ca 0x29740ac86530a96 0x111c32c87a7181a) (w 0x39406f86e5010a 0xb34140833880d3 0x21c0ef811d172a 0x61a0a0c0e5002e))) (q (q (w 0x3ec2e5814100d2 0x1bd435080c680d3 0x1a3c11e83e506b2 0x92432c89270cde) (w 0x84c0a440c78456 0xb340768a050506 0x234094854b018e 0x31c08640ed8dca)) (q (w 0x3b44d98aab0a96 0x1b9407d8085011a 0x31e23780690b96 0x225433983e50049) (w 0xa3402882f710ae 0x3fc2a282890032 0x2341ce85eb088e 0x67c555846f0dca)))))) (q (q (q (q (q (w 0x172c03480c70a96 0x1a4063808b0292 0x152c0858780804b 0x1b943bc81290f0a) (w 0x165405240c78efe 0x44c2b88577009a 0x25cc4f7815f1922 0x1abc356893314ae)) (q (w 0xf941ac84a3022e 0x2aac2a587850f02 0x3fc0e9801f033e 0x1dcc3bc8329018e) (w 0x26b4012877f0ed2 0x23417086e500d2 0x9607d808505c6 0x30ba034c5450fe1))) (q (q (w 0x1fbc034808d03e2 0x26043b7846f0a96 0x9607d82e3004a 0x7c4034c1530e5d) (w 0x30b404685451012 0x3ec012844705c2 0x31e2a58806814b 0x2961708025014a)) (q (w 0x31a054cb770151 0x3fc046880900a2 0x30b42a282e10152 0x23f405280fb088e) (w 0x1f2a012c2e1004a 0xe741f083e5006e 0x7b43ea4037811a 0x5d43e582df0c32)))) (q (q (q (w 0x60c4ee89d71a0e 0x82465c822b0482 0x52401b82870512 0x184046839d088e) (w 0x15b448182e50fa6 0x78c5ff85d4806f 0xd6434f87d51316 0xf94049811306aa)) (q (w 0x2c3447087cb0652 0x18404685eb018a 0x1db423789030fa6 0x15b4035802505ca) (w 0x3340f64051810a 0x2e7c06740a580b6 0x204395853f0fae 0xd543ea80a513ae))) (q (q (w 0xca41f280930216 0xb9c14680450f96 0x8240a4803700e2 0x17ac2b6806b00a2) (w 0x2143e98061011a 0x1db423785cb1206 0x2db201bc02505ca 0x2af409486b503c6)) (q (w 0x1f1c03087d903ce 0xdc028c90305ca 0xde0128085088e 0x60c3e586c30a4d) (w 0x2aac2508a41012e 0x111c3ec81e70e42 0x2143e9808d0bd6 0x47447080ff0eda))))) (q (q (q (q (w 0x940308903006e 0xca44e1406b85ca 0x1141164081811a 0x275c03580810f96) (w 0xdc07f8119023a 0x1f4c030876d08de 0x94481808505ca 0x341c4f5890a806f)) (q (w 0xe743e580e901c6 0x240c1728061011a 0x14a035c0510ada 0xb94012806108d2) (w 0x10c0d74053806e 0xd644c587d5052a 0x238408981150d3e 0x1f4c1948061018a))) (q (q (w 0x1ac1f2808d05ca 0x240c01b810f00a2 0x14c2238085004a 0x96012803703f6) (w 0x1eba01bc69115b1 0x14e0ae81611922 0x216c1468b9f1535 0x153c37289e3111a)) (q (w 0x329c02c82e30fe6 0x21c04188490cde 0x24038808f0116 0x20e14d82148103) (w 0x1fcc5b680810291 0x20c40ca82e3024a 0xb8440582cd0aaa 0x206451802510d6)))) (q (q (q (w 0x77c0cb8b6d0515 0xb9417187d90fe6 0x7cc0408cd10462 0x20c443f82c9059a) (w 0x19ba040c2e11016 0x1d8a042c08b010e 0x10c44688a10106 0x5242a780c501ae)) (q (w 0x1b94124885b010a 0xb9417187d90fe6 0x20604082e11016 0x32fc0cd801b001d) (w 0x67c451854b0436 0x19bc0428241004a 0x4743ec87f310d6 0xafc17282e30242))) (q (q (w 0x202c43f80b10586 0x216040855505c2 0x1fcc33780e50219 0xb8c08e81190fb2) (w 0x204170880b05ca 0x151444d4081810a 0xb943ec40818102 0x2160e680818102)) (q (w 0x214459808105e5 0x65c0e440818012 0xb1c58b8ca316e2 0x24cc1394085919e) (w 0x242da8000811f 0x25e1038c868003 0x24ba01bc037019d 0x4bc01640a58012)))))))) (q (q (q (q (q (q (q (w 0x1002063c5510b56 0x125c13840cd8f2a 0x336c11c81d6819f 0x3b623c846281c7) (w 0x1fd207dc58b0101 0x45655e810b8112 0x3408a81bf1461 0x92408541258596)) (q (w 0x8f2085c1250d06 0x4e443680ef16d6 0x86c5dd81f905be 0x217406282810652) (w 0x33ac04389ad0a8a 0x212c5d782cb123a 0x8ac040888f01a2 0x454085854b112e))) (q (q (w 0x2d42ee410b859a 0x8d455940b59866 0x4be012880e824b 0x2020a0c3f50101) (w 0x12a4040415d8b02 0x61e00482f682c3 0x2020c8c56d0649 0x242df41958b3e)) (q (w 0x6d62b6833c835f 0x2020e4c24b0101 0x2be404041cd849e 0x74e3908080839f) (w 0x2020f3cb230101 0x2aac04041f5969a 0x7ee2b68a5a83ef 0x4c20f4c1e90101)))) (q (q (q (w 0x2405141318012 0x80637480808147 0x1042101c009166d 0x15b421b42118ada) (w 0x8e65aa8080845b 0x2c1a125c56d16b9 0x15b448e424f8ada 0x98e4db808084ab)) (q (w 0x202133cb890101 0x32dc040427198d2 0xa0e58c808084e7 0x202147c8f50101) (w 0x15b40d2429395da 0xa5e1608080834b 0x20214cc56d18d9 0x15b4577429d99ce))) (q (q (w 0x9de13b8080854f 0xe820c2c1850101 0x2405042a98ada 0xab62b688e48143) (w 0x202159c56d17b1 0x15b419642b59906 0xaf646d80808573 0x1052160c8dd0101)) (q (w 0x15b411a42c78ada 0x8de2b68236846b 0x341a167cb430101 0x15b411142d18ada) (w 0xb4e64e80808447 0x202016c02d0101 0x17c040404f809e 0x306060808080bf))))) (q (q (q (q (w 0x1da106c56d0419 0x15b406540778ada 0xb5e55e80808197 0x2aca014c56d0051) (w 0x2411342d98ada 0x97612e8080844f 0x2020ebc1d70101 0x240b642db874e)) (q (w 0xb765a9808082db 0x202099c1330101 0x4ec040412b8256 0x4a609480808277) (w 0x2d9a0d4c1a90101 0x34c04042e78ada 0x94e129808081a7 0x202174c0091735))) (q (q (w 0x9bc040425184a2 0x2ce059808084df 0x55a07bc56d01ed 0x2bc04041578ada) (w 0xbae63b8080815f 0xda042c56d0109 0x31c04040098012 0x31e0718080806f)) (q (w 0x492040c1150101 0x944d840e38ada 0x49601d8115986e 0x91c0c0816b150d) (w 0x10cc0c78125053a 0x66436882e71232 0x22c008800d033e 0x30a409085510b56)))) (q (q (q (w 0x45c36a8506824b 0x23461c8c3706b2 0x86c28c81c70076 0x11c03681bd0736) (w 0x2a1c0c7803902d6 0x10cc24e84310846 0x2c1bc80ff0022 0x91c01683e10a96)) (q (w 0x27340c3402d8aa2 0x10140c8802c8073 0x30a409080bf001a 0x51c0a98919024a) (w 0x1fc2006c08b01ce 0x29bc17187f50b5e 0xb60ae858d0076 0xb8c3fa83970fe1))) (q (q (w 0x29bc61a8c370946 0xb401d808d1872 0x5ac036839b0a32 0x12740c7896f150e) (w 0x10a421983230932 0x16ac05f8011001a 0x15441bc854f0a8a 0x152c61481210016)) (q (w 0x39c0a381531232 0x2654042400d8116 0xb600d82bf0586 0x30a400681f7187e) (w 0x4942a5854501ce 0xb0c5e380fc801b 0x30a41448c3f04be 0x22c0738147024a)))))) (q (q (q (q (q (w 0x10cc08a8136808f 0x22c48c800d008e 0x1fda006cc290242 0x45a023c7e9004a) (w 0x3ec59d83e104ea 0x1e741ac80ff0182 0x15442a5868f1352 0x5bc0b9816702d2)) (q (w 0x46408e800d02e2 0x216148803a80db 0x3a43b58bbf1676 0x5bc090855105a2) (w 0x4740b9817100da 0x1b62a7800d0232 0xc1c26680850ed5 0x30ec5df82e300da))) (q (q (w 0x1b60068119023a 0x21610b82ab0999 0x21205fcc3b0f1d 0x1b40708149001a) (w 0x2160068089017e 0x4d40d385db006d 0x21c00681411466 0xb3467582550c62)) (q (w 0x1b404281df0596 0x3408a8058801b 0xde036808519d6 0x1bac060c8b3030d) (w 0x137c037805501c3 0xec1718a6f0fe2 0x16ac16d8081031e 0x5c2a8854f048e)))) (q (q (q (w 0x1514006825501b2 0x77c01b8ceb135a 0x52006c06d010a 0x58a01bc21f043a) (w 0xee61489af1356 0x1f32036c8b30149 0x414283808d06b2 0x1f32037c6d7012a)) (q (w 0x2063ee81eb004a 0x216170812f1001 0x63a052c2170169 0x9645b040b582a2) (w 0x39e081810881b3 0x8a07dc9ef0145 0x11a423c87cd06b2 0x151c3ea80cd03f6))) (q (q (w 0x70c06583230406 0x1243e882a5033a 0x3e403085410f96 0x68c1cf402383d6) (w 0x281447081190516 0x8c1358ca30056 0x8e03087d103d6 0x4e43e68111030d)) (q (w 0x2b43ed829b0a8e 0x2384114802b033a 0x8c66480c501ae 0x7ac3e887cb0a82) (w 0x1e72011c54f00c2 0x26a41d4868f06b2 0x2f32030c0ff0232 0xd042ee80e31776))))) (q (q (q (q (w 0x1241ce80290246 0x8c2a780810242 0x47c3c840238a8e 0x11e44b740498236) (w 0x84419b8b94819b 0xc740668121038a 0x2341ce8821063e 0x152c37284bf0506)) (q (w 0xb1417088030972 0x5f40bf81791676 0x24c07f89c2819b 0xd64443896f08d2) (w 0x334431802507ca 0x33843d088770652 0xa0c2a786e50a96 0x23459d82c51006))) (q (q (w 0x5e425f84b905c2 0x24e02c817d02fe 0x2a1a04cc0990129 0x24c55140cd8126) (w 0x40e0498a8c81fb 0x3a00ac0930029 0x24c125400f8126 0x4460498b7e8213)) (q (w 0x31f208ac0931945 0x24c019411b8126 0x48e0498cc88067 0x15a092c0930461) (w 0x24c01540578126 0x276049809c8057 0x352097c0930301 0x24c12940d58126)))) (q (q (q (w 0xde0498036826f 0x5ec15080330159 0x8940e8816c8127 0x1fe4170830105fa) (w 0x346068881082bb 0x262053c0a70079 0x58e40a82ff05f6 0x2bda07dc0fb0aed)) (q (w 0x50417c80cd17de 0x50446180890fc2 0x1f12066c0890fc2 0xbec0534127824e) (w 0x20543e282e505fe 0x1d42053c54f019a 0x1cc40d7809d0536 0x15444088155078a))) (q (q (w 0x298437e8b0f106e 0x1b2436188ab0d32 0xbf417d855d09be 0x1514415830105f2) (w 0x7d428c81a0813b 0xbf4587883708f2 0x1f2066c8270602 0x138c0c986370c36)) (q (w 0xc0417d84c9099e 0xf1404480050006 0xe8c34c815502be 0x204406686d30dae) (w 0x209c04e88330aa2 0x20ac10282fd05f6 0x152c05388230a8a 0x20aa04ec12700fb))))))) (q (q (q (q (q (q (w 0x177204ec09d0a7e 0x5740e4816d038e 0x1f84172830105fa 0x209c03e87c50112) (w 0xadc3a8407d813a 0x29e0ae8826813b 0xbec0828b290395 0xc3c9881d061a)) (q (w 0x15143e2830b000a 0x33603e8819102a 0x207c14f828d04dd 0x22dc13181cf1066) (w 0x1f14172807d0392 0x150404487e10a8a 0x151429f80a6820b 0x9c2082c105014f))) (q (q (w 0x14fc35a81330866 0x33408280a70392 0x29e04487e10a82 0x6c41b801d161d) (w 0xa4c172828d199e 0x1ad42d584d50f8a 0xbf44138433015e 0x29c415807d0602)) (q (w 0xb7a00ec0890fc2 0x5dc0ba82c101d6 0xd45a0828504e6 0x2bc289828f05ae) (w 0xb942a381c900fa 0x1f8400e854b0f8a 0x7621980a70112 0x3144df823f0251)))) (q (q (q (w 0xbf417d8099016e 0x9404487e105fe 0x209a01ac07d1032 0x1574587882302c2) (w 0x45c35788d714ae 0xbec094818501fe 0x20ac17f830105fa 0x2243f081c9014e)) (q (w 0x206441b801d1066 0x37404e40cd80fa 0x9401a8815019a 0x206404487e1106e) (w 0xd600e883300fa 0x27604480e90fc1 0x264172854f0f89 0xbfc17d809d102a))) (q (q (w 0x9a40c440cd818a 0x20cc18082fb1046 0x31404e80cd102a 0x27600e80a71056) (w 0x91402780b30a1d 0x72414381b702c2 0xb5402740b383ee 0x94413b8643025e)) (q (w 0x6dc01a81a30166 0x2740fb81c9050e 0x282059c0890fc2 0xbec059882309be) (w 0x7dc0c1801d1066 0x72404e8287051a 0x29c41580890fc2 0x13c00d8cf6803b))))) (q (q (q (q (w 0x740578245051e 0xa1c0db803500fa 0x1f8404e81f70392 0x1b4359401d8112) (w 0xbf448580ff022e 0x206400e87f905fe 0xd604487e100fa 0x3144df823f0291)) (q (w 0xd440a8099016e 0xb8417f82fd05f6 0x1f440c801d0ff2 0x57c170808e806b) (w 0xbec068803500e2 0x7600e87f905fa 0x7417f830101f5 0x22411387e0806b))) (q (q (w 0x3140748232809f 0x1a6c34a8973009e 0x1f8417e82fb02be 0x3a40b1404f8112) (w 0x1cc40a98147018a 0xb94027807100f6 0x1f1406880890fc2 0xe8c00088a6809f)) (q (w 0xbfc180809f0146 0x18ec11d4001803a 0x6b40c985930c66 0x133c45385710aee) (w 0x1a8c34f88d7142a 0x1fe43728815007a 0xbec411800105c2 0xbfc00380030602)))) (q (q (q (w 0x13c10280890fc2 0x13a000c01d1066 0x6000806d8a9e 0xa2c06284330465) (w 0x8ac1d184cf0306 0x25401a80a31652 0x1fe4170806d1046 0x1f84000830105f6)) (q (w 0x6b40c9407b8112 0xc0417d84cf114e 0x13c10280890006 0xc2a788228007) (w 0xe8c11d86550c6a 0xd404f80a304b2 0x22417f80070602 0x1ec158804f003a))) (q (q (w 0x18e42ab80c2800f 0x133c00181a1035a 0x24cc46b8a5702aa 0xbec37785710de6) (w 0xc2c17f830105fa 0x6b41ca4003803a 0x229c0d085090aee 0x235c52b8a15099e)) (q (w 0xbf417d86a30d3e 0xbfc002881d0602 0x209c0278205003a 0x20542a58003007a) (w 0x1c03686e51046 0x16cc02782ff05f6 0x1ec15880890fc2 0x13a000c8110002)))))) (q (q (q (q (q (w 0x3a000c0010aa2 0x6440440038336 0x75a002c2e11926 0x31ea003c0d3025a) (w 0x1dc1278791027e 0x128c26781831832 0x152c40386b5000e 0xca426089030152)) (q (w 0xb843ef897b0082 0x33a007c08d05c6 0x152c007856903f2 0x3bc35188d70222) (w 0x10419487fb1206 0xb8c17087df12f6 0x12414c400f811a 0x1ad4038808b000e))) (q (q (w 0x240c054854b028e 0xb843ef897b0982 0x3c062808d05c6 0x662a78902801f) (w 0x20040c183e50441 0x321c003811f19f6 0x298c07f88070d6a 0xca400780a90a96)) (q (w 0x2344cc8019100a 0x25ec02087fb1206 0x1e17182e10fbe 0xaf419483591911) (w 0x201c35a88051002 0x640a380ff023e 0x240c04680a90a96 0xb843ef897b0082)))) (q (q (q (w 0x46c6438ad105c6 0x240c003817b0542 0xb8c17087df0ff6 0x2a40a58048800f) (w 0x240c17182e10fbe 0x201410a8c26801f 0x51c12680c50a9e 0x20344bd8041171a)) (q (w 0xb8448182e30fbe 0x270c48b8370803b 0x16ac16940358652 0x2c44c38805006a) (w 0x22c043813f0f22 0x2a407f801d00e2 0x25ec0208903011a 0x3c40082e30fbe))) (q (q (w 0x214003801d85c2 0xf145564007801e 0x152c0a988070e5e 0x240c17187df000a) (w 0xb844028329000e 0x7bc0ea400f811a 0xd644878c9101ce 0x1cc14c807900ea)) (q (w 0x14fc3b8872f100e 0x104c172814f02a6 0x26fc3518a57088e 0x20140468a910d3e) (w 0x24cc007800105c2 0x1c0468a910d46 0x57a007c2e1100a 0x22ec57340358072))))) (q (q (q (q (w 0x203412684df035e 0x2b9a01cc08d05c2 0x27340aa403d81c2 0x10ec1168355030e) (w 0xcc4407808d08f2 0x2014194841301c2 0x201c002808d078a 0x200417187df0a96)) (q (w 0x692027c2e11206 0x84410c809701be 0x95c21d825b19f6 0x1fec046839d08f2) (w 0x240c2a58007029e 0x1b617182e10fbe 0x2bec039c0970205 0x1f7c3fd806d055a))) (q (q (w 0xa34170890305c6 0x5443978039009e 0x2004402841302a6 0x1c007803f000a) (w 0x3e17182e10fbe 0x2fc168811f0075 0x55c15982430512 0xe740748a41008a)) (q (w 0xb8c17087df011a 0x3c020403b9206 0x1240a4400f8076 0x67c2a282c1010a) (w 0x1fec1008c87010e 0xb8c17087df001e 0xe4402403b9206 0x1c0a9872f02a2)))) (q (q (q (w 0xb843ef803f000a 0x26ac3c8404f85c6 0x98c04282cf0092 0x152c35a803b04f6) (w 0x240c0cf800f009e 0xee17182e10fbe 0x2adc407858d0781 0xf1401d827f0582)) (q (w 0x1cbc046803f000a 0x152c403800702a6 0xb8c3ef800f009e 0x40a01dc2e11206) (w 0x13c3fd8085040e 0xec17580e50f22 0xb8c17087df001e 0x4dc23c825c80db))) (q (q (w 0x1b40f4827700eb 0x152c35a803f01d2 0xb843ef800f009e 0x1d2036c90305c6) (w 0x384198407583d2 0x1141508075101e 0xec0368289051a 0x13c2a588070d6a)) (q (w 0x1cbc01f8005078a 0x1f7c046800f02a6 0x1c48182e305c2 0x40a003c9030a9e) (w 0x31c042804915ee 0xb1c14480e50a96 0x1c0cb87fb054a 0xb8448182e30fbe))))))))) (q (q (q (q (q (q (q (w 0x10410a8004801f 0x35c0748545049a 0x1c0cb8289018a 0x203448182e30fbe) (w 0xb84402803b85c2 0xb8401c80688083 0xfc002801d0073 0x201400780410546)) (q (w 0xb843ef80070032 0xe4402400f85c6 0xa8c481854f003a 0x1c17187df054a) (w 0xb843ef800505c2 0xfc01d801985c6 0x2c84039881e803b 0x1fec402801d0512))) (q (q (w 0x1f7c4818007032e 0xfc00c82e305c2 0x1e481854f001e 0x76c095826d0569) (w 0x72414982d7033a 0x2c8448a811d05ba 0x4c2007c007060e 0x6d418b831b0a9e)) (q (w 0x3e1728b21001e 0x1f6c45a829b041d 0x35c02187130452 0x1f5423489a314f2) (w 0x1f74106820b046a 0x92448a802b0102 0x1c0118175001e 0x20200cc2e50f8e)))) (q (q (q (w 0x23840ed802b0bba 0x8c0ba8019050e 0x662a7800705ca 0x9b45e881db025d) (w 0x6744eb81a9023a 0x8041398287198a 0x6414b81c90526 0x3e00382e5001e)) (q (w 0x3c00cc5410009 0x1f540f88018801f 0x1cac0ff8469054e 0x17461e8223121a) (w 0xac48580810fba 0x5d40ed82370346 0x48c14481d3122a 0x290400689510976))) (q (q (w 0x3c20980e912f6 0x3e00382e5011a 0x5d409a84791799 0x275c4ee89f50446) (w 0x8dc485806b005e 0x344a8828904de 0x104c074897b1482 0x1c172808d073a)) (q (w 0x8d44d14019801e 0x5343ed401d800e 0xa9c1e285d90b92 0x1c403f805d0e56) (w 0x7b40f182e5011a 0x14fc0028149000e 0x1f341f286190faa 0x643e58329003a))))) (q (q (q (q (w 0x47404682e50fa6 0x3c528822b000e 0x74040402b8016 0x7600c82e50056) (w 0x12c3e680290bb9 0x128c26786c91652 0x31414082950faa 0x27740ba81b9003a)) (q (w 0x1f2c19480070016 0x3c17287d30032 0x1a005c183011a 0x1844153401d9346) (w 0x1f540ee85330572 0x1f3416a83e50c32 0xcc115801d0102 0x23841cf82871972))) (q (q (w 0x1c04681830016 0xb943e980190f96 0xf84076400b801e 0x128c11e85770f9a) (w 0x83c3ee853f0faa 0x1a7c4ba8a150dfa 0x20c14d800501de 0x35c08e822b0452)) (q (w 0x305c14287db018a 0x1c00580ad0512 0x643e583290f8e 0x23400782e50fa6) (w 0x119409a8ae48017 0x16c0318283028a 0x79c02882d70d6a 0x275c0d48175023a)))) (q (q (q (w 0xb94139826f0472 0x1f32014c00f000e 0x38c4d1402b8136 0x1c046839d0242) (w 0x2e0058028805f 0x1c00580df0411 0xf9440d400b801e 0x1a3c4d98c330c32)) (q (w 0x152c0c1822b0392 0x441838817104a 0x26b418c8289050e 0x64007808d073a) (w 0x46003800b13c6 0x206c26789c90095 0x73c61983290946 0x303432c8c870d1e))) (q (q (w 0x278c046839d1726 0x1ad40c180e5018a 0xa04003800b173a 0x1c26b800f0022) (w 0xa600882810016 0xca41f282211051 0x1964643854b039e 0x26a43d38b93181a)) (q (w 0x60c01480ff023a 0x2c4f1800f011a 0xa600880e5000e 0x19642a280830009) (w 0x4746798c0d14ba 0x31400589e3001e 0x1c056801101ca 0x123c40d40338052)))))) (q (q (q (q (q (w 0xc1c4148c330946 0x2f5460686590a96 0x2c4f1808d073a 0xa4c00880e5018a) (w 0xa14115800f000e 0x9e201cc0330052 0x1c9c3af8ae70d82 0xee04684df0106)) (q (w 0x19c409c8975045d 0xa6c0a78187179e 0x1c046803b0eba 0x137c14d803c8077) (w 0xec42a87570e6e 0x51401b800518b6 0x152c10d85450216 0xe400b81df010e))) (q (q (w 0xa4c14282410066 0x1c0468029015a 0x3140058019001e 0x2e00880d701ca) (w 0x2bc02589c100c1 0x3943d389a90a96 0x114046839d018a 0x1c090811d0016)) (q (w 0x13406480d8801f 0x44c11e85710042 0x25cc4f7815f1922 0x1abc356893314ae) (w 0x1841f283590946 0x26a40ac87490d1e 0x474171839d05c2 0x23419480070232)))) (q (q (q (w 0x13408040118002 0x324411e815f0ae2 0xb8c17083590946 0x41f2808d0652) (w 0x1ab44998a5713de 0x8841d4815b0d5e 0xf94046832906b2 0xaec0e08656802f)) (q (w 0x11ac3528345120e 0x1e0406489c30e16 0x5c43a87af0ebe 0xca408780ff008a) (w 0x152c008801f001e 0x2341ce80070982 0x1cfa00bc00b01f2 0x1d7c3c08a0d120e))) (q (q (w 0x3dc1ab835906b6 0x26fc50a8053022e 0x1a8c34f862314ae 0xf9400b804b0d4e) (w 0x43c07f8045051a 0x1c090854b001e 0x400580f9011a 0x9c2918388802f)) (q (w 0x18a4033835d03ca 0x64c3198601061e 0x2ec05e80b90692 0x3cc26784c90362) (w 0x24cc46b8a5701ea 0x1a9c35189730c46 0x130417282e3045e 0x4251808d0652))))) (q (q (q (q (w 0x2c14681868033 0x57c02685088043 0x64c319860106ba 0x1b3c26784c9035a) (w 0x8433889bd1156 0x219c25180190192 0x1e8c430877b0eb2 0x152c008801f002e)) (q (w 0x3e414682e505c6 0x1c08781210016 0x46000808d0652 0x3c00881c90219) (w 0x2334002400f800e 0x328466781070fb6 0x60c0db86b500be 0x130402281f7015e))) (q (q (w 0x3e4114808d0652 0x1c17280810016 0x42404980028023 0x283406486a5068a) (w 0x6c31180570e56 0x11ac1ad86a70406 0x1c2c548846908da 0xca414680071386)) (q (w 0x1e2c3e787c7011a 0x3e4114801f05ca 0x1c2c4f380010016 0x2043e6876d0022) (w 0x23400788e1073e 0x48408e80ff05ca 0x6003810f0232 0x1f4c040801b0045)))) (q (q (q (w 0x484005804505ca 0x192001c001000e 0x1962007c0e50a9e 0x1c08c811d0a9e) (w 0xe0008003001e 0x7dc08681a30fa5 0x72405781690f4e 0x11417280010006)) (q (w 0x464090811d0016 0xb40864001800e 0x152c0fb885f0a8a 0x3034427819f004a) (w 0x46400087cb124e 0x1c172811d0242 0x6fc000c00b008a 0x3e00081488007))) (q (q (w 0x3c06f827d0121 0xc40b8001000e 0x2c02282e50f96 0x324406086d8801f) (w 0x3c0438cfe8023 0x1c17287cb0006 0xb3200bc00b008a 0x3c0438a750002)) (q (w 0x1f2c0018007102e 0x66005804505ca 0x3c00c8213002d 0x2c02282e50f96) (w 0xc175813a801f 0x99200bc00703be 0x30cc3d2801986b2 0x196418384a30652))))))) (q (q (q (q (q (q (w 0x2341ce81650d1e 0x6e0e3800f0002 0x2200cc0190119 0x6a004c08d09be) (w 0xc038854f18c2 0x5c00381e103be 0x2c50280068037 0x20c341401f8002)) (q (w 0x37c52e8659054a 0x15140a48005018a 0x6c011801f024a 0xc0ec81df002e) (w 0x2c022800705ca 0x1ba00bc00f0002 0x15ac24c8519121a 0x3bc10180fd1652))) (q (q (w 0xe743e985530652 0x3140a287c7011a 0x9f447082950faa 0xb9400380010292) (w 0x4200dc00f0016 0x23405787cd0942 0x1f540058045051a 0x4600382e5052a)) (q (w 0x8c00882f108c9 0x540dd81c30036 0x238413e81db00c6 0x1c1728149140a) (w 0x2c0e38001008a 0x1bf445582788023 0x137c06281af0252 0xa34003808d0106)))) (q (q (q (w 0x5600780010016 0x6ba008c0170021 0x25d400286fd09be 0x2341ce82a90a7e) (w 0x1f4c007800b051a 0x54c395401b85ca 0x12004c2e50012 0x50c004c0090a7e)) (q (w 0x77416282a50fb6 0xca400080070016 0x23400782e50fa6 0x2cd407187cc803f) (w 0xe743ea84a30032 0x1c40e3800b008a 0x4402d88e10252 0x4003801705ca))) (q (q (w 0x7c046800f0652 0x16c47080710fa6 0x6600b82e50022 0xc448d85c30195) (w 0x77407181650102 0xe740118b351a0a 0x1f1c0058045011a 0x4402d88e10252)) (q (w 0x4003801705ca 0x4450280188023 0x46000800b000e 0x268c0a180710011) (w 0xb1415287db0036 0xb943e9832905ae 0x9f4502808d001e 0x1c0008011059a))))) (q (q (q (q (w 0x1c401a40098016 0x7fc153814906aa 0xb34165827d0012 0x4416b800b051a) (w 0x1f4c1948001000e 0x26046800f05ca 0x2341ce80e30055 0x40058045000e)) (q (w 0x52417287d5001e 0x400882d7166a 0xb9400487d3000e 0x3e16680068013) (w 0xabc040854701c5 0x9f400480230292 0x2341ce800f0492 0x4416b804505ca))) (q (q (w 0x26003800b0002 0x92413e854b005d 0xb5c00580450bba 0x2400080070022) (w 0x20d41528114802f 0x19643df801505aa 0x152c414854f004a 0x1453a87490f4a)) (q (w 0x92413e8545135a 0x2c07c82cd0596 0xc00080070022 0x6aa002c0170012) (w 0x1413f827b0006 0xe00080070016 0x1c17281fd0591 0x1413d81b70002)))) (q (q (q (w 0x352004c0030016 0x240408b0b03e6 0x1413d8003001e 0x1c172800b0002) (w 0xb8c0a9813c8003 0x31413040038002 0x1c41aa801d175a 0x26f44ba8a9b02aa)) (q (w 0x1fc41e282e90dc2 0x153c53783290a8a 0x22fc00680f105c6 0x160468001000e) (w 0x2600082e30319 0x26b44d180a51255 0x152c090808d073a 0x2e00088bf000e))) (q (q (w 0xb643fa847903e9 0x3140098c130106 0x1fdc004874d0016 0x30d400285190a36) (w 0x1fc42a78a6f0006 0x4842a585451872 0x3c4171808d073a 0x400388bf001a)) (q (w 0x295c06d81548007 0x12c351893311ae 0xd642a287f10156 0xca43f4854b1872) (w 0xb8c001854f14de 0x1c45f800d01e2 0xaf2002c08d0002 0xb8c00180470b56)))))) (q (q (q (q (w 0x1d32004c001117e 0x1fd4005c083031a 0x153c53780050012 0x3407885450fe2) (w 0x1c1718001117e 0x1fd400587f0800b 0x22fc00680f105c6 0x29bc2a28001000e)) (q (w 0x22fc2a78001117e 0x40d940098002 0x75c0e68bb48017 0x2c2a586b504ce) (w 0x343f18009032a 0x40018047117e 0x29ba004c00705c6 0x152c61c854f0136))) (q (q (w 0x3c40048005011a 0x1fa400388bf001a 0x1600082e30006 0x241c0c588bb00a9) (w 0x153c53784df016a 0x2341ce85450fe2 0x1406288bf027a 0x2617180010fea)) (q (w 0x29bc04d81e904b9 0x151461c85ab0a9e 0x34078808d0a96 0xc02387e9117e) (w 0x31400382e30002 0x2c8009000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h95 h108 h111 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4055,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1121 82),Z2115,Z3319⟩,⟨⟨(R u79 Z331 79),Z4149,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1381,Z2365,Z3633⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),Z2707,Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4090,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,(R Z2196 u59 59),Z3437⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,Z1424,Z2488,Z3719⟩,⟨(R u79 Z660 79),(R u98 (R Z1745 u66 66) 98),Z2762,Z3884⟩,⟨Z961,Z1967,Z2995,Z3996⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4107,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1262,(R u112 (R u108 Z2267 108) 112),Z3524⟩,⟨(R Z509 u66 66),Z1481,Z2594,Z3784⟩,⟨(R (R u79 Z772 79) u111 111),Z1795,(R u127 (R u119 Z2837 119) 127),Z3914⟩,⟨(R u82 Z1010 82),Z2017,(R u108 Z3111 108),Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3577⟩,⟨(R u79 Z551 79),(R u63 (R u32 Z1557 32) 63),Z2653,Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,(R (R Z2884 u24 24) u55 55),Z3936⟩,⟨Z1064,Z2064,(R (R Z3225 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u24 24) u55 55),(R u98 Z2151 98),Z3327⟩,⟨⟨(R u79 Z341 79),Z4153,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2370 112),Z3651⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z926,Z1929,(R Z2963 u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1233 u96 96),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨(R u65 Z434 65),(R Z1441 u96 96),Z2525,Z3733⟩,⟨Z678,Z1763,Z2769,Z3899⟩,⟨Z970,(R Z1979 u55 55),Z3004,Z4004⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1273,Z2278,Z3539⟩,⟨Z516,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1815 34),(R u127 (R u119 Z2846 119) 127),Z3921⟩,⟨Z1025,Z2030,(R (R Z3119 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨Z261,Z4129,Z261,Z261⟩,(R u82 Z1329 82),Z2329,Z3594⟩,⟨(R u79 Z557 79),(R u63 Z1568 63),Z2664,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2901,Z3941⟩,⟨Z1072,Z2080,(R u63 Z3235 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u119 Z1162 119),(R u98 Z2160 98),Z3335⟩,⟨⟨Z349,Z4157,Z349,Z349⟩,(R u32 Z1400 32),(R u63 Z2396 63),Z3680⟩,⟨(R u79 Z648 79),(R u98 Z1731 98),(R u119 Z2738 119),Z3875⟩,⟨Z937,(R u98 Z1942 98),Z2968,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1241,(R u112 (R u108 Z2254 108) 112),Z3496⟩,⟨(R u65 Z449 65),Z1447,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨Z699,Z1777,Z2787,Z3904⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),Z3017,Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1282,(R Z2299 u61 61),Z3553⟩,⟨Z532,Z1533,(R u119 Z2621 119),Z3803⟩,⟨(R u112 (R u79 Z810 79) 112),(R u108 (R u98 Z1839 98) 108),(R u127 (R u119 Z2852 119) 127),Z3926⟩,⟨Z1038,(R u112 Z2046 112),(R (R Z3199 u30 30) u61 61),Z4027⟩⟩,⟨⟨⟨Z300,Z4141,Z300,Z300⟩,Z1346,Z2348,Z3614⟩,⟨Z568,(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2681,Z3837⟩,⟨(R u82 Z902 82),Z1898,(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨(R (R Z1100 u24 24) u30 30),Z2096,(R u63 Z3265 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1174 119),(R (R Z2191 u44 44) u59 59),Z3353⟩,⟨⟨Z366,Z4161,Z366,Z366⟩,(R u32 Z1411 32),(R u112 (R u108 Z2474 108) 112),Z3686⟩,⟨(R u79 Z656 79),(R u98 Z1737 98),Z2753,Z3880⟩,⟨Z949,(R u98 Z1949 98),Z2978,Z3992⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,Z1254,(R u108 Z2258 108),Z3506⟩,⟨Z460,(R (R Z1471 u30 30) u61 61),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z721,Z1790,Z2799,Z3908⟩,⟨(R u82 Z1000 82),(R u119 Z2000 119),(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2309,Z3566⟩,⟨(R u79 Z545 79),(R Z1547 u96 96),(R u119 Z2639 119),Z3809⟩,⟨Z830,Z1866,(R Z2880 u55 55),Z3930⟩,⟨Z1051,(R u112 Z2054 112),Z3221,Z4031⟩⟩,⟨⟨⟨Z307,Z4145,Z307,Z307⟩,(R Z1367 u59 59),(R u112 Z2358 112),Z3618⟩,⟨Z597,Z1659,Z2696,Z3848⟩,⟨(R u82 Z909 82),Z1904,Z2946,Z3950⟩,⟨(R u82 Z1113 82),Z2106,(R u63 (R u32 Z3271 32) 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4058,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1126,(R u34 Z2134 34),Z3321⟩,⟨⟨(R u79 Z334 79),Z4150,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1388 u95 95),(R u112 Z2367 112),Z3635⟩,⟨Z625,(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z917,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,(R u108 Z2198 108),Z3439⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,Z1428,Z2499,Z3721⟩,⟨Z663,Z1746,Z2763,Z3885⟩,⟨Z963,Z1969,Z2997,Z3997⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4108,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1264,(R u112 (R u108 Z2268 108) 112),Z3528⟩,⟨(R Z511 u66 66),Z1490,Z2598,Z3786⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1796,(R u127 (R u119 Z2840 119) 127),Z3915⟩,⟨(R u82 Z1011 82),Z2018,Z3112,Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z554,(R u63 (R u32 Z1560 32) 63),Z2654,Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,(R u119 Z2888 119),Z3937⟩,⟨Z1069,Z2065,(R (R Z3226 u125 125) u128 128),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u24 24) u55 55),(R u108 (R u98 Z2154 98) 108),Z3328⟩,⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2371 112),Z3665⟩,⟨(R u79 Z645 79),(R u34 Z1714 34),(R u119 Z2727 119),Z3868⟩,⟨Z934,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u112 (R u108 Z2250 108) 112),Z3489⟩,⟨(R u65 Z443 65),(R Z1443 u96 96),Z2537,Z3735⟩,⟨(R (R Z692 u16 16) u30 30),Z1764,Z2779,Z3900⟩,⟨(R u18 Z972 18),(R Z1981 u55 55),Z3013,Z4005⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1274,Z2281,Z3540⟩,⟨Z520,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u79 Z804 79),(R u108 (R u98 Z1827 98) 108),(R u127 (R u119 Z2847 119) 127),Z3922⟩,⟨Z1027,(R u112 Z2039 112),Z3177,Z4023⟩⟩,⟨⟨⟨Z288,Z4130,Z288,Z288⟩,(R u82 Z1331 82),Z2336,Z3595⟩,⟨Z558,(R u63 Z1571 63),Z2665,Z3832⟩,⟨(R u18 Z891 18),Z1887,(R Z2911 u128 128),Z3942⟩,⟨Z1074,Z2083,(R u63 Z3236 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2170,Z3337⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,(R u32 Z1401 32),(R u63 Z2399 63),Z3682⟩,⟨Z650,(R u98 Z1732 98),(R u119 Z2739 119),Z3876⟩,⟨Z938,(R u98 Z1943 98),Z2969,Z3989⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,(R u112 (R u108 Z2255 108) 112),Z3500⟩,⟨(R u65 Z450 65),Z1464,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨Z700,Z1779,Z2788,Z3905⟩,⟨(R Z995 u24 24),(R u119 Z1987 119),Z3071,Z4009⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1285,(R Z2300 u61 61),Z3555⟩,⟨(R u79 Z539 79),Z1534,(R u119 Z2632 119),Z3805⟩,⟨(R u112 (R u79 Z812 79) 112),(R u108 (R u98 Z1840 98) 108),(R u119 Z2855 119),Z3927⟩,⟨Z1039,(R u112 Z2051 112),(R (R Z3200 u30 30) u61 61),Z4028⟩⟩,⟨⟨⟨Z303,Z4142,Z303,Z303⟩,(R Z1363 u59 59),Z2349,Z3615⟩,⟨(R (R Z588 u16 16) u44 44),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2682,Z3839⟩,⟨(R u82 Z903 82),Z1900,(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R u82 Z1107 82),Z2097,(R u63 Z3266 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),(R (R Z2193 u44 44) u59 59),Z3388⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4162,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u32 Z1413 32),(R u112 Z2476 112),Z3688⟩,⟨(R u79 Z657 79),(R u98 Z1739 98),Z2755,Z3881⟩,⟨Z951,Z1955,Z2984,Z3993⟩⟩,⟨⟨⟨Z146,Z4103,Z146,Z146⟩,Z1256,(R u112 (R u108 Z2261 108) 112),Z3510⟩,⟨Z471,(R Z1473 u61 61),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u79 Z751 79),Z1792,Z2801,Z3911⟩,⟨(R u82 Z1007 82),(R u119 Z2003 119),(R (R Z3094 u44 44) u59 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1308 18),Z2311,Z3572⟩,⟨Z546,(R Z1549 u96 96),(R Z2644 u123 123),Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R (R Z2881 u24 24) u55 55),Z3933⟩,⟨Z1057,(R u112 Z2055 112),Z3222,Z4032⟩⟩,⟨⟨⟨Z310,Z4146,Z310,Z310⟩,Z1369,(R u112 Z2359 112),Z3619⟩,⟨(R u108 Z600 108),(R u34 (R u1 Z1663 1) 34),Z2697,Z3854⟩,⟨(R u82 Z910 82),Z1905,Z2947,Z3951⟩,⟨(R u82 Z1115 82),Z2109,(R u63 (R u32 Z3273 32) 63),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1129,(R u108 (R u98 Z2145 98) 108),Z3323⟩,⟨⟨(R u79 Z335 79),Z4151,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2368 112),Z3639⟩,⟨Z626,(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3863⟩,⟨Z922,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u96 96),(R u108 Z2200 108),Z3452⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1429,Z2512,Z3722⟩,⟨Z664,Z1752,Z2767,Z3886⟩,⟨Z966,Z1973,Z2998,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1265,(R u108 Z2273 108),Z3536⟩,⟨Z512,(R Z1494 u95 95),Z2604,Z3787⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1799,(R u127 (R u119 Z2841 119) 127),Z3916⟩,⟨Z1021,Z2021,(R u108 Z3113 108),Z4020⟩⟩,⟨⟨⟨Z249,Z4127,Z249,Z249⟩,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨(R u79 Z555 79),(R u63 (R u32 Z1562 32) 63),Z2656,Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R u119 Z2889 119),Z3938⟩,⟨Z1070,Z2076,(R (R Z3227 u125 125) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u24 24) u55 55),(R u108 (R u98 Z2157 98) 108),Z3331⟩,⟨⟨(R u79 Z344 79),Z4155,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1394,Z2380,Z3670⟩,⟨(R u79 Z646 79),(R u34 Z1715 34),(R u119 Z2729 119),Z3873⟩,⟨Z935,(R u98 Z1936 98),Z2965,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u108 Z2252 108),Z3491⟩,⟨(R u65 Z446 65),(R Z1445 u96 96),Z2538,Z3737⟩,⟨(R (R Z694 u16 16) u30 30),Z1765,Z2781,Z3901⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),Z3015,Z4006⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1277,Z2291,Z3542⟩,⟨Z521,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R u79 Z805 79),(R u98 Z1829 98),(R u127 (R u119 Z2849 119) 127),Z3923⟩,⟨Z1031,(R u112 Z2042 112),Z3194,Z4024⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4131,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1332 82),Z2338,Z3596⟩,⟨Z562,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2673,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z2912,Z3943⟩,⟨Z1076,Z2091,(R u63 Z3246 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1168 119),Z2183,Z3339⟩,⟨⟨Z354,Z4159,Z354,Z354⟩,Z1404,(R (R Z2404 u15 15) u48 48),Z3683⟩,⟨Z651,(R u98 Z1735 98),(R u119 Z2742 119),Z3877⟩,⟨Z941,(R u98 Z1944 98),Z2972,Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R u112 (R u108 Z2256 108) 112),Z3503⟩,⟨(R u65 Z452 65),(R (R Z1469 u30 30) u61 61),(R u34 (R u18 Z2560 18) 34),Z3753⟩,⟨Z713,Z1782,Z2793,Z3906⟩,⟨(R u82 Z997 82),Z1988,Z3086,Z4010⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4118,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,(R Z2302 u61 61),Z3559⟩,⟨(R u79 Z543 79),Z1535,(R u119 Z2633 119),Z3806⟩,⟨(R u112 Z818 112),Z1852,Z2859,Z3928⟩,⟨Z1044,(R u112 Z2052 112),(R (R Z3201 u30 30) u61 61),Z4029⟩⟩,⟨⟨⟨Z304,Z4143,Z304,Z304⟩,(R Z1364 u59 59),(R u112 Z2356 112),Z3616⟩,⟨(R (R Z590 u16 16) u44 44),(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2690,Z3840⟩,⟨(R u82 Z906 82),Z1901,(R (R Z2935 u59 59) u61 61),Z3948⟩,⟨(R u82 Z1108 82),Z2102,(R u63 (R u32 Z3268 32) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4087,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1211,(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4163,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1414,(R u112 (R u108 Z2479 108) 112),Z3716⟩,⟨(R u79 Z658 79),(R u98 Z1740 98),Z2756,Z3882⟩,⟨Z952,Z1958,Z2989,Z3994⟩⟩,⟨⟨⟨Z158,Z4104,Z158,Z158⟩,Z1259,(R u112 (R u108 Z2262 108) 112),Z3517⟩,⟨Z472,Z1478,(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u79 Z752 79),Z1793,Z2802,Z3912⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),(R (R Z3095 u44 44) u59 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1311 u30 30),Z2320,Z3574⟩,⟨Z548,(R Z1550 u96 96),Z2647,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R (R Z2882 u24 24) u55 55),Z3934⟩,⟨Z1058,(R u112 Z2057 112),Z3223,Z4033⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4147,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1370,Z2361,Z3620⟩,⟨(R u108 Z610 108),(R u34 (R u1 Z1666 1) 34),Z2699,Z3858⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2948,Z3954⟩,⟨(R u82 Z1119 82),Z2112,Z3317,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1141,(R u98 Z2148 98),Z3325⟩,⟨⟨(R u79 Z340 79),Z4152,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2369 112),Z3641⟩,⟨Z627,(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨Z924,(R u34 Z1924 34),(R Z2962 u123 123),Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1232 u96 96),(R u108 Z2205 108),Z3458⟩,⟨(R u1 Z423 1),Z1430,Z2513,Z3724⟩,⟨Z669,Z1754,Z2768,Z3895⟩,⟨Z967,Z1976,Z3003,Z4003⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4110,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1268,Z2276,Z3538⟩,⟨Z515,(R (R Z1495 u95 95) u125 125),Z2610,Z3789⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1811 34),(R u127 (R u119 Z2843 119) 127),Z3917⟩,⟨Z1023,Z2027,(R u108 Z3117 108),Z4021⟩⟩,⟨⟨⟨Z255,Z4128,Z255,Z255⟩,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨(R u79 Z556 79),(R u63 Z1566 63),Z2657,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,(R u119 Z2892 119),Z3939⟩,⟨Z1071,Z2077,(R Z3229 u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1155 u55 55),(R u108 (R u98 Z2158 98) 108),Z3333⟩,⟨⟨(R u79 Z346 79),Z4156,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1397,(R u63 Z2394 63),Z3674⟩,⟨(R u79 Z647 79),(R u34 (R Z1729 u2 2) 34),(R u119 Z2730 119),Z3874⟩,⟨Z936,(R u98 Z1937 98),Z2966,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R u108 Z2253 108),Z3495⟩,⟨(R u65 Z447 65),(R Z1446 u96 96),Z2539,Z3738⟩,⟨(R (R Z695 u16 16) u30 30),Z1768,Z2782,Z3902⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3016,Z4007⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1280,(R Z2297 u61 61),Z3543⟩,⟨Z522,Z1532,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R u112 (R u79 Z807 79) 112),(R u108 (R u98 Z1836 98) 108),(R u127 (R u119 Z2850 119) 127),Z3924⟩,⟨Z1037,(R u112 Z2045 112),(R Z3198 u61 61),Z4026⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4132,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1341,Z2339,Z3613⟩,⟨Z565,(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2678,Z3835⟩,⟨(R u82 Z901 82),Z1893,Z2921,Z3944⟩,⟨(R u18 Z1083 18),Z2093,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u119 Z1171 119),Z2188,Z3341⟩,⟨⟨Z357,Z4160,Z357,Z357⟩,(R u32 Z1406 32),(R u112 (R u108 Z2472 108) 112),Z3684⟩,⟨Z652,(R u98 Z1736 98),(R Z2751 u125 125),Z3879⟩,⟨Z948,(R u98 Z1948 98),Z2977,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,(R u108 Z2257 108),Z3505⟩,⟨Z455,(R (R Z1470 u30 30) u61 61),(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨Z719,Z1789,Z2794,Z3907⟩,⟨(R u82 Z998 82),Z1997,(R (R Z3092 u44 44) u59 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),Z2307,Z3560⟩,⟨(R u79 Z544 79),Z1536,Z2636,Z3808⟩,⟨(R u112 Z821 112),Z1854,Z2871,Z3929⟩,⟨Z1046,Z2053,Z3220,Z4030⟩⟩,⟨⟨⟨Z306,Z4144,Z306,Z306⟩,(R Z1366 u59 59),(R u112 Z2357 112),Z3617⟩,⟨(R (R Z591 u16 16) u44 44),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2691,Z3841⟩,⟨(R u82 Z907 82),Z1903,(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1109 82),Z2103,(R u63 Z3269 63),Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,Z1423,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3718⟩,⟨(R u79 Z659 79),(R u98 Z1742 98),Z2757,Z3883⟩,⟨Z960,Z1963,Z2992,Z3995⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,Z1260,(R u112 (R u108 Z2266 108) 112),Z3521⟩,⟨Z475,Z1479,(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u79 Z761 79),Z1794,(R u127 (R u119 Z2834 119) 127),Z3913⟩,⟨(R u82 Z1009 82),Z2011,(R (R Z3096 u44 44) u59 59),Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u79 Z550 79),(R Z1552 u96 96),Z2652,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,(R (R Z2883 u24 24) u55 55),Z3935⟩,⟨Z1063,Z2060,(R (R Z3224 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4148,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1375,Z2363,Z3632⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2700,Z3859⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z2958,Z3955⟩,⟨(R u82 Z1120 82),Z2114,Z3318,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
