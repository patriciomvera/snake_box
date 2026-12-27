import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 548875) (lf 11584834533905444192282) (lf 57731273482279) (lf 3391851)) (node (lf 5838659603) (lf 1646665) (lf 1080994218401956012) (lf 12215107638)) (node (lf 56628540153895) (lf 16174948557) (lf 7986896999) (lf 14362869846)) (node (lf 63225610018867) (lf 8120901717) (lf 3449251) (lf 63225610018867))) (node (node (lf 11208351879) (lf 139101174472891) (lf 66528037642343) (lf 3424627)) (node (lf 729111) (lf 99739700883462732043010058) (lf 132507057856721) (lf 12482723875)) (node (lf 12416524455) (lf 120410819158163) (lf 136905574121688) (lf 16241279043)) (node (lf 7852204085) (lf 12765570287405265141786) (lf 3473719) (lf 7852204085))) (node (node (lf 13624369291) (lf 106115490054320) (lf 1080992019110232232) (lf 3187075)) (node (lf 102815008776331) (lf 14832738507) (lf 13651122102529593851954) (lf 16241279011)) (node (lf 1417261) (lf 14564368533) (lf 2072701) (lf 131955757547606)) (node (lf 93696104730989123407757334) (lf 16980353243) (lf 3408207) (lf 93696104730989123407757334))) (node (node (lf 1812127763) (lf 56630151028807) (lf 15772246187) (lf 12215091254)) (node (lf 319523) (lf 114912858267791) (lf 68727597867061) (lf 136351656640566)) (node (lf 11812552870) (lf 103367511432038389123694614) (lf 974959) (lf 131956831289446)) (node (lf 106115288719541) (lf 14765719760) (lf 3473755) (lf 106115288719541)))) (node (node (node (lf 1335431) (lf 12685107355) (lf 108203214782563847118569510) (lf 3178861)) (node (lf 100615985488019) (lf 14564270279) (lf 7584211047) (lf 13825720398)) (node (lf 127005875314855) (lf 50033618231379) (lf 7986798647) (lf 15705047146)) (node (lf 100617462112403) (lf 14564384969) (lf 3383707) (lf 100617462112403))) (node (node (lf 13356032135) (lf 139101174472885) (lf 66528037642281) (lf 3178869)) (node (lf 50031738707987) (lf 113813212455051) (lf 132506990739664) (lf 1335363)) (node (lf 15637881001) (lf 1089990970954121427) (lf 136904768684216) (lf 119860592590926)) (node (lf 16443154611) (lf 121510733373595) (lf 3522875) (lf 16443154611))) (node (node (lf 112161729912970) (lf 581699) (lf 59930565173291) (lf 3441021)) (node (lf 121508719730843) (lf 14027432077) (lf 134706483585203) (lf 16912769148)) (node (lf 15906218155) (lf 52232775721043) (lf 14020102025498824769596) (lf 14630559834)) (node (lf 101717107859607) (lf 16980353229) (lf 3539279) (lf 101717107859607))) (node (node (lf 10403094675) (lf 118211393167559) (lf 62129722712141) (lf 13825704014)) (node (lf 1400995) (lf 114363102478478) (lf 136905641320629) (lf 113262180548666)) (node (lf 1450033) (lf 118211661586583) (lf 909375) (lf 131957099724906)) (node (lf 136901614297257) (lf 106994141352965631956762658) (lf 3162467) (lf 136901614297257)))) (node (node (node (lf 89070240874630) (lf 846779546229620890) (lf 127008828350631) (lf 3375473)) (node (lf 118208171532423) (lf 14027399305) (lf 7449927759) (lf 15436333158)) (node (lf 127005875298439) (lf 50033618214931) (lf 113643749955258445950943320) (lf 16913006716)) (node (lf 133603213631667) (lf 16711885001) (lf 3178789) (lf 133603213631667))) (node (node (lf 5033385995) (lf 9298023808194401697964) (lf 132506789404841) (lf 3252619)) (node (lf 102815008792731) (lf 120410416439435) (lf 132506722107568) (lf 14362632278)) (node (lf 10994520700901422022666) (lf 1744981) (lf 2072763) (lf 131955220676686)) (node (lf 12685058197) (lf 14698569883) (lf 3178821) (lf 12685058197))) (node (node (lf 13892706443) (lf 696393) (lf 13355938164155175485482) (lf 3408255)) (node (lf 990895282651873420) (lf 52232104534087) (lf 133605898215603) (lf 113261912113206)) (node (lf 12684992653) (lf 52232775720983) (lf 16980353213) (lf 133055537627226)) (node (lf 101167352135830) (lf 6376087639) (lf 3359063) (lf 101167352135830))) (node (node (lf 12013756563) (lf 118210990497927) (lf 68727060930605) (lf 15436316774)) (node (lf 1384611) (lf 5436465229) (lf 136905641074869) (lf 126456320278586)) (node (lf 16174686381) (lf 118761685827734) (lf 8658067569) (lf 133057014022256)) (node (lf 1116994424628740264) (lf 133056343859362) (lf 3408231) (lf 1116994424628740264)))) (node (node (node (lf 2617434119) (lf 1423171021246464044) (lf 1044962122311188646) (lf 3482023)) (node (lf 963857191810515078) (lf 58829174317131) (lf 111225898279995991999184976) (lf 16644292728)) (node (lf 3825541159) (lf 102158438002440724053245970) (lf 136905641238745) (lf 827459)) (node (lf 8929061900174174208146) (lf 51133398278171) (lf 3326245) (lf 8929061900174174208146))) (node (node (lf 10403045515) (lf 9298023808193998979228) (lf 136905372803241) (lf 3449251)) (node (lf 102814874558603) (lf 1679437) (lf 64329148424243) (lf 15436374118)) (node (lf 12550758539) (lf 14832804051) (lf 1925339) (lf 119861129461846)) (node (lf 31339772698647) (lf 68725718605909) (lf 3293511) (lf 31339772698647))) (node (node (lf 13892837519) (lf 1745101) (lf 130307900137643) (lf 3539327)) (node (lf 10671571094) (lf 100949364644900102929432590) (lf 66528306159701) (lf 126456051843126)) (node (lf 11879669903) (lf 47834326425623) (lf 1056887) (lf 16107044965)) (node (lf 66524279136309) (lf 14765719760) (lf 3490135) (lf 66524279136309))) (node (node (lf 99516339626131) (lf 127008023044231) (lf 132507057873069) (lf 16644276344)) (node (lf 1482921) (lf 132505178595533) (lf 8121147507) (lf 136351925076026)) (node (lf 132504104607917) (lf 5973401685) (lf 3293443) (lf 138554706460786)) (node (lf 34638576050203) (lf 893029) (lf 3539303) (lf 34638576050203))))) (node (node (node (node (lf 9518817198302440800262) (lf 103916399648939) (lf 57731273252903) (lf 3441003)) (node (lf 5838659591) (lf 5973286983) (lf 1135037413930401964) (lf 12483543098)) (node (lf 56628540137479) (lf 16174948553) (lf 7986896983) (lf 14631305306)) (node (lf 63225878470707) (lf 8120901705) (lf 3482023) (lf 63225878470707))) (node (node (lf 13355835527) (lf 103916399665309) (lf 62129454243913) (lf 3473779)) (node (lf 729145) (lf 99740291179273090748661770) (lf 132507057856689) (lf 12483584058)) (node (lf 15637749927) (lf 133605361377491) (lf 136905574121656) (lf 16643981379)) (node (lf 7852236853) (lf 14832853203) (lf 3506487) (lf 7852236853))) (node (node (lf 13624500363) (lf 12953551032) (lf 1117020816129196200) (lf 3375485)) (node (lf 120407194820747) (lf 15906480331) (lf 16443662563) (lf 16241680498)) (node (lf 7315365933) (lf 16443482325) (lf 68727329235005) (lf 133055269191766)) (node (lf 93696104730988573316399126) (lf 14832853149) (lf 3440975) (lf 93696104730988573316399126))) (node (node (lf 3422740499) (lf 56630687948871) (lf 1062978719843958954) (lf 12483526714)) (node (lf 352291) (lf 113813078204559) (lf 112434676557187076642734132) (lf 138550679928886)) (node (lf 11812552846) (lf 119311441748167) (lf 974943) (lf 133056342933606)) (node (lf 136901614297269) (lf 1859683) (lf 3490139) (lf 136901614297269)))) (node (node (node (lf 1204363) (lf 12550824107) (lf 108203214782563297027211302) (lf 3244397)) (node (lf 118208171532435) (lf 15638012103) (lf 7584211023) (lf 14362591318)) (node (lf 12282290311) (lf 63227757764691) (lf 7986667575) (lf 16107700336)) (node (lf 133602945179827) (lf 16711885015) (lf 3522823) (lf 133602945179827))) (node (node (lf 7305658333200028598407) (lf 106115557073053) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 50031738707979) (lf 120410282221707) (lf 132506990739632) (lf 13825064995)) (node (lf 1400875) (lf 981902380739747986) (lf 2072819) (lf 13825253454)) (node (lf 12685090997) (lf 14832853147) (lf 3326269) (lf 12685090997))) (node (node (lf 1171471) (lf 614467) (lf 13355938164705535475786) (lf 3473789)) (node (lf 846763051944411276) (lf 15906611405) (lf 16309313747) (lf 102266795671606)) (node (lf 12685025453) (lf 48934106587207) (lf 14020102025498287898684) (lf 126458467762266)) (node (lf 100617327796375) (lf 14832738461) (lf 3162451) (lf 100617327796375))) (node (node (lf 10403111059) (lf 127007486189767) (lf 62129722712109) (lf 14362574934)) (node (lf 1466531) (lf 114363102445710) (lf 134706483601589) (lf 117660227125306)) (node (lf 7583703085) (lf 118761685926086) (lf 778303) (lf 133056611369066)) (node (lf 136902151184565) (lf 106994141370980030466244642) (lf 3309923) (lf 136902151184565)))) (node (node (node (lf 1105927) (lf 1548349) (lf 127558852821190) (lf 3408241)) (node (lf 118209782210711) (lf 15638143177) (lf 1974385) (lf 15704768618)) (node (lf 8486322021408760414342) (lf 63227757748243) (lf 113643749955258445950943288) (lf 13825065027)) (node (lf 133602945163411) (lf 1117012018962530504) (lf 3227941) (lf 133602945163411))) (node (node (lf 5033517067) (lf 9298023808194401697948) (lf 136904835915977) (lf 3375481)) (node (lf 120407194837147) (lf 129206509461643) (lf 1085497268139327664) (lf 14630469667)) (node (lf 12550774955) (lf 6241820755) (lf 1990891) (lf 133054732320846)) (node (lf 16443220149) (lf 14698504347) (lf 3260741) (lf 16443220149))) (node (node (lf 10671480967) (lf 11953940565911115726914) (lf 15906726115) (lf 3441023)) (node (lf 990895282651824268) (lf 61028197556295) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 15906349229) (lf 48934106488855) (lf 139104664527069) (lf 136354072559706)) (node (lf 101167352037526) (lf 6376087631) (lf 3408215) (lf 101167352037526))) (node (node (lf 14161240211) (lf 127008023109831) (lf 110016382146554406048989228) (lf 15704752234)) (node (lf 1417379) (lf 7583965263) (lf 1117027414004367540) (lf 128655343566906)) (node (lf 12953460905) (lf 118211594469526) (lf 8658034801) (lf 136355548954736)) (node (lf 1116998273120764072) (lf 133056612294818) (lf 3424615) (lf 1116998273120764072)))) (node (node (node (lf 4764917767) (lf 106115557187765) (lf 127558852591782) (lf 3539313)) (node (lf 963870386419851410) (lf 58829979639883) (lf 111225898279995991999184944) (lf 16912728188)) (node (lf 7046766631) (lf 120410953392339) (lf 136905641238713) (lf 15435874371)) (node (lf 1482805) (lf 12765570287955625001034) (lf 3162411) (lf 1482805))) (node (node (lf 11476787339) (lf 4228341815) (lf 132506789159081) (lf 3473785)) (node (lf 120407060603019) (lf 5436448843) (lf 13651122103080490647634) (lf 15704809578)) (node (lf 15772115115) (lf 16443416787) (lf 1925307) (lf 14362124374)) (node (lf 34638307680295) (lf 68725718605901) (lf 3244363) (lf 34638307680295))) (node (node (lf 927828394254614662) (lf 14228750536) (lf 15772442827) (lf 1294492)) (node (lf 10671571086) (lf 100949364644899552838074382) (lf 66528306159669) (lf 128655075131446)) (node (lf 11879637135) (lf 103367511432038939215151174) (lf 1056879) (lf 16241279077)) (node (lf 66524279136297) (lf 1802456) (lf 3359067) (lf 66524279136297))) (node (node (lf 117108525670547) (lf 963883583378350214) (lf 139104396091597) (lf 16912711804)) (node (lf 1482925) (lf 14027448521) (lf 8121147495) (lf 138550948364346)) (node (lf 132504104607913) (lf 66526426882121) (lf 3326211) (lf 138555109113976)) (node (lf 11584834534455804051498) (lf 958565) (lf 3178857) (lf 11584834534455804051498))))) (node (node (node (node (lf 1138823) (lf 12685107379) (lf 108203214782563847118798918) (lf 3457387)) (node (lf 5838921751) (lf 7047094345) (lf 1135039063399170220) (lf 1573022)) (node (lf 12282306727) (lf 1080978823360118984) (lf 7986896951) (lf 1572965)) (node (lf 63225610002451) (lf 14564384981) (lf 3514795) (lf 63225610002451))) (node (node (lf 11208417415) (lf 103916399599773) (lf 62129454243881) (lf 3506547)) (node (lf 10330573028832359645192) (lf 120410416455883) (lf 132507057660081) (lf 1572899)) (node (lf 12416589993) (lf 120410953375891) (lf 136905573990584) (lf 16912449603)) (node (lf 12416622771) (lf 121510733439131) (lf 3522871) (lf 12416622771))) (node (node (lf 95118293049483) (lf 12953551024) (lf 1117024664621220008) (lf 3391869)) (node (lf 120409073901723) (lf 14832771277) (lf 16443662547) (lf 16643981347)) (node (lf 11879686315) (lf 14832803989) (lf 14020102025498824900700) (lf 136353804124246)) (node (lf 101717107957927) (lf 16980353237) (lf 3457359) (lf 101717107957927))) (node (node (lf 5570224147) (lf 47834057990151) (lf 1941613) (lf 1573020)) (node (lf 811043) (lf 114363102478534) (lf 139104933028083) (lf 12886425658)) (node (lf 11812520078) (lf 119311441748119) (lf 974911) (lf 136354877866086)) (node (lf 106115288719529) (lf 63229100089443) (lf 3318163) (lf 106115288719529)))) (node (node (node (lf 1335435) (lf 12550824091) (lf 128108608643271) (lf 3309933)) (node (lf 118209782145171) (lf 14564335817) (lf 7449960551) (lf 14631026778)) (node (lf 15503646887) (lf 63228026200147) (lf 2039929) (lf 16241918066)) (node (lf 102816485367955) (lf 136903762043081) (lf 3227925) (lf 102816485367955))) (node (node (lf 73735) (lf 139101174472877) (lf 136905372803303) (lf 3309941)) (node (lf 87421711769747) (lf 129206375243915) (lf 1085497268139327664) (lf 13825761358)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 2072811) (lf 126457662455886)) (node (lf 12416622741) (lf 14698569931) (lf 3350935) (lf 12416622741))) (node (node (lf 10671480971) (lf 680003) (lf 13355938164705535475754) (lf 3359103)) (node (lf 990878240020267148) (lf 14832738445) (lf 16309313715) (lf 12886392886)) (node (lf 11879686285) (lf 48934106587159) (lf 16980549853) (lf 128657491050586)) (node (lf 828762948696850582) (lf 16980353181) (lf 3277139) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 113812943986823) (lf 68726792478765) (lf 14631010394)) (node (lf 1859747) (lf 113813011087502) (lf 139104933028053) (lf 119859250413626)) (node (lf 7583703081) (lf 972895731106496662) (lf 14093888997944969642046) (lf 136355146301546)) (node (lf 136902151184553) (lf 133606435250403) (lf 3342691) (lf 136902151184553)))) (node (node (node (lf 1543626759) (lf 68723570860085) (lf 127558852821158) (lf 3441009)) (node (lf 118209782145159) (lf 1663051) (lf 62129856946281) (lf 16107421808)) (node (lf 1384489) (lf 63228026183699) (lf 113643749955258445950812216) (lf 14362001475)) (node (lf 6863008549520194945170) (lf 1794139) (lf 3260709) (lf 6863008549520194945170))) (node (node (lf 9597722763) (lf 9298023808194401632412) (lf 136904835915945) (lf 3408249)) (node (lf 102814874558611) (lf 981897982156300426) (lf 1990771) (lf 14631067738)) (node (lf 11611234443) (lf 7852433491) (lf 1990875) (lf 136353267253326)) (node (lf 1499191) (lf 990912328639266970) (lf 3293509) (lf 1499191))) (node (node (lf 113810124955783) (lf 1679561) (lf 130307900334251) (lf 3473791)) (node (lf 87421577519247) (lf 100949364644900102929465414) (lf 2007157) (lf 119858981978166)) (node (lf 8707709976289488486540) (lf 52232641470535) (lf 139104664395965) (lf 138553095848026)) (node (lf 100617260679318) (lf 6376054863) (lf 3424599) (lf 100617260679318))) (node (node (lf 14161436819) (lf 118211393151111) (lf 139104396091627) (lf 16107405424)) (node (lf 1482915) (lf 7583965261) (lf 1135041812513849524) (lf 131953878499386)) (node (lf 16174686377) (lf 1777753) (lf 3162371) (lf 138554572243056)) (node (lf 1531963) (lf 827491) (lf 3457383) (lf 1531963)))) (node (node (node (lf 79187223900077411688054791) (lf 106115557187757) (lf 127008761233574) (lf 3359091)) (node (lf 963870385950048390) (lf 50033081278475) (lf 111225898279995991998988336) (lf 12214255651)) (node (lf 7046897705) (lf 133605092925651) (lf 136905641107641) (lf 15704342595)) (node (lf 4094074931) (lf 12765570287955625000986) (lf 3359031) (lf 4094074931))) (node (node (lf 13624270987) (lf 106115557171377) (lf 136904835670185) (lf 3506553)) (node (lf 102815008776339) (lf 7315529805) (lf 13651122103080490647602) (lf 16107044899)) (node (lf 15771984011) (lf 14832836821) (lf 1794235) (lf 126458199326806)) (node (lf 93696104730989123407855654) (lf 14832853205) (lf 3342667) (lf 93696104730989123407855654))) (node (node (lf 401423) (lf 1630279) (lf 15772442795) (lf 1277987)) (node (lf 10671538318) (lf 114912858300615) (lf 68727329415221) (lf 131953610063926)) (node (lf 11476983951) (lf 103367511432038939215151126) (lf 1056863) (lf 16643981413)) (node (lf 8120639543) (lf 1802448) (lf 3391835) (lf 8120639543))) (node (node (lf 116560313360530) (lf 1035941177416278150) (lf 139104396091565) (lf 1294371)) (node (lf 98967590600866) (lf 132505178595529) (lf 8121147479) (lf 1572931)) (node (lf 1080969475564863656) (lf 5973401673) (lf 3350935) (lf 1080969475564863656)) (node (lf 11584834534455804051482) (lf 1892455) (lf 3342697) (lf 11584834534455804051482))))) (node (node (node (node (lf 1204359) (lf 12685107371) (lf 108203214782563847118798886) (lf 3506539)) (node (lf 47832446984199) (lf 14027399367) (lf 7584211051) (lf 1294403)) (node (lf 15503532199) (lf 1728595) (lf 7986798679) (lf 15436611686)) (node (lf 102816619602099) (lf 136903762043093) (lf 3547567) (lf 102816619602099))) (node (node (lf 13355901063) (lf 106115557138589) (lf 66528037642313) (lf 3539315)) (node (lf 1269787) (lf 129206509478091) (lf 132506789224625) (lf 1573027)) (node (lf 15637815465) (lf 133605092909203) (lf 1121530463204868280) (lf 117661569302606)) (node (lf 12685058227) (lf 14832853195) (lf 3359035) (lf 12685058227))) (node (node (lf 112710479093899) (lf 12953518256) (lf 1925227) (lf 3416479)) (node (lf 8043618171440365453450) (lf 15906513101) (lf 134706483716307) (lf 16644333688)) (node (lf 12684992683) (lf 1761367) (lf 14020102025498824900668) (lf 138552827412566)) (node (lf 101717107957911) (lf 14832803997) (lf 3490127) (lf 101717107957911))) (node (node (lf 10134659219) (lf 98531217821732469624815622) (lf 68727060930667) (lf 1278019)) (node (lf 1368227) (lf 936862535504150670) (lf 136905641320661) (lf 12482797626)) (node (lf 11409866894) (lf 119311441649815) (lf 909407) (lf 138553901154406)) (node (lf 136902151184567) (lf 106993846205060452603936802) (lf 3514795) (lf 136902151184567)))) (node (node (node (lf 1335443) (lf 12550758555) (lf 128108608413863) (lf 3285391)) (node (lf 100615985488007) (lf 15638077641) (lf 7449960527) (lf 1294437)) (node (lf 15503515783) (lf 63228026216531) (lf 66528306077753) (lf 16644571256)) (node (lf 102816619585683) (lf 16711885013) (lf 3522841) (lf 102816619585683))) (node (node (lf 4899282953) (lf 139101174472861) (lf 132506789404873) (lf 3342709)) (node (lf 87421711769739) (lf 129207314800843) (lf 132506990543024) (lf 14362001443)) (node (lf 58827831861259) (lf 1089990970819895442) (lf 2072795) (lf 128656685744206)) (node (lf 16443187381) (lf 120410684874907) (lf 3547567) (lf 16443187381))) (node (node (lf 113810124955787) (lf 811075) (lf 13355938164705535279146) (lf 3383707)) (node (lf 990895282651873428) (lf 1695823) (lf 16309182643) (lf 12214362166)) (node (lf 15906250925) (lf 52232775721031) (lf 16980484317) (lf 131956025983066)) (node (lf 101167352135846) (lf 9298154428528259072156) (lf 3293523) (lf 101167352135846))) (node (node (lf 14161207443) (lf 127008023060679) (lf 68727060930637) (lf 1278053)) (node (lf 10773348927599370633250) (lf 1712209) (lf 139104933028021) (lf 12483076154)) (node (lf 12953460909) (lf 118761685926038) (lf 8658067577) (lf 138554169589866)) (node (lf 864792845495992488) (lf 128658297348258) (lf 3359079) (lf 864792845495992488)))) (node (node (node (lf 4764852231) (lf 68723570860077) (lf 1044962122311188646) (lf 3457393)) (node (lf 819742003734659206) (lf 50033081294923) (lf 62129722695761) (lf 16241639538)) (node (lf 3288670247) (lf 102157552558725185994768402) (lf 113643749955258445145505848) (lf 14630469699)) (node (lf 8929043885775664726162) (lf 52233044189267) (lf 3309861) (lf 8929043885775664726162))) (node (node (lf 10403029131) (lf 9298010295745849426076) (lf 136905372803273) (lf 3424633)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 64329148555347) (lf 15435874339)) (node (lf 15772000427) (lf 14564368595) (lf 1990843) (lf 138552290541646)) (node (lf 31339772796951) (lf 1810525) (lf 3342661) (lf 31339772796951))) (node (node (lf 13892706439) (lf 1745097) (lf 15906726059) (lf 3506559)) (node (lf 87421510402190) (lf 100949364644900102929465358) (lf 68727597867123) (lf 12214640694)) (node (lf 11879669927) (lf 52232641470487) (lf 1139544861982818492) (lf 15435874405)) (node (lf 1515577) (lf 14832836817) (lf 3473751) (lf 1515577))) (node (node (lf 1243039680132456466) (lf 127007486173319) (lf 132507057873101) (lf 16241623154)) (node (lf 1417385) (lf 14027448525) (lf 1135043461982617780) (lf 133053390143546)) (node (lf 16174817457) (lf 66526426882133) (lf 3187075) (lf 136355683172466)) (node (lf 33539064422427) (lf 860261) (lf 3506535) (lf 33539064422427)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 1908841) (lf 3391859)) (node (lf 963870386419851398) (lf 58829174300683) (lf 111225898279995991730552880) (lf 12215148598)) (node (lf 11879653543) (lf 118211795902611) (lf 136904835801273) (lf 16107044931)) (node (lf 4094107701) (lf 12765570287955624935450) (lf 3408183) (lf 4094107701))) (node (node (lf 11476885643) (lf 106115490054320) (lf 1117024664621465768) (lf 3539321)) (node (lf 120407194820755) (lf 14027432139) (lf 13651122103080490516530) (lf 16107462768)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 1135040162709586106) (lf 128657222615126)) (node (lf 93696104730989123407855638) (lf 14832853197) (lf 3359055) (lf 93696104730989123407855638))) (node (node (lf 1204243) (lf 47834058006599) (lf 129207851638955) (lf 1335452)) (node (lf 87421510402190) (lf 114912858300559) (lf 68727597867093) (lf 133053121708086)) (node (lf 96768433111182) (lf 103367511432038939215052822) (lf 1056831) (lf 128658296356966)) (node (lf 8120639529) (lf 1769680) (lf 3440987) (lf 8120639529))) (node (node (lf 1237015) (lf 1035945575462789254) (lf 132507057627309) (lf 1335454)) (node (lf 1368103) (lf 16174948559) (lf 8121147447) (lf 13825998926)) (node (lf 1466419) (lf 8120901719) (lf 3416479) (lf 1466419)) (node (lf 11584834534455803985946) (lf 57731273482311) (lf 3359083) (lf 11584834534455803985946))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb23bec32306d5 0x96a3bfc4890916 0xa1c1744781851a 0x13ec202478385da) (w 0x1e1e32785ee8f0b 0x18523c4c6390c6d 0x127c3c5c6370c72 0x108427d85108f1b)) (q (w 0x1624326856c8f1f 0x1e4e32786328f23 0x16062c086370a29 0x18ca31bc64f0c99) (w 0x1e3c20287958f0e 0x1e5e27d84890842 0x17d22d3c64f0b4d 0x1e6620585f58b06))) (q (q (w 0x18dc319479b8c76 0x1e4e3c9859c8c6f 0xbaa3cec1230889 0xafc3c0479f803e) (w 0x18423d1c2eb0f43 0x193632687a58c9e 0x59a31ec5850c79 0x1e343c747a78276)) (q (w 0x195e32b856c8f1b 0x1ea627d84fd0e79 0x1eae243848d0ec1 0x1ea43b285070e89) (w 0x13f428586e08f53 0x1d1427f86d28f5b 0x1e8c17647ad8f5a 0x13ec27f86d88f47)))) (q (q (q (w 0x1b8428487648f5f 0x24c06f47af8f5e 0x1ece15482e48f63 0x151a3dac1af09ed) (w 0x8562b784e1042a 0x1ede143828d06e1 0x126a2f7c7a50bdd 0x108428b87b98f16)) (q (w 0x13ec246856f08ce 0x1ef60d281948f77 0x16323dfc4750951 0xcdc3d0458d8c62) (w 0x1f0e08684148f83 0x1c2c3668707085a 0x5dc12347c58e1e 0x1f2617f83de8f8f))) (q (q (w 0x423e5c05901b5 0x16436847cd8d62 0x1f4602680108f9f 0x1b243e847d38d3e) (w 0x1a14117869a8fa3 0x171630c85c48fab 0x171a3ebc30307bd 0xf4434645c78bce)) (q (w 0x1f6e11d86828fb3 0x422edc64f0bb5 0xf443a346b58d6a 0x1b2400847dd8eaa) (w 0x1f8635380108fbf 0x16da351c6a30021 0x1f8e2cc82530afa 0xf143f2c2fb04b5))))) (q (q (q (q (w 0x1f9e1ed83df0792 0x1f923f4c27305c9 0x194c2b647e5877e 0xf241e2825a8ca7) (w 0x1fb60a782448fd7 0x1ce23f7c0590e51 0x96a3f8c3d307aa 0x1fd637f87f385ee)) (q (w 0x1fde34483d50d15 0x1fe636983d10da9 0x2fc3fdc0c30021 0xf5435887390ffb) (w 0x193c2ce47ff87a6 0x18f631e85148b3b 0x17522c2c5850b45 0x193c2e845d58c72))) (q (q (w 0x42401c6331003 0x18f42ec469f8d3e 0x20162ea85c28c7b 0x912403c13502c5) (w 0x202e116880982de 0x1912406c10d03a9 0xef412d480f8c8e 0x204e02780da9023)) (q (w 0x5bc07e48158182 0x58a40cc6c9102f 0x5cc40c481b80b2 0x1ac635880fc9033) (w 0x3f240ec5b104a5 0x8b412246c98d92 0x1a542458688903f 0x1c2c24586fe9043)))) (q (q (q (w 0x3bc2be85989047 0x16662e8835e8afb 0x205a2e8c04d01b5 0xc941b7481782e6) (w 0x209e02787e0904b 0x20a607380eb03a9 0x31406080bd0d69 0x30402680de9057)) (q (w 0x209e41386fe905b 0x1f82417c0590dfd 0x37a418c0c1017a 0x13e4386483380b2) (w 0x140c38648358e1e 0x5dc12048378e02 0x20ee05f80d89073 0x1faa41ec64f0b7d))) (q (q (w 0x191c2ee483f8606 0x1a6a420c5d30bbb 0x20fc34a48438ade 0x15bc38748458d36) (w 0x1cdc17f8774908f 0x212e27285209093 0xf72426c5730e1d 0x213e12d87eb0602)) (q (w 0x21463a0842d0e79 0x214e34b830f0d19 0x215608384310835 0xd7c20485f50bad) (w 0xba416083dc90af 0x91242cc05905ee 0x3ac0e7485b82f2 0xb0412d485d81ce)))))) (q (q (q (q (q (w 0x73a42fc3dd05ca 0xbdc42f4861834e 0x219631c85c290c7 0x21740868861102d) (w 0x1f663ec868a90bb 0x219e34a84870d25 0x59a434c10d0835 0x9fc021886b821a)) (q (w 0x21b602882eb05d2 0x1a4a437c30f0e95 0x214a438c689091e 0x1c32429c53d0a6e) (w 0x14dc439c703061e 0x14cc43948758a7a 0x108420448778a72 0x21ee348869510f3))) (q (q (w 0x108443d85ef093d 0x21ee34886950912 0x1c0405f83d10e05 0x423ffc7ff104e) (w 0x124439e48299052 0x1ab4008487d8e4e 0x21fe1f286928d5b 0x13ec43d48818d2e)) (q (w 0xa3c221487b8d32 0x1da2441c4af0956 0x1d0a442c48d0912 0x12c2443c5070a02) (w 0x185a444c28d0526 0xb1c24245838b06 0x222e32785fe8c2f 0x1e2c28b488d8c66)))) (q (q (q (w 0x7c2448c499111f 0x1882449c0f701f6 0x1e942ff46218c72 0x2256327861c8bff) (w 0x12c425582c70905 0x226644a8610912f 0x145a44dc1ab046d 0x17fc227489d8c66)) (q (w 0x169c31945ff893a 0x24404580108b4f 0x119c2108890913f 0x1fea448c5670aba) (w 0x37406d806b0122 0x228640786348ff7 0x1a62451c6410ae9 0x191c30f48a589ae))) (q (q (w 0x22a644a8632914f 0xd440df48ab897a 0x15fc319859f0a2a 0x157430e861f0b12) (w 0x1e4c28a43518ad6 0x12fc1ab8349037e 0xd462b5855d06a2 0x2fc1abc08901b1)) (q (w 0x187c32385f08aff 0x1876452869a8b13 0x15d62bb85750005 0x19222bbc28704fd) (w 0x2cc06d45818b02 0x229640786128c3f 0x12fa456c02705d5 0x1e4c28b48af89ae))))) (q (q (q (q (w 0x15dc17448b18382 0x22ce158857785da 0x90245ac145027d 0x3dc07c817b046e) (w 0x22e617e825a916f 0x22ee2b581830401 0x37a2c3c5870b51 0x3b41f845a980fe)) (q (w 0x22f602a80dc87e3 0xd4245fc2af05d9 0x1bc06c48c189ae 0x231621085169187) (w 0x127a2dfc7a50b7d 0x60c26047a5911e 0x13ce19f84f2911f 0x1812463c1770d29))) (q (q (w 0x53c0b146058c32 0x51c0a581628c33 0x232e08f81629193 0x1802466c18303f9) (w 0x9406e46018c8e 0x12062528480919f 0x362468c08b01b1 0x19042e548d3814e)) (q (w 0x94c18b85b10b97 0x235e26b873691ab 0xf7c3f2c3bd0fc9 0xbfc1ec48d987b6) (w 0x158c2ae88c491b7 0x237e233854a91bb 0xed2470c055119d 0xbdc12d83bd0642)))) (q (q (q (w 0x1543ff882705f6 0x1bfc34282ed05ca 0x1c041e8870307aa 0x238e06d86848fff) (w 0xf5437f87ff05c2 0xcdc1ec48e58e02 0xa43fe83b511ca 0x1c0c35386850ffe)) (q (w 0xcb2472c70107a2 0x1ff41da88e51186 0x1a9c34287ff0052 0x1c041e887030a6a) (w 0x239614483de9187 0xef41df825b05f6 0x1c0c1ea86ff1186 0x1ffe3ff870107a2))) (q (q (w 0x1a12461c1dd0e1d 0x23a601288e781ba 0x1c0c1d9c3b30f95 0xf5437f87ff07a2) (w 0x96a3ffc6850e02 0xdcc1b78269070a 0x23b63fe80d891d7 0xf4c34287030126)) (q (w 0xe24134837091df 0xf6416e837091e3 0x23ac12d83370672 0x1e841ee48f391e2) (w 0x23a247ac25b0582 0x119c24e48e98042 0x1ffc35388ee91ef 0x18e42f948e991d2))))))) (q (q (q (q (q (q (w 0x23be41780dc8c73 0x23a63ff809311d2 0x1fd247cc27305d9 0x96a3fac6ff05f6) (w 0x23a434248fb877e 0x23f601f80da91d3 0x44c08f88ff82c6 0x227c413836b04e6)) (q (w 0x1fd41c286a70116 0xdbc3ff4901859e 0x241601f88ca9207 0xe1447489011205) (w 0xb3c3fa86850ffe 0x94014836c9203 0x1ffc3fa83851202 0xa41b94901859e))) (q (q (w 0xcf412d4903804a 0xb143db836f120f 0x242e02c82e89213 0x2406480890d8d0a) (w 0x1e62487c0210ff5 0x1c1c2d0891187ca 0x1fc12e826f0386 0x158c1c4836f06d6)) (q (w 0x1ffc07f856b0ace 0x60c40888e90d9a 0x14f41df87090dca 0x14d41da870d0a72) (w 0x1a14381890f0ffa 0x1a9c48086ff07a6 0x168647486cd0ffe 0x1f82480c26905c9)))) (q (q (q (w 0xd9406f8021009a 0xc9434283db0ffe 0x1ffc2d083a30762 0x1bfc3fa890c921f) (w 0x243e487870307a6 0x209e37f8055104d 0x1f84089890501bd 0xbb4014827306d2)) (q (w 0xf4c37f8685104e 0x243c18d831f0e06 0x168447487ff0d4e 0x10c44f80dc8b43) (w 0x16843ff86a702c6 0x9cc089811f0d0a 0xa447487ff0d4e 0xa43fe80d6920b))) (q (q (w 0x232c089490f8d4e 0x96c1de83da9227 0x10c155891304de 0x1c0c487889f06ce) (w 0x241437f83d30d0a 0x168447487ff0d4e 0xa241b749058052 0xc94171890f84fa)) (q (w 0x2456014803d0022 0x9bc1b7838511e9 0x1c0c44f8325122a 0x1bfc00883d30d0a) (w 0xa448282e3007a 0x23d62d087ff0d4e 0xc941b9808b0d09 0x1a12482c8f50ffe))))) (q (q (q (q (w 0x245e37f891580b2 0x44482870307a6 0x241635385a1007a 0xdb248cc0bf01bd) (w 0xbac3fa831f070a 0x246438183d30dfe 0x241447a87ff113e 0x246634286a70022)) (q (w 0x1c0c1c483ad06d5 0x1ffc2d088f507a6 0x1bfc17d82ea875b 0xeb648288f5075a) (w 0x7bc48dc0fb02f9 0x48c222852502c6 0xc7419d83f30826 0xbfc1c2891306d6))) (q (q (w 0xb3c17582b30fea 0x23d447487ff0d4e 0x24641d68043120a 0xe141b548e98b42) (w 0x1c0c155825b0636 0xeb447a87ff07a6 0x1bfa1d6c5a11232 0xf6a1d6c3ad11d2)) (q (w 0x1f041b848e98672 0x16843ff89030f83 0xbac1d6802511ea 0x16861d6802111ea) (w 0xf4c34287fb0e05 0xeb401085a10dfe 0x110a1d6c6a70ffe 0x168625484af024e)))) (q (q (q (w 0x1fee1c2838904b5 0x96a3ffc27506e5 0x22a428a48f58722 0x95412c88629207) (w 0x241647382e310c7 0x2414489c7fb07bd 0xb7c38183d10e02 0x1fec1b6490591ce)) (q (w 0x24661e1866486db 0x5fc0ea4905920a 0xb7c48283dc923b 0x3dc0f9490591ce) (w 0xdcc1d780d8923f 0x1c041e987030d0a 0xebe48286ff07aa 0x1a9c1d7802311d9))) (q (q (w 0xf4c381868511ce 0xf6a1d7c9050dfe 0xec406c48ed8ff6 0x2cc33249058d0a) (w 0x241648283729243 0xed43fe805505d9 0x1fd419088269247 0x248c37f82e505da)) (q (w 0x1c0434283d50dfe 0xc861d786a7120a 0xbdc482c7fb06e1 0x1fd417242e785ce) (w 0xb9c413831f124b 0x1bfc1d783d10e02 0xc84381868507a6 0x1c0c1e8870106e6)))))) (q (q (q (q (q (w 0xce412d42e78642 0xb141b987b70643 0xebc37f82e505ce 0xdb41d280d8924f) (w 0xf4c3428703077e 0x24921b6c2e7124e 0xf4437f8703077a 0xb9c1b6870107aa)) (q (w 0x6bc27a42e7875e 0x1c0a1b6c5210a52 0xef447d49259232 0x249649283dc924f) (w 0x754494c07101b1 0xf4c48686fe9257 0x1452492c3af124a 0xb8406e492d86fe))) (q (q (w 0x1bfc49282e7125f 0xf4c49087029263 0xd8c1ed49339262 0x1c0c3808933076a) (w 0xebc49883d307aa 0x1a121d7c68505ce 0x1c0c1e986ff125e 0xebc162825b077a)) (q (w 0xb9e1738925050e 0xebe38383e50e11 0xb9c353889f0d09 0xed415588ec924b) (w 0x1a12497c9251232 0x2496492892f0186 0xb9c1b2891907b5 0x13542904919924a)))) (q (q (q (w 0x14940948440924b 0x10406d492f8a42 0x23f40b3493185da 0x1a1441383ad1267) (w 0x4f40b343ad87a6 0x227c04583ac926b 0x1a9c48c87030d0a 0x181422743ad85ce)) (q (w 0xf541d986fe913f 0x1a1438083d10e06 0x209c06d43b3875a 0x1a14173806f0762) (w 0x1c041e8870307aa 0x9c3fe4919875a 0xb923fec3b51246 0xefc3fa825b11ca))) (q (q (w 0xecc48c87fd077a 0xf541e886ff0e06 0xb9c1d687010d0a 0xbec3f942e78d4e) (w 0x185c0a987ec875b 0x1a9e02c82ec8767 0x1fb635a83d10f99 0x19b23f9c169048d)) (q (w 0x6ac12247fd87a6 0x19a2491c2471233 0x190c2a547fd8ffa 0xc45185b0926f) (w 0xf2c3fe48a384a6 0x24ee0d382429273 0x13da0cac7bd032a 0x1d4a27bc5550366))))) (q (q (q (q (w 0x4249ec73507a6 0xf4c35640f181e2 0x197c008493f8d6a 0x90c09281f08cbf) (w 0xc0c12d4941848a 0x1b541e986d09287 0xf7c16283da928b 0x95412c8393128f)) (q (w 0x1ca41e887269293 0x1ac06e494b8fe2 0x1f324a7c0db129b 0x3ba4a8c6ad07aa) (w 0x52c12147e38fc6 0x169c46e4953848e 0xf7414683da8b4f 0x1d041ea873092ab))) (q (q (w 0x25661ea866a92af 0x19a24adc28f07bd 0xf44376495992b2 0xf443a5495d8dd6) (w 0x10f4290495f8e7a 0x1d041e8874e92c3 0x2596037809c92c7 0x3724b3c28904f5)) (q (w 0x4a42924969809e 0x10441f8496b8a42 0x25be0f0881692db 0x25bc4b8c18903a1) (w 0x79c2224817902e 0x73c20e828b0252 0x14524b7c10d082a 0x135c31bc56d0c6e)))) (q (q (q (w 0x1774328497389f2 0x25de2b6839b12eb 0x25e614b829d1145 0x25ee14782870835) (w 0x120a4bec38b06dd 0x5ec255497f8596 0x121c233844a9303 0x261621684b09307)) (q (w 0xc4618883091145 0x250a47ac38f11e9 0x53c4bf49438602 0x118a4bfc4b10952) (w 0xa343d0825b058e 0x26261398372930f 0xba2465c8cb02cd 0x16f24c5c0410072))) (q (q (w 0xc151857b0b5a 0x15ee2c285d88547 0x8bc1214585837e 0x26360f282468b7b) (w 0x19442b6498f82f6 0x166632785989323 0x15b432286470ca1 0x94a323c5450c8b)) (q (w 0x190c2a345b78b6e 0x194602780de8c9f 0x10124c9c4a10a41 0x17622f7c4990bde) (w 0x1fc1af45d98bce 0x265e2c38658932b 0x1692100c56d0402 0x6fc32c85a58b5e)))))))) (q (q (q (q (q (q (q (w 0x2140ee89998ada 0x267617784989337 0x267e1b5802706dd 0x2686174802305c9) (w 0x91a4d1c02705d9 0x4a412349a583ae 0x26a601380dc934f 0x26ae4cf827d06d5)) (q (w 0x9fa4d6c37506d5 0x24ba4d7c2e51342 0xe2c1ec49b18716 0x26d616583dc9367) (w 0x16c2326c64d0ad9 0x16c612985e90c82 0x1e124dbc33711d1 0x4940e949b98842))) (q (q (w 0x105409085289377 0x42420a49bd886a 0x27064528544937f 0x104c20a802904f5) (w 0x271613b841c9387 0x1e76209879d0839 0xf7a4e3c42d0a41 0xa9c4d749c9875a)) (q (w 0x273612d83ad1397 0x11024e7c3b707b5 0xdd41ed49d18246 0x16d62da825293a7) (w 0x178a4eac38b1355 0x265c2b645e38bce 0x265e1c289aa8bcf 0x17ca0fec5e703f9)))) (q (q (q (w 0xbbc24f45e790ca 0x25d41ce45f382d2 0xcf41ef48658ada 0x98c16a497587ba) (w 0x2766139836a93af 0x101a4edc42d0951 0xe406e49dd81fe 0x27862ee839a93bf)) (q (w 0xfba4f1c1e70a49 0x3ac0cc43ef81da 0xfce07683f28333 0x4fa0cbc0eb032d) (w 0x39c089413f81d2 0x1ef607587bc8227 0x13da45ac0e91169 0x15cc3c744f78686))) (q (q (w 0x99e12482668f1f 0x10aa150c24b0541 0xfec271442b87ee 0x11ce1fc847289c7) (w 0xc6218bc24d062d 0x38c0984319849a 0xfa607283e88263 0xfaa1f3c0e507cd)) (q (w 0x13449a43eb81ca 0x1e5e2b98796926b 0x21720cac0eb0329 0x14141a8423d847a) (w 0x217627e88c086a3 0xa8a40bc00f102d 0x158c44842a38496 0x230612589789123))))) (q (q (q (q (w 0x17ba188c24d0621 0x21ec34845ef8912 0x25e6285899a90f7 0x72001c5790005) (w 0x1644077401d8b16 0x162e2c980ee8af3 0x3ba2c8c59501dd 0x16cc12940ef8b2e)) (q (w 0x164e32c856c84a7 0x163a2b6c6550ad9 0x16bc00e458f8b5e 0x165632085e8803b) (w 0x162a2cbc6410b35 0x183c2c8458b8c62 0x94e30782528b23 0x173a2cdc5e50b71))) (q (q (w 0x179400145af8bca 0x16ce2f285b48007 0x422d5c5ad0b55 0x3d400840e781ce) (w 0x3b6076801081eb 0x42074c0e90021 0x3cc00840eb81d6 0x16b6354801081e7)) (q (w 0x422dac67f0021 0x1b0c00845b98d72 0x179635f80108b9f 0x422f4c6c70021) (w 0x2407e40118d76 0x3600680fc8013 0xfa2007c00f01f9 0x93c1f340fd849e)))) (q (q (q (w 0xfa612783ea87cf 0xf9a07ec3f501f9 0xfd41f443e787ea 0xfae163848087d3) (w 0x16ca240c00510d9 0xf7a1bbc37b06ee 0xa6c4eb437b8716 0x17742e0460f891a)) (q (w 0x190617783dc8c63 0x53c07b84430961 0x19662d086558906 0x3aa33fc1c70f79) (w 0xf72354c00d0012 0xb2c25746b9876e 0x1afe450878e8d77 0x36c06c801f0139))) (q (q (w 0x1b1e326849c8d87 0x21b628a880306b9 0x26ba4cdc2f707b9 0x2c406749d7854a) (w 0x16940df49e5843e 0x27a640282da93cf 0xe824f5c47b0b41 0x29c06d49ed9082)) (q (w 0xf415b49ef8096 0x27ce17582e513e3 0x12a4258814f0905 0x27de17f83dc93eb) (w 0x228a4fcc4e7138d 0x3324fdc26504be 0x27f605780db006a 0x1e724ffc22b0489)))))) (q (q (q (q (q (w 0xcaa500c25d07c6 0x9641c94a0380de 0x19c0d8807c940b 0x6c606c80cd01a2) (w 0x106a503c8a50a8d 0x97420f8a0981fe 0x283600380c69417 0x283e0c9808903a1)) (q (w 0x1b1a508c42d12fd 0xc9c1b946c788ce 0x28561c789f89427 0x285e0b482130489) (w 0xd7250cc80f0a91 0x2144364a1b9082 0x287613f82ea90db 0x26bc15b803d000a))) (q (q (w 0x288623c84ae943f 0x21b2511c02101cd 0x97c460486d83ba 0x175a513c265144b) (w 0xf941ad844b0c0a 0x28a6187829b04c6 0xf943c7888d1305 0x49c4d3488d89ae)) (q (w 0x28ae04780dc934f 0x1f8e238846f0fc5 0x143c1238169093d 0x1844319851703ae) (w 0x1e72516c6330a22 0x84c1214a2f87e6 0x12540eb85471463 0x18cc32185110a2a)))) (q (q (q (w 0x28ce10e8244892b 0x193424c4a3582f2 0x28de21689c28c9b 0x1f251cc4790955) (w 0x1a606980d100d2 0x37451dc02306e5 0x28fe20f84a8947b 0x25de247829b12ed)) (q (w 0x105200bc01704cd 0x195a133c41f01fe 0x119c2a24a4189f2 0x974183836a9487) (w 0xdac037832e948b 0x50c2394a4786e2 0x104a239c5450a92 0x104a524c26f085e))) (q (q (w 0xa1c2544a4b84de 0xa3c2554a4d8516 0x5c16a4a4f895e 0x5416d401785ae) (w 0xf9a00ac26506be 0x15f42fe4a518bd6 0x16cc30684728bfb 0x294e26b8a428c1b)) (q (w 0x295620e828b0829 0xdc251fca3f0809 0x9c412d4a5784f2 0xa3414987be84e3) (w 0x296603881d08f7f 0x27d252dc94307b9 0x98c1ad4a5d8526 0x296c1c283da94bf))))) (q (q (q (q (w 0x95c1438a4694c3 0x95c1378a4694c7 0x95421789f494cb 0x299e0c881ce885f) (w 0xdb2534c09106e1 0x79c1204a6b8516 0x74c0d2819894db 0x23c0888a6f83aa)) (q (w 0x75c1ba852494e3 0xe341c3825a94e7 0x29de219841294eb 0x270a525c4331495) (w 0xdb253cc4130512 0x10b44e38a7b8686 0xcf4162878094fb 0x95c21b836c8f03))) (q (q (w 0x2a0623b84a894ff 0x2a0e27781e30a45 0x2a1612b828f06d9 0x4c62bc85970261) (w 0x165e32986210975 0x1492543c18f03a9 0x6cc27a4a8983c6 0x2a360f485289517)) (q (w 0x10e425581250a51 0x3e427a4a8f88ea 0x1fac1ed4a918882 0x14041878a5e9527) (w 0x2a064a18a8094bf 0x10ba544c4e91511 0xedc2a54a95851a 0xfa62d883e8952f)))) (q (q (q (w 0x9022d8c39107bd 0xfb45254a99843a 0x1df414383de9497 0x2a7600280969537) (w 0x26ba54fc2730825 0x1492550c2e50512 0x1e7c1b84aa389e2 0xcec12d479f84ea)) (q (w 0x95c1348a46954b 0x2aa626b8548954f 0x241a555c30706e5 0x107c20d4aad8582) (w 0x2ac615982e8955f 0x2ace193808d06dd 0xb9255ac2c30951 0xbe445c4ab7854e))) (q (q (w 0x2ae60e384d29173 0x96c17e843713e9 0xbf617e89009577 0x272a480c32706dd) (w 0x27c417549cb84aa 0x27ca4f8c2730fd2 0x2afe12a8abd84d2 0x90a32ac2c30ca9)) (q (w 0x54c1224ac18366 0x2ad655a89f49587 0x260232ac6550b41 0xb041904ac58862) (w 0x2b1e21985208643 0x2b261b982e30769 0xcba565c12f08a1 0x1bc4ec4acd866e))))))) (q (q (q (q (q (q (w 0x1e72567c27306e2 0x29da568c4130526 0xc3c1ae4a7784d6 0x2b56187835a95a7) (w 0x21b256bc3ad07b9 0xd8256cc4d7061e 0xf7256dc39b1082 0x2b7e1c88add8fd6)) (q (w 0x27ca570c28913e5 0x1efe12a82890f7e 0x1492571c3c107b9 0xd0c12d4ae589de) (w 0x2b7e56f83de95cf 0x12a2574c5c70c0d 0x266a575c25b0596 0x266e1c888f50fd6))) (q (q (w 0x23d2576c42d0825 0xf044fb4aef85ee 0x18b6001862c93ef 0x2bc60bc8ac30955) (w 0x149412183431515 0x2bd619f84f495e7 0x10843c64af78a46 0xa4c09384448f1b)) (q (w 0x138426f87e295f3 0x10a40ef851689bf 0x39a57dc5650abe 0x1a7a57ec02500de) (w 0x2c0601c8aff815a 0x362581c48b0f9d 0xfc0744b05803e 0x2c2617586d0960f)))) (q (q (q (w 0x1f8e21384290fc5 0x2bfa47bc48711ed 0x1441744aff815e 0xf2c1e3825a9617) (w 0x1e42587c3d9161b 0x3434f4b118a02 0x2c0c5844b13801e 0x5dc3664b098916)) (q (w 0x122c36e8889162b 0x2c663e78680962f 0xa2458b86d10f46 0xc9c4c44b1784ae) (w 0x2c760bb81609637 0x123c3688b1905d5 0x245894b198db6 0x2c8619e83dc963f))) (q (q (w 0x2c6458b847704b6 0xbc03b80a49647 0x18342c5807f03be 0xc54186819d06e6) (w 0xf9c25d84bd060e 0x182430585950b1a 0x1b3c3fd82b908e6 0x15841ba86d70d3a)) (q (w 0x135c2a485450286 0x225440786b90ab6 0x18fc31986350b1e 0x168420f83fd0a22) (w 0x143459184d70952 0x2c5c2b0855b06ea 0x1b8c36f8493088e 0x1b82017cb190a5a))))) (q (q (q (q (w 0x1b42017c02f0716 0x10b436c89cb0922 0x2c641c788f51502 0xb4c1d04077805e) (w 0xc17580ab0da2 0x18c20e85eb02b6 0x12fc00d83e307ce 0x225456a835d0976)) (q (w 0x144431988010bb6 0x12bc2d0841f07fa 0x1b8459184d70952 0xbc369830f00ee) (w 0x14b429d86e30d96 0x156c1ba869d0d9e 0x111c58b85670ac2 0x1b52017c6df1632))) (q (q (w 0x14cc58c802f0a72 0x2c24340402f9632 0xc04017c02f0dba 0x105a03bc48b0dba) (w 0x41c4c0816108aa 0x91c11381f10862 0x19843668177048a 0x1b7424886d9071e)) (q (w 0x2c5c03b825b0916 0x29648c81f080ef 0x122c36e8177048e 0xbfc01741df8d9a) (w 0xe82169c0770da2 0xc3c053807f1436 0x1fec36980db01ba 0xa5429986d50dbe)))) (q (q (q (w 0x1e8c17682590a72 0xdd416986dd1606 0x1dc36885670ac2 0x5c40b140778d02) (w 0x121c17f86dc85a7 0x1b6c24786d1061b 0xbb2017c02f00ee 0xcdc195407780a2)) (q (w 0xbc2088166862b 0x14b430c861688e7 0x1b6c09e847308c6 0x1b7424484870db2) (w 0x44c0b3447380a2 0xbfc239458d9196 0x58a239c05105d2 0x121c36e8043162a))) (q (q (w 0x14423982b30db6 0x135c24a86cc88e7 0xbfc57786dd0dc2 0x2c842b0855b06ea) (w 0x9741ba8ad51002 0x12562b38561005e 0x125412d83cb15ad 0x1b6413986d30cc2)) (q (w 0x14b4371802f162e 0x14e436a85330dbe 0x11dc1c585a08b1f 0x1b4a304c2ff1396) (w 0x182412d87fb092a 0x1b7c29686e3162e 0xff429c86d50a66 0x12562c784890dba)))))) (q (q (q (q (q (w 0xbfc2c7c90b0d01 0x125436d84870dba 0x182e19e88fa8c13 0x18360b288b502cd) (w 0xb8c15289f5081e 0xbfc297853d0c12 0x121c36e8473005e 0x125436d848d0db2)) (q (w 0x9cc58b8a048c13 0x125436d848d0db2 0xadc2c74619805e 0x182424a84730c32) (w 0x125418686da88e7 0x10b458a84b0861b 0x1b7436c830d08e6 0x125436d8487091a))) (q (q (w 0xe3c54088f4861b 0x123c36d842d08e7 0x122c36e84910db2 0x105224ac30d0da2) (w 0x115c257458f820e 0x1b7423b84ae8c13 0x11de24786db0916 0x11da30cc7890a21)) (q (w 0x122c36e8301162a 0x77a23bc30d0da2 0x8c014816502ea 0x2c5c23b87fb04f6) (w 0x122c36e8495005e 0x36a017c30d0da2 0x16417541df8162 0x11de19b8a02861b)))) (q (q (q (w 0xada24ac8011139 0x27a452f48cb857e 0x27b452f48fb84c6 0x21041ad4919861e) (w 0x89c58948418742 0x2d406749e98456 0x280e113824293db 0x28161158227163d)) (q (w 0x10224f6c07913d9 0x5823cac5170f2a 0x86c58f4a1b820e 0x52c2574b03843a) (w 0x2c4e16585a09613 0x33406781510091 0x2b4e2818ad2962b 0xcf454a8a110725))) (q (q (w 0x2c5e17986dc952b 0x1b641ef83dd152a 0xb5c369826305de 0x123c1e9808b05b6) (w 0x7c3e787d30536 0x1a7a54ac6db0096 0x28fa58cc06b1316 0x29ec2904a3f8bea)) (q (w 0x2c860c184bc94f7 0x2a461b68a91125d 0x12ea591c8990931 0x119424e45898b12) (w 0xdac57e8370964b 0x107c07f88b0964f 0x3aa458c413083a 0x220a594c06d003e))))) (q (q (q (q (w 0x59a595c0f702e2 0x22c41d4b2d81fe 0x22ee09588ba965f 0x3aa566cacd06e1) (w 0x30c06d4b3180da 0x44c07b813e9667 0x163401f860d0b1a 0x232e46582ea966b)) (q (w 0xfc3064b378d4e 0x1a9c3e082ea9673 0x9f23e0c2750ffe 0x243c1b94b3b8512) (w 0x2cf60b580ee921f 0x74a59fc10b0c19 0x39c0b34b41821a 0x2443e04b4381d2))) (q (q (w 0x10c2c647c180b2 0x2d1617582e904e6 0x1ad2498c04f1261 0x3725a3c0910116) (w 0xcdc1b84b498122 0x28aa5a5c2750ffe 0x7840cc4b4d80aa 0x10725a7c1d503a6)) (q (w 0xf9425d4b5184e6 0x2d560c184be96a7 0x12fa5abc2691521 0x60c0de4b59914e) (w 0xcdc1b187a296b7 0x2d7e139841a96bb 0x12a4526829306e1 0xa4c1458370949b)))) (q (q (q (w 0x114430085f096c3 0x8c59d4b638816 0x107259dc37306de 0xdba5b2c0210046) (w 0x1f325b3c31f067a 0x2725b4c08f0112 0x21725b5c0050016 0x23c598485d8306)) (q (w 0x151a5b6c1d3039e 0x10b420a48a19142 0x22449481d096df 0x31c02a80da9253) (w 0x266c3f34b718d6a 0x23c04487ec9337 0x135c3aa4b738fb2 0x16045294b758ea2))) (q (q (w 0x2dde57783dc8b03 0xb0415b4b7987b6 0x2df62b18b5296f7 0x325bfc28b04fd) (w 0x119c2a3415582aa 0x2e0e05780da9703 0x9fa5c2c4d30a7d 0x24c401f8b6b10d6)) (q (w 0x2e1e06d80dd000a 0x84c4af85a703fd 0x1d4c069841703ba 0x2de41ba834115f2) (w 0x2dc402483c707b6 0x4ec09b845f12ba 0x5943538b370256 0x1fe4012802702ce))))))))) (q (q (q (q (q (q (q (q (w 0x15ac5c38b730d6a 0x37406d806b014e 0xbdc3f887d90fde 0x258c17d83d1075a) (w 0x1ad22d3c94b05fe 0x169c175898b004e 0x1fbc06e80db00d6 0x252c3ec87f107a2)) (q (w 0x1fc61f284bc8b4f 0x127a3fcc38b0fed 0x182c1ee495d85e6 0x2dc605880d892bf) (w 0x149a5c4c5710931 0x173a293c28d051e 0x225c5c00d0012 0x4fa5c6c17302de))) (q (q (w 0x1a8a5c7c161028e 0x1a8a5c8c00d0012 0x14c06e4b938476 0x2e4e5c9869e972b) (w 0x2e5e376823b0da9 0xb5a3edc7db0d01 0x15ac2b4839f0c62 0x2e6607381608c63)) (q (w 0x2e6e006800901d2 0x58c0b080391445 0x2e760078b909447 0x65e1088537032d) (w 0xcba5cdc00f1735 0x2e861d28b9f8672 0x2e8e004800d0b69 0xa6c47b85bf05ad)))) (q (q (q (w 0x3c5d14ba585e6 0x22ae45585129747 0x15942af88a10a25 0x2e9e00787e09143) (w 0x2ea609981390012 0x2e9e004800d174d 0x15ac2b4855f1749 0x119c21088a0974b)) (q (w 0x2eb602987e09757 0x3d25d7c29b0e05 0x2eb25d8c04d00a6 0x3740398bad809a) (w 0x16406e4bb381b2 0x8ec41886e4976b 0x2ede08686cd021e 0x10740ea819307e5))) (q (q (w 0x2ee611d86cd175a 0x1c025ddca5504f5 0x10525dec70704c6 0x4840b04bbf87da) (w 0x97420e4bc1824a 0x2ce659c81669787 0x27825e2c7990bc1 0x18324f0c5c1061e)) (q (w 0x2caa5e3c167026e 0xc8c0634bc988fa 0x2f3604980dc9797 0x1645e7c10d1675) (w 0x1cc03881d5179a 0x2e9a5e8c0931052 0x277c5e84bd383c6 0x2d8422149df8126))))) (q (q (q (q (w 0x2f564a184b097a3 0x277e04989df01b1 0x7cc08581a503a9 0x484029816497af) (w 0x2f6e1158b9097b3 0x277e0498b9513bd 0x2f76372823b0d99 0x2f7e029804d1725)) (q (w 0x2c7a5f0c9df01ba 0x2f825c8cb910476 0x57c09a8b930122 0x7b45ef8b9102de) (w 0x2f864ef8bdd03d6 0x5bc5f1c1470489 0x5bc0b089df17ba 0x7ac0f68be1001e))) (q (q (w 0x19825f0c9df17ba 0x58c580c0d91602 0x2f9611d80070116 0x5bc5f28bdf02c5) (w 0x7ac0f6823b163e 0x5bc5f189df17ba 0x7ac0f6823b163e 0x198a5f2c9df17ba)) (q (w 0x9140078be78456 0x2fa65ee815b17be 0x2e445c9816f100d 0x2fa406e808b004a) (w 0x7ac0f68be117ca 0x19825f0c9df17ba 0x36c0488be595fe 0x2fa611d89df01ba)))) (q (q (q (w 0x2c025f5c4750955 0x2fa402987d30116 0x44a3e9c23b13be 0x58c0b080530242) (w 0x1bc421086f49603 0xf7c3f58a650606 0x16cc59e4be987b6 0x15f42f680fc967b)) (q (w 0xb1c0d5855697db 0x1fac09083dd03e2 0xfcc1c487fb082a 0x14bc295852d17d2) (w 0x2f525f7c41f0df2 0x2fc60bb8a61078a 0x6bc29584f317d1 0x10843788bef0a5e))) (q (q (w 0x1be420f8bf10dea 0x2fbe14d82d497d3 0x2a7c12e86e905e6 0x2e5c37983f30826) (w 0x15a4297852b0a5a 0x24cc5c94bf38ad6 0xdcc045809117be 0x3fc0dd84c1060e)) (q (w 0xf943c2840704ba 0x15a42b2852d0de6 0x6ee44a87870d96 0x1bda3c2c29b05ad) (w 0x1bd45f986f10376 0x6ee5ee883d17e2 0x10fc2228af914c9 0x6ac122852f02ee)))))) (q (q (q (q (q (w 0x14ac0dd812903e2 0x1f4c5f086f917d2 0x256a0ddc9df17ba 0x9140bb844515f2) (w 0x24ce09481f10356 0x2f7c4adc0ad11a1 0x4841228165046e 0x2f8444981f102e6)) (q (w 0xc125f8c9df17ba 0x44c12b833913b2 0x30c0578167079e 0x22c04886a3007e) (w 0x145a5f9c0dd01b6 0xf3431983db06ea 0x15942af8be90376 0x198c5f086f903ae))) (q (q (w 0x6ee4ef8bdd0fa6 0xf2c1ee82c901a5 0x12405680ca97d3 0xf7c5f9804d17be) (w 0x5dc5f487fb07b6 0x3e40d681ab048a 0x2f7433181bb17e2 0x277c3e98be11126)) (q (w 0x1f4e05e88d08377 0x20c2468c10b03a9 0x2eb406e80db0122 0x81c1224be18fa6) (w 0x2fce5f08bf182b2 0x2445fac0b10cbd 0x1f4c5f980dd01b6 0x2fd25f9c1bb0272)))) (q (q (q (w 0x37406d80910182 0x2fd25fbc1bb0fa6 0x1f4c5fb804d00a6 0x2e942f24bf98376) (w 0x2d1c5cc816902ee 0x14ec29e87df0022 0x1ab40258bf30a62 0x2fdc026805300b2)) (q (w 0x2fe406c81bb0fa6 0x2a7a5a3c1bb17c2 0x96a5cccacf0a3e 0x8c06f431f863e) (w 0x235c3994be186e2 0xf6c4a383ce91af 0x15942af8ad897e7 0x84256cc37f0ad6))) (q (q (w 0x65a5fbc0db1652 0xf3a0cbc21100da 0x86c1214bf9867a 0xa7414b831097f7) (w 0x83e1078166852f 0x14f40088ba50d69 0x12c11087d10a76 0x5a40bb85e50486)) (q (w 0xa7602680590d5a 0x3c10d818d0421 0x1f460ac816f02e6 0x1225fec2071781) (w 0x32c06782cd859a 0x30065d681de97ff 0x8fe029829d047d 0x8fc5a3809d01b1))))) (q (q (q (q (w 0x300410f80db00a6 0x13432f423f8162 0xa7606d823f00a6 0xf7a600cbad01b5) (w 0xbcc2ff4c0386ea 0x17fe2b4855f0536 0xf7c5f982570609 0x374012820e980b)) (q (w 0x30432f8053053a 0x3a107c23f053a 0x8fe10d82470242 0x83c14ec0bd01b5) (w 0x2c5416483dc980f 0x302e1db8c09819a 0x1b7c14d89e11529 0x2c3a4f0c6d30daa))) (q (q (w 0x2b4c21982ef06ea 0x17142ea841305ae 0x98c2f085df0e0e 0x2b6c1cd870f04ba) (w 0x1c3443a829b15b2 0x15944f087010e06 0x12c3e9856b0ad2 0x14f42a08c07105e)) (q (w 0x14ec29b83f30e12 0x83c05e80d900fe 0x2c06c80671816 0x1c422efc20f017a) (w 0xf3a2efc5df0a62 0x1992417c25504ae 0x56412245df8bbe 0x2a56417895493c3)))) (q (q (q (w 0x8743e8823f02c1 0x177c603800b17ee 0x2fc410780bd01b2 0x1a12107cc070bbe) (w 0x91a11fc20f048a 0x87c32d45df83da 0x83c342823f847e 0x2c05a8bfe95b7)) (q (w 0x86c0b781ad0cb6 0x2fc62338692961f 0x2e8c10d8b0f0485 0x1a1456d816f02e6) (w 0xedc2c04adb841e 0x157c1ef83dd06ea 0x274a2c0c4d70aca 0x4ec44b4b0f876e))) (q (q (w 0xbbc6014bf782c2 0xbcc4d086889807 0x113c24e829505de 0x190c325888b0b06) (w 0x12743c585148c97 0x16041ed82ef06ea 0x119c2b485650abe 0x187452983b7180f)) (q (w 0x3a432585370d2e 0x75c56d812b0272 0x14c434d869308ce 0x86c12181eb0d32) (w 0x1a540b781731746 0x15a40b4868502ee 0x25a325c20f0abe 0x1a2c5d0836f133e))))))) (q (q (q (q (q (q (w 0x160456c8c0707ae 0x14dc34686970c3a 0x1a4c32582110a7a 0x1a540b4868115b6) (w 0x75c0bb85310d36 0x90c0f58699034a 0x5bc0b98ba30436 0x25e29d820f0d0a)) (q (w 0x8fa325c10f02c9 0x25e1078685012e 0x14ec29b83f30829 0x7c0128164841f) (w 0x2b6e27d8790847f 0x301e231853307e1 0x148c292829313a1 0x59401d813e9817))) (q (q (w 0x48407b8bc1181b 0x108424d4c0f824a 0xd6c40282d49823 0x95c4a1842e900b) (w 0x304e21684aa885f 0x12ca60ac3910fad 0x25842948553024a 0x15043f588450722)) (q (w 0xf62259c4390926 0x12cc1ed45539286 0x23d41808ade908b 0x305e1b5868a92c3) (w 0x258429481ed0d09 0x1a124b0cba30872 0x13bc2928c1983d6 0x213a422c8451746)))) (q (q (q (w 0x213e4228437071e 0x148a60dc47b11e9 0x2e8a60cc4ef1832 0x12ce4278c190966) (w 0x13bc2ab81ab0a45 0x213c25989611836 0xa6c1cf44b3908a 0xf6c1a18bf2908b)) (q (w 0x14042c48404909f 0x291c003827c8b13 0x119c3264961865e 0xa4c222464d8ae2) (w 0x306e28f81291833 0x59260ec4350829 0x307e0838415024e 0x1902436c37f10d9))) (q (q (w 0x3ec11a4641876e 0xb044f942338466 0x15b211ac9af04fe 0x1be23ccc3e50f32) (w 0xdfc3704c2186fe 0x36405686609847 0x28144048b1e984b 0xa3c29481ed03d6)) (q (w 0xf6c33083c704b6 0xc12613c94707be 0xdd46134c2980b2 0x1112615c23b0d9a) (w 0x2f7c06d4c2d851e 0x20bc1b5808b074a 0xe963ed82870f6e 0x36c2c6808b160d))))) (q (q (q (q (w 0x1f0402c88eb13b2 0xe9412d83050672 0x52c5028b1f0452 0x90c123817302ee) (w 0x6ec4a383df07b6 0x1f6c6158c230da6 0x8ec0fa83750d9a 0xe960ad82468377)) (q (w 0x57e12381c902bd 0xfc0af81770609 0x30ae1e3866a960f 0x2d0a617c9df04b6) (w 0xeac0634c31970e 0x23c6188b070192 0xf7c06e80db0112 0x2c1e1ba83db128e))) (q (q (w 0x220a618c37f0bd1 0x226c0868c3382a6 0xd5c03880ad03aa 0x79c2a88c310112) (w 0x1641828177048e 0xf7c5838053009a 0x2c1e1ba83db128e 0x374044808f1861)) (q (w 0x79c1828059170e 0x2c1c122824302ee 0x6ec0fa89df185e 0xdd41ed894707be) (w 0x2e8c07f8860960f 0x5dc0a5823d10f6 0x2186121824702d2 0x5820afc13502bd)))) (q (q (q (w 0x9141b781c9028e 0x21840f08ba302de 0xdfc345836b04ba 0xd0c19c89e30d32) (w 0x6ec2af8b0704b6 0xf7c17783db128e 0xe8c1b5486186ea 0x8b4345882f160f)) (q (w 0x1a645d1837f0456 0x91c12281e703c2 0xe8c60b4b8786ea 0x8a434c882f06fe) (w 0x7841218529044e 0xdd45c3816f1746 0xeac0ad80da970f 0x89c11481cf105e))) (q (q (w 0xeae0f08243034e 0x30c260bc1e70a51 0x2e3400686b1001e 0x90c123814b0756) (w 0x23c085802a985f 0x207c54a402b80a6 0x3c05680bf02de 0x5bc0af481f86ae)) (q (w 0x57e026800d01ba 0x207c0af8c310f99 0x305c61781e10056 0xa1c1488b8713be) (w 0xf7c1ed8861051e 0x2db2015c1bb06ea 0x34007829181ce 0x6cc0a58b8d1746)))))) (q (q (q (q (q (w 0x79c2928243048e 0x2e1e0b9898c90c3 0x96a015c1bb0056 0x2a34273843d128e) (w 0x1c041bf870f0a4a 0x73c04480930332 0x30be07c837503a6 0x7a4380837f0e1d)) (q (w 0x30be0828c2f168e 0x59a495c0891255 0x37404787e1026a 0x7261ac92b175a) (w 0x23042e48083005a 0x1c0c131863105b2 0x29c05f86ff00be 0x3645da804b175a))) (q (q (w 0x4340e4870701ba 0xbbc1db8c3501fe 0x78c5d383df07b6 0xdfc1bc837d0e1e) (w 0x15a41ba8b470e02 0x7638286a50ad6 0x251c1ed828f15cd 0x2ecc1b7402d87be)) (q (w 0xb429440838126 0x1c041bf870f0a4a 0x1a14617801d0106 0x6ec0fa83750056) (w 0x132403a8198803b 0xa3c4e8402b8352 0xc12041c3d90aa6 0x1bfa0ddc25704b2)))) (q (q (q (w 0x30c073437d8d4e 0x6a40e744c9817e 0x267c04685b48aa7 0x2545a745c986de) (w 0xc8c19285b50216 0xaac1da43258b92 0x21ac4ea42ab877e 0xed416e8043007a)) (q (w 0xa2c12d83bd07b2 0x172660b836b0556 0x73c08683a30105 0xc942e4831b0056) (w 0xae60b89e303ce 0x20e1b5828b1355 0xc960b7822d0481 0x5822e4c1531735))) (q (q (w 0x1b40cc46318076 0xe82573c1d3039e 0x20f42ed82d5148a 0x372522c56b0ad2) (w 0x89c5d14b4f809a 0x1445a24bb38456 0x18c63188164968b 0x30be0f681eb1745)) (q (w 0x73a61ac5330d2d 0x59261bcae7040a 0x1e0a61cc1270246 0x225a61dc255056e) (w 0xa2c2944c3d8872 0x41c5cd4c3f86d6 0x15a42b28b629883 0xf945e283a096c7))))) (q (q (q (q (w 0x15ac2b485650536 0x122456d8632978b 0xe243054adb8f1e 0x169e1a385a69887) (w 0x11da1f5c14f07d5 0x1cc5d0447786ca 0x2da60498b689743 0x27b247bc57111ed)) (q (w 0x3c35449ed8446 0x2aa62b78aa88d53 0x2b4a46fc57111bd 0x2f7c3ed4ad387a2) (w 0x311609b82d297bf 0x2e42468c09511a1 0xf4c3074b91801e 0x298e1468a628c1f))) (q (q (w 0x2b5252fc3d314bd 0xa343df4ad58a06 0x2576245895c8f7f 0x29c261fc38d187d) (w 0x145a24a71800e 0x21b6285886c968b 0x2b6a61ec0f71879 0x15bc4b94adb8ae6)) (q (w 0x561ea801492e7 0x24624ebc25513ad 0xf44420491987a6 0x23ee24888fa9083) (w 0x137a3f1c3f70fc5 0x121c32643f987f2 0x1936246879889bf 0x28a23ccc3d51009)))) (q (q (q (w 0x15cc51648058a06 0x22c627f88b09453 0x26e04d8007013d 0x2a9a04fc3d115a9) (w 0x15cc5294a2d871a 0x25de1e9897694a7 0x2cda47dc3d511f5 0x14043264ad580b2)) (q (w 0x20161ea88048c9b 0xade02083a9056d 0x29ba51dc01f1475 0x135c31e4b378216) (w 0x2f9406c463d813e 0x2e5c03f883a97cb 0x170c2ea809f06be 0x15ac2b4856505b2))) (q (q (w 0x2fac371483b8fb6 0x14545cd84d7181e 0x75c49988930356 0x157c0bb8247048a) (w 0x8ec5ee801d0aca 0x281433049338a1a 0x56c557849e988f 0x31262b4855f02d2)) (q (w 0x312412285df188d 0x98c36c825d0c22 0x2f740258bdf1076 0x7d43ed87cf003a) (w 0x114c1f94c478476 0x5dc21684ab0826 0x98c36c8c470dba 0x2f7400e883b04ba)))))))) (q (q (q (q (q (q (q (w 0x8ec5ef87cf0096 0x114e0fa87db096a 0x114c369838b184d 0x114e0fa8bdd0476) (w 0x31025f2c08b17c9 0x91420d88930356 0x28a4624841f048e 0x98c36c89330dba)) (q (w 0x2f94369883b04ba 0x15a42b284530dc2 0x2f743198611003a 0x14c5ef87cf0096) (w 0x114e11d81f50fb6 0x14ac36d84670dc5 0x5dc36e849d0a66 0x20ee2b4855f02d2))) (q (q (w 0x14cc60789e90cc1 0x1b7c41d8247048a 0x184411d805308a6 0x114e0fa8bdd0fb6) (w 0x27241dc2270cc1 0x91c5a38165004a 0x36c03581771267 0x1ac49949e981ba)) (q (w 0x1f6c5ee80dd01b6 0x20ee41d82429267 0x27408780270835 0x1b8421086d9168e) (w 0x2e4420f883b03d6 0x5a40b78173093e 0x1ac4f486dd1266 0x15a42af80dd01b6)))) (q (q (q (w 0x2f743ed86110476 0x2ffa229c45303ea 0x2c1138079015a 0x5cc5c886611077) (w 0x7d45ee87db02de 0x14cc36f49e98476 0x943698ad30c1a 0x2bfc05786d50122)) (q (w 0x36c11d801d0c3e 0x7d43ed80dd00fe 0x20044f48bdf0cc2 0x27a611d81f508a6) (w 0x309a460c3091181 0x303c1df81f111ea 0x23045cb8539076a 0x1fc035806f06ba))) (q (q (w 0x1b5c34e801d0aca 0x97c12281ab1002 0xa545ef805f04ca 0x15ac02582d905ae) (w 0x1f3c229883d0ad2 0x91c5a386d31266 0x7d43ed8bdd13d2 0x24cc5ef8c250476)) (q (w 0x8ec0fa87db13d2 0x23061f2840688a7 0x902499c0051419 0x118445a49e99126) (w 0xba40b281670086 0x5dc58b4a0d85de 0x28343688165162f 0x114c11d81f517ba))))) (q (q (q (q (w 0x2f961798452941b 0x52461c89231721 0x1b7425784b102c6 0x7d45ee8b1717ca) (w 0x2f9622982ef0476 0xa406e8b1901b5 0x28345f286d105d6 0xbbc11d81f50fb6)) (q (w 0x4a42e44a0d88a6 0x91449184af0962 0x2c5c17986dd048e 0x114c1778a0d0f9e) (w 0x8ec0fa8bdd0fb6 0x7942e484ae8477 0x8ec12382451246 0x52409f445385de))) (q (q (w 0x58c22c80430b93 0x172222cc0591216 0x9022e4c1610c62 0x2dfc17247cf83c2) (w 0x7940f08b9a941b 0x2c6647a89e2962f 0x110a5eec2550905 0x2b7c5f2c3df1112)) (q (w 0x1724082810d0962 0x7d411d82ef095e 0x23fe02688fe97ff 0x62422181e303a1) (w 0x120e2418ba704aa 0x110c612c8f507bd 0x309e11d8105021a 0x11fc613829307bd)))) (q (q (q (w 0x23fc3f080890906 0x172408681050216 0xbbc11d84b1095e 0x114c5ff81f50d0a) (w 0xbbc30481608907 0x98c20446098906 0x4340828be491ff 0x1826177823b0c12)) (q (w 0x1f824b8c08912e1 0x5940b1810b027a 0x28843544be5975a 0x25c45b681d1020a) (w 0x2e9a5ffc0890016 0xbbc2584a219442 0x2ffc23c8bd2984f 0x309c3048439095e))) (q (q (w 0x114c342848317ca 0x2ffa229c23b05de 0x11e4258843917a6 0x23fc3834483895e) (w 0x1e1c0ea80ff021a 0x288438086330312 0x75c5a381290a2e 0x15a42b2855f17fe)) (q (w 0x12c420f8089003a 0x1c3c25784590dfe 0x8ec34281f50906 0x12c07f816488b3) (w 0x4a422b84aa8907 0x75409b81a5174e 0x224005816116da 0x28e222bc23b0d0a)))))) (q (q (q (q (q (w 0x78c2048ba7083e 0x18f42eb870f0bea 0x15a42b2855f06b6 0x41407f801d0ad6) (w 0x75c11d810d0e0e 0x18263428b470e02 0x164176846102c5 0x182412e82630dfe)) (q (w 0x14cc43b87030e1a 0x1c0429687110a72 0x4343838685168e 0xafc15a46098476) (w 0x14e40b18c0700b2 0x25c45d38479026e 0x115c08681050c12 0x116411d86850016))) (q (q (w 0x1bfc2e3860e88af 0x2dfc2038ad50bee 0x1c242b48565083e 0x12ac3818707068e) (w 0x1c24005800707ca 0x1166383816501fe 0x146c269807301bd 0x283c0c981f30956)) (q (w 0x132406f44798112 0x11e438684590c13 0x4fc1f780fb0292 0x5940b1810d020a) (w 0x2c00381f508a6 0x115c11d86850112 0x107c2e484aa88b3 0xf94205840501fe)))) (q (q (q (w 0x170c31c84570e12 0x114c025856905b2 0x16437f82630aca 0x15ac0fa868508b2) (w 0x139c28d8bd488f3 0x134c60781af03e6 0x11e43868a0f0326 0x170c2ea835b060e)) (q (w 0x1c1c1f7826305b2 0x742b585690aca 0x12c22b84530476 0x1a1422c80590dfe) (w 0xfcc52a445383ea 0x2ee40ea827b0326 0x116402c8453021a 0x1a140448007068e))) (q (q (w 0x243a229c4570476 0x1c408680df00b2 0x2d1c0e88b6d00ea 0x2c04484530e02) (w 0x114e342823b000e 0x59408588fd0fc1 0x114c5d6823b02c6 0x1d448744538d0a)) (q (w 0x115e5a381d11052 0x91a22cc92308a5 0x434221847983ce 0x54c0b084ab149e) (w 0x11645cd823b028e 0x2634229824508a6 0x220a229c4530476 0x9f41b844599586))))) (q (q (q (q (w 0x79422c8b1691ff 0x434082888288b3 0x288600f81d2931b 0x274251ccbdd0885) (w 0x148c29381cf021a 0x16d2293c1b3034e 0x74c0e78a2100da 0x196a4e8c1650c62)) (q (w 0x27440828a4f9766 0x8ec34281e70482 0x11bc19983e893a3 0x157c2a3854908ce) (w 0x102420584230e22 0x203c2ea863906b6 0x98c16c85c10b86 0xbcc5a387070e02))) (q (q (w 0x1bfc50780ff021a 0x12c02c8bad02c2 0x1c1411888c9028e 0x6cc23c86fd0e16) (w 0x15a42b284d509ca 0x8ec00e81f50ad6 0x84c4e884b508a6 0x78c0f4800e8463)) (q (w 0x18c45b68bad028e 0xfa6086816502c2 0x59406e81c91815 0x2ee605683568e0b) (w 0x14ac1198705175a 0x8ec22981f507d2 0x302a118c23113a2 0x11e411843e9821a)))) (q (q (q (w 0x4d45d342318476 0x42c1f487e109d2 0x2eb40b28163020a 0x72406e4705941e) (w 0x27441188a6d0e0a 0x3625e9c23b08a6 0x2f4c5d68665015a 0x8c453687050392)) (q (w 0x1c1611d845313a2 0x2eb4044819303a9 0x2744382816517a7 0x8c611d823114da) (w 0x64c5d3813501e5 0x21dc38447058316 0x18e41ad840b07ca 0x98c16c85c30baa))) (q (q (w 0x4345a387070e02 0x15940ea81d101fe 0x12c00e856b0ad2 0xbcc11d8bad0112) (w 0x274634280590dfe 0x274403883570475 0x114c38582310e1a 0x2e9a4e8c685175a)) (q (w 0x74438481e3026e 0x1c0c038830f178a 0x29c01f84c90fc2 0x41407f868501be) (w 0x43438382630216 0x24443844a6d8476 0x2241af8be50bae 0x15941318a6d00fe))))))) (q (q (q (q (q (q (w 0x1a1400e856b0ad2 0x3fc0b182310e1a 0x27440b2810d0e0e 0xfc22b42318476) (w 0x8c438080930f62 0x4340b18685059e 0x8ec4e881650216 0x115e61d827e8463)) (q (w 0x10c2bb491195aa 0x239c04480930fc2 0x58c34282310dfe 0x27440b2810b021a) (w 0x8c611d84790476 0x1992473c3e903a5 0x22460049d1815e 0x20a2536c6850476))) (q (q (w 0x1c40858a23007e 0x2f165a381d103a6 0x58c085803f01d5 0x2f760388bad02ca) (w 0x1e1c204826311dd 0x1c1c21085170c66 0x74407f8bb703ae 0x15a42b2855f03aa)) (q (w 0x1c045ee870f003a 0x8c4229870b178a 0x1992477c23b0d0a 0xfc5114bb7815a) (w 0x23bc04780890fc2 0x215a477c6850476 0x215e2b585690aca 0x215c12e826306f9)))) (q (q (q (w 0x43402187070842 0x1f840b2816301fe 0x24c0448701175a 0x8ec00e807f011e) (w 0x114c385870f0d0a 0x364342437d8462 0xdf6477837d10af 0x1112477c45d07e5)) (q (w 0xdf2222c41514aa 0x73a5e2c147048a 0x18c40b281d31652 0x8ec5e28b169653) (w 0x8ec0b08b2906fa 0x2f16123837c9653 0x98c210849506bd 0x12562b585650abe))) (q (q (w 0x4141be8a4f0489 0x3a5eec23b1652 0x10843bd4be592e2 0xe40734bff8ece) (w 0x2fe2600c0d901ba 0xc141ee83df0aa2 0x2ed4122881f1292 0x300406c80ad017e)) (q (w 0x41408581e1168e 0x724229823106fa 0x2f7411d8b29178a 0xf7448383de8463) (w 0x1e0c3d8827e86fb 0x114e021803f05da 0x1a5c440852d0c39 0xce418283d88aa3))))) (q (q (q (q (w 0x10aa40fc25704b2 0xfcc20945fd8bfa 0x2ca60c481cc920f 0x104148c08f0521) (w 0x39a5e2c0db01ba 0x2f5a5eecb6d0216 0x2f5e342823b011e 0x2fe6044808f1685)) (q (w 0x1ab2600c05901ba 0x14c02c815b1256 0x253c04786ac984f 0xbcc6138c0101ba) (w 0x1bfa600c2310476 0x36c020890b05e6 0x148a613c04d05de 0x11041c98c3b8366))) (q (q (w 0x5cc0f083ab0486 0xfc435815f067a 0xf7c1ee89df01b6 0x13417784930476) (w 0x8c46008c2702e6 0x7360f081cc82bf 0x2241ab800f00e2 0x159418788408757)) (q (w 0x277e51587e09083 0xac41578b3f0b69 0x1442da4a2b85d2 0x1ee43c74b3f80ae) (w 0x157c34c861d0842 0x8c40b4801d0ad2 0x19044e0849a8f73 0x119c0b485690abe)))) (q (q (q (w 0x14e4349852f0d36 0x28724e0c15f0462 0x7440e7802502b6 0x148c60b81a90722) (w 0x135458c4a1d83c2 0x107c22089c104aa 0x8ec1fe87b9143a 0x5bc5d182ef0926)) (q (w 0x119c29a869702e6 0x14e4349852f0d36 0x8c434282f30d12 0x9c59847b982be) (w 0x295420e81d30902 0x1ee4348810d12de 0x124c29c853507e6 0x5bc5d181e105de))) (q (q (w 0xbcc344823b02e6 0x12060af82310d0a 0x7843dcc23d0485 0x5cc0b78ba312df) (w 0x22b602b88ac9383 0x73a13fc8e504fd 0xbac0ad80511662 0x2e8c0f088ad04fe)) (q (w 0x1a144e0817302de 0x2d8a13fc23b0462 0x2104349888103f2 0x1a5c159825d052a) (w 0x62c2da82eb05d2 0x205c07f815b0216 0x1a4413f81d303a2 0xd1c240868d1382)))))) (q (q (q (q (q (w 0x2e8c0f082ef003a 0x1a2411d817302de 0x57c118868505e6 0xba415488f28903) (w 0x205c0ad810b0b6a 0x5bc5d181e103a6 0x72c5c2481782e6 0x59c1ec83c50686)) (q (w 0x9cc1b383ef04b6 0xaa4021836904d2 0xbac1748a2b0566 0x2344568b3f0b6a) (w 0x1a24240868b102e 0xbbc0af868505e6 0x57e118823b03ea 0x305c0218b2d10f5))) (q (q (w 0x9cc1b385b50882 0x8ec2af808d04d2 0x5cc0af849302d2 0x9fc12e82310d0a) (w 0x9fe45682eb05d2 0x56c59f8189039d 0x5bc5d181e104fe 0x1a1411d823102e6)) (q (w 0x6a4605887a84ff 0x157c0e981d101fe 0x2d040af849302d2 0x5cc0b78ba303c2) (w 0xf1611d86850462 0x120613f82eb04ba 0x12040ad8b29167d 0x5bc5d181e104fe)))) (q (q (q (w 0x1a1411d823102e6 0x1084291869884ff 0x27041184481883e 0x120240bc6850476) (w 0x78440b86911582 0x8c40b9816f1746 0xf12240c6850476 0x62c0e743c5932a)) (q (w 0x101407f85511083 0x7842b485650812 0x8c40b9816f1746 0xe822a8c6850476) (w 0xc1c14d85ff03f2 0x134c346869307f2 0xf8c29a85330d36 0x3fc203852b15f6))) (q (q (w 0x15ac2b2818b039e 0x2e8c0f0867d0d0e 0x13542ed823b02de 0x1a140b9855104c2) (w 0x18543c486990f1e 0x127c3088787003a 0x15a40af823102d2 0x9fc34484810abe)) (q (w 0x1546114824284c3 0x1e3c13086970c3a 0x2e8c0f0801d0d32 0x1e2411d817302de) (w 0x5a4240849f0c2a 0x8c4342855f0ad2 0x2e84015426182be 0x13c461f828b148e))))) (q (q (w 0x305c4f18a890882 0xae0f089b30716 0xac34582630789 0x15ac2b283fd04c2) (w 0x124c11d801d03ea 0x1a140b9816f1746 0x1844400827f0d12 0x8c40b48481093e)) (w 0xae2af856902be 0x78401587b90d21 0x8c40b9816f1746 0x15c6850476)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,6937411064062484277705970576605191),(11,55501881161928667857851224503502848072),(14,5973205051),(21,936835591495475259),(22,16443580632),(23,119309226336310),(52,8117522258919379148940),(59,113813011087499),(65,8597218685024632193230),(75,12550848575),(77,117659959279767),(79,12618090910408166268998),(82,9150454357005060931752),(115,91819019944070),(116,94018043199622),(117,98416089710726),(118,124804368777350),(119,14905419600110310195234),(120,92918531571846),(121,95117554827398),(122,99515601338502),(126,194621209362531),(137,1035927981128999046),(152,247605539200120032794440384522),(159,1053944578930204810),(170,584364524697841970863217410187),(175,62127843303483),(202,869296994879168658),(203,56826413423925238221193367),(204,1089973376486105234),(216,8117522242974917017740),(221,131955691233486),(230,7121267470701444776086),(239,102815008792718),(254,2596440616365613470554450263687194),(256,2596440616365613470553899903827994),(263,127558852501670),(266,14020088512500382261301),(280,11811676219),(281,1135012671898730652),(282,4746653366473757432139193024839814),(285,12214329403),(286,1040437629479739569),(287,11812397191),(297,14794739153262386675778),(307,127008760471591),(312,968390481809039495),(328,6789226065278232838282),(331,2028466291749516073564784185065478),(334,102815008710798),(336,12175256455500821782538),(337,262466865186225991416331452422),(341,986403780873633931),(347,1053963822531436699),(358,121507578749066),(361,132502762373262),(371,1572959),(382,1085485721589465289),(390,114363102445727),(392,2028466291749516060052333485178886),(394,981904030141407378),(395,12470404365078758055954),(396,12470512451469814947858),(399,968389932053233811),(400,121510196502728),(402,139101174431917),(424,299616552599009877521965965362),(427,100615985512595),(438,9298280542513307254996),(443,122408203798455938494070850),(445,16711868624),(446,13960315080),(466,106115221479567),(469,58337423079448341401297043),(470,14228791503),(471,1053968769527734371),(473,1135039063399211201),(499,194620672491619),(500,9187577558970179969191),(501,130307833077937),(503,15705358563),(504,16242229475),(505,16242262243),(508,2535600817311215543840439949131810),(533,13282196222757367775272),(535,1135039612953878729),(546,9150666051479267508390),(553,569514986734718517448069439622),(555,4746653365566915461945481910894726),(556,74962293182684566419595440),(569,1121528814138884313),(571,119861331779735),(572,136902151168176),(577,11811479567),(586,2454451367623817491130021256298518),(601,1139547611097039006),(612,986380138286637190),(623,309520677302469803284835729470),(625,13724936103172250435636),(633,1117027414004408500),(635,136355885326525),(659,75264487649522285029023925),(680,139101174431925),(681,1103483076057931942),(694,15643415500136571977790),(698,14351864145614343323654),(699,8486466158039661658246),(700,14315123789751604543522),(701,2810167),(702,15089887040847405711394),(703,120408805466259),(704,515020839739211193444192477240),(705,3481969),(706,103669742742809814099181590),(707,3547451),(708,287236849790274271574143680582),(709,14647165183078376472610),(710,1035927981263011974),(711,127558852821161),(712,14794739135668052885538),(713,15938563405315924803646),(714,3187043),(715,2596440618179777179421165010698302),(716,124825944730198607066087446),(717,3318087),(718,3383607),(720,9150670557827942711496),(722,3547447),(723,14630510679),(724,87421510336535),(725,3350845),(726,80273610948675),(727,3318099),(728,16711811273),(729,14942313105852063088706),(730,86871217619078),(731,15052993570294320398402),(732,1035908187906162790),(734,139101174431901),(735,3023183),(738,3481935),(739,3514703),(740,1067481767030948006),(741,3187027),(743,1089951383434608754),(744,10671571083),(746,3449175),(748,3514711),(749,3383643),(750,3416411),(751,136902151110825),(753,3514715),(754,1080944184179867760),(755,2941263),(756,1116972981198831736),(759,2596440617272824533274312479211590),(761,111228886940776205038501992),(762,3481959),(766,2434149150677748454006948261855266),(767,279807093823638639889791451178),(768,3416427),(770,3481963),(772,8080426092843796381830),(773,121510733488328),(774,1053944578527314058),(775,100949254004974105169363023),(779,1135039063399211180),(780,127244165425923024166387800),(782,1135043456143368307),(783,120407194837134),(784,3449203),(790,13761568335255637671942),(792,11812520075),(795,2596448046424512694996076985827384),(796,3449191),(798,21270183533376267487165577360776413240),(800,761937),(802,14056995509797550538814),(803,2596457949944826978045973163114558),(805,127005405331591),(806,316947410622438425180156444710),(807,15200693646216236204092),(808,932332544376094859),(809,15495841547546895564862),(810,623996742093032377856596467912),(811,15790989452726248390718),(812,623996742093032377856596476104),(815,85771705991302),(831,837771247530205330),(847,819735405792378934),(849,837749804301860922),(851,113813011087519),(852,98968060395688),(854,927821796849270862),(856,963869287847886934),(858,981864992377716826),(860,1704029),(861,1085489020191482032),(863,14056963983500848717912),(865,963870386486984850),(867,21270183525947115909783397579920752688),(868,1135006073687965820),(898,73449327915570176407699590),(958,1094495120471548102),(959,126457662546031),(960,14832836817),(961,113813011112078),(962,826977195650700046106884694030),(963,3383655),(964,3449209),(965,3088753),(966,2596448045819939104729267943637040),(967,13872496542763753201752),(968,15237587130514961842238),(969,3088695),(970,21270102396307794387358044236804456486),(971,36574286196931022469922886),(972,2393596706639118028016075976294470),(973,113945612425732785607065638),(974,9150666051479267770566),(975,972895730972352647),(976,119311240405195),(977,977397681265098894),(978,21270102396308701303088187693498564656),(979,129205166981262),(980,136354878636151),(981,131956831281259),(982,136353804632183),(983,136354878374007),(984,968374535870169230),(985,936862535705477259),(986,1135043461982617785),(987,118211527385238),(988,1040437629144195249),(989,309521583996834513706558095408),(990,837771247731761298),(991,9335137988668561154249),(992,118211392823431),(993,127558852821175),(994,8338793078423387160630),(995,16174817464),(996,16175005903),(997,13892837530),(998,963850593868234838),(999,869298094457921712),(1000,7121285482899320234127),(1001,118210050646163),(1002,103914453311612),(1003,16175005897),(1004,119861130018911),(1005,102266796490815),(1006,1135026967227105375),(1007,1134987379708313724),(1008,105562915291270),(1009,2535600816102142132265419658395682),(1010,121510733422799),(1011,16980312271),(1012,1040449725382910154),(1013,16980353224),(1014,8043744266731232739423),(1015,981872139538481230),(1016,111829992268435379989569586),(1017,12953518129),(1018,116562259869774),(1019,117661569892447),(1020,1121515618052587615),(1021,14564384972),(1022,119860593131615),(1023,968389382498336903),(1024,3383639),(1025,3088727),(1026,2332749483873530079161968570851407),(1027,96768634241163),(1028,12953551021),(1029,16980123821),(1030,127005875388566),(1031,3416445),(1032,121510733381832),(1033,113810125045899),(1034,113812004135051),(1035,127004196724795),(1036,1135013221050491004),(1037,113811266027679),(1038,14315123807345938333762),(1039,1080982672120635598),(1040,131955221053551),(1041,131955221332079),(1042,986407080079573139),(1043,864778549428609102),(1044,824241204979908742),(1045,842260551895662682),(1046,102815008735371),(1047,1135028616763613340),(1048,864793943463911558),(1049,113810125045910),(1050,136355683762295),(1051,133055269830775),(1052,132504104698040),(1053,7121258458553112567955),(1054,3383631),(1055,139104395960529),(1056,1094475876803190950),(1057,138549069357177),(1058,104576031423286146071388186),(1059,136352327803005),(1060,1135022013384884302),(1061,1139547611231748312),(1062,136352327802993),(1063,1135041810903269532),(1064,9187528005075795230806),(1065,102814941110355),(1066,132506654916777),(1067,12886163606),(1068,13893214367),(1069,132504104698029),(1070,309521584070567438007828676663),(1071,954877484105007302),(1072,1121515067424563368),(1073,13893214406),(1074,2596440616365613605679483058634778),(1075,131957100101743),(1076,127558852591799),(1077,127005875323022),(1078,38690090862203210962714679),(1079,8486484121853924925523),(1080,128656686170223),(1081,1089990969476702291),(1082,105565666336851),(1083,129205501878355),(1084,886401642488316187993707167782),(1086,1035945575864721494),(1087,1053929181941653603),(1088,1089999763288154211),(1089,9150670557827942449320),(1090,131957099716711),(1091,133055269232743),(1092,132505715417264),(1093,3383659),(1094,309521584070648513799190675530),(1095,111829992263922432835280951),(1096,2535600816102068336287974356025400),(1097,136351858475181),(1098,3383667),(1099,9298244509318241452204),(1100,3039601),(1101,9298010295746184970396),(1102,124524082331790107717861432),(1103,15680227917992938782762),(1104,309521584107519482296520900664),(1105,2028448957264014187361744988487686),(1106,3121521),(1107,3416435),(1108,3088755),(1109,2596448046424512717519573351858226),(1110,114363102060679),(1111,111830250545372059864285234),(1112,38386042693122816755359914631568482326),(1113,69521315265629591570571398),(1114,1053944579265749130),(1115,76171218835662161023672476),(1116,132505379938511),(1117,94906986144187786790887450),(1118,113810125013127),(1119,1058466322848465038),(1120,886400735683257500131486654502),(1121,136352327213111),(1122,930969599633477187580793126968),(1123,106114751643760),(1124,12684992654),(1125,70730204160228680669446282),(1126,94904919870141509616984090),(1127,91819892392071),(1128,118209782366343),(1129,10671538203),(1130,2028463815567242959403672777801746),(1131,9298248997517256466510),(1132,14698610895),(1133,132505916866767),(1134,113643491664804369251631160),(1135,14020088508102268911676),(1136,113810661957767),(1137,12886163598),(1139,9187577558970179969174),(1140,14497259731),(1141,968389382498779286),(1142,14765711564),(1143,16242204843),(1144,118211393167510),(1146,16711885004),(1147,13577366650333239574576),(1148,1040449725315760270),(1149,284757342233196325944452268046),(1150,94018915647627),(1151,69521204589668203077222534),(1152,1094493471136465043),(1153,112132592680740159482429496),(1154,118211191816342),(1155,1089999768255258822),(1156,995413729243439254),(1157,114363102478495),(1158,114363102478528),(1159,8486470663288824971398),(1160,4746653365566915461923491678339206),(1161,14430109900),(1162,13893107855),(1163,12886073422),(1164,284757342233196325944452268058),(1165,1080969475833340072),(1166,100616455241779),(1167,1116998273120764077),(1168,120409409446043),(1169,12953493680),(1170,136904768684149),(1171,14832853192),(1172,101167351980179),(1173,100616455315603),(1174,113643749955258445950804024),(1175,9187577558973267247304),(1176,113812742332555),(1177,981886983818403975),(1178,129203757637771),(1179,15200693646215699202108),(1180,995415378242412639),(1181,106115221594291),(1182,1117012568180719711),(1183,8043708237934213775455),(1184,1116998823077920948),(1185,16174973137),(1186,981897980679020598),(1187,1769677),(1188,16644751565),(1189,119861130412127),(1190,87421577486478),(1191,10671513742),(1192,7896134285344537362527),(1193,12953518253),(1194,1802441),(1195,1080981572138434655),(1196,117661569876063),(1197,118208171581587),(1198,13577380161131920351280),(1199,120411087569096),(1200,4908912642396202648349303235002568),(1201,1080983771698561119),(1202,963886330949066886),(1203,977398780709625990),(1204,113810125013131),(1205,136905573990569),(1206,133056142303399),(1207,1040437629077070001),(1208,828762948898119827),(1209,309521584070634995852476137528),(1210,1745104),(1211,316948317316753594907674402878),(1212,316949224121807775320701853746),(1213,127007620407462),(1214,136903627784342),(1215,9298244509318241820880),(1216,1085497268139204777),(1217,13356005721448725102666),(1218,1121528813870252208),(1219,8670987647470515396778),(1220,1040449725517127830),(1221,114363102093451),(1222,9150670557824788332711),(1223,132504104657065),(1224,15348267594957219151934),(1225,9187577559523492823249),(1227,8486470664938361307336),(1228,2596440616365613470552250971996182),(1229,16980582607),(1230,111228886720091576758796392),(1231,118761685926023),(1232,114363102478471),(1233,932356183674699911),(1234,12953452601),(1235,15637946537),(1236,109412078436487),(1237,8486475169637500305608),(1238,118211594469465),(1239,8486466158589753508040),(1240,9187577558973267239112),(1241,136903963369680),(1242,15906504909),(1243,1745107),(1244,108203325476542386793103430),(1245,824256049930616982),(1246,1121523315976634537),(1247,1044962122311065769),(1249,8560329705974331457736),(1250,1040455772629418119),(1251,1121530463808970968),(1252,14497251535),(1253,8671005660219488985293),(1254,8671005660219757420744),(1255,1769565),(1256,105563787845771),(1257,1802329),(1258,9187514494833246453960),(1259,8486488679886492393677),(1260,1040450275608510671),(1261,1121528814205984976),(1262,108205022599515166275854434),(1263,7084373970457250087050),(1264,106115489947791),(1266,8117436689975294009492),(1267,130870573684138970530070550),(1268,9150454358654328373421),(1269,76473708761179823231574216),(1270,990894734506696851),(1271,10670530575),(1272,70730683825120790760251596),(1273,8634058125577939419334),(1274,9298244509318241714380),(1275,139104395944143),(1276,9187573055923462799573),(1277,16617114724944771795730637837180223498),(1278,990879339733221515),(1279,106114684657821),(1280,9150666051477522112583),(1281,106115221594269),(1282,7121294492848293650486),(1283,13614273655877214765116),(1284,127558852591655),(1285,127000640020519),(1286,70428415458710739180142726),(1287,1094475876803010707),(1288,76171514199766513923891408),(1289,1094492920239800467),(1290,1121529914053157077),(1291,12952510513),(1292,15385161086953331589180),(1293,127005405561001),(1295,579425459663930110651060027592),(1296,828762947891355783),(1297,96768433021074),(1298,16617195862012337906097615151594356742),(1299,2028466291749552967052931537059858),(1300,8356830638134012355363544593268816),(1302,9187568539678377894089),(1303,74962330121231253187920070),(1304,12953518141),(1305,106115422879917),(1306,132504104689837),(1307,75264524642109967228846280),(1308,623996741945458426917663637672),(1309,118211594018951),(1310,968389379277111431),(1311,8620620839985193217753103737831494),(1312,129359785610246975551946814),(1313,114852675792886373922201692),(1314,8377170021388231641408110347149338),(1315,8929206035155875692742),(1316,1085494518957662409),(1317,9187573052624927908041),(1318,8892393611251523592342),(1319,106115557032094),(1320,222108463186019),(1321,114852565094406983399596124),(1323,1040450275608019079),(1324,828762947153215635),(1325,16175038676),(1326,76171219020326789786992841),(1327,103367400792108542938767439),(1328,16175038679),(1329,1089990971021205705),(1330,8929264583050610270409),(1331,1094477526137757862),(1332,972895730300870791),(1333,76171514204260216671379655),(1334,864775800984428603),(1335,8929061901822569136274),(1336,8929264565456209174663),(1337,136905572950073),(1338,136903762043084),(1339,1121523315976560841),(1340,8560329705974532849870),(1341,9298280542513307295960),(1342,76171514204273961841959128),(1343,9298280542513911234761),(1344,1085496718383546573),(1345,1139547610493149365),(1346,9298280542512233455817),(1347,842273746773524627),(1349,1135041812513849533),(1350,1121523865061089449),(1351,9335174030111171870889),(1352,623997044361407791259610415304),(1353,16980312264),(1354,138553096478876),(1355,14020520861914041778236),(1356,869297544769175725),(1357,1094495120471548105),(1358,819742003734659211),(1359,1044962122311327951),(1360,8486479672687237652682),(1361,1121515068766748853),(1362,134704336044232),(1363,8929206035155875651785),(1364,14020088512500852293692),(1365,118210788769875),(1366,121510599155912),(1367,127006881923177),(1368,1058460275534053515),(1369,1094493471136735379),(1370,9298244509318241714379),(1371,1058460275534569670),(1372,73753441132041179422449815),(1373,76171514199766512648708300),(1374,70730204196260227071967433),(1375,8634058129426297249993),(1376,134703127920821),(1377,130305081344173),(1378,1085497268072095913),(1379,1121530463137759433),(1380,544759813907237043329574289551),(1381,109411845440759197577207819),(1382,73148055835491134084399250),(1383,1040450275608486035),(1384,9150666051479267909830),(1385,12618090910408166268950),(1386,8634058125027579256970),(1387,14765686991),(1388,37783396492986990186717239),(1389,36574286196931022201487422),(1390,16980246728),(1391,16980582608),(1392,70730204205267426326708425),(1393,16980336848),(1394,1139547609419415733),(1395,8929061902373466046630),(1396,2974031),(1397,8892375600151817486536),(1398,1121528813870399686),(1399,136903761993935),(1400,132506721984685),(1401,76171514204262965718819000),(1402,1135041812513890484),(1403,76171514204269013099806900),(1404,1117024664621359281),(1406,116009685147786),(1407,6715331001493094449206),(1408,8486335539904827965599),(1409,7121294495598012334134),(1410,87421510344839),(1411,995415928669397190),(1412,1085497266528559277),(1413,114363102478475),(1414,14832697501),(1415,761945),(1416,124826313759667769133744190),(1417,74962293182699961126068424),(1418,8117486213078185050250),(1419,869296445190439084),(1421,8966158069548157419667),(1422,132504104550566),(1423,819754099772031030),(1424,111829992268435379385229367),(1425,112132592644706963880214608),(1426,111229919737759704493457456),(1427,972895730300936330),(1429,1117025214578606253),(1431,120410952949907),(1432,98416425255046),(1433,120407194714251),(1434,70730646787499309766131846),(1435,8929061901821495361671),(1436,1053944578527420558),(1437,8486470663288824971407),(1438,18777373889419200718953646369133625378),(1440,127005942538390),(1441,80273879416966),(1442,968388282986971275),(1443,118209916428351),(1444,118208171458695),(1445,968391031765778567),(1446,113811735699591),(1447,10671538315),(1448,1040455773166624934),(1449,111829992268435379989569618),(1450,111829992268435378311487543),(1451,41875732786451682312181585703694098631),(1452,15385116046009188368434),(1453,767558491911644794567556259878),(1454,977399330801049742),(1455,1044962121573064870),(1456,128107534688406),(1458,127008760782983),(1459,995413729444282515),(1460,824246153117778006),(1461,117659959222411),(1462,828762947891486858),(1463,1121528813870399654),(1464,102815008792726),(1465,8043744287073070301279),(1466,9298249004114326233178),(1467,136903963386063),(1468,16711909583),(1469,1053963823470960778),(1470,111829918476951087208980562),(1471,1049465171377447046),(1472,114852675792886373922201660),(1473,87421711663243),(1475,12953510057),(1476,111225787599531549741875280),(1477,8929034874177625145458),(1478,106114953126023),(1479,8633927509092037083274),(1480,6863008549519725232191),(1481,6863008530825745580095),(1482,10671538311),(1483,981886985562701887),(1484,75264155684704447117074579),(1485,98967859069096),(1486,837768498281513018),(1487,1089992620489990290),(1488,133055739748507),(1489,98967590600862),(1490,309519165923762284773838815246),(1491,105565197271208),(1492,864793944873328808),(1493,2535600817008984079946625629782072),(1494,105563787772047),(1495,981890279064330315),(1496,99516473819279),(1497,869298643206914205),(1498,13892837526),(1499,105563787845779),(1500,100615985537171),(1501,69823804974949734867583110),(1502,1035945574924935239),(1503,1094503917638443174),(1504,12416532649),(1505,127008760971335),(1506,7490206856873499574414),(1507,837764649587949706),(1508,1139547061341700269),(1509,601703846640862854327546560650),(1510,118209782210702),(1511,64987511364639415912808591),(1512,9150634525731381903510),(1513,8965982411567752536207),(1514,132506722140336),(1515,74960485199089612400091195),(1516,833262699429486727),(1517,477901983772133113061960728634),(1518,828762947421618314),(1519,837769596048105535),(1520,7969961801183921356935),(1521,106114684657835),(1522,6789226072426199376019),(1523,869298644414996538),(1524,112712559599764),(1525,1139543212648366256),(1526,282281160255261575416230772770),(1527,826977195650700046106884694086),(1528,1053929182612824173),(1529,1135026967362044060),(1530,6899798441130074390662),(1531,76171219011303095710089382),(1532,824246153117810826),(1533,106115422945461),(1534,103916399698089),(1535,9298276032309361516649),(1537,729169),(1538,76171182054780498439930012),(1539,1062978720112394410),(1540,990878240020267146),(1542,8633913992795328438438),(1543,128655344214185),(1544,911162559004888583535338512432),(1545,1121528814205984944),(1546,16712081609),(1547,1121523865061171383),(1548,1117024664621359272),(1549,131957033476281),(1550,1121523315976249510),(1551,127008760995982),(1552,1116994968142667834),(1553,1116992769119412278),(1554,16711811276),(1556,8855378519866314317967),(1557,121510397911126),(1558,1117024664621293736),(1559,1121502422503882910),(1560,9150242661980829327447),(1561,74962293182682366792278184),(1562,15771877490),(1563,8929075413172348158118),(1564,15637749902),(1565,1121523863249158325),(1566,9298280541963685331113),(1569,121510733488343),(1570,132506923147406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c2ff81f91489 0x26418e83ad0d12 0x57c0b4847700de 0x62c0e7810b0056) (w 0x5cc0b78ba303c2 0x1a3411d86850462 0x14cc349846703a2 0x101c1f184d30a6a)) (q (w 0x1a5c0c581cf01fe 0x13542a8869b0c3a 0x18543c387890a22 0x1a44210849f0c22) (w 0x15a42b2855f102e 0x7840af8169003a 0x8c40b9816f1746 0x7e634c86850476))) (q (q (w 0x124c0fc85270485 0x5cc0b78ba303c2 0xac342823b0462 0x7e630c86148057) (w 0x9863b184210eed 0x9fe3af84210ed9 0x34145c00f1685 0xf160b78173171a)) (q (w 0x742b4855f0f19 0x11de0af823102d2 0x15942af81f9093d 0x8c40b4801d0ad2) (w 0x3c2dc41f982be 0x5cc0b78b8d001a 0x15942af87a48903 0x8c40b4801d0ad2)))) (q (q (q (w 0x784240452782be 0x3c2f446198e0e 0x79c3c6c009001a 0x1e96092816f03c2) (w 0x7d43f0810b178d 0x205e0158bad0476 0x27440158a6d01bd 0x78c5d38bad102e)) (q (w 0xac11881250476 0x21ee5dd841c902f 0xac11d892b102d 0x23ce0ad80dc91cb) (w 0x1c3c40b808911ca 0xac118823b0f4a 0x23960448a58902f 0x265600282b30aed))) (q (q (w 0x2f745fc88e51065 0x1645e648e580b2 0x27045e285769383 0x16447280050016) (w 0x2396015823b0dfe 0x1fc38884e511cd 0x1844386835f11ee 0x170c41e830f0baa)) (q (w 0x1594131860f0f32 0x8ec00e856b0ad2 0x57c249823102d2 0x23cc0e944e58536) (w 0x8c411d809311cf 0x4f45b648f38056 0x160c59249e382ae 0xd6c14a85d708c6))))) (q (q (q (q (w 0x14cc43b83f10f32 0x98c272870913c6 0xff447288f30e02 0x15ac2b485650abe) (w 0x8c40b4823b003a 0x1396381802b02be 0x2db402688fd10d5 0x8ec2728707021a)) (q (w 0x22406f44e58056 0x2db4073815b0992 0x23960038bdc90ef 0x134599487790ee) (w 0x1c3c272887711e7 0x205c01582310476 0x8ec5f28bdc89cb 0x5cc0b788170056))) (q (q (w 0x148a43bc23109ca 0x1ee422048fd9582 0x21dc0b7800d11fa 0x139440b823102e6) (w 0x30ea3dcc23b0926 0x1ee443082430526 0x5bc40b823b001a 0x21dc11884e502e6)) (q (w 0x134c29983ee8f73 0x205c501867890c3 0x21dc0b787b9001a 0x139611884e502e6) (w 0x7523dccb4f0055 0x108430c810d0d52 0x139411d81d70a4e 0x239c118817302de)))) (q (q (q (w 0x205e118802b0476 0x280c0e9810b0cbd 0x1ee440b81e112e2 0xe823dcc02b0476) (w 0x239c11d48178536 0x1c1a43bc02b0462 0x69421081d5021a 0x75c09281f30a4e)) (q (w 0x8c411d87b910ee 0x7ca3dcc4e50a1a 0x124c11881251236 0x111243bc4e50a1a) (w 0x1052382c70507e6 0x3e40938199099a 0x124c11881f50e0a 0x14340b38877039e))) (q (q (w 0x1f8449a8bad09ca 0xac3dc8089011e 0x166430847058476 0x108437f849f04c6) (w 0x59c382870708a6 0x15ac2b485650abe 0x57c1188169003a 0x1f845d684e500fe)) (q (w 0x24c3808089011e 0x114e015823b0f72 0x12dc1f184d30e19 0x1e1c1ae8407060e) (w 0x135424f86111002 0x72c38384770842 0x1c0422980ff021a 0x15ac2b485650abe)))))) (q (q (q (q (q (w 0x57c1188169003a 0x1ee4049807f09ca 0x1cca229c02b0476 0xf8c25b84d31262) (w 0x15a4131840701ce 0x3fc015808f0112 0xc1c3c3823b0396 0x20041af825d06ba)) (q (w 0x1ee403f85650c22 0x7e426a801d0ad6 0x280c338401d89ca 0x114c00e81f9878a) (w 0x724118810d02b6 0x152a00ec7b90476 0x12de2a4847787f2 0x740fcc42103f1))) (q (q (w 0x4340ad845309ca 0x8ec3dc81c90462 0x740fc849e803b 0x57c0b485690abe) (w 0x4340ad845309ca 0x1ee411d81c90462 0x1ac4501866a803b 0x1ee404981c9003a)) (q (w 0x5cc0b7802b0476 0x1d1a00ec23108a6 0x114a0afc74309ae 0x149c0eb81cf1276) (w 0x1aa400e823b09ca 0x8c4229817302de 0x139429381d7039e 0x320fcc01d0476)))) (q (q (q (w 0x114c0b9816f1276 0x741188619039e 0x1ee4044808f0b72 0x7e4210823b0056) (w 0x21041f941f989ca 0x3b4006893503c2 0x5cc00e81f9088a 0x224047845302de)) (q (w 0xac272850d0f72 0x76118823b0926 0x7545eb808901e9 0x8ec5b681a503c6) (w 0x1c2c0ba8171174e 0x1142015c231003a 0x2d1c0e841f98536 0x36c5db8b4288a7))) (q (q (w 0xd5a272c0db13a2 0x8ec2728bad176e 0x14085802a89cb 0x732015c23b09ca) (w 0x17920e6c00f0312 0x36c029815b0756 0x5cc0b7823b0ba2 0x74118802b02ee)) (q (w 0x3540e685e48757 0x5cc0b7805302b6 0x2b433a41cd82ee 0x740bb83ab0bca) (w 0x784472802b0462 0xac11d81cd078a 0x7361d5801d0462 0xeac0e680af0ce9))))) (q (q (q (q (w 0x74118802b02ee 0xac46386848057 0x2c5a00ec231003a 0x5dc04b8247146a) (w 0x2e6a015c01d0d06 0x12ea0e6c21d0436 0xbbc47b4231861e 0xf2c3fd423b8b02)) (q (w 0x1396320849e8757 0x17a43ef84d71715 0x149e004800d001e 0x3b22c0c16f1465) (w 0x1666004800d001e 0x2a62382c00f01cd 0xcec27a47b982de 0x1dd426b87709083))) (q (q (w 0x231e0b9824690ef 0x108425e88990935 0x15a42b2855f07ca 0x1b7c26b86e09133) (w 0x7b40b9824091cb 0x24ee0428ad291cf 0x2a424b8cc230da5 0x108428949e38686)) (q (w 0x229645288f6943b 0x28ae11181870421 0x16d2519c1e70485 0x7c2da4a458072) (w 0x29660f2868494ab 0x22ae2b2855f1155 0x160c12281690475 0x8ee01586950c76)))) (q (q (q (w 0x8441b78ba107b5 0x1a4422281c50392 0xdd41bf84210d16 0x187411d85150a26) (w 0x14c434983f30d36 0x157c29b86970a76 0xac34a81d70aca 0x2e8c10e81e70d32)) (q (w 0xae00e868303c2 0x87401581450489 0x7434181e11746 0x8ee1bf8ad28057) (w 0x25c52c802b0d09 0x2882015c01d0d06 0xe2c04c4a218042 0x6440c384f494b3))) (q (q (w 0x28ae05c8a2a89eb 0x74341821f0d09 0x7c5224a6d8cb6 0x29b40158242948b) (w 0x28e444b402b8d0a 0x29b604681d09473 0x21ea544c10d039d 0xdfc56d4a998212)) (q (w 0x15bc3228aa89583 0x220421084068c8b 0x2bde57b8c1695f7 0x286a322c4f90c89) (w 0x12243484b1782e6 0x1a5c29986929633 0x148c57a8528964b 0x2ca60f6843515eb))))))) (q (q (q (q (q (q (w 0x6fa596c13b162d 0x240084b3f8306 0x3a25b1c00f001a 0x1ab25c2c00f0012) (w 0x2ede007800d0012 0x2407380e91639 0x8b45ddc00f001a 0x20125e2c2430452)) (q (w 0x5ec2ef4805891a 0x2eea5e2cbc5179b 0x2eee5e281ed03d6 0x2eec5e2c22d10b5) (w 0x2f5e28487629777 0x197a5f2c07f06dd 0x3006006800f0012 0x34c06780370091))) (q (q (w 0x2d6e00e8b5a806f 0x2fba605c3d30d11 0x1e143684bef891e 0x242dc47858db6) (w 0x2e2a611c00d001e 0xa343be4b8b801e 0x15c42b6477d850e 0x740fe4c27803a)) (q (w 0x30fe19f87b483fb 0x2d52620c1e7039d 0x142c3a14b55861e 0xd40aa4c478a0a) (w 0xa6c3af41558076 0x312616c82d704c6 0x15361ed854d109d 0x213e00e80970dd1)))) (q (q (q (w 0x312e131849105b1 0xbaa48fc0fb123d 0x9b61d6805504da 0x31362b882f30d8d) (w 0xa044c883f91431 0xf1c3a0825b0916 0x2c544c08727076e 0x2dac3e6806700b2)) (q (w 0x1c5406c80db003e 0x454232801d0d5e 0x13845f646af8ade 0x43c4e244e189ae) (w 0x105461c8444938b 0x76c0ec857c9433 0x76e05a87cc83b3 0x143e24d850f0a8d))) (q (q (w 0xcce1cb833311a9 0x1b1a1cbc6050899 0x1440b146c7890e 0x2fb65b2887a91ab) (w 0x148a57ec2b115f9 0x41c60e4c39885a 0x304c0a48896983b 0x119c1cb8c26989f)) (q (w 0xabc3ec4c51890e 0x29c06f4c538fee 0x315e50a894298ab 0x1ac262cc22b0d61) (w 0x303450d4c5b8242 0x6b401b4c0d820e 0x317e17b89d698bb 0x91449185df18b1))))) (q (q (q (q (w 0x31661138c5898c3 0x1832631c583184d 0x2bc04e8c65804a 0x20ec5d880db01ba) (w 0x96c136894a98cf 0x1fc04e83c71332 0x252406e861f006e 0x75c0f581ad1762)) (q (w 0x1b4c62c8a031076 0x1234428461f8d62 0x20e439f84ab03e2 0x1ac40a381370292) (w 0x304c58041498e82 0x1ac40a481f102a6 0xa1c13d41498e82 0x2b142588455082e))) (q (q (w 0x5240908bc10252 0x123c245873f0e82 0x164029872710fa 0x5944648c5a8293) (w 0x91412389230292 0x1e4435789368293 0x3341db83c31296 0x252406c804900ce)) (q (w 0x214662c866a8d5f 0x280c20d81eb1859 0x31c0138025115a 0x3740358b6b013a) (w 0x1c9c29c805901b6 0x1224245873f0e7a 0x5bc3a086b1090e 0x1c04345817702e6)))) (q (q (q (w 0x52634587010292 0x311c0c1861f0cd5 0x2b4357461f8e86 0x164029856f0f9a) (w 0x18c40b287450f5a 0x8ac09081ed0252 0x84c123801d18b2 0x19aa357c66b048a)) (q (w 0x1ac4345853318ce 0x187c380817302de 0x5cc0b787410ae2 0x1bac369801d02ee) (w 0x1abc0a4868b0e02 0x1bac380868b0292 0x4ac07f81608293 0x1abe19a84e28c3f))) (q (q (w 0xf6a43ec04b02c5 0x34a49bca5b071e 0x7446640d38682 0x155c29683ea919b) (w 0xf3433543eb87ba 0x90c0d783eb158b 0x5cc0b786b10452 0x316e38081490e8e)) (q (w 0x2fae0948beb181d 0x2fac4a48c2902c9 0xf7411686b10242 0x248c123824512aa) (w 0x1c040a487470d16 0x5243a38ac518b6 0x30a60f58242958b 0x5cc0b786b10452)))))) (q (q (q (q (q (w 0x316c630866a98b7 0x1c040a48747158a 0x2224165825a8293 0x25d41ee8889895e) (w 0x316e0ee81c0958b 0x1f32630c8931135 0x2cc056894b117a 0x319e06c80dd0072)) (q (w 0xf1c1e583ad1849 0x2de4635c66b18d3 0x31be6348b7898db 0xf741ef83cb11e9) (w 0xbfc56287c898e3 0x31ce53d83da958b 0x1abe25e86af0981 0x3bc1f384db0979))) (q (q (w 0x11d425740ef8bd6 0x222619e888898eb 0x2cc263bc1790e81 0x2d040e78631047e) (w 0x5d45f54c79821a 0x31ee4c6816097d7 0x58263ec3e50981 0x1d0a63fc631027e)) (q (w 0x4a44df4c8189f2 0x69c0d581ce937f 0x10ee21d825a9907 0x19ea642c10515cd) (w 0x1d7a643c67709ae 0x1dda3d5c7ab110a 0x12fa442c4fd0a06 0x9341b04c89861e)))) (q (q (q (w 0x52c6094c8b8492 0x15c0b34c8d82a6 0x3246243874e991f 0x324e24784870e61) (w 0x13d264ac263176d 0x141c36c4c978686 0x345c24c998a16 0x326e07381ce970b)) (q (w 0x2b9a644c5611911 0x13fc33c4c9d8212 0x10b42944c9f8cc2 0x76e05c81da9943) (w 0x328e05d80b70d59 0x149264dc0eb1935 0x60c0fe44f589ea 0x32043a241fd8a0a))) (q (q (w 0x141461a4885910a 0x3296131840a9903 0x329e39784670e61 0x326439e85090da5) (w 0x1cf428187629953 0x3c2f24887910e 0x1302655c00d0012 0x225a656c183061e)) (q (w 0xa657c4ab02a6 0x148a001c0a90156 0xc2c45140a989d2 0xc2e23d89da8157) (w 0x1a02451c1451709 0x1b62658c6970a0a 0x1b7a659c5050a02 0x1be25ebccb317ae))))) (q (q (q (q (w 0x32d637886f5143a 0x1b5265bc1790b31 0x1dea65cc75309fe 0x1be265dc6e309fe) (w 0x90a65ec6cb09fe 0x2435a4cbf9766 0x1d82660c00f001a 0x299c57b4cc384c6)) (q (w 0x79407c811f024e 0x2bde653873694cf 0x152a662cc8315cd 0x1522663c737194e) (w 0x57e3a3874502be 0x32c068834500f9 0xd1619f836e80fb 0x3b2664cad106e1))) (q (q (w 0x1d8a665c08d012a 0x1dda666c4f909f6 0x25cc3b84ccf8a02 0x9cc6644cd18eea) (w 0x299457e87e89993 0x2b443ce8c2d13b2 0x2bf62228273153e 0x2aaa64ec0f91939)) (q (w 0x1d92555c07f04ba 0x1dca666cccd199e 0x42461b4ccf99a2 0x7940bd824101f2) (w 0x334627c8772986f 0x334e39685010e65 0x1c1266ac27306e1 0x2272382c00d0012)))) (q (q (q (w 0x335e210889d8f22 0x225a3d1c2730f45 0x10c607b817b0862 0x137a66cc42d182d) (w 0x21dc3f84cdb8842 0x2e0266ec7710ed2 0x1d9c3b1875f09ae 0x119c3234b818ec2)) (q (w 0x424093841499bf 0x280c5ed82428213 0x33861598c9a97b7 0x326a409c0af1025) (w 0x36406e80af1442 0x2db2148ca0f0522 0x1062507cc9b0222 0x3b4222441989a2))) (q (q (w 0x2272268c0890392 0x1a8c2f28421003a 0x216a671c5b90bd2 0x11403e485b8456) (w 0x134422280af0b32 0x22407940458392 0x75410680de80fb 0xada106c11116ca)) (q (w 0x24c22942b78582 0x35606a8a4488a7 0x7ea0ffc01d03fd 0x14145ad41fb803a) (w 0x29161ea8c4a89a3 0x2c425adc3d317dd 0x3ec41d4b11803a 0x24b627e892c9077)))))))) (q (q (q (q (q (q (q (w 0x2cfa594c0f91651 0x15cc6084b3f8a0a 0xfde1fb85fc97df 0x4c22fec337103d) (w 0x39427040e381c6 0xcce12683328263 0x80203ec08f00f9 0x13f431e4201803a)) (q (w 0xf461e88c4889c3 0x9b231ec4fb0f29 0x123c626426d84ae 0x207e27d8cdc8f2b) (w 0x352077c4f901dd 0x12244dc40d580d6 0x2cfe00e8b3e9373 0x21125f7c48917dd))) (q (q (w 0xa34542484587a6 0x4c61fd8130950b 0x32b25aac50b16a9 0x15bc2704c118a16) (w 0x1b1e2b886c689c3 0x36410680c11051 0x3a2106c0930fa6 0x1e3a624c08f0112)) (q (w 0x312e398872d11ae 0x207e3b9881f0ec1 0x924390809f0e29 0x1d0443b892c989b) (w 0x8c5664cad8ee6 0x7842a84acd9476 0x24a451088288aa3 0x24c06c80dd0072)))) (q (q (q (w 0x283e4948a0e99bb 0x33961ef89750725 0x3c2673c949060a 0x25541c9834113fa) (w 0x22945294ce987b6 0x741bf8636914b 0x33b661086ea99d7 0x1ac2677c01d0cc5)) (q (w 0x2e74293878d19d6 0x30c46714ceb910a 0x23c51080dc9863 0xdfc677863699c7) (w 0xcdc1da4cef89ae 0x36c01e83b499e3 0xcdc07a8cf38186 0xf6a1c9c3db0726))) (q (q (w 0x25cc5ff4cf199e2 0x34c1ed4cf5913a 0x86c3c640d3878e 0x89c3c64cf7843a) (w 0x3c0738c4099f3 0x31063548009001a 0x299e0a5821b14ce 0x2b4c67dc2630e95)) (q (w 0x13cc1f54cfd86be 0x8bc6004cff87b6 0x340e1e68c009a03 0x2b861ef8ae119c9) (w 0x2912682c46717dd 0x25245704d0785e6 0x322e645871495c3 0x19aa684c37f0e7d))))) (q (q (q (q (w 0x3c6184d0b86fe 0x30c63588009001a 0x1e2e5f7878b0f1d 0x1e2a075c18f01d5) (w 0x11123c5c46709ae 0x12443984d0d821a 0x12023bfc77f0ec2 0x33d41304d0f9a0a)) (q (w 0xdfc39e4cf5913a 0x1a6c26b86968e7b 0x1bc41bf878a9a23 0x1bac37d86f70dea) (w 0x344456d478b8de6 0x221458c8cf49a23 0x308a58cc683003a 0x151c32487890f1e))) (q (q (w 0x1b24655846706fe 0x8745b186b10a4e 0x220a689c2130436 0x321c2a34a399472) (w 0x14ec6898cf69a2b 0x83c4d3844499ef 0x269e29d810d07e6 0x186467584891955)) (q (w 0x5bc0b981d703c2 0x34344b7859899d7 0x1eea4b7c16f02e6 0x206465586b106fe) (w 0x7843d2861916c6 0x5a4121853b03ae 0x5cc67b816f02e6 0x14ec6894cf7934e)))) (q (q (q (w 0x8740f2878d134e 0x33dc4918245048e 0xf7c144830c934f 0x25741778c4b19ca) (w 0x184444284211452 0x1eac33a8c4b8c66 0x342c32d86431702 0x1eac3c5801d0f22)) (q (w 0x2aa23c5c213110a 0x18ec407858309ca 0x135c210878f0c6a 0x1bdc37a86f11842) (w 0x742b486eb0df6 0x22143c88c4a89cb 0x5a410984e50cea 0x269c4b78ceb0486))) (q (q (w 0x253c4ca8b429553 0x19c24cac77f00b2 0x1e2c67189951552 0x5a44b78ceb0486) (w 0x3444338478b934e 0x84c272878b0d2a 0x5a44b78ceb0486 0x139633c8d0b134e)) (q (w 0x1e34293801d1581 0x31645ce84811956 0x33ac12184e5044e 0x269c4b7816f02e6) (w 0x1bec67786f689cb 0x221400e85690dd6 0x1e2e67a8cce8dd7 0x122446480590d29)))))) (q (q (q (q (q (w 0x2656442878b0efe 0x32b20afc37f02bd 0x19243c887890912 0xf6c1db815f0c86) (w 0x1bac442899506ea 0x16458c415f8426 0x1cf44b9877f1192 0x57c3b387630ec2)) (q (w 0x2e6a0afc2370dd6 0x57c33c46eb83ca 0x248c4d386eb0456 0x139412381d7048a) (w 0x434477816082bf 0x91c0f2815f1a1a 0x248c5cd415f89ca 0x1bae4c7817709cb))) (q (q (w 0x9140a9814718f5 0x57c4cac6eb02f2 0x269e00e868282bf 0x1eaa554c48919ad) (w 0x342c5544ac18a66 0x237c32084989633 0x91440785830426 0x145c0b486350c76)) (q (w 0x190621084670f76 0x5cc4d3892917b5 0x19040eb82470cc6 0x1bec37c85690aca) (w 0x14cc3798ced0dea 0x57c29b801d0de2 0x7940a38b9c8f77 0x31e4491824502c2)))) (q (q (q (w 0x743dd896f021a 0x30c23ddc15f0a6e 0x186630c8b8193fe 0x5bc1138d0f16c5) (w 0x91c121816902e6 0x75c3d4861897b7 0x137a30cc1e503c2 0xdd468483df05de)) (q (w 0x75c30c84211552 0x1ea43c8861117b6 0x5cc0b78cf88c33 0x2e025edc2470486) (w 0x75c0f081e50f4a 0x20625c0c7a917b6 0x312e1238243044e 0x2ffc1bf889d03ae))) (q (q (w 0x32aa30cc6190e8e 0x90c0b9816f044e 0x8ac4044c7b848e 0x7840f28c31195b) (w 0x23a2618cc7b03ae 0x14d4037832b062a 0x6cc0c581d109a6 0x91c121816f046e)) (q (w 0x57c29b853307de 0x19e458c86708657 0xcac0eb87bb0f52 0x1eec30c432b8cea) (w 0x14cc1958b810f52 0xcac618815f0a6e 0xcae0af85370f52 0x4341228631171d))))) (q (q (q (q (w 0xcaa3ddc96f0c33 0x14dc29987bb1582 0x30cc51c432b82be 0x22de0bb8839116e) (w 0x31fa22cc17708b2 0x225c51c88e98246 0x28e442d84589473 0xcac299853702ee)) (q (w 0x5dc30c445982be 0xcac29984590a6e 0x8ac51c415f82be 0x14dc0bb8839116e) (w 0x27740e7432b8a66 0x1166308817f0f0e 0xf1c1e18a6304b5 0x18664a383df07b6))) (q (q (w 0x2cec06285fd065d 0x24c06e80d90fa6 0x24c06e805902be 0x277601588b782be) (w 0x12045b18d051955 0x1a42560c17302d2 0x3fc3d5869515f6 0x2b040c381cf15f7)) (q (w 0x194c31c87910c22 0x333412387b90f56 0x277445b869b0d32 0x2b060b78ac08f73) (w 0x149c28984211845 0x160458ccccd1956 0x1eac4ee87910c66 0x7940f081d7199a)))) (q (q (q (w 0x14dc45b86990f72 0x318c56045818a76 0x1eac5ce88191956 0x2fba3dcc16f02e6) (w 0x1084233889908b2 0x1bcc37884d707ca 0x7437d86f70dea 0x2bec64144598f56)) (q (w 0x194c31c8cdd0486 0x33343d587b908b2 0x11660af858102d2 0x14fc2dd83950541) (w 0x4b409784250b16 0x181424d844b05ea 0x1e540cd8c510c22 0x7461384670d8e))) (q (q (w 0x1db43c683e51622 0x1dec3b987650df2 0x11643bb86c50eba 0x1eac0b4817302de) (w 0xa861238581199a 0x333417ac5810f71 0xa843d282a103c2 0x45c01980e288b3)) (q (w 0x101c225844d17de 0x6743c3888b0b06 0x32d445586330c76 0x119c1f28bab0282) (w 0x1bc45ce84d70842 0x1bdc37a86ef0de6 0x33343d5801d0df6 0x144c30c8c868067))))))) (q (q (q (q (q (q (w 0x1e44319815f0842 0x794019878b06ea 0x75c2c087ab03c2 0x19c208bcccd0542) (w 0x19d20a0c3750c32 0xdd40a081170c32 0x1eac0af80330f16 0x7840eb8ccd0b02)) (q (w 0x19e2019c2a103ca 0x1164019878d13fe 0xce15081e103ca 0x45e2c087b9048d) (w 0x45c0c584530055 0x2fba08bc15f0066 0x1a6a0a0c4670fe6 0x1ee40c581d10126))) (q (q (w 0x24c34942a1848e 0x91c3dc818b03a2 0x1e4430882a10282 0x16043d5815f022e) (w 0x24c34841178066 0x91c240818b03a2 0x45e019815f022e 0x19c412182270901)) (q (w 0x45e08b824709f6 0x62c0e880930d29 0x91c3b084fb0f72 0xcc2c0815f022e) (w 0x45c0f082f4822f 0x50427d84808283 0xdba0a0c11703c2 0x2f9c12242a19572)))) (q (q (q (w 0x7845ce814105eb 0x114e2c0811703ca 0x745548c0309bd 0x108408b81d708a6) (w 0x914115867288a7 0x7940f0845316c6 0xa82229c141022e 0xf6c11583cf063a)) (q (w 0x135429a8245128e 0x2aa431983750a26 0x1bec364801d0f22 0x1eac0af842108a6) (w 0x75c019858107de 0x50408b81e503c2 0x9141158c228067 0x78401982a18ce2))) (q (q (w 0xce0a0811703ca 0x50401984fb0541 0xce08b81e503c2 0xcc6558cad0ce9) (w 0xce08b81e103ca 0x7840f28cad0f19 0xcc33c811797b6 0x5062c086628067)) (q (w 0x3d415687fb1809 0x3454232846319c2 0x14e400e87910c86 0x301c1d982e88543) (w 0x55c150877f19c2 0x69c53688d102b6 0x84c662814b046e 0xcc0af8243048e))))) (q (q (q (q (w 0x5042c08ccd07e2 0x50633d80330a66 0xb8c16d88790e59 0x118c1b8829504ba) (w 0x54c02580ff0392 0x4dc122816302c2 0x309c2e285f502de 0x2c643c5837507e2)) (q (w 0x198c00e87910c66 0x33342c0815f0066 0x5040eb81e503c2 0x122433a41418cea) (w 0x50633d81410ce2 0x54e1c48a9b1529 0x50601985330281 0x9020d3c0f91909))) (q (q (w 0x191211bc22b02de 0x2b6c2448375139e 0x2e2c2938c23003a 0x8ac1138173173a) (w 0x50412182470426 0x32b45ce42a18b02 0x33d41ba8618855b 0x50466682ad003a)) (q (w 0x7840eb815f0b02 0x308a229c2a103ca 0x7942298489195a 0xa860a082a103c2) (w 0x7840f28cad1955 0xa860a082a118f6 0x8ac1ef85f30489 0x79428b8b1906ea)))) (q (q (q (w 0x18cc62581d703c2 0x1de42448b110c22 0x1dd43b38bff0df6 0x5042c08ccd0542) (w 0x19e4019c0330a66 0x2bf2019c033022e 0x2a7c5a88cc90246 0x1c5e58a3a822f)) (q (w 0x30fc26941238072 0x2acc0c983730822 0x48c41483271256 0x24c06c80dd0072) (w 0x306c20c81d48247 0x28ec52b811104f2 0x36405780dd1052 0x4460498cdd1772))) (q (q (w 0x5060f2817318f1 0xfcc22e896f02c1 0xa8608681411a1a 0x10661f685370f75) (w 0x44666e81110245 0x111420c82a10065 0xce019810d0282 0x832150c1e11405)) (q (w 0x96a106c53b07e6 0x14e41de83bf085e 0x114e247872c8833 0x11660198a350dd5) (w 0x1baa240c1e5034d 0x116424088831586 0x134a22cc03302ee 0x1edc12d831d068a)))))) (q (q (q (q (q (w 0x7240e28bd10962 0x794595847f0b92 0x14dc19583ef1472 0x5dc0af84590a66) (w 0x2f8c5cd415f8066 0x50463c81e1038b 0x5dc0af810d02c2 0x50629880338066)) (q (w 0x1bc20afc2290f9d 0x90a195c6f50912 0x7455481d71a02 0x202c2a88b87173a) (w 0x1ac43c68c2306fe 0x15444058b871956 0xd160a080330f52 0x2aa40eb8cdd1745))) (q (q (w 0x116627d801d0aa2 0xdd423fcd0307b5 0x308c5ce878d08b2 0x5042a8880b170e) (w 0x32aa1a2c033068a 0x14ac24085511016 0x5060a08033068a 0xcc0a08bc90dd5)) (q (w 0x8bc67f82448283 0x12046864345879a 0x14b4295853107e6 0x2e6a22cc0330282) (w 0x30dc0bb815f178a 0xcc0a084590a56 0x5065a38cdc8067 0x36a0afcbb11705)))) (q (q (q (w 0x64c53644598992 0x132604688248903 0x185a293c2250421 0x58c60382e9029e) (w 0x154609e82b300a2 0x20a22c0c0bd17e9 0x7ca2c5c0bf16d2 0x16ee64d80f101ea)) (q (w 0x1c2438188170dfd 0x17ce1ba8be48b93 0x1866269852b187d 0x1b1605e80c10bd1) (w 0x23fa375c2630e65 0x1d761978257066e 0x1e2e383848d0e11 0x1d8a3d2c30f18f9))) (q (q (w 0x1bae569835f0dd6 0x96a3aec75d121d 0xb0c2d047a993d6 0x1ee64f982e504aa) (w 0x1eee0ba810502c1 0x1d7a3e7cbbd0dfd 0x1244397445388a6 0x1a4a229c453091a)) (q (w 0x15da3f9c691091a 0x162a40bc0410072 0xad22c5c3470186 0xc4c05542df85be) (w 0x29bc00f860c8157 0x1429a853d0a72 0x2e52412c10b000e 0x23d446c4879811e))))) (q (q (q (q (w 0x145b988bc9107 0x362445c94b0fb2 0x302c3464899811e 0x22de2fe832c9157) (w 0x159c1a4834f0b11 0xd3e0038b368693 0x157443b8903103d 0x209444548ff8ac6)) (q (w 0xdc418e82709117 0x2d72138c7fb133e 0x9d43ff837100ae 0x2094455888b012a) (w 0x28ec26781d49207 0x222c04a80dd0042 0x1d2c1e9872c92df 0x25be4b78902933f))) (q (q (w 0x1c5a5832f0ffd 0x273e0038acc8fff 0x254412896f01ba 0x1cc2412c9031116) (w 0x2dd2445c74f07a6 0x196a481c8d707a6 0x30c328496f8786 0x277602c8b428ca3)) (q (w 0x13c40bc81701b5 0x252c3ec882516e6 0x27ae3ec894b176a 0xd9c4ffc3ad05c9) (w 0xf41754a39870a 0xc741b489fe94af 0xd9c3d987fa93ff 0x209404685b507be)))) (q (q (q (w 0x323d9c0931156 0x26c2403c3c5100e 0xf1c32d4a6d89ce 0xeb43fd83db1537) (w 0x24c45587b305ee 0x23aa3d9c53513d6 0x2ae617b83ad063a 0x134c1c583850f69)) (q (w 0x64c1938ab30902 0x12061548b0a8327 0x23aa3dac31d04b6 0x64c2da87b50902) (w 0x2ae4295853307de 0x27ac3d988f1104a 0x25a441444818a6a 0x14ac29983ef0326))) (q (q (w 0x27ac3d988250902 0x2d3c41441938a6a 0x64c455890f064e 0x209429a89eb0f66) (w 0xd5444a8b7c8327 0xd243c787970c66 0x108434b88810c3a 0x23aa240c6930d32)) (q (w 0x26b218fc8f1063e 0x2df4288825d060e 0x1e1c44a87891372 0x158c2ae86430c92) (w 0x197a288c42107ca 0xf2c32d47b38786 0x14462888a528f6b 0x26aa440c30716f9))))))))) (q (q (q (q (q (q (q (q (w 0x26b654888eb8636 0x135c5be88a90f1d 0x22a61ba838b0d32 0x2a9a288c4d70a21) (w 0x22041b54a918712 0x2a842c1899c9103 0x22343c782950c76 0x119c2b3855d06ea)) (q (w 0x1204345478f8842 0x14e40c986910d2a 0x3fc31e44818a5e 0x1c40e881d503ae) (w 0xd8c1da80391052 0xba451c82e504ba 0x159c2ae87fb054a 0xeb42108375104a))) (q (q (w 0xe243058699070a 0x3fc3cd85148c7b 0x1c40e881d503ae 0xd8c56480391052) (w 0xba41728a3904ba 0x159c2ae87fb054a 0xeb41ba88250ac6 0x21dc3b883e50c16)) (q (w 0x14e431e87730ed2 0x7461c483850a5e 0xe441480b70ce1 0xb9451c83631592) (w 0x20943fd82a505d2 0xe240e8860b075a 0x7462408193070a 0xe8c1b5826904b5)))) (q (q (q (w 0x7441ed83bf077a 0x328c33441d18902 0xc1c1688295076a 0xdd44548797111a) (w 0x2202168c4d707ca 0x17bc308825d112a 0xb441ec82ef0932 0x135c2888467076e)) (q (w 0x1a6c34c842107ca 0x1a4434a86930d2e 0x159c2ae848103a2 0x14e40c988250ac6) (w 0xb465bc81d18a5e 0xeb447a8a0d06d9 0xe2c5ab836a8903 0xef41d183a70902))) (q (q (w 0x64c41282d1077e 0x26b2168c1d10a5e 0xe8c04144818a5e 0x95c542836d07b2) (w 0xb443fb87f90902 0x7460c9852f03a2 0x1f641c28ad71155 0x12060e882d187b6)) (q (w 0x15742338b2316f9 0x1ed43fd45ef8ace 0x1f6424083df0c7b 0x2a6c1d6479b83a2) (w 0x74445584810f36 0x1d141ea873483a3 0x173c26b878e8903 0x17942f480110b72))))) (q (q (q (q (w 0xd542f7478f8fbe 0xf641a4879705de 0x1e3c26b842107ca 0x17a400885b90b9e) (w 0xd563ef85e50f9a 0x22ca1ecc57f03a1 0xf641aa85ef809e 0x14bc29c81d1104a)) (q (w 0xd2435f43558326 0x119c2a2842107ca 0x442dc85cf09ae 0x1f7c2f287cd0bd2) (w 0x15dc027857f0aba 0x14e41aa83b7074e 0x14bc0e88193104a 0xd562c580d88693))) (q (q (w 0x20941a485778126 0x2ccc0e8434983a2 0xd2441283d912a2 0x20941ec8951009a) (w 0x20942bb834903a2 0xf665bc834983a2 0x20941ec85ef0f65 0xf660e8857f03a2)) (q (w 0xe2c32884c91051 0x74441283d90126 0x2a1418243d98692 0xaac47a83df0aef) (w 0x15fc4a880c3116e 0x14bc0e88193104a 0x9f2155c3d90692 0x243c1b8831b14d6)))) (q (q (q (w 0xf6415580930716 0x64c412852f0692 0x209440b42ab83a2 0x19aa1a4c1d1009e) (w 0xf663e68357015a 0x7441a485a7104a 0xd260e889c10556 0x243c3ae807306ad)) (q (w 0xaac1a4894b0126 0x64e412819303a2 0xaae3ec81d193ee 0x2a843058c5314b9) (w 0xbfc4eb87c907ba 0xaae0c982ab0fb2 0x9a42d082cb0cb1 0x26d42d043498f72))) (q (q (w 0x1fec1c582ff0712 0x64c3e482ab0326 0x19541498ab48557 0x236c47a8aa1055e) (w 0x27d45bf82e5074e 0x209462f81d10a72 0x7464f5819305fe 0xd56049882506a9)) (q (w 0x1fec2d082c31215 0x24c47882ff0716 0x162e0c981d10556 0x236c1b783211215) (w 0x74404988f10b16 0x7460c982ff0556 0xaae0e88ae31295 0xefc4bf82930cb1)))))) (q (q (q (q (q (w 0x257a2c5c94b07ba 0x14e42c585ef8722 0x7444a581930556 0x33cc4a842ab87be) (w 0x1fdc41283370afe 0xf6c2c5c94b077a 0x252c1558943077a 0x244a155c1d10326)) (q (w 0xf4c376460b877e 0xf4c39b46518dd2 0x153c52646558eaa 0x2c4c3fd46598fd6) (w 0xf741ef838b0712 0x23aa35fc2ab0326 0x74445589430ff6 0x1afc18083030556))) (q (q (w 0x24c482475d8326 0xc0c180827d0eba 0x64c0e882ab0d7e 0xe9c1724193904a) (w 0x9ae12d826b03a3 0x1f641ee83bf077a 0x64a155c1930fee 0xf741de83bf04d6)) (q (w 0x2ac21d3cae104d7 0x20bc67246bf809e 0x14b435f87ed1772 0xaac1ee8825074e) (w 0x79c38043a784d6 0x2ab4174804f141e 0xf7c1ee83a70722 0x64c155826b0b4e)))) (q (q (q (w 0xf7c4b38ad084d7 0x64c29a853907e6 0x16c4412826b1296 0xf741df83bd04b6) (w 0xf72155c26b1296 0x252c155852f0832 0x2d42135c19304d6 0x9cc5678b2701da)) (q (w 0x3b46658a128557 0x29843ce43a787e6 0x1fec5568ab7074e 0xf4155838b0712) (w 0x20943f4827305d6 0x28ba1d3c26b0326 0xf72191c32306c6 0x24aa2d8c26b0c16))) (q (q (w 0x2e8401c8829179e 0x24c41280d901ba 0x9ac1d385b11156 0x1f4c088460b87ba) (w 0xe2401c87eb1052 0xf7c06c80dd0716 0x22ac04988250c16 0x64c13583a70b62)) (q (w 0x2984135411187ba 0x103c49545b18222 0x14fc1b988291502 0x8343fd8ba10072) (w 0xf7c4ba80d901ba 0x24c32c8419104a 0x64c13581110b62 0x133c20781d4841b))))) (q (q (q (q (w 0x48a207c36f06e2 0x103c3fd8cdd0796 0x14cc29b897f1422 0x24c2d88659041a) (w 0x48e088819304d6 0x22ac2d883c10831 0x64c1d381110246 0xef447687f68223)) (q (w 0x22ac180830304b6 0x2d02091c11105fe 0xd9c3e1820d9836 0xfcc1ed838b15a2) (w 0x1fdc09181930a72 0x9ae45585351156 0xef412d826f160d 0x22ac13583d7077e))) (q (q (w 0x9ae08881930fee 0x9ac1d3c2f711d9 0x2ec32d440f8222 0x2dc32d44198fb2) (w 0xb741da84190b6a 0x20945778ad1066e 0xeb409187d90326 0xfcc1ed826b0222)) (q (w 0x2de20787d90a72 0x2b3c4ec87e5173d 0x48e08883d70326 0x44409187e50fb1) (w 0x1fec3f3412384d6 0x2de09180b6881f 0xeb43fd831d13b1 0x44413582f70326)))) (q (q (q (w 0x14d43ec4123816e 0xd5405bc0b70246 0x434495893e8247 0x209406c80dd0072) (w 0x9ae0c980b70126 0x9cc48241238246 0x64c049812305ee 0xed2091c0b70222)) (q (w 0x1e8419689510186 0x444412858b0afe 0xf6c091894b016e 0xa1c29c890686ab) (w 0xefc1de825b051e 0x4440c9894b06aa 0x306c20a43558246 0xb840cc8459039e))) (q (q (w 0x96c1c7879d0726 0x64c17f8123104a 0x14f41aa82f705f6 0x4442bf853907e6) (w 0x26fc64e4393816e 0x20441c983da877b 0x4441aa82f705f6 0xd044fe866a8727)) (q (w 0xbdc17d825b07b6 0x169c1aa80b70222 0x20941ec81230726 0x2dc09183930b4e) (w 0xe4c2d3825b1856 0x48c1aa82fb05ee 0xd5629a81238222 0x9ae1aa826b1295))))))) (q (q (q (q (q (q (w 0x1121c9c0931571 0x33a41488c590542 0x19ac5dc8c6713fa 0xeb41ed8b790682) (w 0x9ac17f83930e02 0x169c0918111104a 0x1160c980b706aa 0x9ac1c98c2b0759)) (q (w 0x48c1aa85a7008a 0x1a04022c111016e 0x44653087f6816f 0x160c0de82670931) (w 0x22bc31386230b4a 0x159c2b5855d03ba 0x109c19941238ac6 0x294c24c806507ea))) (q (q (w 0x203c2c18b3f097a 0x18d431d85a5112a 0x48c28a863f0c66 0x1a6415c84d703ba) (w 0xf6c1ba838b0ff6 0xd1c2b185670aba 0xbbc05b81830fee 0xf74088869508ce)) (q (w 0x1a5c29e868307e6 0x14bc34d85390d26 0x1a640ee88908247 0x1a441ed83750716) (w 0xbbc08886950246 0x14e434d869307ba 0x44605b87f70a5e 0x48e03f81d7167d)))) (q (q (q (w 0xd420c9c3850759 0x187434c818303ba 0x1a0c57786810d2e 0x1141ee81930292) (w 0xf6c29e852f0222 0x64e0ee885c8223 0x27c4161815b095d 0x6f63f48b510f46)) (q (w 0xb42133c2a70ff5 0xe2c1ed41118222 0xfcc0de811684d7 0xa46042868a837b) (w 0xf72088c5350221 0x44416842c3874e 0xb4628886908223 0x27c2199c96f0221))) (q (q (w 0xd261a487e90582 0x22ac3ec811105fe 0x45c16843518666 0x1a4c1f983510d2a) (w 0x1a6c34b8699076e 0x1f644558a910fd6 0x1682168c3330222 0xdf416082cb0fd2)) (q (w 0x22ac08887d905fe 0x1ed408843558666 0x1f644558a9106fa 0x77405b437d8666) (w 0x144c3c98b3e8727 0x14ec21086830726 0x24244ec807f0d22 0xdf41eb83ad0672))))) (q (q (q (q (w 0x135c16883550d2a 0x157454887eb0d36 0x22ac3ec81110ac6 0xccc34b8699016e) (w 0x1fac1e48abc85a3 0x22ac3ec811106a2 0x190417343518666 0x2ab43f481dd0d22)) (q (w 0x158c2b3855d06ea 0x1f6434c80b71156 0x1a6c1a886950d26 0xf7c19981110fd6) (w 0xccc45587d9157e 0x186c1c989e686a3 0x1084269849902fe 0x2764233869107de))) (q (q (w 0xc741a1807f0d36 0xeb455c87e70d2a 0xd4417783d705fe 0x159c2b5855d0d26) (w 0x2dc45581110ac6 0xccc3ec82d10d32 0x24ba05bc2d10a66 0xdec05b42d193c6)) (q (w 0x24ba1a8c3330fb2 0xd5619c834313b2 0xd4417f82fb075a 0x1f6445580b70716) (w 0x6c205bc1110666 0x11c0d84111815a 0x106a199c0b7015e 0x24413c80dd0042)))) (q (q (q (w 0xf4c3a64351816e 0x24e43fd437d8e5e 0xe4e1ef83dd1886 0xe4c4a5892707b9) (w 0xe9e1ea87368727 0x134c30c84f70485 0x36402780c700e2 0x28e4174836307de)) (q (w 0x2c34556885f0fd2 0x14dc4ba839307be 0x19e21b1c2e7016e 0xd8c1ee43d9961a) (w 0x1794288801086c7 0x1f4c2e785b90fbe 0xba44d0804f0a7e 0x6f41db8349155a))) (q (q (w 0x2dc1ef897507ba 0xf720dec3630726 0x6f656e81bd07b2 0x2dc1a4c08b1201) (w 0xf6615b82e886c7 0xe4c05b82671215 0xc7a0dec1bd07be 0x6f218fc0b70116)) (q (w 0x6f667283df12be 0xe4e07380f10889 0xf4e39983d30ea1 0x95405b809104e1) (w 0x10661c483de84e3 0x6f2267c1bd1296 0x14ec57044198832 0x169c02284190292)))))) (q (q (q (q (q (w 0xe9c3a344cf899e 0x1d0c1ea8732874f 0x25541e1895889ef 0x106620c84cf037a) (w 0x6f41ef828903a1 0x6f61ee8419099e 0x11436983d50da1 0x14943de84d283a3)) (q (w 0x29a220cc4e7063a 0x30f213ac0b704ea 0x31ac4a544cf823e 0xf7c1ee838b0b4e) (w 0x17bc1ef4511837a 0x1ff20dec511037a 0x2e0c0a94511961a 0xd8c49f804d0a56))) (q (q (w 0x2dc2888a6304e2 0x54e0de83d71296 0xa1c29084c506d5 0x29844a54271851e) (w 0x2be460d8246898b 0x6c4056893f06a2 0xb244cf87fd0666 0xdd41c287fb1122)) (q (w 0x2dc0ee82e707b6 0x25144a581bd05de 0x1314445893d008a 0xcce32a837d02a6) (w 0xd466168af91435 0x10540ad810709c9 0xe4405813f06a2 0x2b441b380dd01b2)))) (q (q (q (w 0x13021a8c1bd016e 0x225459f89b91556 0xf94514859d0f0e 0xb9c1a8899f0842) (w 0xdd429886510306 0x14ac1f983d307b6 0xbbc2b1856703ba 0x1144a2894b037a)) (q (w 0x54c262888b127a 0x2752199c33306fa 0xd461c589f9063a 0x54c4a5826b0665) (w 0x25a419089fe8667 0xbec05b89d90556 0xd9e0de83d704ea 0xdf619c834309a5))) (q (q (w 0xb9c29b819504b6 0x1141b1836707de 0x6f41eb82fb05ee 0x3c40f843638666) (w 0x824060824301ea 0xb8417380db0a7e 0xeb418f833906d6 0xbdc05b804506c6)) (q (w 0xccc0de83d704ea 0xccc0de83d70fce 0x206a104c3330586 0x5240b48245040e) (w 0x9d605b80450b4e 0xf6c335834113c9 0x1d0c13a88a5076e 0xb9c29885370fba))))) (q (q (q (q (w 0x52439f8963075a 0x2dc02282090e8a 0xccc17f85a705de 0x2c341ed4209837a) (w 0xf6c1c5835484eb 0x6f417f82fb075a 0xd56104838b0666 0x3721b1c1390b19)) (q (w 0x8221b3c94f013a 0xd542d3833318da 0x2982199c5350413 0xd560de8303124e) (w 0x249c1d1828706d5 0x17921d1c1bd07ae 0x2b441da82790186 0x1e840ee88ff0646))) (q (q (w 0xf6c4aa8375070a 0x1dc437a81830746 0x14f41aa86dd0ee6 0xfcc59781bd008a) (w 0xd5610480b70a6a 0x9e41da80c30b9d 0x19043b18ad10646 0x1b7c3bb876b03ba)) (q (w 0x1142b185670aba 0xdd44aa83f30926 0xf6c1c281bd0f42 0x82405b8b2f0746) (w 0x151c50b88f68647 0x18d431d880f0b06 0x119c0de82ef0aba 0x84c50388f6898b)))) (q (q (q (w 0x75c123824302d2 0x157423384c50a2a 0x13160de82ef0ac6 0x36451d80c30021) (w 0x12fc03f830701ba 0x18cc2d28895167e 0x60c0ee85150c7e 0x135c26286db0de6)) (q (w 0x2cbc02285630aba 0x12fe10480b70a7a 0x17a4288c0911479 0x2dc59783b50186) (w 0xec41b280d88b17 0xc8c25f858b0763 0xf6c1ba83850f42 0x6f405b82e70746))) (q (q (w 0xc8e19983550412 0xed406185110fbd 0x1e841d880b7165e 0xc8c1d183db070a) (w 0xc8e10481bd016e 0xcce1238c610489 0xc8e104852f0645 0xf04493877d1509)) (q (w 0xc8c1c583db037a 0xf0c4ac83238412 0x8243f283558412 0x217437443a3837a) (w 0x77429e814907aa 0x12040e88045074e 0xc8c104853509ee 0xb9a1d8c2090a5e)))))))) (q (q (q (q (q (q (w 0x64c37a4481898a 0x1b7429a853d0ee2 0x212402281bd05fe 0xc8c3a082cf0412) (w 0x6f41d882ff0ee6 0xd9a0c9c2090a5e 0x1d8c45882e104ee 0x15743b58891010a)) (q (w 0xbbc05b80450ad6 0x64c1d88323037a 0x131437944bf87e6 0x64c25f84d710ba) (w 0x77402283230292 0x82429e853505ce 0x12fe1d183db06ea 0x12fc36d88e50901))) (q (q (w 0x82429a8193008a 0x12061d183db06ea 0x248c1238c0f03e1 0x29c3e544bf82d2) (w 0x75c1218213119a 0x186c2d28587037e 0xb9c04284bf11ee 0x1db43bb86f90306)) (q (w 0x158c2b584810dc2 0x6f41d882ef016e 0x14f40a485350326 0x120602283230412) (w 0x1054170827708b1 0x145c3b3841f15a2 0x2cfc2ce863311ba 0x1de437d81dd010a)))) (q (q (q (w 0xdd4240877b0dc6 0x14f41f9814907b6 0x1142b1855d0a6a 0xe8c1918209016e) (w 0x64c0de83b105fe 0x2de20c9c2090a5e 0x6f40c982090fca 0x2edc0a38b008747)) (q (w 0x177c123824514f2 0x12640b4841f1246 0x1142b3855d093a 0x6f40c980b705de) (w 0x82429a83f30646 0xed402989648763 0x29c095816701b2 0x90c10988cd03f6))) (q (q (w 0x2cfc0e181d701fe 0xec430d85a50b0e 0x15ac29a84f70306 0x74410480450ac6) (w 0x296c4ab81bd0f42 0x2dc0c983db071e 0xe3c52d8ca70646 0x1ba4042835507b6)) (q (w 0xf540c981d1074e 0xb9c02283230292 0x14bc104853d0746 0x74629981938412) (w 0x54e0c9853902a5 0x3644c380a71175 0x2cfc25e807f07c6 0x18cc2d28587112a))))) (q (q (q (q (w 0xdd41c285150c7e 0xf4c481818307b6 0x157449e81dd03a2 0x64c0de80b70ac6) (w 0x1144a2894b02a6 0x54c4a5826b0ca2 0x54c29c819282a7 0xb9a0a9c1930a76)) (q (w 0x31c01f8c070766 0xdac17082dd01b6 0x2c3418f833913b2 0xbdc0c980b7075a) (w 0x169c0a482fb05fe 0x6f41eb8153008a 0x6f40a982f711da 0x14e402285a70292))) (q (q (w 0x14ec0c940458326 0x1160c9852d008a 0x2fcc063808b16cd 0x1f840f88242816f) (w 0x24c04880f101ea 0x1edc12d415381ba 0x2b4064815301aa 0x32616280b7078e)) (q (w 0x2c51181770cc9 0x1b3206ac03f015e 0x15bc3ba41539186 0x35418241938ae6) (w 0x14ac06480af105e 0x3261ef82c50a6e 0xdac20680930831 0x29b4290800b1212)))) (q (q (q (w 0x153405b833906a2 0x3241388b0d04b6 0x14dc29583df058a 0x2acc5f08828816f) (w 0x3b41be40c98126 0x2fcc04580911662 0x35605b852b01b2 0x16e43d78cdb0bd1)) (q (w 0x250c4bd8cab04e2 0x443ef8b9304b6 0x3c407380f501e6 0x364177808b0122) (w 0x3541e383cb07be 0x14dc299852b0192 0x1da2064c045016e 0x32206acc930916))) (q (q (w 0xdc205bc0b70ba2 0x1dca011c023003e 0xcc064c56f0ae2 0x2dc32d40e7808a) (w 0xf1c4a183de837b 0x1a4a104c1bd03a3 0x1ebc346868912ee 0x32418384cb0826)) (q (w 0xa3c143827106d6 0x2c3429b87db0a66 0x2dc0de83b707be 0x2dc295869b0412) (w 0x9c401986848413 0x11434a8b0d0ae2 0x6f40e8820907be 0x2dc295869b016e)))))) (q (q (q (q (q (w 0xdc4011827c816f 0x30a20dec0930f62 0x285c46f4209844e 0x1844321849d04d7) (w 0x27bc422427188ce 0x123c41e85db05ae 0x197a16ec0450536 0x3642e8808b0122)) (q (w 0x2c3433242e7814e 0xc8e05b8389063f 0x22221a8cb0d0cb5 0x2dc1aac3d702ee) (w 0x327c4c843a38646 0x114064801d0bba 0x19b41738844874f 0x19cc33d80e7074e))) (q (q (w 0xe24586866901aa 0x237a073c3b70716 0x190c227884503ee 0x195c3c886050bc6) (w 0x119c2b8801d184e 0xe8c07341f7808a 0xc8c05b85330a56 0x23da073c0b70c7a)) (q (w 0xb74138426b84d6 0xedc1798571091e 0x1bb41aa86fb0dea 0x14cc29b86f30a56) (w 0x39c37483230d06 0x271a05bc537016e 0x123c38440e789d2 0xb1435d42718dfe)))) (q (q (q (w 0x1bfc248870685bb 0xc8e21c8a8c85cf 0x1cba0fbc29b03ed 0x19fa06acc9301aa) (w 0x15c4385406d80da 0xe8e5f8869486ab 0x177a1d3c1930ef5 0xa6c4c143b182e6)) (q (w 0xf56426870a87a7 0x103633a85730cf1 0x1c4220cc1770489 0xce44cb4459908e) (w 0x32606483a68673 0x1cdc3978ca70899 0x43c20e43a781aa 0xd54388427984f2))) (q (q (w 0x120609c80e886ab 0x258225fc04510c9 0x131605b89ab0672 0x1dda265c8d70e69) (w 0x1b8227bc4ff0a0a 0x144627b86df09f2 0x153639a848f0ed9 0x157658683ab14c9)) (q (w 0x754468808d01d1 0x756022835a811b 0xe721adc045073d 0x1141cd439d808a) (w 0xd7e022835e8737 0xd721b0c04506c1 0x1141d0435d808a 0xb5e02282d6873f))))) (q (q (q (q (w 0xb5216cc04505b1 0x11416d42d5808a 0xe86022897285b7 0x25e22b1c0451331) (w 0x1143c84567808a 0x162e02286368ad7 0x194a2c9c0450b25 0x1144c8459d808a)) (q (w 0x169e02286568b43 0x5a2b6c0450ad9 0x1144364017808a 0x80602282008b63) (w 0x137a2dac0451481 0x11432644df808a 0x165e02285968bdf 0x1e12305c04515b5))) (q (q (w 0x1143234619808a 0x188e02286448c37 0x1b1a31bc0450f29 0x1140fe463d808a) (w 0x19060228aa883fb 0x33f2322c04519bd 0x11444e4647808a 0x19460228c8a8c9b)) (q (w 0x1722019c0450065 0x11437545c9808a 0x194e2f185a6808b 0x2e2a262c9270989) (w 0x19565e6885b0412 0x2a8a32bc70d0cee 0x17641af465983d6 0xa4614886808cbf)))) (q (q (w 0x157c2ac858506b9 0x291424184088b0b 0x156c2ac85c50bea 0x2dea204c26305de) (w 0x8d611a89af000a 0xc7e49b8391063d 0x1c4063467f87be 0x1a1406e80d902aa)) (q (w 0x14dc0d2823300da 0x129c29983ef06fa 0x14844b585251326 0x250c58684e7142a) (w 0x195c33f830307ae 0x30544934155926e 0x55649b81550467 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,122407096840672632358789126),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,6937411064062484277705970576605191),(11,6775131977774495552084508932653128),(14,516155),(17,118761685377159),(21,1294399),(22,16443580632),(23,119309226336310),(25,136352395354240),(27,8117486230121823314068),(34,6937183316948720626917346711887894),(52,8117522258919379148940),(54,102266997989527),(59,113813011087499),(62,824253850236149898),(65,8597218685024632193230),(70,7932924208294927843466),(75,12550848575),(77,117659959279767),(79,12618090910408166268998),(82,9150454357005060931752),(84,1121529913448792245),(85,19109680895795185690677187267669344262),(91,1094496220117393614),(100,138555110064257),(105,117110606110860),(106,131957100494959),(113,30225285546889652440727562),(115,9187573055923462799541),(116,94018043199622),(117,842273747645841542),(118,124804368777350),(119,549957784193497929607120731413282958934050),(120,92918531571846),(121,95117554827398),(122,99515601338502),(126,194621209362531),(132,1040455771018895529),(136,8117522242974916960396),(137,1035927981128999046),(139,74962330121229603585056975),(145,11437814574651831443511),(152,37783396502000237560561704),(159,1053944578930204810),(160,118209782210623),(164,117660227911766),(169,136352328237113),(170,1135044011469832306),(175,815238954265755787),(201,138554572284025),(202,869296994879168658),(203,56826413423925238221193367),(204,1089973376486105234),(211,1089973376754573481),(216,8117522242974917017740),(221,131955691233486),(222,569517707998561919610821795994),(226,869293695941566632),(230,869298644482130088),(232,132505983975581),(234,12618104419557713788998),(236,123617129618052973334986786),(237,7896048723000072126550),(239,102815008792718),(251,2535593388461943322483516661948475),(252,109411845440759198718222378),(253,1414163272303001642),(254,38689869474234035106930714),(255,1414163272302936090),(256,38689980154697927004340250),(260,136902151151773),(262,8855486621101919232150),(263,127558852501670),(266,14020088512500382261301),(280,111829992268435379385491543),(281,136905372704987),(282,579425459774628592790428836040),(283,106115221528733),(285,12618117945200271351830),(286,1040437629479739569),(287,11812397191),(297,14794739153262386675778),(304,9150675058121249792105),(307,1058465223873781963),(309,940945658153299779342303985744),(310,113812943659143),(312,128656686448751),(314,14497153181),(316,127008761372807),(319,9150639029324163661929),(325,6641602578039853629574),(328,117659959279639),(331,2028466291749516073564784185065478),(334,102815008710798),(336,106115154485405),(337,262466865186225991416331452422),(341,8523368657784717525126),(342,7121280980949899911226),(347,128657693171867),(353,14765711567),(358,121507578749066),(360,623997044361407791259945992392),(361,132502762373262),(362,12322920481182758551622),(363,12322920481182758551566),(364,12322920481182758518798),(365,12322920480632667160590),(366,132505983885488),(367,8043721780623295242378),(371,126457663193199),(378,869296994476466234),(382,1085485721589465289),(389,9335174030110903369933),(390,114363102445727),(392,2028466291749516060052333485178886),(394,981904030141407378),(395,12470404365078758055954),(396,12470512451469814947858),(399,136905372672192),(400,121510196502728),(401,1121528812863414441),(402,139101174431917),(405,1080990366889271354),(409,76171477090079192823234716),(412,8486497687635838484680),(418,9335169527058481447069),(420,1094493471136538771),(423,1089973376687194247),(424,14832697502),(426,138554572800129),(427,100615985512595),(429,1558296054712582170),(430,12618104419557713788950),(431,12618104419557713690646),(432,12618104419007622332438),(433,8486344547101800751238),(435,963870386486886534),(438,9298280542513307254996),(443,122408203798455938494070850),(445,16711868624),(457,74962256293718157952106630),(459,15680227917992938979370),(461,1558296054712647754),(462,1558296054712647706),(463,1558295504352788506),(464,37783396492997435614281784),(465,1080992564033593453),(466,106115221479567),(467,896344759624742151614636867626),(469,121510599254173),(470,14228791503),(471,1053968769527734371),(472,16711688361),(473,1135039063399211201),(478,8929264587446643253417),(482,106114953126030),(488,6774904233075336800979828582506510),(489,109412398870107956041179215),(490,136355549544577),(492,8634071636376821129358),(499,194620672491619),(500,9187577558970179969191),(501,1139544860908814513),(503,15705358563),(504,16242229475),(505,16242262243),(507,297137347494716228791800496162),(508,2535600817311215543840439949131810),(516,1052312206260483033517844521039),(518,136355549249665),(519,139102651015372),(524,16174817468),(533,13282196222757367775272),(535,1135039612953878729),(536,9298244509318174482601),(541,1085495617529675945),(546,9150666051479267508390),(553,128658297176175),(555,4746653365566915461945481910894726),(556,138555109671041),(569,1121528814138884313),(571,4237315833064323812798556827553779309965803554),(572,136902151168176),(575,1139529465061540008),(576,102815814008966),(577,11811479567),(586,2454451367623817491130021256298518),(601,1139547611097039006),(603,517250467903359839219810658547481989939234),(607,316948317427434059349931573274),(610,8486497688185728516296),(612,986407080079843475),(613,9298276038911934242894),(615,9298280541963685273767),(616,11437499272096421175334),(623,37783285803524145908678718),(624,309521584070549424160954171448),(625,13724936103172250435636),(626,106114684649640),(633,1117027414004408500),(634,623997043402050974995499638963),(635,136355683164215),(647,517290344804090521445893640713561082110000),(648,136355683680375),(659,6899884019420209848474),(678,1117021364273741935),(680,9298240006268235931787),(681,1103483076057931942),(686,8929264584700011929757),(689,316948317427298932117844934678),(691,38690090835177763229851698),(693,1860057022767939646),(694,1909596618669015102),(698,14351864145614343323654),(699,76171514204273410609627340),(700,14315123789751604543522),(701,2810167),(702,15089887040847405711394),(703,120408805466259),(704,842260551895695494),(705,3481969),(706,319415129713762427550740922390),(707,3547451),(708,287236849790274271574143680582),(709,316949224417054772337985437752),(710,1035927981263011974),(711,127558852821161),(712,14794739135668052885538),(713,1945625415687979070),(714,3187043),(715,316948317648898581472310083646),(716,124806650757288),(717,3318087),(718,1891582220159533118),(720,1873567821650051134),(722,3547447),(723,1927611017178497086),(724,87421510336535),(725,3350845),(726,80273610948675),(727,3318099),(728,4722911482202070597687),(729,14942313105852063088706),(730,15790989454375851507774),(731,15052993570294320398402),(732,1035908187906162790),(733,9150449852303505703046),(734,139101174431901),(735,3023183),(738,3481935),(739,3514703),(740,104580717454789901032243226),(741,3187027),(743,1089951383434608754),(744,10671571083),(746,3449175),(748,3514711),(749,3383643),(750,3416411),(751,136902151110825),(753,3514715),(754,1080944184179867760),(755,2941263),(756,1116972981198831736),(759,38689869460746876463071270),(761,118211593576471),(762,3481959),(766,131955691249870),(767,279807093823638639889791451178),(768,3416427),(770,3481963),(772,8080426092843796381830),(773,4464634545523806371902),(774,1053944578527314058),(775,100949254004974105169363023),(779,1135039063399211180),(780,6774904225824438300009259652792334),(781,316950433342874386968502566974),(782,1135043456143368307),(783,11811512359),(784,3449203),(785,37783396492997435882717244),(790,13761568335255637671942),(792,11812520075),(795,37783285803524144230809648),(796,3449191),(798,37783285803524144297918512),(800,316949224417041257690812629048),(802,2596457949944826991557872429269054),(803,6937153602757753678477440510976022),(805,127005405331591),(806,316949224417027747441686331448),(807,15200693646216236204092),(808,1540348728224276502),(809,1562819447361486910),(810,9187568552321284808818),(812,1121515068766822581),(815,15827837888383175671830),(847,819735405792378934),(849,837749804301860922),(851,113813011087519),(852,98968060395688),(854,927821796849270862),(855,7545972485668620737230982064013362),(856,963869287847886934),(858,981864992377716826),(860,1704029),(865,963870386486984850),(866,9150427321111833264248),(868,1135006073687965820),(898,98967590600871),(926,1035945570160394329),(958,1094495120404390089),(959,131956832059503),(960,14832836817),(961,113813011112078),(964,3449209),(965,128658297061487),(966,1116991675178483832),(969,3088695),(972,2393596706639118028016075976294470),(975,972895730972352647),(977,8523373161384681005198),(978,916111296626093113730287722546),(979,129205166981262),(980,76473708761179823500034248),(981,131957100691567),(982,136353804632183),(983,136354878374007),(984,968374535870169230),(987,118211527385238),(989,132503433461929),(991,9335137988668561154249),(992,118211392823431),(993,127558852821175),(994,8338793078423387160630),(995,16174817464),(996,16175005903),(997,13892837530),(998,963850593868234838),(999,1035945575865385031),(1000,7121285482899320234127),(1001,118210050646163),(1002,103914453311612),(1003,16175005897),(1007,1134987379708313724),(1008,105562915291270),(1009,2535600816102142132265419658395682),(1011,16980312271),(1012,1040449725382910154),(1013,16980353224),(1015,981872139538481230),(1016,111829992268435379989569586),(1017,128658296782959),(1018,116562259869774),(1021,14564384972),(1023,8929206034605582499975),(1024,3383639),(1025,3088727),(1026,284758853980834210783664201807),(1027,869293695404458123),(1028,12953551021),(1029,16980123821),(1030,127005875388566),(1031,3416445),(1033,113810125070475),(1034,113812004135051),(1036,1135013221050491004),(1037,113811266027679),(1038,14315123807345938333762),(1039,7505115550093248009750285254524978),(1040,131955221053551),(1041,131955221332079),(1043,864778549428609102),(1045,842260551895662682),(1046,102815008735371),(1047,1135028616763613340),(1048,864793943463911558),(1049,113810125045910),(1050,136355683762295),(1051,133055269830775),(1052,132504104698040),(1053,869294244556415123),(1054,3383631),(1055,139104395960529),(1056,1135041812513841332),(1057,138549069357177),(1061,1139547611231748312),(1063,113261912113215),(1064,963876435814318166),(1065,102814941110355),(1066,132506654916777),(1067,12886163606),(1068,13893214367),(1069,132504104575133),(1072,1099011915177935026),(1073,13893214406),(1075,131957100101743),(1076,127558852591799),(1077,127005875323022),(1079,8486484121853924925523),(1080,128656686170223),(1081,1089990969476702291),(1082,105565666336851),(1083,9298249016208954138736),(1084,12282224775),(1085,8523413693231168536710),(1086,11812552719),(1087,1053929181941653603),(1089,136903896195276),(1090,136355683942519),(1091,133056343752823),(1092,1085489020795486384),(1095,111829992263922432835280951),(1097,136351858475181),(1098,3383667),(1099,9298244509318241452204),(1100,100615985512583),(1101,9298010295746184970396),(1103,15680227917992938782762),(1104,309521584107519482296520900664),(1105,98967926169768),(1107,3416435),(1110,114363102060679),(1111,111830250545372059864285234),(1114,1053944579265749130),(1116,132505379938511),(1118,113810125013127),(1119,1058466322848465038),(1120,886400735683257500131486654502),(1121,136352327213111),(1122,930969599633477187580793126968),(1123,12953518249),(1124,12684992654),(1125,70730204160228680669446282),(1127,91819892392071),(1129,10671538203),(1130,113811266027659),(1132,14698610895),(1136,113810661957767),(1137,12886163598),(1139,136902151209129),(1140,8634125667475641434281),(1143,16242204843),(1145,14698143883),(1146,16711885004),(1147,13577366650333239574576),(1148,1040449725315760270),(1149,284757342233196325944452268046),(1150,1121523863517593781),(1156,995413729243439254),(1157,114363102478495),(1158,114363102478528),(1160,4746653365566915461923491678339206),(1161,14430109900),(1162,13893107855),(1163,12886073422),(1164,284757342233196325944452268058),(1165,1080969475833340072),(1166,100616455241779),(1167,136352328261805),(1168,120409409446043),(1169,12953493680),(1170,136904768684149),(1171,14832853192),(1172,101167351980179),(1173,100616455315603),(1174,13872528070710125060152),(1176,113812742332555),(1177,981886983818403975),(1178,129203757637771),(1179,16712081628),(1181,12618090910408166268983),(1184,1116998823077920948),(1185,16174973137),(1187,1769677),(1188,16644751565),(1190,87421577486478),(1191,10671513742),(1193,12953518253),(1194,1802441),(1197,118208171581587),(1198,13577380161131920351280),(1200,4908912642396202648349303235002568),(1202,963886330949066886),(1203,977398780709625990),(1205,136905573990569),(1206,133056142303399),(1208,1117010367546597430),(1210,1745104),(1211,316948317316753594907674402878),(1214,136903627784342),(1215,9298244509318241820880),(1216,1085497268139204777),(1217,13356005721448725102666),(1218,1121528813870252208),(1220,1040449725517127830),(1221,114363102093451),(1222,9150670557824788332711),(1223,132504104657065),(1225,9187577559523492823249),(1226,136355616661687),(1229,16980582607),(1232,114363102478471),(1233,932356183674699911),(1234,12953452601),(1235,12483543103),(1236,109412078436487),(1237,8486475169637500305608),(1240,9187577558973267239112),(1241,136903963369680),(1243,1745107),(1244,13208413754460270772294),(1245,824256049930616982),(1246,1121523315976634537),(1247,1040455771153162409),(1249,8560329705974331457736),(1250,127008761307271),(1251,1121530463808970968),(1252,14497251535),(1253,8671005660219488985293),(1254,8671005660219757420744),(1255,8929206034601757237383),(1256,105563787845771),(1257,1802329),(1260,1040450275608510671),(1261,1121528814205984976),(1262,932332543839125638),(1263,7084373970457250087050),(1264,106115489947791),(1268,9150454358654328373421),(1270,990894734506696851),(1273,8634058125577939419334),(1274,9298244509318241714380),(1276,9187573055923462799573),(1277,16617114724944771795730637837180223498),(1278,990879339733221515),(1280,9150666051477522112583),(1281,106115221594269),(1282,7121294492848293650486),(1284,127558852591655),(1285,127000640020519),(1288,76171514199766513923891408),(1290,1121529914053157077),(1292,9150666051479267491982),(1293,127005405561001),(1294,930969599633477189230731780152),(1295,579425459663930110651060027592),(1296,101167351849095),(1297,96768433021074),(1298,16617195862012337906097615151594356742),(1299,2028466291749552967052931537059858),(1300,8356830638134012355363544593268816),(1301,6899906541816393212043),(1302,9187568539678377894089),(1304,12953518141),(1305,136902151209143),(1306,132504104689837),(1307,75264524642109967228846280),(1311,8620620839985193217753103737831494),(1313,114852675792886373922201692),(1314,12322888959833724805134),(1315,8929206035155875692742),(1316,1085494518957662409),(1317,9187573052624927908041),(1319,106115557032094),(1320,222108463186019),(1321,114852565094406983399596124),(1322,711651764051501194),(1323,936862535571259531),(1324,9187455916698049331334),(1325,16175038676),(1327,103367400792108542938767439),(1328,16175038679),(1329,1089990971021205705),(1330,8929264583050610270409),(1331,76171513983568989845381297),(1334,75264598469620857803808968),(1335,8929061901822569136274),(1336,8929264565456209174663),(1337,136905572950073),(1338,136903762043084),(1339,1121523315976560841),(1340,8560329705974532849870),(1341,9298280542513307295960),(1342,76171514204273961841959128),(1343,9298280542513911234761),(1344,1085496718383546573),(1345,1139547610493149365),(1346,1135044011537080521),(1347,842273746773524627),(1348,127005942538418),(1349,1135041812513849533),(1351,9335174030111171870889),(1353,16980312264),(1354,138553096478876),(1355,14020520861914041778236),(1356,69823804974949733793865862),(1358,819742003734659211),(1359,1044962122311327951),(1360,8486479672687237652682),(1362,134704336044232),(1366,121510599155912),(1367,127006881923177),(1373,76171514199766512648708300),(1378,16174932144),(1379,1121530463137759433),(1381,109411845440759197577207819),(1384,9150666051479267909830),(1385,12618090910408166268950),(1386,8634058125027579256970),(1388,37783396492986990186717239),(1390,16980246728),(1391,16980582608),(1393,16980336848),(1394,1139547609419415733),(1395,8929061902373466046630),(1396,2974031),(1397,8892375600151817486536),(1398,1121528813870399686),(1400,132506721984685),(1401,76171514204262965718819000),(1402,9298280542513306992820),(1403,9298240005716868702286),(1404,1117024664621359281),(1407,6715331001493094449206),(1408,8486335539904827965599),(1409,7121294495598012334134),(1410,87421510344839),(1412,1085497266528559277),(1414,14832697501),(1415,761945),(1418,8117486213078185050250),(1419,127006546411689),(1421,8966158069548157419667),(1422,132504104550566),(1423,819754099772031030),(1424,111829992268435379385229367),(1426,10604134506),(1427,972895730300936330),(1428,9298280542513239957673),(1430,1058472918978617513),(1431,120410952949907),(1432,98416425255046),(1434,70730646787499309766131846),(1436,1053944578527420558),(1438,18777373889419200718953646369133625378),(1439,11437499272096421175318),(1440,127005942538390),(1441,80273879416966),(1442,968388282986971275),(1443,118209916428351),(1444,118208171458695),(1446,113811735699591),(1447,10671538315),(1448,1040455773166624934),(1449,111829992268435379989569618),(1450,111829918476942290041921591),(1452,15385116046009188368434),(1453,12322906976431257542726),(1455,1044962121573064870),(1456,128107534688406),(1457,1053941280395296874),(1458,127008760782983),(1460,824246153117778006),(1461,117659959222411),(1462,828762947891486858),(1463,1121528813870399654),(1464,102815008792726),(1467,136903963386063),(1473,87421711663243),(1474,98967590625448),(1475,12953510057),(1476,111225787599531549741875280),(1477,1089970077414260850),(1478,106114953126023),(1480,6863008549519725232191),(1482,10671538311),(1483,981886985562701887),(1484,75264155684704447117074579),(1485,98967859069096),(1486,837768498281513018),(1488,133055739748507),(1489,98967590600862),(1490,309519165923762284773838815246),(1491,105565197271208),(1492,864793944873328808),(1494,105563787772047),(1495,981890279064330315),(1496,99516473819279),(1497,869298643206914205),(1499,927840490828922958),(1500,100615985537171),(1501,139104932995265),(1503,1094503917638443174),(1504,12416532649),(1505,127008760971335),(1506,139104395731117),(1507,837764649587949706),(1510,136905372475561),(1513,8965982411567752536207),(1514,132506722140336),(1515,133056343490679),(1516,833262699429486727),(1518,828762947421618314),(1519,837769596048105535),(1524,112712559599764),(1525,1139543209359646889),(1526,8523413693231168536719),(1531,76171219011303095710089382),(1532,824246153117810826),(1533,106115422945461),(1534,103916399698089),(1536,98967590600860),(1537,729169),(1539,1062978720112394410),(1540,990878240020267146),(1542,8634116660276386693289),(1543,128655344214185),(1544,111829881506892948957519927),(1545,1121528814205984944),(1547,1121523865061171383),(1548,1117024664621359272),(1550,136904701657257),(1551,127008760995982),(1552,1116994968142667834),(1553,1035926881885814886),(1554,16711811276),(1558,1117024664621293736),(1559,1121502422503882910),(1562,15771877490),(1564,1121530463808970936),(1565,1121523863249158325),(1566,9298280541963685331113),(1568,9187347844052834156712),(1569,121510733488343),(1570,132506923147406),(1571,133055269232695),(1572,824252750724522122),(1574,12618662935181008764995),(1575,623997044324487282614945054891),(1578,87421241901083),(1579,1121529914053157073),(1580,7896075762190894997590),(1581,93696215663658443332698134),(1582,66498447197165125025235101),(1583,1035948325181448397),(1586,8633913979049419554951),(1588,136904030412957),(1591,16711803037),(1592,16711811229),(1593,1135044011537268952),(1594,1139543212648169648),(1595,7896075755594160406614),(1596,127005942538416),(1599,1053944579198648486),(1600,129203220439095),(1601,103916131229862),(1604,111829918476953285426864178),(1606,1121528813870096557),(1607,113810863341703),(1608,1080983764786307162),(1610,62266321312731439733334087),(1611,9298262516566905512115),(1612,126456051982423),(1615,136351656935543),(1616,1121528813870317752),(1618,886400735498758529248056172582),(1620,126458199982199),(1621,1080962878159519856),(1622,12953428125),(1623,9298244509318241558704),(1624,133053122068599),(1625,126456051982451),(1627,8892353066758370107560),(1628,1117012566570098778),(1629,1135043457754038391),(1630,1116994974384054330),(1631,869295894427844765),(1632,981883686357368922),(1633,8855473044873370263623),(1635,7707939643711617773674649356976188),(1640,1117024656970113136),(1641,1089997567486255182),(1642,1040450275608486038),(1644,9187564043225643098295),(1650,136353804845256),(1651,1117024663346200776),(1654,1117010367815032890),(1656,990912328840593562),(1661,8486484108109022879815),(1667,12322934004626561294350),(1669,117658214146137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a1bec0850b09 0x175c1b04585894e 0x10262ac840904c6 0x1a42010c0210225) (w 0xa440a486690812 0x7b40f58b9a8813 0xa6c1e8873e8caf 0x32ac2b886c887a3)) (q (w 0x1aee0f681eb0cff 0x32c235fc01f139d 0x6d462387ff0122 0xfcc5938b508d8f) (w 0x9cc15282af14ea 0x13dc00286c7054b 0x1b1e0da8bd7188e 0xe92152c2b10549))) (q (q (w 0xa9c1f98b511732 0xaac1c38a750f46 0x196440343878b9e 0xfcc53a825b183a) (w 0xe1c15982a9007a 0x1b1c38682a5145a 0x6d45eb8c4709ee 0x23e40278cb0854b)) (q (w 0x311c0da8bd7054a 0x8e01182aa8553 0xe1e623838b09ed 0x23e41c382a90045) (w 0x6d45eb8c47054a 0xa961e08a628047 0xaa61ed83df0fd6 0x7ba1c3c3c30ab9)))) (q (q (q (w 0x97416c43a5835e 0x24404585ce8abb 0xc1232ccb8301ba 0xe2c4a383df14ca) (w 0x311c01181b517ae 0x2a14493402389ee 0x1b1e1ef82a907b6 0x8a2aec55d0835)) (q (w 0x311c249838b0d8e 0x133c107402389ee 0x2f52267c42d0a76 0x2eec27681ef024a) (w 0x29f453041ef835e 0xe2c4e38ca103de 0x2f5c0118771085a 0x8e0da84f7188e))) (q (q (w 0x8c36f8cd90e19 0xc0450883dc83df 0x10b40f788f508e6 0xc2e180830a83df) (w 0x2e2c4a1847d13b5 0x23d44e3832309da 0x10b40f78a830616 0xaa20f7c0230dbe)) (q (w 0xaa60f788870716 0xbfc4a1833914c1 0x221c1c582a914fe 0x221c1c583df03de) (w 0x154c29241ef83de 0x88453342a983c6 0xcbc0628a6e8617 0x6f413e80730052))))) (q (q (q (q (w 0x1edc4d8833b075a 0x24c1b7837103de 0xe2c34b80230dbe 0x221c1c583df110e) (w 0x28cc11e824680e7 0x8c36f870d03ce 0x434495407380e6 0x7be44483de837b)) (q (w 0x156403980330e19 0x2a92011c0230dbe 0x1ce2948525086e 0x69a11ecb610881) (w 0x154c61c41a7824a 0x11f4584427d83c6 0xcee27689c68647 0x13b64ed814f1309))) (q (q (w 0x11da1fbc11d07ed 0x11de2b5858b0c86 0x91c11581731715 0x11da27bca030486) (w 0x7c437b8115003a 0x1c841098227043e 0x1b7c0ee80230d82 0xa5c1ad44778eee)) (q (w 0x742d384bf0bc6 0x173c05386f70026 0x57c39980db03be 0x250441d830d1762) (w 0x8c360875b08ee 0xf0c01984f70ea2 0x124c0c98b0d0502 0x31c43bb83cd0ef2)))) (q (q (q (w 0x4e34b83dd076e 0x4c245830d0e65 0xeac58687430512 0x4e1ba869707ba) (w 0xdc11f82270789 0x2e0c5fc8341013a 0xbdc1d6894f01ba 0x57e656878100b2)) (q (w 0x32b410483b11715 0xa340af8ce68327 0xb2408885ce82bf 0x1fec1c2804d00a6) (w 0x1a5c0c9815f0cb2 0x4e00987810926 0x173c0bd8bd9048d 0x2c5411380ad1716))) (q (q (w 0x25241a089fd006e 0x195442d8a6114b6 0x44634b80130ee2 0x248a0afc17b1111) (w 0xf5c0af8b8b02ee 0x4c3b8885b0222 0xe1c49687428027 0x2574214826107f2)) (q (w 0xa043608721093a 0xf343bc8571161a 0x12da088c7770916 0x5a40b682450426) (w 0xcc36f81dd0222 0x18cc32181930eee 0x1b04390856b0c22 0x2c3414083b70046)))))) (q (q (q (q (q (w 0x122c1e687790ae2 0x305c01941118e66 0x44400e86f7012e 0xbec14787710ae2) (w 0x2c340e882ef0ef2 0x4c1ed83df079a 0x2a5c1ee40138cee 0x119c2b582ef0c86)) (q (w 0x1c32088c4870c7a 0xafc16f40138026 0x12c0ef866482bf 0xd842eb85c505b6) (w 0x7437285690aca 0x64e131829b0d0a 0x743728b710cc9 0x64e0c9807f0d0a))) (q (q (w 0x2e9a130c8cb05d9 0x1b9451580b90a4e 0x1f8214bc665003a 0x200c4964095812a) (w 0x1c0c0c9870885bf 0x1b9429e853b10ea 0x135c3884193803a 0x8ec26b82de85ef)) (q (w 0x1b94044809685bf 0x1b9223bc685003a 0xa5a25bc01d012e 0x1c1c54c887b0396) (w 0x209c01d83f30326 0xd1c06d8537009e 0x11dc04787e11062 0x7437284b70a76)))) (q (q (q (w 0x16fc16b41938d0a 0x64e0c98856852f 0x1b940c980b10cc9 0xe7a0c9c685003a) (w 0x43420e434791a6 0x12de26b892c88ef 0x1f820a0c141012d 0x1c0227bc0910116)) (q (w 0x1b9434281930282 0xc3c25f4141803a 0x12fe187839e8327 0x1162188c12f0621) (w 0x1f2418fc355063e 0xc7c1ef452786aa 0x29c03f88568aa7 0x17742ea839d06c2))) (q (q (w 0x291418785c10b86 0x249c383870304c6 0x12d42ac83b714fa 0x1c0418f845902aa) (w 0xc0c17785270dfe 0x154c18f83db06aa 0x16a432d45cf8096 0x17541ce8361014e)) (q (w 0x16a62e085c30bba 0x1024499823f01bd 0x5945c281e30226 0xb5414a8c07188a) (w 0x149420f84a70b52 0x14ec53d896b1326 0x173c177855b0ab2 0x250c1a18b0d076e))))) (q (q (q (q (w 0x12d453e870704c6 0xc3c29386ff063e 0x154c18189270e06 0x11641aa81550e02) (w 0xa2a204c31f07b6 0x1c1a004c00d0012 0xd5412e826315da 0x149c37f870108b2)) (q (w 0x12d418f8c72801b 0xa2e1aa845902aa 0x1b3408581c90c11 0x1a1437280ff09a2) (w 0x1c0c025853d02ca 0x16942e38b5b05b2 0x129c20285f90bee 0x15640eb828b083e))) (q (q (w 0x3417786ff0ab6 0xfcc51b870707ca 0x149c2a98303096a 0xd540aa84090e12) (w 0x2f7436641c988b2 0xed40c18135017e 0xa543728685170a 0xb5425e853d10fa)) (q (w 0x171c453870305b2 0x16242fb85f1061e 0x13541a184f1080a 0x149420f8439094e) (w 0xf940e4852900e6 0x15640068a370e0e 0x1bfc380831f0ab6 0xc0c18082ef0a4e)))) (q (q (q (w 0x12d41f985531286 0x1c2422c835502aa 0x29f419c400d8812 0x29fc17f894314c2) (w 0xc7c0aa84b5001a 0xc7c1ef835508b2 0x12c2039c7e7001b 0x287a09ac439024a)) (q (w 0x2614258847b086e 0x8d20aacc75095e 0x128c28d85570a5a 0x5560aa8437085a) (w 0xf520e4c1830de9 0xa341ee42358722 0x1efc039800d0782 0xa2e039800d046a))) (q (q (w 0xa2c00682ff15b9 0x2b7c16787f48517 0x3414583d5071e 0x29c419407380e6) (w 0xa3603986fe8517 0x297c2328a3f0bad 0x156c2ac8263100a 0x179c203431f87ca)) (q (w 0x58402580ff05ae 0xce62ad855902c6 0x171c203848305ad 0x7e430186070c72) (w 0xa6c2ad855907ca 0xd0c09583388687 0x1c34381829b07ca 0x14b4297852b0e12))))))) (q (q (q (q (q (q (w 0xce614682ef001a 0x1b340a9818306f9 0x1e6412e841d131a 0xa6c3fd8701061e) (w 0x1c1c21687030dca 0xce41f987090e1a 0x14c4296852f0a56 0x1564255841f051a)) (q (w 0xbbc1ba800d0ab6 0x98c38343398602 0xc3c14d8a790f32 0x1c04381870d07e6) (w 0x1fec384852f0a56 0x156c2ac86ff0a5a 0xbbc1ba8073001a 0xce619c84a70602))) (q (q (w 0x1cc25a83f314f1 0xd0c295870c8687 0x3423a87fb0942 0x1a121a1c3010672) (w 0x14ac0064355809a 0x1c34402870086fb 0x1c0c1a1870706fa 0xa3438487fb0a5e)) (q (w 0x3419c846508ea 0x1b3219cc30106ea 0xce44ba4343810a 0x1fec1498a78876b) (w 0xf241ee440984b6 0xed40398409086f 0x1c02204c00d0672 0x1ea41c48707063e)))) (q (q (q (w 0x1c241f987030812 0xdd4006852d0a5e 0x1bfc38683b50672 0xedc1cd431f80e6) (w 0x3456f831e876b 0xc7e006852b0672 0xbbc16b804b11c5 0x96c1e4855b07ba)) (q (w 0xc7c11a83d5071e 0x17741cf80a7001a 0xd742eb85d30b8a 0x1c3418783750ab2) (w 0xe2c380829b06fa 0x315211ac31f07aa 0xce647d89190096 0x1c1c1a1820d14f1))) (q (q (w 0x8d403f86850672 0x1cc1be870d07e6 0xf541c5870106ea 0x1ce14d8447063e) (w 0x34039852f0e05 0x1c24296800c80e7 0x1992039c28d00e6 0x36006820d879a)) (q (w 0x36006807307b5 0x2a4a039c3cd07b5 0x258419442358fae 0x26f454783f2851b) (w 0x96a18fc4391096 0x276c2cc847b14ee 0x13bc37f88b909da 0xc7e4e3833b063e))))) (q (q (q (q (w 0x11f409a84ef174d 0x4d625485290a42 0x4d421c847d174d 0x4d421c8ba68653) (w 0xca619484af02e2 0x183219cc2c11341 0x14b42598b4500b2 0x10e40aa879f0226)) (q (w 0x6ac29781e301f6 0x4d419484ef0a4a 0xc3c1b041138a62 0xbfc18f8112826b) (w 0x12f4310859c8227 0x44e08986fe82ab 0xc7e4e182870825 0xd82194c5710e6d))) (q (q (w 0xf4416b433b8bb2 0xf465ac85a086fb 0x77a1eac89f0ad9 0x31da204c0b1160a) (w 0x1d1401986b10ae6 0x90c51981e508b3 0x10240a482a1048a 0x11d633587010d16)) (q (w 0x11d462c81e51441 0x10240a48b6901ba 0x14380866b0d16 0x11d60dd81b08813) (w 0xcc638852907ae 0x2e0c01c8035009e 0x2ee43a387cd0ae2 0x1d04204866b045e)))) (q (q (q (w 0x7941238127131e 0x116201cc8510d16 0x90c51981e503c2 0x36201cc039048a) (w 0x19ac34580b1032e 0xe40a481eb1146 0x7861228243024a 0x7860f080391281)) (q (w 0x1a2c06c883b0139 0x10240f0866b03b6 0x19aa0edc0390292 0xe40a481db043e) (w 0x6ac61d40398e02 0x2a60f580a88293 0x6ae29083a50a51 0x193a0edc6050ad9))) (q (q (w 0x78623385710ad6 0x860b1802102c1 0xb5c0f2c5c70b4d 0x123c14d83d4874b) (w 0xf5e421869887ab 0x102611282231735 0x198222cc8730b91 0x25c365447b879a)) (q (w 0xb041724483803a 0x1b643d788c485cb 0x183a250c6e10ae6 0x49445144a383ca) (w 0x169a257c2450486 0x124413184b38cbe 0x13be00e856a8923 0x2ab2278c4d70c35)))))) (q (q (q (q (q (w 0xba4175851b8512 0xf7428d83de8a4f 0x3228dc2e905d6 0x2d94435452992a6) (w 0x156e0be86308aa7 0x169a1f4c1b307d1 0x76c2284589890e 0x14140c1820083b7)) (q (w 0x28cc53382468403 0x12242d3445183ce 0x15ec59f45a98ae2 0x170e1bf808506be) (w 0x92c127844b0e39 0x173e28080228b93 0x335214bc2970939 0x12ba2e9c07f06ea))) (q (q (w 0x57a257c243034a 0x1e04444403d807a 0x1146298845082bf 0x110412b829309e9) (w 0x13d60c3819115ea 0x5842ebc1710d51 0x1f822f3c1870f76 0x5522f8c18f08a2)) (q (w 0x257434a415587ca 0x1cb43d287268bef 0x221c39487330e5e 0x180e28180228bf3) (w 0x28ca303c1c7048d 0x4d2185c6070616 0xc2c342413584c6 0x179a185c5f1011e)))) (q (q (q (w 0x29d404c45e78272 0x1d443f8874c8be3 0xc2c0e585e68c0f 0x13c09c81668bcf) (w 0x183e40a830a8c13 0x2bd2071c46b01c5 0x1464016464f8a62 0x6440c381c70c9e)) (q (w 0x124431085f8805b 0x14941ba81410b3a 0x180c00680d5005a 0x183c22880930e0e) (w 0x64403f81c70bce 0xfcc002887b02fe 0x72c18580930c1e 0x24c22887010322))) (q (q (w 0x14f418581cb126a 0x17c42bb83e0805b 0x2e458680d1008e 0x10f4068c665000a) (w 0x13d421980d082ff 0x6442988af502fe 0xb41858187031e 0x8140e382430bce)) (q (w 0x5fe52c852481a3 0x5fc52c8c9707b5 0xc2c0168005031e 0xb6068899b038e) (w 0xb62068cc5709d9 0xa141fb417f85e6 0x78c2748c38830f 0x2d0c5c18662831f))))) (q (q (q (q (w 0x1f2c06e806b004e 0x64600e86a700b2 0xaa0e3c08506bd 0x6460da80970322) (w 0x1a8a0e5c1b5012d 0x74159828591c2 0x10401286a28617 0x16400e87cb01ba)) (q (w 0x280c1138c5c87ef 0xabc15387cb018e 0xfdc0b38043116a 0x50402c83c502de) (w 0x1644a687ca854f 0x1644a782a6855f 0x108410486f8854f 0x127c20f84170de2))) (q (q (w 0x160c01388ad05de 0x59c2f080dd08be 0x31c351830b06b6 0xea402082b70dda) (w 0xedc15787cb014e 0x5dc1e286f5054e 0x5042b4855f02d2 0x10600e829500b2)) (q (w 0x10c0b2801d0509 0xabc02c804102c6 0x213c01581910396 0x198a020c483036a) (w 0x743e58b830182 0xac02c8bf900b2 0xac02c80dd0082 0x1ba4058866882c7)))) (q (q (q (w 0x37c0b1802b003a 0x2f41ab41918056 0x1ba40c880530d5a 0x104015801d02c6) (w 0x17420c8c02b169e 0x7437482858182 0x64404780890d5a 0x1060b1802b0082)) (q (w 0x1e32047c6030965 0x1cc20b1ccab0ae6 0xa841a241918652 0xa861f48c82852b) (w 0xa9e3c6856f0d91 0x2b8c1ee87bf0fd5 0x74a15bc2ff0fce 0x1e94381430b805a))) (q (q (w 0x1c2438387010e1a 0x5543864329910e 0x55600687090e0e 0x73a1a2c43b17a9) (w 0x96454041cf8616 0xd6e06085808617 0x32089cbbb0225 0x122c0bf43a98d76)) (q (w 0xf1627c88ae82ff 0x133a1f4c56f096d 0x17fc02043f78a62 0x10f65d280408877) (w 0x1902228c4950081 0x180c022445f89f6 0x125612b8a6c808b 0xb7a0c9c5030325)))))))) (q (q (q (q (q (q (q (w 0x13e427842df8ade 0x124628384908967 0x170a14bc48b052d 0x16448844b783ba) (w 0x6460c88cc6899f 0x7da278c5710c89 0x93405541f7891e 0x128e24784a28157)) (q (w 0x3220aac14102a9 0x123c0fc43a98752 0x117e2b9845e83f3 0x782259c56f0965) (w 0x13e425b41e1890e 0x13d628087a4896f 0x128a278c48709e1 0x173c30344a38a0e))) (q (q (w 0x5563c5815489f7 0x1ce2263c4c706d5 0xdf61be82d919f6 0x141e0b788c90489) (w 0xcc064852b0529 0x2654019840d132a 0x19d214acc410067 0xa5228cc67b0ae2)) (q (w 0x79c123814b0542 0x79e5c380331466 0x79c0bb84790065 0xf20f3c6650067) (w 0x1a1201ecc070a72 0x7742c542958066 0x49c50d42a189fe 0x4dc01044798b1e)))) (q (q (q (w 0x47e08f89ba8ad3 0x1a621d2c29b0749 0x1bc22b7c691143a 0xb5a2b8c6cb0a12) (w 0x25022c0c44b15d2 0x5d42eb458f845e 0x173e13181d48b87 0x6c03180310545)) (q (w 0x30c05f87e08063 0x9c45f860c80c7 0x31403180c3004a 0xa8e02c80db01ba) (w 0x1f84012846102cd 0x37415786a71262 0x27443f045d780b2 0x36c15785d7004e))) (q (q (w 0xd822ebc05901ba 0x1c1a2bdc1c30af6 0x1cc22f0c70b0912 0x108c05545e79986) (w 0xcf43c08aea8157 0xd7404286d88be3 0x295c17e45cf8b9e 0x124217ec2691172)) (q (w 0xac345829106fe 0x12a42a7897e8bff 0x10b42f88a7c8953 0x181e18785b08a9f) (w 0x1dfc3f582890fcd 0x14b42294289856e 0x183a144c2890c1f 0xc3432d460f856e))))) (q (q (q (q (w 0x183c3bf87eb05f6 0x982144c3cd0512 0x121c379460f800a 0xa6c16b46418dea) (w 0x98c1f289b88c8b 0x19562338b888c9f 0x3422c82710ca5 0xcc2c744598c06)) (q (w 0x94e15c82528b1f 0x19c215cc1af0b1d 0x180e33a86790c16 0x1d3c3b484f50ec1) (w 0x1d2a305c7410ee2 0x1d4c3a687390c9e 0x306461683de8ca7 0x197e1bf86988cb3))) (q (q (w 0x21a233bc033012d 0x1a5e244867104e6 0x7740f3c1e70cc1 0x1aee29a80b68d63) (w 0x112a360c1eb17f5 0x101a15dc2bb057a 0x261208ec11d0232 0x32da15ecc13058e)) (q (w 0xa430744078862 0xa602c81670b1a 0x1da225cb0d07b9 0x1de15582730566) (w 0xaae26b81831911 0x1a12307c0530c95 0x1401987e1169a 0xa4c3e4464b800e)))) (q (q (q (w 0x1cea21fc43f0886 0xfd43a4875b0462 0x18742b7423187f6 0x1a3427a86928887) (w 0xb1419c456f8d22 0x1b1e2ec835c8673 0xd3c30684611345 0x1402b810b191e)) (q (w 0x1402883628217 0x12240868670869f 0x118607c891a86c7 0x1b4e5b2810f1431) (w 0x1b7e20a81290889 0x19cc33880770cd1 0x1de24384890916 0x199401981d90cc1))) (q (q (w 0x19743378663042e 0x1f8c0ce80ee8dd7 0x15cc2898a1d0852 0x3be23884d709f2) (w 0x67c37581f50431 0x16dc2d985ab01de 0x12cc310847108de 0x1974337859d0c46)) (q (w 0x13e427885730cce 0x1ac428a40ef89ae 0x67626b84f90ae6 0x2b4c04f80310739) (w 0x19b4644830f0736 0x19cc32e866b0a72 0xe141d687e88063 0x12ec18389d904ce)))))) (q (q (q (q (q (w 0x11bc018811707c6 0x203c24585450cd2 0x20042ed88950ad6 0x180c0ce86330c6a) (w 0x19cc25a85730926 0x19e426b84f909e2 0x1dc3e0865a8063 0xdd4685848b0cd2)) (q (w 0x3ba04fc0310cf2 0x15ac31983830702 0x13e42b98031013e 0x274c1d040318cf2) (w 0xc41db86790d62 0x1dc57c81608063 0x1a5c29d810b11de 0x45c243867306c6))) (q (q (w 0x19c424586690926 0x174c28a40778912 0x22542d28633167e 0x198c0c184bd0c4e) (w 0xf8c03b86610a76 0x12d42b981170d62 0x122c334867909f2 0x19cc24486710926)) (q (w 0x1ac41f44077890e 0xaac29c866c813f 0x18cc04f40ef8cd6 0x79c33580ef112a) (w 0x14ec24386730cc6 0xc4243867300ee 0x1a52018c67909ae 0x17a203bc69b09be)))) (q (q (q (w 0x8a04fc0910116 0x8a077c5050a6a 0x327a085c5050a66 0xe406e809f1706) (w 0x67627f81b50a16 0x79e282852b0045 0x13c04f8b1b0bd1 0x2dc530405580aa)) (q (w 0x8c3d7819d00aa 0x13fc28580390a0a 0xd1a10cc1b501de 0x17a4128805f0632) (w 0x17ec32a80530856 0x27c2ee86110b5e 0x20f40b685eb0b2a 0xa5c07e804d0b82))) (q (q (w 0x119c17985810c8a 0x79c65d82190ee6 0x12c02a87350536 0x32e4085876d033a) (w 0x156434c87af01de 0xe428484ff0ac2 0x141401181b50a16 0x5b61c5803880ab)) (q (w 0x94610c819d8a16 0xaf412d84c31491 0xa1c2638a48852f 0x6aa155c9f504b6) (w 0x14cc42580e7080e 0x6ae6508125085a 0x6ac20a81710e09 0x10b40738ca1024a))))) (q (q (q (q (w 0x27e44e3829701cf 0x142c01c821904a2 0x6ae2828023036a 0x212c12d8a4b0555) (w 0xaf453a89f9138e 0x16645b74219885a 0xe2c07342518e0a 0xe428280230432)) (q (w 0x6ac34c81b50a16 0x1b443040e789fe 0x242445c84e70a4a 0x5e438341ab8f02) (w 0x134a0bcc0e70a12 0xb7210cc52500da 0x13a412d8c2302f2 0x25fc21c821909ce))) (q (q (w 0x44c134853307de 0x6ac167836b06de 0x1ebc28480ef016e 0x141401181f501ce) (w 0x6740da850b0072 0x5e60da80e70f5e 0x67619c8a750f3d 0xc84174804f0d21)) (q (w 0x22e40ce85b905fa 0x2dc0bc8327063a 0x8c285803901de 0x39c3d785090a0a) (w 0xbe44d9404f836a 0x6d43d7850b0072 0xdba0bcc04f01ce 0x2aec18e84e70432)))) (q (q (q (w 0x29d4089853307de 0x8c285803902f2 0x39c3d781f50a0a 0xe2089c2cf036a) (w 0x6d43d7850b1366 0x26aa027c0e7009e 0xe2c4a18303063a 0x39c3d78113009e)) (q (w 0x142c01c85050046 0x2dc1ed404f836a 0x8c285803901de 0x142c01c838b0a0a) (w 0x2722073c1b50f5e 0x142c01c838b092a 0x1ebc02785050046 0x3a011c0e7036a))) (q (q (w 0x1a8a073c2270456 0x3be06d85d100a6 0x44e025815b0ab9 0x5e61048c1d0559) (w 0x253c35180af0cc5 0x7433b802b01b6 0x75c16f419d8282 0xe41048a030df2)) (q (w 0x8fc5a48b8d1266 0x36c29986f7033a 0xe5433b80dd00fe 0x6760158141003a) (w 0xe20d5c5bf12b9 0x1bdc3658b4715b2 0x7401580330a66 0x198a10cc1410cee))))))) (q (q (q (q (q (q (w 0x90c0b9822b81ce 0x2f7c37c8219048e 0x19dc00e819d0066 0x24ec01c42198282) (w 0x257430a85d50716 0x148c292841f06ea 0x2e740f582430366 0x5dc0b9816f0dea)) (q (w 0x1bdc01986cb02d2 0x9142ef822a8367 0x2f7c29982190366 0x157c00e8677033a) (w 0x6760a080330082 0x2e4400e8cad0cc5 0x50401981ed03d6 0x50411b86628367))) (q (q (w 0x2e4210cc01d0366 0x198a115c033118e 0x6cc10c822b0412 0x198a0d9c01d0282) (w 0x5bc5ce801d1406 0x91c00e814102e6 0x1392115c1410433 0x29211bc177181e)) (q (w 0x504019819d181e 0x272052c22b0366 0x3744a78167021e 0x10f421d804b0256) (w 0x114437880a502d2 0x21411b86f508ce 0x2d1c449803919da 0x6cc37c822b03ae)))) (q (q (q (w 0xac00e86cb0de6 0x2960ce81410066 0x6760a08033012e 0x2e6a0d9ca35112d) (w 0x91c4918a350252 0x109c59e41b38366 0x8de0bd83448457 0xf72119c233126d)) (q (w 0x2bc2e841ef83de 0x9400f87a684d3 0x961bf81c6803f 0x23a20e3c52707bd) (w 0x10b4627429781ee 0xab60868a868557 0x118c0a784a50c2d 0x1a9c485896d0a5a))) (q (q (w 0x10b41708412829f 0x2ff40f842dd930a 0x91449182470666 0x57c0e842e18066) (w 0xbe65d6868482bf 0x21aa089c41f0225 0x1a1217cc03305f2 0xcc17c80898112)) (q (w 0x312434242f9901a 0xcc17c813d05fb 0x7940bf42f9901a 0xa1c256870b0916) (w 0x21a4025825d04f6 0x2f0437f845502ca 0x20cc4df811f0252 0x16ec0d2807103e6))))) (q (q (q (q (w 0x29c449a8b3116da 0x504006850d0d0a 0x20dc29d82f9021a 0x44c24f40718066) (w 0x13bc2b686110b8a 0x245c0b4848b05e6 0x2f1c0b085c30e16 0x2b9c0f48ba7026e)) (q (w 0x504006800b0312 0x14ec17c86e5021a 0xcc038870f106e 0x156c5ee86848227) (w 0x3e407d81e304fa 0x1c438781130332 0xcc29d82f9021a 0x6245d8868480e3))) (q (q (w 0x44e01982f90d52 0x1d44c481bd00b5 0x66403680070016 0x21ac08980fb15ce) (w 0x14cc0d382f9021a 0x25453740078a76 0x1c09e88a30312 0x14ec0868033034e)) (q (w 0x26fa003c53305f2 0x69409b86a908ba 0x1c40038c7902c2 0x1e08682f90a66) (w 0x7ca02dc4e10e05 0x1b60198c79034a 0x21ec16d84c9175d 0x1c384810d0dfe)))) (q (q (q (w 0x2454019847704ba 0x1f14243856d0b8a 0x6d4036850d0a3e 0x1c241fe8141001a) (w 0xfcc5b2804b0f86 0x1b60198c79000e 0x20d441b851f06dd 0x3cc598807500da)) (q (w 0xec5b28c79027e 0xfcc1de87c302b2 0x1a12036c033000e 0xcc038c87b0f62) (w 0xdd41544075821a 0x1d45a88701011e 0x6d428687c5090e 0x1c241fe8141001a))) (q (q (w 0x1c1f9847704ba 0x1fc0028033021a 0x1c6486807080eb 0x29bc03a8445094e) (w 0x14005803f0086 0x1b40b2860d1146 0xfcc3e1810d077a 0x1b61058033000e)) (q (w 0x14f41bf805b0e21 0x78c380870f0a62 0xcc09c8ba9011a 0x247c09f405b83ae) (w 0xec03840758066 0x1d43188043094e 0x26fc02d87c30dbe 0x1b44068a89004e)))))) (q (q (q (q (q (w 0x1c1f9847704ba 0xee019810d0026 0x2e9c318807d0d09 0x203408681e31146) (w 0xfcc0368a89137e 0xea038c033000e 0x16c0388075007e 0x4340368a89137e)) (q (w 0xfcc23b825d0026 0xd54435403b800e 0x3d202dc0330076 0x5c45d3805b0112) (w 0x11e40868161088a 0xec00383f30aa6 0xcc044405b8066 0x1c60d5817e80db))) (q (q (w 0x1b43f080510dfe 0x6d402d850d0f8a 0x1f0c20f83fd001a 0xfcc2a9847704ba) (w 0x5a4435804b000e 0xcc086803b02c2 0x1c2c038891680b7 0x2d0440681a50b86)) (q (w 0x584025816900b6 0x107c12e803b10d6 0x341f987c308ee 0xee0198007021a) (w 0x434342803317a5 0x2a2202dc0330076 0x5f40848125099a 0x59443581450076)))) (q (q (q (w 0x1b6019810d00b6 0x1447c85d10131 0x10e021803f0016 0x76a03ac6bb14c1) (w 0x13f41f18535175e 0x1bfc03a870110f6 0x34002804304e2 0x1c09587090282)) (q (w 0x62c406818f0e1e 0x5140368175174e 0x43402d816510d6 0x203417e80330076) (w 0x1b40ba8ba70316 0x16c4358165028a 0x1e019803b021a 0xee00984f90b25))) (q (q (w 0x782021c5350025 0x225a02dc4f909ae 0xcc0bb8caf13d2 0x123c0f28b5a80db) (w 0x1f63be892680eb 0x2da044c3e507a5 0xa94182407d80fa 0xf42046c2c50aee)) (q (w 0x60c31181fd0732 0x7ea04ac4ff09ae 0x16942c384d10c3e 0x2b407440998306) (w 0x21436e4109815e 0xc3c1bf87528227 0x31c208fc35f06c2 0x4a092c3c71286))))) (q (q (q (q (w 0xa4c25441378a56 0x131403e854e828b 0x5fe03e857682b3 0x4a0c4c4b50a7d) (w 0xd6401c418b8a6e 0x6660198940831f 0x23f20d3c2450019 0x8a460041ab83d6)) (q (w 0x14a20dec22f045a 0x3401982a703e2 0x796299801283c3 0x6bc1f583cd0819) (w 0x5bc0b981630486 0x58e00681a702ee 0xdd41c58ad30071 0x11fc0f58ae483e7))) (q (q (w 0x82e006816311ce 0xfaa13ec80b0019 0x82c1c8851d0fd6 0x58c13e81a70486) (w 0x5cc6004163801a 0x58c114822f045a 0x6f40b141a7801a 0x69c2ef41bd801a)) (q (w 0x91a0dec00d037a 0x2e6a105c00d034e 0x340b18229045a 0x82c5f5840c845b) (w 0x8b40b18221045e 0x58e00681a7037a 0x58c00687c70191 0x57c03d80cc834f)))) (q (q (q (w 0x14c19980e90212 0x2fdc5ea8bc10066 0x1b4185804902ca 0x4a4090863101ee) (w 0x3240068177034e 0x1ee0b183d702c6 0x3240bb892303c1 0x1ee03d800d02c6)) (q (w 0x19fc1d48a030a31 0x340bb817302de 0x58c28c40c982c6 0x3412383a9195a) (w 0x69e064816382c6 0x2f3432b8c8d0041 0x340198247048a 0x69e0d380c900f6))) (q (q (w 0x91c12281470cad 0x340bb81a700f6 0x2d8a006c0c902c6 0x32ac285853b0222) (w 0x84c10d8b030d92 0x5cc0b48033012e 0x1f2a03dc00d02de 0x2edc1ee805907b2)) (q (w 0x2d8c31e863705de 0x32ac58f853b0a16 0x32601980970d92 0x30400f802704c1) (w 0x1643e5836701ba 0x7ac29e8a9519ce 0x5bc03d82430192 0xcc01c816902e6))))))))) (q (q (q (q (q (q (q (q (w 0x1db41d28752804f 0x6743a9407b801a 0x326298853d0ef6 0x1dca088c0530d89) (w 0x58e17782f303de 0x1540b1853d00f5 0x1c3c01987d10dc2 0x44439a854d0bd2)) (q (w 0x12c02c8053009a 0x1a6403dc0c90a76 0x32c16689ec8193 0x3ec05a822300f2) (w 0x1c2a088c65b00f3 0x58e388870900b6 0x1bea0d3cc2f197d 0x745cb80a5814a))) (q (q (w 0x5340a58068837b 0x53613f876880d3 0x3418784d70b2d 0xeec237861a83c3) (w 0x289c16b420b801a 0x8b627480128447 0x4a13ec4eb0025 0xfb4009427f89a6)) (q (w 0xa9625a83f2850f 0x1452153c4b5065d 0x3428b42a9801a 0xb5e0068512859b) (w 0x127217cc4b50659 0x3424c42fd801a 0xc66006854a8617 0x151a18ec00d0935)))) (q (q (q (w 0x342a44327801a 0xcbe006849e865b 0x13ca19cc4b507e1 0x12d41b64345896a) (w 0xd560068562868f 0x291a1b0c00d0acd 0x28540094363896a 0xe06006856a86db)) (q (w 0x164a1c1c00d0b15 0x342ce4395801a 0xe9600685a08733 0x15b21d4c00d0b4d) (w 0x344bb43bd801a 0xf6600685b087af 0x2a121f6c00d0b69 0x12d453143ef896a))) (q (q (w 0xfce25a8af287e3 0x29ea203c4b51515 0x12d45d0440d896a 0x10e600685ee8857) (w 0x21da21dc00d12b9 0x12d4477443d896a 0x117625a8b2888ab 0x221a237c4b51109)) (q (w 0x340fe4471896a 0x45e25a811683fb 0x207a23bc4b519a5 0x12d4626447f896a) (w 0x1256006864c8927 0x15da022c4b50089 0x12d435f4499896a 0x127625a85108937))))) (q (q (q (q (w 0x4a05bc0b70025 0x12d416843498692 0x127e25a84ca85a3 0xa320c9c00d0325) (w 0x12d4420428d896a 0x8060068200894b 0x1242253cbbf0025 0x2a40094491801a)) (q (w 0x76e00681da8153 0x13ba1eac00d07a9 0x3425144a9801a 0x12d4006808e8947) (w 0xca625a8328811f 0x552256c4b50bf1 0x3440094155896a 0x12ee00685f681a3))) (q (q (w 0x13ea1e8c00d07a1 0x12d430544c3896a 0x116625a8458898b 0x290a263c00d0bfd) (w 0x3415044cb801a 0x133600686068543 0x8c2269c4b50a9d 0x342214231896a)) (q (w 0x138600685888887 0xe1a0a7c4b5029d 0x340384387896a 0x12d4006803a80e3) (w 0x1d600680748077 0x4a273c00d0a1d 0x12d4046401380fa 0x36006809480fb)))) (q (q (q (w 0x1c42046c0531691 0xa9a04ac703033a 0x5dc0d9419d8bfa 0xa9e298853b0367) (w 0x171c322853d0d69 0x1ab42f283a905e6 0x1a7c06a84ff0022 0x16403d80970fa6)) (q (w 0x23406d804b009a 0x1ee153853b0066 0x251c1ed817f07bd 0xa9c298807b0716) (w 0x1ee046835b0f96 0x1f820bfc08d06b5 0x17443e9808d00f6 0x4f42c6407b82fe))) (q (q (w 0xe5a002c005009a 0x1cbc0bfc3bd07ca 0x11dc22980410e5a 0x2dbc0ab82aa854f) (w 0x7405286ec8557 0xd6e1b88038814b 0x5fa1cbcc910e99 0x14c463f417f8a02)) (q (w 0x7741aa44778a5a 0x1d4c27c86d50306 0x7409b852d072e 0x12d629785310dda) (w 0x12d4274c0330e05 0x12d2275c52f00fe 0xd2c1a984c1123a 0xdd412e83710072)))))) (q (q (q (q (q (w 0x1d2c1f2845f1372 0x1d3c3a682a50dbe 0xe9445383bd0bea 0xe5c09b875309f2) (w 0x14c4376801d0a5a 0xd2e0eb84eb0a5e 0x1b521a9c4211181 0x3fc26884ef89d2)) (q (w 0xec2d281d70696 0x14b41cb81370ea6 0x14bc29886ed003a 0xd4e27c83528697) (w 0x1b54278c1dd09a1 0xec2d280ff09d2 0x14b41cb81370ea6 0x14bc29886ed003a))) (q (q (w 0xec2d284f089d3 0x7429683970ea6 0x13ac27481d30daa 0x14c437681370696) (w 0x9741ad403b8a5e 0x26e42608375069a 0x4dc27c83e508be 0x49e0938296869b)) (q (w 0xd343a58445082a 0x12d40c1803b0372 0xd2c27481d30daa 0xe942fa88a709d6) (w 0xa943a984f9077a 0xe5c3a7874d026e 0x14c4376801d0a5a 0x37c346403b8a5e)))) (q (q (q (w 0x6e6053807f0096 0x5840a382450e05 0x14bc07f816908ee 0x37c03887ee828f) (w 0x1fc05381b90d1a 0x1c6297874f04ba 0x68c032862d09c5 0x4bc25e84c1066a)) (q (w 0x1c410081fd0892 0x107420f8147063a 0x6fc07f8019082a 0x1c5c152854109a2) (w 0x14343a7874d0d66 0xe542d281830076 0xe9445383bd0b06 0x14b41cb81370a0a))) (q (q (w 0x14bc29886ed003a 0x1abc032862c8033 0x61c18e40718982 0x172c18b414785fa) (w 0x1940c3c629010e 0x13043578071066a 0x67c0a38449097a 0x8040fe812f025a)) (q (w 0x229c1de85830306 0x67e00e8505074a 0x1abc0388335030d 0x51c22484bd0982) (w 0xc9438140718a0a 0x51e0eb819b1982 0x60c097812d00e1 0xe9445383bd0b06))))) (q (q (q (q (w 0x67c030801d0a0a 0x84c121870280c3 0x1504030807183f6 0x14343a686b30e2e) (w 0x14141ca85870306 0xff429886ed003a 0xa9460e814703ae 0x186297852d026e)) (q (w 0xc9412082291981 0x61e0b487030a5e 0x14b41528c1d00c2 0x1860eb852f026e) (w 0x61e0eb852f030d 0x18bc357844900e1 0x61c18e846b0afa 0x105420f8435028e))) (q (q (w 0x1840e180ff0232 0xa942a0801903ae 0x1d3c3a687490d66 0x16940c1803b0a1a) (w 0xef42c183950b0e 0x4dc28283a5114e 0x1bb400e852d072e 0x110200cc52f0a62)) (q (w 0x14941498061824e 0x130c26a803b0a46 0x229c0c180190e96 0x14b41cb8505074a) (w 0x14bc29886ed003a 0x63c2024071826e 0x46603f841f047a 0x9741ac83730071)))) (q (q (q (w 0x17320a3c07f060e 0xe418b8a7504a6 0x51c2028423010a 0x19460781190a42) (w 0xcd403881d7037e 0xf9426184c109aa 0x17d445380190e96 0xe541de83a50b4a)) (q (w 0x1c5c09b85050306 0xe5c3a7874d0e92 0x14c4376801d0a5a 0x14bc277803b0a5e) (w 0xee5a389a68033 0x32cc366818302a9 0x1c60c1835480cb 0x96c08cc2c90361))) (q (q (w 0xd045b58b14828f 0x3640a38259070a 0x2cc1e1895507ba 0x54401a8048830f) (w 0x33606680cf01ae 0x12fc51288bd0da1 0x20406680a715fe 0x7541ae801b00fe)) (q (w 0xfb418785d90bc6 0xd04370849d0072 0x964198838f070a 0xbc1ba869d0dae) (w 0x19840c386d50906 0x17541cc401b8d02 0xe4040c50315a6 0x2bfc5ca807f0122))))))) (q (q (q (q (q (q (w 0x198424181870daa 0x51c1ba802f0d02 0x1a044aa83dd0036 0x28c40a9401b8cc2) (w 0x1b841d0862303ae 0x1e041e68c710dc6 0xbc1ba801b076e 0xae200dc6610906)) (q (w 0x8bc1ed83eb0a3a 0x8bc12285bd08f6 0xc62066c6610d9a 0xe041c183f90c86) (w 0xa0411b87ad0dba 0x2c341e5833d0756 0x120c367869d076e 0xdd433080cd0dc6))) (q (q (w 0x33e3708115005e 0x9ac25084a70db5 0x18cc30880cd0dc6 0x260436e40d78c86) (w 0x1b8c18c846501ae 0xbbc00d8375019a 0x5820a8c64307ba 0x2c5405381ff0256)) (q (w 0xd041ca89fd0b0e 0x29841808a5b0f5a 0x1b2c090802f0906 0x177c06783dd043e) (w 0x84c502824703ae 0x1a043668661048a 0x23dc10a822a831f 0x129c36d84670caa)))) (q (q (q (w 0x5441dd83b90942 0x1b5c30886330c86 0xbc1ba86cf0d3a 0x61c36a86cd0036) (w 0x45406686e30cc2 0x1a041ee82ef0dc2 0x2bfc0258b48822b 0xe145af81470c32)) (q (w 0x20f41c084a70f5a 0x1b7422f81150db2 0x25541ee82ef031e 0x177c36586e1019e) (w 0x87c0eb81210252 0x9141238213140a 0x6c01783750906 0x1a040c386d50d9a))) (q (q (w 0x5cc502402f8cc2 0xbc33080cf9282 0x5cc58f41158d9a 0xe441c78b0d00d2) (w 0x1984366802f022a 0xf7c1f78274805f 0x334330802f03ca 0x132c147892480d3)) (q (w 0x184c1db8b0d101e 0x1b6c17788f707b6 0xf7c0b486e300d2 0x1a60178661019a) (w 0xf6c03481250db9 0x1b32034c02f0cc2 0x1a63308069019e 0x25c43d6838101ad))))) (q (q (q (q (w 0x188c0eb8121016e 0x9141098a05048e 0xbec368848b0d9a 0x2c341e182ef051e) (w 0x120c1ed83df076e 0x1b8433080cd0dc6 0xf6a067c069005e 0x281206bc66103a2)) (q (w 0x198436682450bbe 0x1a406b86dd019e 0x25c41d0402f805e 0x1b4436e848b07e2) (w 0x2c341e182fb0606 0x1b8c24183db07be 0x7ac37081d7019a 0x1b3433082270486))) (q (q (w 0x319200dc01b005e 0x1a7c0ef80dd03ca 0x198400d82691762 0xbc330883b005e) (w 0xf4a00dc6810d9a 0x244a017c0751402 0xb0c58683cb05f6 0x33e1e180b680d3)) (q (w 0x7f206bc04f1979 0x51412d4115814e 0x5163c0833d0792 0x107c24a82ff04e1) (w 0x155c0a584ab0646 0xdd41a2870f028a 0x79c23e80fb046a 0x4dc2968bc50282)))) (q (q (q (w 0x5145e288c2828b 0x24dc41f8ade828b 0x4cc0104145828a 0x14c4378402181ee) (w 0xfc44894147803a 0x52e3f583c10792 0x14141aa80a30101 0x10cc29140a3810a)) (q (w 0x77412186790aaa 0x1354563415183ae 0x2b4c644867906ea 0x167c2ec88a70476) (w 0xa240a88b3f0b46 0x198c00e81830146 0x52c01c8531010a 0x83401980cd0fd6))) (q (q (w 0x28e1e683c10cda 0xf62066c48b0de9 0x12dc37d415189ae 0xe620c7c6e30ef6) (w 0x107c21d419b8c42 0x14c0878166833f 0x271c0d782508347 0x6be0ba81711942)) (q (w 0x6e650c805910f5 0x12fc008829b0d59 0x6fe05380bd1056 0x1ab42ee848f0749) (w 0x140c05e81bf0022 0x27745b5882c837f 0x14ec15289c5055e 0x3124156848083a7)))))) (q (q (q (q (q (w 0x434325886b0c12 0x9a0e9c1d300b2 0x14c406d80b102ee 0x37414e809c804f) (w 0x9c0198165021e 0x7345968430804f 0x6e20eac1770832 0x11745968107054a)) (q (w 0x86c0ea8b9b00a6 0xbcc31e8b628373 0x2edc65580970a76 0x6e40b481731032) (w 0xe428181d30436 0x14c401381d50066 0x75629d82a48373 0x75443d815b0489))) (q (q (w 0x74c01381b900a6 0x6e618783d0804f 0x14c0e981d510f5 0x8440c68bac83cf) (w 0x14f404a853b037e 0xe40ae804d00a6 0x2542048664812b 0x79c083815b0e0a)) (q (w 0x256013853103a6 0x36a0b1c1630e1d 0x50401c818d837e 0x6fe142810f0a76) (w 0x19620f3cbc3011d 0x47c12e84170b0a 0x17540f383750a7a 0x50401c85030732)))) (q (q (q (w 0x59407c853b054a 0x9c40df80dd00fe 0x307c5d340f98a76 0x74c29d82a501f2) (w 0x5f207cc027012a 0xa9460e816516de 0x43c142818c82fb 0x74c0a0803902fa)) (q (w 0x25401380f90a76 0x2fc06186a2804f 0x64c2a183d0812b 0x60c187850503fa) (w 0x5f614881f281f3 0x26a0c6c33b0751 0x1bc52a409b852a 0x8e01185708327))) (q (q (w 0xbb417d832107b5 0xda41b2819305d6 0x1bc14a8a9d0136 0x64e4db83ac8137) (w 0x22b44b2836507bd 0xbe402141bf8326 0x1bc1ef8315066e 0x64c04d81bf0126)) (q (w 0x64e0c183c48137 0x96412a8b0d14b5 0x74e0428c5a837f 0x248c1238c0f1735) (w 0x139a0ffc85b03cf 0x91c12181690426 0x8840d9420d83ae 0xb620d9c177048a))))) (q (q (q (q (w 0x106c34842158446 0x3fc12e8403083e 0x7740e98025092a 0xea42ec83950b4a) (w 0x1a2c32f802b09fe 0x111c0d942218a1a 0x5dc0ff86668447 0x8be65681e68457)) (q (w 0x8de4ec809b19a9 0x1bf422382230455 0x934127888e8447 0x8f60f2871c8457) (w 0xdd424942418446 0xe6c1db8a6107b6 0x17642f185390e2e 0x934125822b0c4a))) (q (q (w 0x90428282230e3a 0x94e29d86e68483 0x88e111871d0482 0x92c1cf828b0d0d) (w 0x66c1154241849a 0x1404585ac8337 0x76c2f1871d0482 0x4ac02187170752)) (q (w 0x1a1c02c87c10b1a 0x12240da824f0496 0x104111871f0e36 0x1fc1204255859e) (w 0x9241d4818d0bc6 0x1c5c1678041049a 0x1c6c24482550e2a 0x63212cc2230e3e)))) (q (q (q (w 0x934124883300fe 0x88c38f871b0912 0x95438a82cf0082 0x954059866684ab) (w 0x76a059c68704b2 0x14ec38e85c901c6 0x101426084250302 0xef431c86210c0a)) (q (w 0x92c12481f50732 0x9340008719049e 0x104111871f0912 0x66c3734001859e) (w 0xb3c02080b30002 0x88c38f871b0912 0x2ce00e819a8003 0x1714071c2f305a9))) (q (q (w 0x1c4c1258249077a 0x1c6c244801d0002 0x60637382230e3e 0x12c24b87a70b91) (w 0x102c16d82d501fe 0x18e42e28605080a 0x92c1248399077a 0x1c7c38d8489049e)) (q (w 0x60400087130446 0x1c92000c1810396 0x72c37341818a62 0x121c11e419b803a) (w 0x189411582230e3e 0x1c74129819b0752 0x88c38f83a9090e 0x260c0c041cb8336)))))))) (q (q (q (q (q (q (w 0x1c7424383bd0c0a 0x1c7c127824b0a76 0x1a1a0c0c19b0446 0xacc46a8167029e) (w 0x19420edc13d00a2 0x904343807f0122 0x15c13b88bf0e2e 0x76c2d640578e3a)) (q (w 0x2cc243871d00ae 0x88c38f81810dce 0x72c2f185d90002 0x2fc1cf871680af) (w 0x1a1c03f8833014e 0x1764126824b0ca2 0x23e2048c1cb0bc6 0x4048823704ce))) (q (q (w 0x2cc02c86868167 0xa941c58ad08167 0x24411b82730166 0x6000822300ae) (w 0x4389848b01c5 0x88c38f824b0492 0x794000c1cb0b8e 0x260c09b872480af)) (q (w 0x1c7424383bd0c0a 0x93c125800100ae 0x60cd82230e3e 0x170430089830479) (w 0x2dc4d982ef05aa 0x1c7c127824b0492 0x8dc38985610446 0x1c541c581370e4a)))) (q (q (q (w 0x13fc39185050a16 0x10c00085090e36 0x592000c0010a0a 0xcc37e405782ea) (w 0x29ca000c0010d9e 0xf441aa808109aa 0x7540c540918a0a 0x15e08380568167)) (q (w 0x15a20c0c4590e01 0xcc385419b81ee 0x91c5f58b908397 0x1b2c0bb81451246) (w 0x303a0eac033003a 0x91c11981f10a72 0x2940bb80331246 0x296019809703aa))) (q (q (w 0x2e420eac07b0055 0x91c11481db82e6 0x7d619280330486 0x10ea111c1d50076) (w 0x7437a804102d2 0x18ec2c18247014a 0x135c21081dd05ae 0x29437a85650df2)) (q (w 0x7437880330d96 0xc6c19f89aa8453 0x182115c40704ae 0x8ac2928523071a) (w 0x10601d8041059e 0x29402081790cc5 0xa9400e81d50446 0x249c1ed40418a72))))) (q (q (q (q (w 0x104c154826f06ea 0x2284324841f0f12 0x8a426b81dd064e 0xa9423380410df2) (w 0x159410985390de6 0xcc36580a50dea 0x75411186fb0076 0x75401d8243003a)) (q (w 0xec0fa81bc8083 0xcc04b80410066 0xcc0b781da8077 0x177c4058b908083) (w 0x18629880410066 0xcc07b81f10649 0x1144606814681ef 0x2e4467681dd010a))) (q (q (w 0x10403086f901ee 0x1b2c05286f50072 0xcc00e803b0a62 0x3de49180618a5a) (w 0x1b7c369815b06cd 0x3dc015852d054a 0x7740428451028e 0x33b401c86f90d96)) (q (w 0xec29886f50066 0x14c40fa80a5003a 0xac0f581f48057 0xf6a015c53100c2) (w 0x294c12e83b715a2 0x1bc4400880f004a 0xfa422886330c6a 0x1bd42b286f919da)))) (q (q (q (w 0x21401586fb014a 0xcc365803b0072 0x74379821903ae 0xbd45c8403b854a) (w 0xec0f581ed0082 0x14e410c8033003a 0x25c0158033037a 0x10c0de401d8066)) (q (w 0xae33b801d0066 0x504015801d026d 0xae21082cc803b 0x3840728ca50d6d) (w 0x10600089fa8077 0x1a52030c27315a1 0xe2c2644097817e 0x140c66886dd0e82))) (q (q (w 0x1dca052c0430a0a 0x25c3e540bf887a 0x72c36e40e18d2a 0x3de2bf869481cb) (w 0x75c12188c701cd 0x36403f83550e16 0x1b740c180a5012e 0x10c29e86f501ee)) (q (w 0x25e33a801d0d2a 0x38404b853901a9 0xea42e38214812f 0x79406a40a5803a) (w 0x79415780d481c3 0x163c21e83d881cf 0x1c2c637883b0ee6 0x1b7404b874f061e)))))) (q (q (q (q (q (w 0x3de07380ad06ae 0x25243ba83cd1629 0x5063a0850d02a2 0x6ec24c82c50231) (w 0x5043b98c710a5a 0x3dc06a80d900ce 0x2b41ab86dd0016 0x1d0404b874f061e)) (q (w 0x19d2033c67501ce 0x7e2033c06712b6 0x2074097859501fa 0x2943b482f10082) (w 0x124412f830903ca 0x1af4569835f06ba 0xea42ec87310eb2 0x43a783bd0c0a))) (q (q (w 0xbbc6384041803a 0xdfc1bc8773014a 0x44c06d804b0082 0x1af402f895b0e82) (w 0x25c3a780670eb2 0x6d405682af0e62 0x142c4ad87408083 0x10633a80e50082)) (q (w 0x1bd43a085030315 0x10437a87d30082 0x31a410a8730814b 0x1dcc1ef83db05de) (w 0x20411d837506f2 0x1d3c3ac86bd00be 0x1d040ef804b00fe 0x17642e38b710116)))) (q (q (q (w 0x10437a86750752 0x740528067012e 0x10602086f50316 0xf7c1ed83c70759) (w 0x19e020869480bf 0x218a045c4371225 0x740e0409784ba 0x2b600e81c2814b)) (q (w 0xd52072c01d0741 0x741b040e7803a 0x44e00e838081ef 0xe6208cc01d0729) (w 0x741d24141803a 0x54600e83a8828f 0xf5a0adc01d0779 0x41bb4179803a))) (q (q (w 0x70600085b6837b 0x137a0e1c0010ae9 0x7421c41cb803a 0x76e00e863683ab) (w 0xa0efc01d0c79 0x7422f40018002 0x7ae00e84948007 0x12420f6c01d0965)) (q (w 0x741ea41f5803a 0x85600e85a883f3 0x23a10cc01d0945 0x74150408f803a) (w 0x8a600e857a8447 0xc203bc01d00ed 0x742704031803a 0x3600e800c8457))))) (q (q (q (q (w 0x1d2105c01d0415 0x740f04075803a 0x16e00e805a83c3 0x632017c01d005d) (w 0x74038418d803a 0x5fe00e817e80e3 0x3e20b1c01d02c5 0x740e940f9803a)) (q (w 0x24600e809083a7 0x2020c0c01d0301 0x740dc4081803a 0x8e0da8022803b) (w 0x191206bc1b501ad 0x2c03c41b9891e 0x5fe246817e80f3 0x74a012c4fd0049))) (q (q (w 0xcc0ca41d389fa 0x8a62858228832b 0x24da11dc03306cd 0x121c1a94125824a) (w 0x4d62808134847b 0x173a120c0330b75 0x140c08f42499932 0x78627e81e0823f)) (q (w 0xcca005c00b0221 0x23dc3bd41118066 0x2ec061865a8497 0x249c67883ac8177) (w 0xac405d82e90f06 0x12e4363405180a2 0x21411180e702a2 0xa7c56540bb83ba)))) (q (q (w 0x93e0ee8734849b 0x248c258812903e1 0x70c2bc4129848e 0x4a60bb81288387) (w 0x1bfa129c8cf13b9 0x122c2f242558bae 0x95438442578d5a 0x95638584870916)) (q (w 0x72a12cc7890281 0x84c4f0426785e6 0x60c05381fb01b6 0x92100c12b0402) (w 0x122c05f426f8bce 0x72436e40bf893e 0x9ce20084bc8393 0x9d615e8a75138d))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942272559708702466054),(1,544997684231733304),(2,1058472368484376715),(3,1892535),(4,98967590600846),(5,102816485195923),(6,309521584070634994201329623095),(7,98967590600851),(8,1053922586415644778),(9,995413729176305778),(10,6937411064062484277705970576605191),(11,6775131977774495552084508932653128),(12,16980508762),(13,1490998),(14,35667591841231097664561202),(15,129205166858375),(16,1035930730847666349),(17,126456320417847),(18,1540297598853234743),(19,8523359635189951357043),(20,70730646931628243549503647),(21,113643491687327865483493432),(22,1121499123834839191),(23,4036772480923553964953439397897703474791579727),(24,1116978477884399729),(25,1581239),(27,8117486230121823314068),(28,1753174),(29,108207346889268452538310691),(30,8707921675161204768911),(32,131952066846832),(33,1794162),(34,846820507706404471567714803734),(39,132499137585207),(40,14698537099),(42,16643973175),(43,132506654679182),(45,4612231017211802509372),(47,14497210525),(48,74962256293718162717466831),(49,986393882181984390),(50,70730646814520904912887867),(51,16107331696),(52,14430101661),(54,9298276038364058419393),(56,35667554925196912213024790),(57,16980312221),(58,4353913536588731244614),(59,76171181784510638083342416),(60,102816485187731),(61,14429937823),(62,75264487703579775886540915),(64,4243246582945892982806),(65,8597218685024632193230),(68,896306371617738378730550288463),(69,16980304080),(70,14429708423),(71,4243246581296558293014),(72,5050604750767119311708061060972566),(74,8080511661237051899962),(75,13893214279),(76,130872713745144500380434487),(77,14161666199),(79,9150553421901131235448),(81,16980353139),(82,11437512781245968597014),(84,1121523863517569138),(85,156548666258980209387730866219538066784262),(86,11437512780695877238806),(89,1859771),(91,995415378846400626),(93,36574359992918364182470711),(95,76171477301759366063349871),(100,136351992373368),(102,1080966172600033338),(103,995413728974577778),(104,1121528813869965426),(105,117110606110860),(106,131957100494959),(107,1117025211222253623),(112,131955220693103),(113,12322934008474315079750),(114,4612231017211601027128),(115,4353927028144481910806),(116,94018043199622),(117,842273747645841542),(118,124804368777350),(119,837756952201281594),(120,92918531571846),(121,95117554827398),(122,99515601338502),(123,544996033890279474),(124,309519770497352560928461611034),(126,194621209362531),(132,770202957992124550),(133,15771557943),(136,9298276011972557668508),(137,27716927598),(138,5719008637284275150903),(139,74962256293718162583183475),(140,28991996014),(142,108203214782563297027104809),(143,103372308143959300899389462),(145,11437814574651831443511),(146,16712081565),(147,128658498338985),(148,1117025212699254966),(152,37783396502000237560561704),(154,103367400792108542871592982),(155,2072690),(159,1053944578930204810),(160,28186689646),(162,139104395567159),(163,27918254190),(164,136904768463029),(165,139103053734003),(166,9150666053128802877545),(167,581894387828575622644779704435),(168,28723560558),(169,136352328237113),(170,70730646814485720540799026),(172,5111783787105720131769325525254344),(173,28455125102),(175,132505983647901),(177,76171477301774764259303484),(182,16711884886),(188,4353913537139225280591),(190,846826250510321917073491386459),(191,517973337956999210),(192,70730204191755526925606938),(195,986407627620868253),(196,1135035763589070963),(197,1532018),(198,4353927045188724244502),(199,623996740063656284287564177478),(200,940910601039015841510602686524),(201,111830250545370408382062647),(202,106115355795602),(203,56826413423925238221193367),(204,136352395395252),(205,1058472368484516013),(206,8855419056111653896307),(207,1657452763560927280),(209,127005002817671),(211,9187347838004714782877),(213,136904768495797),(215,1121528813870317745),(216,8117522242974917017740),(217,132506856202427),(220,12322906976431257542670),(221,131955691233486),(222,14942407690241203429452),(223,16174915741),(224,1837523629186318408),(225,247603725516224686323537100806),(226,869293695941566632),(227,121509995208846),(228,8855274924974552252467),(229,4612217505313006092368),(230,869298644482130088),(231,1121499123901980838),(232,132505983975581),(233,1396182410777255974),(234,517972787932479526),(236,123617129618052973334986786),(237,4612217505313005887536),(239,4612217505313005895728),(240,37783396492997436285608023),(242,1925234),(243,1053948428160467116),(245,4464643551073860780088),(246,4612231017211601191004),(247,16174940336),(249,12618694462029278437398),(250,463919145969901590),(251,309520677302469796687564628027),(252,4353918048985189834794),(253,1414163272303001642),(254,4243246565901516333082),(255,8892384591956164346013),(256,777484681651517827273049202743),(260,136902151151773),(261,37783285817038243728416845),(262,7708226831591831828404251013251129),(263,127558852501670),(266,1927609367911080039),(268,3948067152569081397327),(272,963857189796954167),(273,544999333968937015),(276,26297162157928486757777430),(277,235303408115819),(278,136905640812658),(279,1053948428160467101),(280,13651572516919498924133),(281,16712081627),(282,16980517080),(283,127008090284239),(285,963876433800839302),(286,108203325485551235583762470),(287,11812397191),(288,1116993322700849286),(292,103371643899028217363316815),(293,911200040390801158608572252208),(294,109411845440759197912752139),(295,1117005962520502327),(296,9187564043223227007144),(297,7637704235074498707594),(298,131954281537647),(299,8855364977177434046575),(300,25301008494),(304,8634058125027579117706),(307,4612217505313006092367),(308,10671595659),(309,940945658153299779342303985744),(310,113812943659143),(311,846823530906807067739085791287),(312,128656686448751),(313,916111296663022631775042420775),(314,9187577559523090161840),(316,127008761372807),(318,134704470073458),(319,1099002567986659442),(323,129208120270962),(324,139103657762927),(326,569518312498392242719450267763),(328,117659959279639),(330,1499294),(337,120410416349343),(338,15705333875),(339,70730646877534465519370282),(340,13872496543863466033208),(341,76171514199766513923932331),(343,13892837523),(347,16980517071),(349,13355938164155175542861),(350,1121528813870227632),(358,13872496543862660726840),(360,623997044287575774020696080499),(361,132502762373262),(363,13872496543863466164280),(366,75264524642109966758838415),(367,37783396492986990186659862),(368,1135043458492661916),(370,995409880751382726),(371,126457663193199),(379,1135012667334762611),(389,13577312605488510992464),(390,114363102445727),(392,145657470238023674397888280710453490106374),(399,8560329705974331482318),(404,916146359718113035517862764594),(405,1080990366889271354),(406,1711436585662906428),(407,13577312605488242360368),(412,15436898419),(417,105565330792471),(419,9298280537014675341427),(420,972895727683526770),(423,1035941726299537547),(424,14832697502),(427,100615985512595),(430,12618104419557713788950),(431,12618104419557713690646),(433,8043753311868605218931),(438,1121528813870293106),(445,16711868624),(446,6774904233079321851655148395945998),(451,1040453024387145843),(457,74962256293718157952106630),(459,1080992568060010586),(462,1558296054712647706),(465,1080992564033593453),(467,896344759624742151614636867626),(469,121510599254173),(470,14228791503),(471,1053968769527734371),(472,16711688361),(473,1135039063399211201),(474,1558366973212639306),(482,13651153631026661179442),(489,109412398870107956041179215),(499,194620672491619),(503,1135044009322422387),(504,981902930294153331),(505,76171514109684623221391475),(507,1121528813870080169),(518,9298280537015010918515),(519,139102651015372),(533,121510196109427),(535,1135039612953878729),(536,9298244509318174482601),(541,1657386792259280944),(543,1117020816129253544),(545,7626810007714714941077250896699448),(546,9150666051479267508390),(549,13960282269),(553,128658297176175),(554,15235113075),(555,4746653365566915461945481910894726),(558,9298280536463375671411),(560,131954281717937),(567,136353804116083),(568,126458199466099),(569,1121528814138884313),(570,594277717488728188311731126412),(572,127008761004201),(575,7505115550093174195750185911320626),(576,102815814008966),(589,981902925864427635),(594,1135041810433212531),(596,227057070882875),(598,7505070978810781986970028349177906),(599,106115490013355),(603,4464630027628313010231),(605,13577884589029197471792),(610,7505085835300621971024521898885170),(611,7896026205549409132623),(614,4464634546622512685111),(615,579425459663930110098082447494),(616,11437499272096421175334),(617,76171514199764863985188979),(626,106114684649640),(630,1121528813870252205),(634,111829881547431942942285874),(635,968379483672469642),(643,12953428110),(653,13960339598),(680,9298240006268235931787),(695,916146359718113004726369574962),(702,15089887040847405711394),(707,3547451),(711,1139547058120065181),(712,14794739135668052885538),(716,124806650757288),(717,3318087),(722,3547447),(739,3514703),(744,10671571083),(747,129206509371551),(748,3514711),(751,136902151110825),(752,131956831944815),(753,3514715),(754,1080944184179867760),(756,1116972981198831736),(760,1085495068377948360),(761,118211593576471),(766,131955691249870),(768,3416427),(770,3481963),(775,127005405470855),(782,1135043456143368307),(784,3449203),(796,3449191),(800,1080992565912526906),(803,6937153602757753678477440510976022),(805,13893034119),(807,886401642377635721902182555727),(809,59487983428382150590640564383324520527),(811,1121502422503915692),(852,98968060395688),(854,927821796849270862),(855,7545972485668620737230982064013362),(860,1704029),(864,136902151200949),(865,963870386486984850),(868,1135006073687965820),(873,1117024664487215239),(879,9150666051479267647654),(898,98967590600871),(926,1035945570160394329),(959,131956832059503),(960,14832836817),(965,128658297061487),(969,3088695),(981,131957100691567),(983,136354878374007),(992,118211392823431),(996,16175005903),(997,13892837530),(999,1035945575865385031),(1002,103914453311612),(1007,1134987379708313724),(1008,105562915291270),(1011,16980312271),(1012,1040449725382910154),(1017,128658296782959),(1021,14564384972),(1028,12953551021),(1029,16980123821),(1033,113810125070475),(1037,113811266027679),(1040,131955221053551),(1041,131955221332079),(1047,1135028616763613340),(1052,132504104698040),(1053,869294244556415123),(1065,102814941110355),(1066,132506654916777),(1068,13893214367),(1069,132504104575133),(1075,131957100101743),(1077,127005875323022),(1079,8486484121853924925523),(1080,128656686170223),(1084,12282224775),(1085,8523413693231168536710),(1087,1053929181941653603),(1089,136903896195276),(1098,3383667),(1099,9298244509318241452204),(1100,100615985512583),(1101,9298010295746184970396),(1107,3416435),(1118,113810125013127),(1124,12684992654),(1132,14698610895),(1145,14698143883),(1146,16711885004),(1147,13577366650333239574576),(1148,1040449725315760270),(1161,14430109900),(1168,120409409446043),(1169,12953493680),(1171,14832853192),(1172,101167351980179),(1176,113812742332555),(1177,981886983818403975),(1178,129203757637771),(1179,16712081628),(1185,16174973137),(1187,1769677),(1188,16644751565),(1194,1802441),(1197,118208171581587),(1203,977398780709625990),(1210,1745104),(1214,136903627784342),(1215,9298244509318241820880),(1217,13356005721448725102666),(1221,114363102093451),(1229,16980582607),(1234,12953452601),(1236,109412078436487),(1241,136903963369680),(1244,13208413754460270772294),(1250,127008761307271),(1253,8671005660219488985293),(1254,8671005660219757420744),(1257,1802329),(1262,932332543839125638),(1263,7084373970457250087050),(1273,8634058125577939419334),(1284,127558852591655),(1285,127000640020519),(1288,76171514199766513923891408),(1297,96768433021074),(1298,16617195862012337906097615151594356742),(1300,8356830638134012355363544593268816),(1307,75264524642109967228846280),(1314,12322888959833724805134),(1319,106115557032094),(1320,222108463186019),(1328,16175038679),(1338,136903762043084),(1354,138553096478876),(1359,1044962122311327951),(1360,8486479672687237652682),(1366,121510599155912),(1367,127006881923177),(1378,16174932144),(1384,9150666051479267909830),(1385,12618090910408166268950),(1386,8634058125027579256970),(1391,16980582608),(1400,132506721984685),(1403,9298240005716868702286),(1408,8486335539904827965599),(1414,14832697501),(1415,761945),(1419,127006546411689),(1422,132504104550566),(1424,111829992268435379385229367),(1426,10604134506),(1431,120410952949907),(1434,70730646787499309766131846),(1436,1053944578527420558),(1439,11437499272096421175318),(1444,118208171458695),(1447,10671538315),(1448,1040455773166624934),(1449,111829992268435379989569618),(1450,111829918476942290041921591),(1453,12322906976431257542726),(1456,128107534688406),(1457,1053941280395296874),(1458,127008760782983),(1463,1121528813870399654),(1467,136903963386063),(1473,87421711663243),(1474,98967590625448),(1478,106114953126023),(1482,10671538311),(1489,98967590600862),(1491,105565197271208),(1494,105563787772047),(1497,869298643206914205),(1499,927840490828922958),(1500,100615985537171),(1501,139104932995265),(1510,136905372475561),(1518,828762947421618314),(1524,112712559599764),(1526,8523413693231168536719),(1537,729169),(1539,1062978720112394410),(1540,990878240020267146),(1544,111829881506892948957519927),(1550,136904701657257),(1552,1116994968142667834),(1553,1035926881885814886),(1554,16711811276),(1559,1121502422503882910),(1562,15771877490),(1564,1121530463808970936),(1566,9298280541963685331113),(1569,121510733488343),(1572,824252750724522122),(1583,1035948325181448397),(1591,16711803037),(1592,16711811229),(1600,129203220439095),(1604,111829918476953285426864178),(1606,1121528813870096557),(1610,62266321312731439733334087),(1616,1121528813870317752),(1620,126458199982199),(1621,1080962878159519856),(1622,12953428125),(1632,981883686357368922),(1650,136353804845256),(1651,1117024663346200776),(1654,1117010367815032890),(1667,12322934004626561294350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9de394848b0e9d 0xa063ba848b0e6d 0x1aa2142c1dd03d5 0x794339428b834a) (w 0xe141d581b0851f 0xa5e1f88b0c8363 0x1fa421f429d8786 0xe2c2f88aad02f6)) (q (w 0x1f2453081ef0712 0x774001417b85fe 0xa3e018828e853f 0x2d8c123816903b5) (w 0x118c2c781f10d92 0x3a435680f501e2 0xafc04685e501da 0x112c02a81bf058e))) (q (q (w 0xcc1c4838b0ff6 0x32b4134806912b6 0xf7c14e80ce81d3 0x3a603480e907b6) (w 0x3c61f7815900f9 0x5dc0acc0310ce9 0x28c33d80f10222 0xcc00d80e90026)) (q (w 0x3c61ed83df00f6 0x1f2c59a855113b9 0x8dc3e082af00b2 0x251c078817b081e) (w 0x2da078c07b0066 0x19ec62186750062 0xe2c04583dd0252 0x2164019801b01d2)))) (q (q (q (w 0x7f20dfc0f10ff6 0x135409b85570426 0x2cfa0fec0d50446 0x169406c813700fe) (w 0x3540fe8119014e 0xe2c02a83750a5a 0x77c14741fd83ba 0x7f433d811102d2)) (q (w 0xc043c082c70cea 0x19e442c81bf05de 0x3c41c587fb00aa 0xcc00d80e90cc6) (w 0x964221407b80f6 0xdc0678387079a 0x208402a81ad17d2 0x75c6178ba30d2a))) (q (q (w 0x914121817302ee 0x1c201bc069195a 0x2982038c0e50142 0x2c92050c82102be) (w 0x10c348868d005e 0xdd417786950006 0x25541ed83dd14c2 0x56c0388605019e)) (q (w 0x1a6402a81d70142 0x1a0c0b985df048e 0xdc10f87d51766 0x6c32d80690d12) (w 0x19ea017c07b0066 0x17cc59f407182b2 0x3fc056407b81ca 0x33e1ba82a88143))))) (q (q (q (q (w 0x1a12078c42b01b1 0x57e0468159805e 0x16a0dfc4430d29 0xbc3f0405b8426) (w 0xbc332421f82be 0xf0c0c383da84b3 0x3640498665030f 0x57c0178063005e)) (q (w 0xa5c05b406382b2 0x24e3fd805f07b6 0x6c2147c02f0cca 0x1f84023c0af008e) (w 0xbc1e5895b07c2 0xbe12c891302be 0x11d20afc95b043d 0xf2c14741b194c2))) (q (q (w 0x204c5c180350362 0x964017815f015e 0x3c41b7402f80c6 0x18e03385e4806b) (w 0x702057c02f02b1 0x19c12b40f18afa 0x24c48940678916 0x16404d80dc8127)) (q (w 0x20432387288137 0xcc0b7819a8103 0x16643828bec82b3 0x456109811482bf) (w 0x107c166879309a1 0x860b880208337 0x51c45381c90989 0x27ca0d8c4710f56)))) (q (q (q (w 0x3fc0cd41c185ca 0x8dc5a88a9f06ea 0x18603082368337 0x726096846d0899) (w 0x5360a6832f0ed1 0x87e15d84690615 0x2d8c6608075176d 0x29d4252836e846f)) (q (w 0x148212bc2bd04ea 0x2abc0f540838106 0xdfc39a425981fe 0x33606686e884eb) (w 0x1d4a147c38714c1 0xa5e25e875509ae 0x2dda0d6c1ad0485 0xc1214ec8d9124e))) (q (q (w 0xaa150c3dd12aa 0x1cb439a824f04ea 0x31bc094402b8e62 0xb32094c2ff0066) (w 0x4d4374424f83ba 0x25fa154c6f10dda 0x14bc1ee8ce50526 0xbfc0bd88d90466)) (q (w 0xab60bb81108527 0x1bc437a829f0df1 0x71c1718aa08563 0x5ec3e483dd0382) (w 0x94c59c41c185fe 0x71e3e58059055e 0x1fc121811501b1 0x60c26880ad03ae)))))) (q (q (q (q (q (w 0x30440008a50822b 0xfc0e3400181f2 0x2772014c7cb0052 0x23e201fc2af000a) (w 0x2712030c06108b6 0x18404e81a308aa 0x16406e82af0066 0xacc09e814e80c3)) (q (w 0x248c10480c7126a 0x141c030845d0012 0x1863e58059055e 0x5dc283805709c9) (w 0x2e542f4405780b2 0x195c123409d813e 0x2d2204fc15902ee 0x2e5404a40c78936))) (q (q (w 0x3dc01c40f981b2 0x53e0c180f6827b 0xf9c2f681d900f5 0x12f410b83070072) (w 0x135c00683c5003a 0x4642d2818307fa 0x3628281410c42 0x60c2828c11052d)) (q (w 0x85e0bb860e83b3 0x10b457881ab04a1 0x4bc0e141ab979a 0x1cdc1d381c909ba) (w 0x12f426083130a5e 0xf940808103095a 0x1cac3558183022a 0x4642d286e90e5a)))) (q (q (q (w 0x51c30081410c42 0x4be01c850501aa 0x2cbc077808d0129 0x5dc5808246812b) (w 0x248c0e240ef8066 0x79a0e2c17701de 0x93c37c41e782ee 0x134413982d6849f)) (q (w 0x3c2129c18309ae 0xc2c514846b0506 0x136c01c808b05de 0x87c25e856f09b2) (w 0x60c29781011372 0x19f4347823d10fe 0x184434984210d06 0x50431086390226))) (q (q (w 0x1a4424481470c02 0xdd414240f18046 0x4c4e941018fce 0x131c0ee808b0006) (w 0x8c07881010d12 0xcc34884210912 0x4e34a86990a5a 0x3c601f89330f95)) (q (w 0xcc009852f0051 0x1db402581b88203 0x7f407f81670e6a 0xac400c81150402) (w 0xf6c1508375058e 0x161c2d281510b8e 0x40401187ab0232 0x52c009808b05de))))) (q (q (q (q (w 0xedc0bc86728027 0x9241ba83db00e6 0x6c40158653061e 0x176429780130072) (w 0x18e4089863302a2 0x1eac01180330282 0x33b415840138202 0x406012876c80e7)) (q (w 0xe2c1ed807d026d 0x31bc32d414b86f6 0x4dc037819c82f3 0x9741c5837106d6) (w 0xbcc10c8b5b0072 0x14bc34681790d12 0x171c34a86910d26 0x8c29687ab02a2))) (q (q (w 0x67604282a880df 0xdf40fec04b02cd 0x45410084ad01fe 0xbbc01c819d0306) (w 0x171c4cd8adf0296 0x161c2d281510bb2 0x1eac0a086210232 0x14b409b852f0046)) (q (w 0x7740df406f80de 0x122408986330d32 0x79401186950d22 0x9bc210843a8297) (w 0x96c11380d2837f 0x22f411f8b8d0092 0x1442c80f104da 0x34e019803f02b2)))) (q (q (q (w 0x52a10cc4d716a9 0x300c0f5421f81a6 0x184421081dd065e 0x3a403841eb8226) (w 0x1be211ec14b044f 0x8fe08a80a503ba 0x1d9443781930ecd 0xad460341938de2)) (q (w 0x1cc4a48201090a 0x52c0198159000a 0x8c3bf81190b0e 0x1874590414b847a) (w 0x8c341869110fe 0x50431081c7047b 0x14402180230f56 0x17c1ba829e84b7))) (q (q (w 0x1a5434886990cb6 0x17e019825b0052 0x1a2421082f300ed 0x1a5434886990d26) (w 0x1ab4133801080ef 0x27404684210fbe 0x2540c1847f11e6 0x5043108043165e)) (q (w 0x8c02f80770f56 0xa641fd80aa8023 0x93425e84c1080a 0xf9423f81031306) (w 0xcc0c18115031e 0x180431081190b4a 0x50431c803b028e 0x5442ec82630202))))))) (q (q (q (q (q (q (w 0x1dea04ec0230f56 0x2ae0df877303b6 0x1cc015809d0085 0x44c31980110072) (w 0x8c02f80770f56 0x440c386708023 0x8c019805f00ee 0x1dbc10c874c8023)) (q (w 0x1be204ec6f30eda 0x4bc1f2864f03b2 0xe401981b1013a 0x1bec13386e8813b) (w 0x17941348674830f 0x2740c940418082 0x188431c82270072 0x17c03b87ab0282))) (q (q (w 0x92a04ec0110046 0x5a40a6804103d6 0x184404680e90222 0xf7417787ab0226) (w 0x1dc008809d016e 0x4c2074c02300be 0xf4c0ef842902d6 0x1d7c3b38a290446)) (q (w 0x1d843b2874b0e5a 0xf741ba82ef01d2 0x180408980b707b6 0x8c02f87ab028e) (w 0x2c0204ec09d0022 0x32b41348247027e 0x339c0558a9502d2 0x40403b80110c22)))) (q (q (q (w 0x18cc02f802b04c6 0x176404e80390226 0xcc01187ab02a2 0x5412f831080ef) (w 0x9412483bb089e 0x1cf40fb829b08ce 0x1d943a5875f0ece 0xec03b87610eae)) (q (w 0x27401c80730056 0x17642e3805f0022 0x18e4089863302a2 0x1eac0a386010282) (w 0x2eca008c0230066 0x30bc123824302e6 0x3c200ac65b02b2 0x540198c6f0a72))) (q (q (w 0xdec03e83da8057 0xecc01e403b8716 0xb2c1608462807b 0x59c01e8c2507ba) (w 0x67408a820101fe 0x176400a803b0072 0x4642c385a502a2 0x14e4011802b0efe)) (q (w 0x2dc1ed40158672 0x540f2402b8716 0x9142ef8a4e802b 0x1a2434a81db02d2) (w 0x5434d869302f2 0xe4414e403d8046 0xdd40fa405f91b2 0xedc01c807f07b6))))) (q (q (q (q (w 0xbcc135809501f2 0x1bd437d86e90de6 0x1de097872e80e7 0xf7417781fd1489) (w 0xefc1f78c2480fb 0x80403b807d124e 0x45401d80ff0072 0x161c2d281510b8e)) (q (w 0xf402f80730232 0x1eac08986110c86 0x2cfa039c0150046 0x76c0428169134a) (w 0x1bc43b0875f0ece 0xec039803900ee 0x4642d2805f0086 0xf401180150f56))) (q (q (w 0x54019802880e7 0x38a03ec073007a 0x61c14d83d307fe 0x1bec37686e90de6) (w 0xbbc11b40958dea 0xec41048c71195a 0x19cc27a866c813b 0xe403b8263013a)) (q (w 0x504310803b0306 0x1cc03e8095007a 0x5442e381470c02 0x1de01180150f56) (w 0xec46568c950139 0x24cc11d40958412 0x341c020409d81b6 0x19a404e804b00a6)))) (q (q (q (w 0x1dc0158039012a 0x543d581510b8e 0x1f4039803d0046 0x32b41d88c22807b) (w 0xf601e86710412 0xf3a039c14503cd 0x25d41ee89cb0252 0x1de29c82ff02f6)) (q (w 0xf6c08483411811 0x226c0b28b0d00a6 0x91418189430242 0x56400281ef048e) (w 0xcc0bb80ef038a 0x25614981c080fb 0x10c26380b714c1 0x188411e80950d12))) (q (q (w 0x1a4434c87f30282 0x74204ac0330046 0xab4055ca610756 0x714093806c816f) (w 0x2a541a8406d812a 0x2eec09289370466 0x2545e681c4812b 0x1a42668038812b)) (q (w 0x1a3400680311042 0x14b434d861d0a72 0x1a54341867d0d1e 0x3661a84470d32) (w 0xdd40ee80e50085 0xc629788d90d36 0x5a4021805b0489 0x1a24297869b03b6)))))) (q (q (q (q (q (w 0x1a4c34c86950062 0x882018c05510ce 0xd8a02dc65b00d2 0x97409b82a515a2) (w 0x22c17781bb00ea 0x1a6344868d0d26 0xe409b814f0d31 0x154018805b00d2)) (q (w 0x1a6341869910ce 0x2c5c1108bb3006d 0xe8c0fc865b0256 0x16c34480690d36) (w 0x1a4c34c80310d1a 0x1be2018c05510ce 0x14b403040378176 0xda034c1e50a72))) (q (q (w 0x19a201bc03919da 0x3b41c9406780ce 0x24c1ed80470117 0x31c038838712b6) (w 0x11e0f285390a5a 0x6f407281b715a5 0x82c00e83e70bd6 0x1be437684d703c2)) (q (w 0x5442ec86f50df6 0x21ec4d4841c803b 0x4541f180ff17da 0xe4118801d03b2) (w 0x5042d28621008e 0x111c02a83fd0232 0x14b40f2853900d2 0x11e0578038803b)))) (q (q (q (w 0x242049c61d16a9 0x1440e34091861e 0x3a014c02900a3 0x5cc0d1808b1076) (w 0x3e656822f027e 0x824656815f0011 0x2bc36140bb8762 0xf8c6088286818f)) (q (w 0x9450581d281c7 0x1be42858c21049e 0x3b612e825881d3 0x1640e38b830139) (w 0x1a340bc809281df 0x5043108539164a 0x11c28586830a5a 0x1dc10f4093888e))) (q (q (w 0x5203bc5390a5a 0x1de2968077012a 0x24c03b805700d1 0x196c637869880ef) (w 0x14bc077405b80b6 0x14402d4093815e 0x1dc05780ef00ee 0x1ec345405180b6)) (q (w 0xf1418380f703ba 0x16943108c350306 0x14b434d81190282 0x16e64086830d32) (w 0xd441ed838b02f9 0x1a3432d8c7107de 0x5442ec80330a72 0x16c2968c351902))))) (q (q (q (q (w 0x14e40a581e480b7 0x1f203bc52d00a2 0x16c03b807b8a5a 0x14b405b803680ef) (w 0x42c03b81e5003a 0x3fc58e403780b6 0x161c01b8201022a 0x740f281190b4a)) (q (w 0x7602d810b00ee 0x5604a806f0029 0x6141ed8a250769 0x2440f9826506f2) (w 0xc3c042818d06ba 0x1bb4374803b0072 0x176402886a10dde 0xde28281510bc6))) (q (q (w 0xf6c01a812307e5 0x67c20d40358716 0x2a54071827b0e52 0x2ec43d806302d2) (w 0x14b40d1893502c2 0xd401c81ab0a72 0xdc100811501fe 0x18442d285870c42)) (q (w 0x141408981190282 0x14b40f285390356 0x14402d801d002a 0x540098136802b) (w 0x42009c01500e6 0x46009801500da 0x2ce403f80ff047d 0x6e402580db01ba)))) (q (q (q (w 0x16940a885c705e6 0x1bcc37680550232 0x4dc02886e9002a 0x4401886f50a5e) (w 0x2c5c2224013802a 0x3fc00a82a50022 0x161c2d281150402 0x4401880550232)) (q (w 0x4dc009801d802a 0x392009c01500e6 0x10c01ac1ed161e 0x44c3088643041a) (w 0x1bcc37a846700aa 0x5400986fb0df2 0xbcc213801680b7 0x171c319818701d2))) (q (q (w 0x4642d281510bb2 0x44c02886e907fa 0x1be400a86f300aa 0x17ac2cd80110026) (w 0x1bb414d83d301fa 0x119c106803500b6 0x1bcc37c86f50dd2 0x190c30880510df6)) (q (w 0x1540a386010226 0x54008801307fa 0x3a00bc043003a 0xc4339800f84d2) (w 0x19ea00ec0150022 0x5a4046804103b6 0x7433482e119ce 0x154028800f152a)))))))) (q (q (q (q (q (q (q (w 0x4400a80310026 0x216c156400f802e 0x54007801183ce 0x8bc32d400f8026) (w 0x104c20f84bb02d2 0x64308807504ba 0x4dc15285050952 0x1a4c344869505e6)) (q (w 0x4e00a80510d06 0x3c09b852f006d 0x3fc0d1887a802f 0x5c00cc1150402) (w 0xec08c85a50b0e 0x4c09b82a50a0a 0x3c00a805100de 0xec465681a68027))) (q (q (w 0x1ae200bc00f0cb6 0x190c20f826b063e 0xec08981cb0c22 0x1bcc00782a50a0a) (w 0x1ba437a82f3002a 0xf4021801d80a2 0xc600986fb001e 0x1bec007801d0079)) (q (w 0x2ec331401d8026 0x144018801d0056 0x760078013007a 0x62018c0150ce5) (w 0xec08c85a50b0e 0x5402882a50a0a 0xf40218019801e 0x7400b800f0026)))) (q (q (q (w 0x540098188806b 0x2ec0184037806a 0xf402880370056 0xc601a800f0026) (w 0x10417981b90cd9 0x274334804b00a6 0x142c0a885c70176 0xc400c802b0072)) (q (w 0xf400b801d006a 0x4e00780510026 0x10b406880a904a1 0x5c2698936802f) (w 0x2545dd8431085e 0x3e00780150026 0x122434881790019 0x3c34a88671042))) (q (q (w 0x190403480cc801b 0x4e006800f0656 0x3c296809301a9 0x14e40694015801a) (w 0x66200bc77f0f56 0x29c10980cb035a 0x1241db839d065a 0x32b413489490542)) (q (w 0x22542f1864300e2 0xe4644830f0c4a 0xa0405f8277044e 0x3400b80690a72) (w 0x4c0c18015001e 0x97418782288033 0xe403f80ff072e 0x37459c80c31262))))) (q (q (q (q (w 0x1643e581c7022e 0x60c00c80d5054a 0x3c00680170026 0xeb413e827e8027) (w 0x262c08387050822 0x2ce428381951262 0x1f2c157809b038e 0x5c0f280e100b2)) (q (w 0x14c02680668033 0x18401d80bb013a 0x5e00b80190a72 0x5c06a805f0311) (w 0x3400a80190026 0x33c1ed400d801e 0xc0c04c83510c7e 0x9140f781d70426))) (q (q (w 0x3c2b08177048e 0x14b430e8683001a 0x5dc56240138d32 0x3e006800f10e2) (w 0x3e00780131869 0x4e007807b0019 0x7c4147827b10a9 0x248c0f78303055a)) (q (w 0xcc0bb8217048e 0x34009852d00ae 0x202c156400f801e 0x3c0bb81e703fe) (w 0x4e0f2800f801a 0x3c00981370021 0x6ac04a400f801a 0xcc00d800d001e)))) (q (q (q (w 0x1f82007c685001b 0xdfc380808d0692 0xc129801186ea 0x4642d281130c66) (w 0x1c4437281410c42 0x343838153001a 0x6d400780050046 0x563e780248027)) (q (w 0x5e05585d70072 0x6605583430071 0x7617f80590a35 0x3438585e10025) (w 0x5c33240138a5a 0x3417381510bb2 0x3c009801d0046 0x4c006870e8027))) (q (q (w 0x5e00685d68027 0xae1fd83f50979 0xd1a018c00d0dc9 0x25f42fe828d16c2) (w 0xd61c584f70a72 0x14e438183430269 0x5c37f80350072 0x8542ec81b5000a)) (q (w 0x14b438887070e16 0x1a140098023001a 0xfbc1684005801a 0xd66378664802f) (w 0x317c4414037801a 0x1600281e48077 0x3401ec1250cc9 0x1a12002c0050026)))))) (q (q (q (q (q (w 0x60c09e40138546 0xc4057800d0e1e 0x3400782550083 0x1c4416f87028093) (w 0x14e40a9870f0032 0x11c0da86650a5a 0x1260f28049001a 0x1a9438880010e05)) (q (w 0xde01b80488003 0x1c0c00080870121 0x14140a086210306 0x111c00688230a72) (w 0xdc018804707fa 0x600280490a5a 0x10b4239840d126d 0x14024852d0002))) (q (q (w 0x34490400183ca 0xde03f80a0800b 0x1c22024c38b0105 0x1c2c37f87030112) (w 0xca2026c7070e22 0x400686e50306 0x1eac0a086210a5e 0x14605785050002)) (q (w 0x40da8029001d 0x46c08181c28053 0x13740ea84050626 0x1f3c0e4824d0982) (w 0x1bfc38483af00ca 0x6d435287070e22 0xac0a386010c72 0x14140a086210306)))) (q (q (q (w 0x144018802900a7 0x1eac00680af008e 0xd0c04840518002 0x11c020852f0e06) (w 0x1c2c3848183090e 0x40da800d0dca 0x1c2c243870880ab 0x36401b8bec80af)) (q (w 0x624002801301b6 0xa9400686e50306 0x4642d280af00a2 0x15400780010a0a) (w 0x16000800d00ae 0x9a40084013826e 0x1c1c0a980030cca 0x1a14387870b000a))) (q (q (w 0x92001c00d036a 0x54c0e9837f01da 0xde13481c6804b 0x4642ec85a50049) (w 0x15c001870f0456 0x6d4006870b0e12 0xe00080470a16 0x6e2002c0050085)) (q (w 0x31c417788f700ba 0x1bfc00287030cca 0x54430885c7006a 0x1c2402b87110226) (w 0x11c285800d0e16 0xe00180010026 0xc3401c825d096d 0x1e2c138819b05fe))))) (q (q (q (q (w 0x6d415281530082 0x1b9400180d70002 0x4dc00686850e1e 0x5fc0a181fa800b) (w 0x4743158591025a 0x1c1c1d781a10d5e 0x161c352870902aa 0x188401586390232)) (q (w 0x21407340138282 0x11c28580310306 0x3401881830026 0x142c002850d0a82) (w 0x24da009c001008e 0x1400180130512 0x43c4b34013826e 0x105420982b7046a))) (q (q (w 0x10b40578001054a 0x4dc00180050026 0x1c3c17b8154800b 0x12402980388027) (w 0xa40da806509aa 0x60c2608013060e 0x188400686e5075e 0x8c00080050282)) (q (w 0x114c00e87f28027 0x4e00180010026 0x1bfc01c801103e9 0x6401b80ab04d2) (w 0x1c1c00181b50cca 0x4600680010026 0x34008803d0e1d 0x4600686850006)))) (q (q (q (w 0x440da80250e1d 0x176408c85a5001a 0x11c00180d702a2 0x32841a1816c8027) (w 0x3fc26880ad03ae 0x6d4152818316de 0x28240524019809e 0x30e41af81d704ba)) (q (w 0xdd401c822d0686 0x6bc50889b3174e 0xdb444b894302ea 0x10b40da801901a2) (w 0x4642d280110026 0x1b9402781510bb2 0x40028003001a 0x9c400e8002800b))) (q (q (w 0x4002800d0d0a 0xe22b82608003 0x1639482750089 0x2ee41348bad13bd) (w 0x902006c00d0cca 0x465dc826910f2 0x3c000800d0035 0x191c131873c8003)) (q (w 0x162378005023e 0x360a885d90101 0x2007c53d0001 0x14ec00040138436) (w 0x7609d80008033 0x2011c0c50001 0x2e400040258182 0xae05880008053))))))) (q (q (q (q (q (q (w 0x2018c0bd0001 0x14c40004035816a 0xf61088000806f 0x2020c18b0001) (w 0x4cc0004043840e 0x12609c8000808b 0x2027c21d0001 0x81400040518406)) (q (w 0x156112800080a7 0x202bc8530001 0x83c000405b832e 0x17e0e6800080bb) (w 0x2030c0b30001 0x73c000406387ee 0xb6016800080cb 0x2033c34f0001))) (q (q (w 0x1e4000401f803e 0x1b6360800080d3 0x2037c0c90001 0x1204000400b8016) (w 0x86010800080e7 0x2013c0270001 0x3ac00040758366 0x7a408280648003)) (q (w 0x1e65a9869280ef 0x20e203dcaf7054d 0x5dc61e865700be 0xa401a80f480bf) (w 0x2e140f1806480fb 0x19603b804502ba 0x19c56a89a90005 0xfa001c02f00b2)))) (q (q (q (w 0x16406e8003003e 0xb45a78000803f 0x19462480de8003 0x24a45ee402d8092) (w 0x1a341d181f8807f 0x126349869b0d12 0x1a4430e805700f1 0x1d43d581410c42)) (q (w 0x6401b80470f5e 0x17a02bc0410d0a 0xdc00b405f9776 0x1a1200bc3db07be) (w 0x6400b802100be 0x25c047401780ae 0x27343d54065801a 0x27c02f40678efe))) (q (q (w 0x1e602b80210d0a 0x23d4033829100c9 0x3c1ba838f0722 0x32a40238057002e) (w 0x5e0208079015e 0xbc01b8a9519cd 0x1d400a870e808f 0x3c0028040802b)) (q (w 0x6422981510bb2 0x36406d807f00de 0xbc65480390f96 0xac0234005802e) (w 0x5c0028023003e 0xe40a885d9002a 0x114c00d802f1952 0x14011801f0032))))) (q (q (q (q (w 0x2243644005802e 0x308c5b18cab176e 0x13c40440159982 0x181402080150037) (w 0x71400f87ab02b6 0x32a401b806d0762 0x6400b8023005e 0xec0014015800a)) (q (w 0x640028017005e 0x84c095805a8007 0x20bc0c8807b00d2 0xc141db80a306fa) (w 0xf7c4a383db05de 0x171c01c800d06ea 0x32a4089864302a2 0x12c020807f08a6))) (q (q (w 0xbc06c80db018e 0x640078003002e 0xac00a86648007 0x1992001c0170006) (w 0xc010812500be 0xa54001c0050032 0xbc32584ce800b 0x360c080250046)) (q (w 0x1401980110cc9 0x118400440118006 0x13402c881b1192 0xb401b8033007a) (w 0x1eac0ad860500ee 0x3c00c804108e2 0x1401780030022 0x1400080028013)))) (q (q (q (w 0xd5c07940018022 0xcc01f81e30472 0x40048125007a 0x1444c802d006e) (w 0x142e880110006 0x4053800c8003 0xbc00780190082 0x60018033000a)) (q (w 0x90c12281570dbd 0xa9400086850086 0x1c12001c0410032 0x11140b18013009e) (w 0xdc020821308f2 0x64001803d00c2 0x14425740038002 0xa2a002c6850006))) (q (q (w 0x14c122824302de 0x140018001162e 0x1602a86648007 0x1a12001c0030d09) (w 0xc004c01900ea 0xd4014808a8007 0x1c400086d30002 0xc00c8037054a)) (q (w 0x122001c0410012 0x9e400780390a06 0x4ac0008037138a 0x1ca004c01d054a) (w 0x30745c280090016 0x4001801d054a 0x1845b24009808a 0xa005c10f02ce)))))) (q (q (q (w 0x32b4342400d82f2 0x3443d87050cb6 0x2bc00c82a508f2 0x2600080090016) (w 0xc004806d0d09 0x2e03e86648013 0x288a004c0090081 0x28dc12b805b00d6)) (q (w 0x5c416983ef05ba 0x18c12884ed191a 0xdc02082a50556 0x30e2006c0010032) (w 0xf2007c1a9034a 0x52402f800f0016 0xaac087800d01f6 0x10b400c82a500ba))) (q (q (w 0xc01b80090082 0xe00080070002 0x3ca003c01b004d 0x9400080450346) (w 0x1a004c0030062 0x1e0008003005e 0x1c06c800500b5 0x9c07d80450012)) (q (w 0x104001802f0002 0x1641528bec800b 0x9c022886b0032 0x140868003005e) (w 0x410002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h8 h12 h16 h87 h95 h97 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1473 u61 61),Z2598,Z3803⟩,⟨(R u12 Z516 12),Z1799,(R Z2802 u114 114),(R Z3964 u15 15)⟩,⟨Z926,(R u112 Z2051 112),(R u63 Z3029 63),(R Z4068 u32 32)⟩,⟨Z1239,(R u12 Z2239 12),Z3333,Z1239⟩⟩,⟨⟨(R u65 Z126 65),Z1530,Z2652,Z3837⟩,⟨(R u16 (R u12 Z572 12) 16),Z1874,Z2897,Z3985⟩,⟨(R u82 Z998 82),Z2097,(R (R Z3118 u123 123) u128 128),Z4097⟩,⟨(R u18 Z1303 18),(R Z2302 u61 61),Z3577,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1654 u95 95) u128 128),(R Z2696 u114 114),Z3866⟩,⟨Z658,(R u98 Z1936 98),(R Z2938 u61 61),Z4011⟩,⟨Z1076,(R u98 Z2158 98),Z3177,Z4120⟩,⟨Z1366,(R u112 Z2358 112),Z3682,Z1366⟩⟩,⟨⟨(R u1 Z417 1),Z1752,(R u125 Z2746 125),(R Z3944 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1991,Z2978,Z4048⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2196,(R u63 Z3241 63),Z4154⟩,⟨Z1421,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3738,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u125 Z1483 125),Z2619,Z3810⟩,⟨Z550,(R u98 Z1827 98),(R u63 Z2811 63),(R Z3969 u15 15)⟩,⟨Z952,Z2065,(R u63 Z3036 63),(R Z4074 u32 32)⟩,⟨Z1264,(R u112 Z2254 112),Z3341,Z1264⟩⟩,⟨⟨(R u65 Z130 65),Z1539,Z2665,Z3842⟩,⟨Z637,Z1882,(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨(R u82 Z1011 82),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128),Z4104⟩,⟨(R u82 Z1323 82),Z2311,Z3596,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u34 (R u1 Z1663 1) 34),Z2707,Z3876⟩,⟨Z707,(R u98 Z1944 98),Z2948,Z4016⟩,⟨(R u82 Z1109 82),Z2171,(R Z3200 u61 61),Z4125⟩,⟨Z1375,(R u112 Z2369 112),Z3688,Z1375⟩⟩,⟨⟨(R u65 Z437 65),Z1777,Z2756,(R Z3949 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2008 u111 111) u119 119),Z2995,Z4053⟩,⟨Z1182,Z2211,(R u63 Z3245 63),Z4158⟩,⟨Z1429,Z2512,Z3765,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1494 u95 95),Z2636,Z3826⟩,⟨Z556,(R u98 Z1838 98),(R u63 Z2823 63),(R Z3975 u15 15)⟩,⟨Z963,Z2077,Z3092,(R Z4078 u32 32)⟩,⟨Z1274,(R u112 Z2266 112),Z3488,Z1274⟩⟩,⟨⟨(R u1 Z212 1),Z1548,Z2680,Z3854⟩,⟨Z647,Z1893,(R (R Z2910 u119 119) u128 128),Z3996⟩,⟨(R Z1044 u23 23),Z2117,(R u127 (R u125 Z3154 125) 127),Z4110⟩,⟨(R u82 Z1331 82),(R u125 Z2321 125),Z3632,(R u82 Z1331 82)⟩⟩,⟨⟨(R u87 Z342 87),(R u34 Z1720 34),(R Z2726 u61 61),Z3882⟩,⟨(R Z721 u80 80),Z1969,Z2958,Z4038⟩,⟨(R u82 Z1119 82),Z2177,(R u125 Z3213 125),Z4130⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2394 63),Z3716,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1781,Z2768,(R Z3955 u14 14)⟩,⟨(R u82 Z901 82),(R u8 Z2015 8),Z3007,Z4059⟩,⟨(R u87 Z1212 87),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63),Z4162⟩,⟨(R Z1444 u76 76),(R (R Z2538 u97 97) u114 114),Z3786,(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1521 u14 14) u32 32),(R Z2644 u123 123),Z3830⟩,⟨(R Z560 u76 76),Z1855,Z2880,(R Z3979 u15 15)⟩,⟨(R u18 Z972 18),Z2088,Z3111,Z4087⟩,⟨Z1286,Z2283,Z3496,Z1286⟩⟩,⟨⟨(R u65 Z231 65),Z1552,Z2691,Z3861⟩,⟨Z652,Z1905,Z2922,Z4006⟩,⟨(R u87 Z1063 87),(R u98 Z2148 98),(R u127 (R u125 Z3164 125) 127),Z4114⟩,⟨Z1349,Z2335,Z3649,Z1349⟩⟩,⟨⟨(R u87 Z346 87),(R u98 Z1739 98),Z2736,Z3886⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1983,Z2968,Z4044⟩,⟨(R u87 Z1158 87),Z2185,(R u63 Z3233 63),Z4145⟩,⟨Z1398,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3722,Z1398⟩⟩,⟨⟨Z491,Z1792,Z2783,(R Z3959 u14 14)⟩,⟨(R u82 Z907 82),Z2040,(R u63 Z3019 63),Z4063⟩,⟨Z1223,(R u12 Z2227 12),Z3325,Z4166⟩,⟨Z1461,(R u34 (R u18 Z2560 18) 34),Z3792,Z1461⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1478,Z2604,Z3805⟩,⟨(R u12 Z521 12),(R u34 Z1801 34),(R Z2804 u114 114),(R Z3965 u15 15)⟩,⟨Z937,(R u112 Z2054 112),(R u63 Z3030 63),(R Z4069 u32 32)⟩,⟨Z1248,(R u12 Z2243 12),Z3335,Z1248⟩⟩,⟨⟨(R u65 Z127 65),Z1532,Z2653,Z3839⟩,⟨(R u16 (R u12 Z584 12) 16),Z1875,Z2898,Z3986⟩,⟨(R u82 Z1000 82),Z2102,(R (R Z3119 u123 123) u128 128),Z4099⟩,⟨(R u18 Z1306 18),(R u125 Z2308 125),Z3578,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2697 u114 114),Z3873⟩,⟨Z659,(R u98 Z1937 98),(R u125 Z2943 125),Z4012⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3196,Z4121⟩,⟨Z1367,(R u112 Z2359 112),Z3683,Z1367⟩⟩,⟨⟨(R u1 Z420 1),Z1763,(R Z2749 u119 119),(R Z3945 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,Z2991,Z4049⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2198,(R u63 Z3242 63),Z4155⟩,⟨Z1424,Z2488,Z3739,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u125 Z1491 125),Z2620,Z3813⟩,⟨Z551,(R u98 Z1828 98),(R u63 Z2814 63),(R Z3970 u15 15)⟩,⟨(R u87 Z960 87),Z2067,(R u63 Z3037 63),(R Z4075 u32 32)⟩,⟨Z1265,(R u112 Z2255 112),Z3349,Z1265⟩⟩,⟨⟨Z139,Z1540,Z2671,Z3847⟩,⟨Z638,Z1887,(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨Z1023,(R Z2112 u97 97),(R u127 (R u125 Z3151 125) 127),Z4106⟩,⟨(R u82 Z1325 82),(R u125 Z2312 125),Z3604,(R u82 Z1325 82)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),(R Z2721 u61 61),Z3877⟩,⟨(R Z718 u80 80),(R u98 Z1948 98),(R u125 Z2955 125),Z4034⟩,⟨(R u82 Z1113 82),Z2172,(R Z3201 u61 61),Z4127⟩,⟨Z1381,(R u112 Z2370 112),Z3697,Z1381⟩⟩,⟨⟨(R u65 Z443 65),Z1778,Z2757,(R Z3950 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2009 u111 111) u119 119),Z3001,Z4054⟩,⟨(R u8 Z1198 8),(R (R Z2217 u111 111) u123 123),(R u63 Z3246 63),Z4159⟩,⟨Z1433,Z2513,Z3773,Z1433⟩⟩⟩,⟨⟨⟨Z88,Z1500,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z557,(R u98 Z1839 98),Z2859,(R Z3976 u15 15)⟩,⟨Z967,Z2080,Z3093,Z4079⟩,⟨Z1277,(R Z2273 u76 76),Z3491,Z1277⟩⟩,⟨⟨(R u1 Z213 1),Z1549,Z2681,Z3858⟩,⟨Z648,Z1894,(R Z2911 u128 128),Z3997⟩,⟨(R u87 Z1051 87),(R u34 Z2122 34),(R u127 (R u125 Z3161 125) 127),Z4111⟩,⟨(R u82 Z1332 82),(R u125 Z2322 125),Z3637,(R u82 Z1332 82)⟩⟩,⟨⟨(R u87 Z343 87),(R u34 (R Z1729 u2 2) 34),(R u125 Z2731 125),Z3883⟩,⟨(R Z723 u80 80),Z1970,(R Z2962 u123 123),Z4039⟩,⟨(R u82 Z1120 82),Z2179,Z3220,Z4131⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2396 63),Z3718,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1789,Z2776,(R Z3956 u14 14)⟩,⟨(R u82 Z902 82),(R u8 Z2021 8),(R Z3015 u114 114),Z4060⟩,⟨(R u87 Z1213 87),(R (R Z2222 u111 111) u123 123),(R u63 Z3269 63),Z4163⟩,⟨(R Z1446 u76 76),(R (R Z2539 u97 97) u114 114),Z3787,(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1527,(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R Z561 u76 76),Z1866,Z2881,(R Z3980 u15 15)⟩,⟨(R u18 Z974 18),Z2091,Z3112,Z4091⟩,⟨Z1288,(R Z2297 u61 61),Z3517,Z1288⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1566 63),Z2692,Z3862⟩,⟨Z653,(R u34 Z1906 34),(R Z2933 u61 61),Z4008⟩,⟨(R u87 Z1064 87),(R u98 Z2151 98),(R u127 (R u125 Z3165 125) 127),Z4116⟩,⟨Z1352,Z2337,Z3665,Z1352⟩⟩,⟨⟨(R Z348 u72 72),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2743 125),(R (R Z3940 u14 14) u15 15)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1984,Z2969,Z4045⟩,⟨(R u87 Z1161 87),Z2191,(R u63 Z3234 63),Z4147⟩,⟨Z1403,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3733,Z1403⟩⟩,⟨⟨Z492,(R Z1794 u97 97),Z2793,(R Z3960 u14 14)⟩,⟨(R u82 Z910 82),(R u112 Z2042 112),(R u63 Z3023 63),Z4064⟩,⟨Z1226,Z2231,Z3327,Z4167⟩,⟨(R Z1469 u61 61),(R u34 (R u18 Z2561 18) 34),Z3793,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u125 Z1480 125),Z2615,Z3806⟩,⟨(R u12 Z522 12),(R u34 Z1811 34),(R Z2805 u114 114),(R (R Z3966 u15 15) u32 32)⟩,⟨(R u87 Z948 87),(R Z2060 u72 72),(R u63 Z3031 63),(R Z4071 u32 32)⟩,⟨Z1251,(R u112 Z2250 112),Z3337,Z1251⟩⟩,⟨⟨(R u65 Z128 65),Z1534,Z2654,Z3840⟩,⟨(R u12 Z589 12),Z1880,Z2901,(R Z3987 u32 32)⟩,⟨(R u82 Z1007 82),Z2103,(R (R Z3120 u123 123) u128 128),Z4101⟩,⟨(R u82 Z1316 82),Z2309,Z3579,(R u82 Z1316 82)⟩⟩,⟨⟨Z281,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2699 u114 114),Z3874⟩,⟨Z660,(R u98 Z1942 98),(R u125 Z2944 125),Z4013⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),(R Z3198 u61 61),Z4122⟩,⟨Z1369,(R u112 Z2367 112),Z3684,Z1369⟩⟩,⟨⟨(R u1 Z421 1),Z1764,Z2753,(R (R Z3946 u14 14) u32 32)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z2992,(R Z4050 u32 32)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2200,(R u63 Z3243 63),Z4156⟩,⟨Z1425,Z2499,Z3756,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u125 Z1492 125),Z2623,Z3816⟩,⟨Z554,(R u98 Z1836 98),(R u63 Z2817 63),(R Z3971 u15 15)⟩,⟨(R u87 Z961 87),Z2070,Z3071,(R Z4076 u32 32)⟩,⟨Z1267,Z2257,Z3415,Z1267⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z1541,Z2678,Z3848⟩,⟨Z645,Z1888,(R Z2908 u119 119),Z3994⟩,⟨Z1032,(R Z2114 u97 97),(R u127 (R u125 Z3152 125) 127),Z4108⟩,⟨(R u82 Z1328 82),(R u125 Z2319 125),Z3613,(R u82 Z1328 82)⟩⟩,⟨⟨(R u87 Z340 87),(R u34 (R u1 Z1668 1) 34),(R Z2722 u61 61),Z3880⟩,⟨(R Z719 u80 80),(R u98 Z1949 98),(R u125 Z2956 125),(R Z4035 u32 32)⟩,⟨(R u82 Z1114 82),Z2174,(R u125 Z3209 125),Z4128⟩,⟨(R Z1388 u95 95),(R u112 Z2371 112),Z3703,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1779,Z2762,(R Z3951 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2010 u111 111) u119 119),Z3003,Z4055⟩,⟨(R u8 Z1201 8),(R Z2218 u111 111),(R u63 (R Z3247 u61 61) 63),Z4160⟩,⟨Z1438,Z2525,Z3774,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1507,(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨Z558,Z1852,Z2860,(R Z3977 u15 15)⟩,⟨Z970,Z2083,Z3094,Z4081⟩,⟨Z1282,Z2276,Z3493,Z1282⟩⟩,⟨⟨(R u65 Z221 65),Z1550,Z2682,Z3859⟩,⟨Z650,(R Z1900 u97 97),Z2912,Z3998⟩,⟨(R u87 Z1052 87),(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127),Z4112⟩,⟨Z1341,(R Z2324 u111 111),Z3639,Z1341⟩⟩,⟨⟨Z344,(R u98 Z1735 98),Z2733,Z3884⟩,⟨Z761,Z1979,Z2965,Z4040⟩,⟨Z1126,Z2181,Z3222,Z4132⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3719,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),Z1790,Z2781,(R Z3957 u14 14)⟩,⟨(R u82 Z903 82),(R u8 Z2027 8),(R Z3016 u114 114),Z4061⟩,⟨(R u87 Z1215 87),Z2223,Z3317,Z4164⟩,⟨Z1447,(R u34 (R u18 Z2551 18) 34),Z3789,Z1447⟩⟩⟩,⟨⟨⟨Z113,Z1528,(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R Z562 u76 76),Z1867,Z2883,Z3983⟩,⟨(R u18 Z985 18),Z2093,Z3113,Z4093⟩,⟨(R u18 Z1293 18),(R Z2299 u61 61),Z3572,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1643,Z2693,Z3863⟩,⟨Z656,(R u34 Z1917 34),(R Z2934 u61 61),Z4009⟩,⟨(R u87 Z1065 87),(R u98 Z2154 98),(R u127 (R u125 Z3166 125) 127),Z4118⟩,⟨Z1363,(R u112 Z2356 112),Z3670,Z1363⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z1746,(R u125 Z2744 125),(R Z3941 u14 14)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1985,Z2972,Z4046⟩,⟨(R u87 Z1167 87),Z2193,(R u63 Z3235 63),Z4149⟩,⟨(R u12 Z1404 12),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3735,(R u12 Z1404 12)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z1795 u97 97),Z2794,(R Z3961 u15 15)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2043,(R u63 Z3024 63),(R Z4065 u32 32)⟩,⟨(R Z1234 u72 72),(R u12 Z2232 12),Z3328,(R Z1234 u72 72)⟩,⟨(R Z1470 u61 61),Z2594,Z3800,(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z1482 125),Z2616,Z3808⟩,⟨Z532,(R u98 Z1826 98),(R u63 Z2808 63),(R Z3967 u15 15)⟩,⟨(R u87 Z950 87),Z2064,(R u63 Z3035 63),(R Z4073 u32 32)⟩,⟨Z1262,Z2252,Z3339,Z1262⟩⟩,⟨⟨(R u65 Z129 65),Z1538,Z2664,Z3841⟩,⟨Z618,Z1881,Z2904,(R Z3988 u32 32)⟩,⟨(R u82 Z1009 82),Z2106,(R Z3121 u123 123),Z4103⟩,⟨(R u82 Z1319 82),(R u125 Z2310 125),Z3589,(R u82 Z1319 82)⟩⟩,⟨⟨Z282,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2700,Z3875⟩,⟨Z669,(R u98 Z1943 98),Z2946,Z4014⟩,⟨(R u82 Z1107 82),Z2170,(R Z3199 u61 61),Z4123⟩,⟨Z1370,(R u112 Z2368 112),Z3686,Z1370⟩⟩,⟨⟨(R u65 Z434 65),Z1770,Z2755,(R Z3947 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2006 u111 111),Z2994,Z4051⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2205,(R u63 Z3244 63),Z4157⟩,⟨Z1427,Z2511,Z3763,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u125 Z1493 125),Z2630,Z3823⟩,⟨Z555,(R u98 Z1837 98),(R u63 Z2820 63),(R Z3973 u15 15)⟩,⟨(R u87 Z962 87),Z2076,Z3086,(R Z4077 u32 32)⟩,⟨Z1273,(R u112 Z2261 112),Z3439,Z1273⟩⟩,⟨⟨(R u12 Z161 12),Z1542,Z2679,Z3849⟩,⟨Z646,Z1892,(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨Z1043,(R Z2115 u97 97),(R u127 (R u125 Z3153 125) 127),Z4109⟩,⟨(R u82 Z1329 82),Z2320,Z3620,(R u82 Z1329 82)⟩⟩,⟨⟨Z341,(R u34 (R u1 Z1669 1) 34),(R Z2724 u61 61),Z3881⟩,⟨(R Z720 u80 80),Z1958,(R u125 Z2957 125),Z4036⟩,⟨(R u82 Z1115 82),Z2175,(R u125 Z3211 125),Z4129⟩,⟨(R (R Z1389 u95 95) u123 123),Z2380,Z3704,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1780,Z2767,(R Z3953 u14 14)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3004,Z4057⟩,⟨(R u87 Z1210 87),(R (R Z2219 u111 111) u123 123),(R u63 Z3265 63),Z4161⟩,⟨(R Z1441 u76 76),(R (R Z2537 u97 97) u114 114),Z3784,(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1509,(R Z2643 u119 119),Z3829⟩,⟨(R Z559 u76 76),Z1854,Z2871,(R Z3978 u15 15)⟩,⟨(R u18 Z971 18),Z2086,Z3096,Z4083⟩,⟨Z1285,Z2277,Z3495,Z1285⟩⟩,⟨⟨(R u65 Z225 65),Z1551,Z2690,Z3860⟩,⟨Z651,(R Z1903 u97 97),Z2920,Z4005⟩,⟨(R u87 Z1053 87),(R u98 Z2145 98),(R u127 (R u125 Z3163 125) 127),Z4113⟩,⟨Z1344,Z2329,Z3641,Z1344⟩⟩,⟨⟨(R u87 Z345 87),(R u98 Z1736 98),(R u125 Z2735 125),Z3885⟩,⟨(R (R Z772 u80 80) u111 111),Z1982,Z2966,Z4042⟩,⟨(R u87 Z1156 87),Z2183,(R Z3229 u128 128),Z4141⟩,⟨Z1394,(R u112 Z2472 112),Z3721,Z1394⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z1791,Z2782,(R Z3958 u14 14)⟩,⟨(R u82 Z906 82),(R u112 Z2039 112),(R Z3017 u114 114),Z4062⟩,⟨(R u87 Z1217 87),Z2226,Z3318,Z4165⟩,⟨Z1455,(R u34 (R u18 Z2557 18) 34),Z3791,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,Z2647,Z3835⟩,⟨(R Z563 u76 76),Z1868,Z2884,Z3984⟩,⟨(R u82 Z997 82),Z2094,Z3117,Z4095⟩,⟨(R u18 Z1299 18),(R Z2300 u61 61),Z3574,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1653 u80 80) u95 95),(R Z2695 u114 114),Z3864⟩,⟨Z657,(R u98 Z1932 98),(R Z2935 u61 61),Z4010⟩,⟨Z1074,(R u98 Z2157 98),(R u125 Z3175 125),Z4119⟩,⟨Z1364,(R u112 Z2357 112),Z3680,Z1364⟩⟩,⟨⟨Z406,Z1751,Z2745,(R Z3942 u14 14)⟩,⟨(R (R Z776 u95 95) u111 111),Z1988,Z2977,Z4047⟩,⟨(R (R u87 Z1176 87) u95 95),Z2195,(R u63 Z3236 63),Z4153⟩,⟨(R u12 Z1414 12),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3737,(R u12 Z1414 12)⟩⟩,⟨⟨Z512,(R Z1796 u97 97),Z2795,(R Z3962 u15 15)⟩,⟨Z917,(R u112 Z2045 112),(R u63 Z3025 63),(R Z4067 u32 32)⟩,⟨Z1235,(R u12 Z2233 12),Z3331,Z1235⟩,⟨(R Z1471 u61 61),Z2597,Z3801,(R Z1471 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
