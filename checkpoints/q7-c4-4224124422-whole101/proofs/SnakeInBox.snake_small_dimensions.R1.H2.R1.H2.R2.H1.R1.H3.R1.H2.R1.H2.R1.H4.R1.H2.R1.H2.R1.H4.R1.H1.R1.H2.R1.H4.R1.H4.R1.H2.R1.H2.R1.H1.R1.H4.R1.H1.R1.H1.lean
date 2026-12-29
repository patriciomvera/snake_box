import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094009387) (lf 133605092909203) (lf 3260741)) (node (lf 5570224147) (lf 12416622741) (lf 53332555767837) (lf 136349106503696)) (node (lf 87421711769747) (lf 106115557138589) (lf 139104127393965) (lf 16241279011)) (node (lf 123708011454623) (lf 15638012103) (lf 8389369917) (lf 133054732320846))) (node (node (lf 13355786375) (lf 1450033) (lf 1761367) (lf 3539287)) (node (lf 86321931657363) (lf 1515577) (lf 16242204834) (lf 138548666662936)) (node (lf 33537051025429) (lf 1499311) (lf 1990771) (lf 136351119769646)) (node (lf 417827) (lf 13758980237) (lf 3449251) (lf 136354475212896))) (node (node (lf 13624254603) (lf 132503030833297) (lf 66526426882121) (lf 3441009)) (node (lf 87421443301511) (lf 106115288703129) (lf 127558852591782) (lf 95668115193886)) (node (lf 1302559) (lf 11953940565911115726914) (lf 136905641320629) (lf 12482797626)) (node (lf 56628540203047) (lf 53331750395921) (lf 3195173) (lf 133057014022256))) (node (node (lf 5301985297) (lf 133603213598867) (lf 136903762026649) (lf 3416479)) (node (lf 119307280507029) (lf 12550824091) (lf 132506789159081) (lf 12214255651)) (node (lf 18143888220177) (lf 118211393151111) (lf 136905641238713) (lf 126456722931776)) (node (lf 11879653543) (lf 132505178579089) (lf 3424567) (lf 11879653543)))) (node (node (node (lf 1335431) (lf 15906218155) (lf 7852433491) (lf 3211591)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 1843297) (lf 95667712540696)) (node (lf 10537361555) (lf 139101174472861) (lf 1657386792527921232) (lf 16912449571)) (node (lf 106113677893777) (lf 15638143177) (lf 16980541628) (lf 14362124374))) (node (node (lf 891803995751907463) (lf 62126769446959) (lf 1540278906820018198) (lf 3440993)) (node (lf 1237015) (lf 66524816023607) (lf 958565) (lf 100066027552796)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 134706483585203) (lf 12214362166)) (node (lf 1466531) (lf 1695823) (lf 3424537) (lf 16241279077))) (node (node (lf 86321394720907) (lf 132504104607889) (lf 66526963769369) (lf 3539313)) (node (lf 118207768879239) (lf 136902151184553) (lf 62129454243913) (lf 10603749406)) (node (lf 87971601793174) (lf 14228750536) (lf 139104933028021) (lf 12483076154)) (node (lf 127004935774343) (lf 101553901283135817486237712) (lf 3211559) (lf 138554706460786))) (node (node (lf 97316510998665) (lf 3825639475) (lf 136903761928345) (lf 86871082516496)) (node (lf 119309428007061) (lf 35738222026781) (lf 1080992019110232232) (lf 12885426211)) (node (lf 53328528777233) (lf 1035941177416278150) (lf 1121530463204868280) (lf 136352327729216)) (node (lf 11879653513) (lf 132506252353681) (lf 3277117) (lf 11879653513)))) (node (node (node (lf 89070240874630) (lf 15906349229) (lf 7852433429) (lf 3211601)) (node (lf 10403111059) (lf 1396146674501730326) (lf 15101264080) (lf 113259898847256)) (node (lf 10671579283) (lf 9298023808194401697964) (lf 132507057856721) (lf 105564793733166)) (node (lf 123705863905425) (lf 13758980235) (lf 3162371) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 62126769446953) (lf 972895731106496662) (lf 3539297)) (node (lf 47832447000599) (lf 66524816023593) (lf 1612345848116297766) (lf 123155772080156)) (node (lf 103914386186381) (lf 12953559225) (lf 134156727763122) (lf 12214640694)) (node (lf 1384611) (lf 13960339658) (lf 3391773) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 8855301943827497320592) (lf 123709622509769) (lf 3252619)) (node (lf 118209782145159) (lf 9150449853405433594024) (lf 136905372803303) (lf 10604027934)) (node (lf 35736342749213) (lf 98530627489893313900199942) (lf 1117027414004367540) (lf 133053390143546)) (node (lf 6715398561535624495238) (lf 123709085573321) (lf 3440943) (lf 6715398561535624495238))) (node (node (lf 936836693155217544) (lf 4094074901) (lf 9150562459341049888920) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 7181459531) (lf 14362001443)) (node (lf 53330676293657) (lf 7047028807) (lf 1024107) (lf 16241279043)) (node (lf 8560118009301034123400) (lf 1728595) (lf 3440961) (lf 8560118009301034123400)))) (node (node (node (lf 581639) (lf 3288719399) (lf 16443449557) (lf 3359063)) (node (lf 14161240211) (lf 12282388647) (lf 123709555343520) (lf 10201415704)) (node (lf 12550627475) (lf 1581215) (lf 132506990739632) (lf 126455514972206)) (node (lf 8265006124671624773784) (lf 6241787981) (lf 3285391) (lf 126458870415456))) (node (node (lf 1138699) (lf 106114751783081) (lf 1777753) (lf 3457383)) (node (lf 47832447049751) (lf 106115288719513) (lf 127008828350631) (lf 136349911810076)) (node (lf 720662262378037388) (lf 581699) (lf 66528305913909) (lf 133053121708086)) (node (lf 1482921) (lf 62128917192783) (lf 3473695) (lf 16107044970))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 119311441666201) (lf 3506553)) (node (lf 84628054252200188107210772) (lf 3959840795) (lf 136904835915945) (lf 133051511095326)) (node (lf 53328528793625) (lf 113812943986823) (lf 1693419988130267192) (lf 113262583201856)) (node (lf 3288670247) (lf 123709085573265) (lf 3277107) (lf 3288670247))) (node (node (lf 7674638256168252833928) (lf 12685058227) (lf 1720522) (lf 123154966773776)) (node (lf 17044376608787) (lf 139100906021045) (lf 62129722712109) (lf 868387)) (node (lf 123705863954589) (lf 7047159881) (lf 876603) (lf 13825253454)) (node (lf 102815948431499) (lf 16309199059) (lf 3547567) (lf 102815948431499))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315234859) (lf 16309182611) (lf 3293509)) (node (lf 3422773267) (lf 12685058197) (lf 53332555702301) (lf 138548129792016)) (node (lf 87421711769739) (lf 139101174472885) (lf 131957301805228) (lf 16241680498)) (node (lf 88521223381137) (lf 14564335817) (lf 139104664527037) (lf 136353267253326))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1540279456911474758) (lf 3244381)) (node (lf 99516339658901) (lf 35737953558581) (lf 827491) (lf 86871887822876)) (node (lf 51129237069845) (lf 1499295) (lf 7852679251) (lf 138550143057966)) (node (lf 811043) (lf 15906513101) (lf 3482023) (lf 138553498501216))) (node (node (lf 13624369291) (lf 106114751733905) (lf 66526426882073) (lf 3457393)) (node (lf 100615985504407) (lf 136902151184565) (lf 127008761233574) (lf 100066161770526)) (node (lf 1288047087694594070) (lf 1679561) (lf 139104664576213) (lf 113262180548666)) (node (lf 88859811084653856798556166) (lf 62128917192777) (lf 3260709) (lf 136355548954736))) (node (node (lf 3154370571) (lf 6863008549520194945170) (lf 136904298930377) (lf 3383707)) (node (lf 119307817394327) (lf 846779546229620890) (lf 136904835670185) (lf 12215148598)) (node (lf 35736342732825) (lf 127007486173319) (lf 136905574121688) (lf 12885770304)) (node (lf 12416524455) (lf 132506252353737) (lf 3473719) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 7852466261) (lf 3293511)) (node (lf 10403094675) (lf 1499191) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 10537361547) (lf 139100905971869) (lf 1657386792527921200) (lf 16912769148)) (node (lf 123705863938193) (lf 14564270217) (lf 16980476092) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 119311441748167) (lf 3473761)) (node (lf 17044108140563) (lf 66524279136297) (lf 1892455) (lf 102265050841116)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 133605898215603) (lf 113261912113206)) (node (lf 1859747) (lf 1504246261309063238) (lf 3490073) (lf 16643981413))) (node (node (lf 95118293049483) (lf 7084346957107568115856) (lf 123709622509781) (lf 3277173)) (node (lf 118208171532435) (lf 136902151184537) (lf 66528037642313) (lf 113260301500446)) (node (lf 1318945) (lf 1630279) (lf 139104664330421) (lf 126456320278586)) (node (lf 100617059360903) (lf 123709085573325) (lf 3326247) (lf 138555109113976))) (node (node (lf 114910844559501) (lf 4094074931) (lf 9150593986187843240136) (lf 10939924496)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 1117020816129196200) (lf 12886237248)) (node (lf 53330676293661) (lf 1035945575462789254) (lf 136904768684216) (lf 138551351017536)) (node (lf 15637815465) (lf 8855446076609906966728) (lf 3350935) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 15906218125) (lf 14564368595) (lf 3162451)) (node (lf 12013723795) (lf 1396146124410372118) (lf 123709555343520) (lf 117657945423896)) (node (lf 102815008776331) (lf 1581243) (lf 132507057856689) (lf 113261375242286)) (node (lf 123708011454617) (lf 13893197963) (lf 3187075) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 118761685926038) (lf 3309923)) (node (lf 30238650327059) (lf 66524816023577) (lf 1612345298024710182) (lf 10469851164)) (node (lf 103914654638229) (lf 12953559217) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 1417379) (lf 13960339654) (lf 3359007) (lf 133056342933606))) (node (node (lf 112711552966797) (lf 8855301943827497287824) (lf 136904298930391) (lf 3375481)) (node (lf 6715326495144419672198) (lf 1531963) (lf 132506789404873) (lf 126454441230366)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 1135043461982617780) (lf 136351925076026)) (node (lf 8486322024707362447522) (lf 132505178595529) (lf 3457327) (lf 8486322024707362447522))) (node (node (lf 936845489248239752) (lf 7852236853) (lf 9150593986187843141784) (lf 105562780467216)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 7181459499) (lf 14362632278)) (node (lf 53330676293649) (lf 4899528713) (lf 1024059) (lf 16912449603)) (node (lf 58827026571307) (lf 12470512450370236071954) (lf 3473729) (lf 58827026571307)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 14564368533) (lf 3424599)) (node (lf 14161436819) (lf 12282388631) (lf 1859683) (lf 131951596797976)) (node (lf 12550627467) (lf 1532087) (lf 132506990543024) (lf 11677810734)) (node (lf 8265006124671624773776) (lf 5436448781) (lf 3293443) (lf 15033253984))) (node (node (lf 221195) (lf 97318524493969) (lf 53332287348809) (lf 3211625)) (node (lf 47832446984199) (lf 101717107875993) (lf 127558852821190) (lf 138548935098396)) (node (lf 846764701413228692) (lf 680003) (lf 112434676543674628493180980) (lf 136351656640566)) (node (lf 1482925) (lf 53331750412305) (lf 3490079) (lf 16241279082))) (node (node (lf 2080514055) (lf 133603213615283) (lf 136903762043033) (lf 3539321)) (node (lf 84628054252200188107210760) (lf 12685107379) (lf 128108608430249) (lf 136350046027806)) (node (lf 35736342749201) (lf 127008023060679) (lf 1693419988130136120) (lf 117660629778496)) (node (lf 3288670217) (lf 132505178595473) (lf 3309875) (lf 3288670217))) (node (node (lf 1204243) (lf 12148170901) (lf 1720474) (lf 9664544784)) (node (lf 17044376608779) (lf 103916399599773) (lf 139104396091597) (lf 1335402)) (node (lf 88521357598865) (lf 7047028745) (lf 2072701) (lf 126457662455886)) (node (lf 783720904639398026) (lf 14295916691) (lf 3178821) (lf 783720904639398026))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 1089988771796639890) (lf 3342661)) (node (lf 5570256915) (lf 16443220149) (lf 68725987057693) (lf 85772107743256)) (node (lf 10671595675) (lf 106115557073053) (lf 138554371571884) (lf 16643981347)) (node (lf 106113677893785) (lf 15638077641) (lf 16980541676) (lf 138552290541646))) (node (node (lf 13355901063) (lf 35737416622121) (lf 1540279456911474710) (lf 3318163)) (node (lf 117108525703317) (lf 35737953558569) (lf 860261) (lf 10940022812)) (node (lf 51131384569877) (lf 1433759) (lf 7852679219) (lf 102266795671606)) (node (lf 1368227) (lf 14027432077) (lf 3514795) (lf 868453))) (node (node (lf 13624500363) (lf 132504104607913) (lf 66526963769429) (lf 3482023)) (node (lf 118208171548823) (lf 136901614280857) (lf 1908841) (lf 102265185058846)) (node (lf 10805829787) (lf 1745097) (lf 139104664576181) (lf 117660227125306)) (node (lf 96218610196615) (lf 53331750363153) (lf 3309861) (lf 138554572243056))) (node (node (lf 3154370567) (lf 8929043885775664726162) (lf 123709622395033) (lf 83572547584016)) (node (lf 101715094462601) (lf 1548349) (lf 1117024664621465800) (lf 12482723875)) (node (lf 53328528777241) (lf 127008023044231) (lf 136905574121656) (lf 131954281152576)) (node (lf 15637749927) (lf 123709085524113) (lf 3506487) (lf 15637749927)))) (node (node (node (lf 1335435) (lf 11879686285) (lf 5973385237) (lf 3342663)) (node (lf 12013707411) (lf 1396146674501828646) (lf 1585320401323032608) (lf 102264782405656)) (node (lf 12550643867) (lf 139100905906333) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 139104597409980) (lf 14362165334))) (node (node (lf 110510650499207) (lf 62126769446957) (lf 119311441649815) (lf 3490145)) (node (lf 30238650343447) (lf 66524279136281) (lf 57731273252903) (lf 105563585773596)) (node (lf 86322065875085) (lf 1441187618913386528) (lf 134156727894226) (lf 117659958689846)) (node (lf 434211) (lf 114363102478534) (lf 3522841) (lf 16912449637))) (node (node (lf 112710479093899) (lf 8855301943827497320616) (lf 136903762043093) (lf 3309941)) (node (lf 118209782145171) (lf 136901614182553) (lf 108807456308923179341512744) (lf 117658348077086)) (node (lf 18144022470681) (lf 56630687899719) (lf 1135043461982863572) (lf 12483117114)) (node (lf 127005875364007) (lf 132505178595533) (lf 3162411) (lf 127005875364007))) (node (node (lf 114910844690577) (lf 7852171315) (lf 8265118743802991411352) (lf 95667175669776)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 1117024664621220008) (lf 13825064995)) (node (lf 35736342700049) (lf 1646665) (lf 1121530463204868280) (lf 14362001475)) (node (lf 15637881001) (lf 8265082710607389065360) (lf 3375425) (lf 15637881001)))) (node (node (node (lf 73735) (lf 8707709976289488486540) (lf 16443416787) (lf 3277139)) (node (lf 14161207443) (lf 12416639155) (lf 15101264032) (lf 123155503644696)) (node (lf 10671579275) (lf 1581239) (lf 132507057660081) (lf 117659421818926)) (node (lf 123708011454609) (lf 113263389532298) (lf 3195139) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 118761685827734) (lf 3359079)) (node (lf 47832446984211) (lf 101717107974297) (lf 128108608643271) (lf 131951865233436)) (node (lf 103914386137229) (lf 12953526449) (lf 133605831098546) (lf 12214681654)) (node (lf 1482915) (lf 13893189830) (lf 3408159) (lf 136354877866086))) (node (node (lf 918820095555379338) (lf 1466419) (lf 123709622509721) (lf 3424633)) (node (lf 7896026205551422750854) (lf 4094124083) (lf 132506789404841) (lf 10604068894)) (node (lf 18144022437905) (lf 118211393167559) (lf 2039929) (lf 138550948364346)) (node (lf 8486285992611741450374) (lf 114912858284177) (lf 3506479) (lf 8486285992611741450374))) (node (node (lf 936845490254913676) (lf 7852171285) (lf 9150593986187708924056) (lf 113259361976336)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 1941613) (lf 15033172003)) (node (lf 88521357631641) (lf 5973352521) (lf 942187) (lf 117661569302606)) (node (lf 58827026554891) (lf 14430150867) (lf 3506497) (lf 58827026554891)))) (node (node (node (lf 10134560903) (lf 11879702695) (lf 16443416725) (lf 3473751)) (node (lf 29139004497941) (lf 12282290327) (lf 106994141370980030466244642) (lf 133051108442136)) (node (lf 6862900449933387776138) (lf 1532079) (lf 132506722107568) (lf 131953073193006)) (node (lf 319523) (lf 14027432139) (lf 3326211) (lf 131956428636256))) (node (node (lf 352267) (lf 106114751766673) (lf 66526963769431) (lf 3342697)) (node (lf 87421443301523) (lf 136901614297257) (lf 127558852821158) (lf 10603487262)) (node (lf 846764701413228684) (lf 811075) (lf 139104933028083) (lf 138550679928886)) (node (lf 98967590600866) (lf 62127843434513) (lf 3522847) (lf 16643981418))) (node (node (lf 3154370577) (lf 133603213631667) (lf 136904298930389) (lf 3187075)) (node (lf 84122774184073) (lf 12685107355) (lf 136905372803273) (lf 138549069316126)) (node (lf 53328528793617) (lf 118210990497927) (lf 1693419987324829752) (lf 123158187999296)) (node (lf 7046832169) (lf 132506252353741) (lf 3326259) (lf 7046832169))) (node (node (lf 1812111379) (lf 16443154611) (lf 1654938) (lf 131951059927056)) (node (lf 32437673631771) (lf 139100906021037) (lf 139104396091565) (lf 16107044899)) (node (lf 123705863954585) (lf 14027399367) (lf 8389566557) (lf 13825294414)) (node (lf 837765199679471754) (lf 16309215443) (lf 3195205) (lf 837765199679471754))))) (node (node (node (node (lf 1204359) (lf 7315365933) (lf 6241820755) (lf 3162439)) (node (lf 5570453523) (lf 16443154581) (lf 12839492372788570325020) (lf 86871619387416)) (node (lf 102814874558611) (lf 139101174472877) (lf 1974385) (lf 16644333688)) (node (lf 123705863938201) (lf 14027399305) (lf 139104597409980) (lf 123159664394326))) (node (node (lf 13356032135) (lf 35737416622097) (lf 1540279456911376406) (lf 3375457)) (node (lf 954862087519248530) (lf 35737953558553) (lf 893029) (lf 95667980976156)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 134706483716307) (lf 105565330604086)) (node (lf 1400995) (lf 15906480269) (lf 3547567) (lf 16107044965))) (node (node (lf 1155085) (lf 132503030800529) (lf 66526963769417) (lf 3506545)) (node (lf 100615582834823) (lf 106115288604825) (lf 66528037642343) (lf 105563719991326)) (node (lf 10671579287) (lf 1745101) (lf 139104933028053) (lf 123157785346106)) (node (lf 100616656707719) (lf 62128917192721) (lf 3326245) (lf 136355683172466))) (node (node (lf 5301985311) (lf 8929061901273685835922) (lf 136904298930329) (lf 85771570872336)) (node (lf 101715094446217) (lf 35738222026805) (lf 1117024664621465768) (lf 12483584058)) (node (lf 35736342732817) (lf 963883583378350214) (lf 136905573990584) (lf 133053792796736)) (node (lf 12416589993) (lf 132505178546321) (lf 3522871) (lf 12416589993)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 7852499029) (lf 3457359)) (node (lf 14161191059) (lf 1396146674501828630) (lf 1585320401054597152) (lf 105563317338136)) (node (lf 102815008776339) (lf 7084401006900703232156) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 106113677861009) (lf 13893214411) (lf 139104597409980) (lf 131955757547606))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 118761685926086) (lf 3514795)) (node (lf 47830836387863) (lf 66524816023605) (lf 1612345848116297798) (lf 117658213859356)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 134156727894194) (lf 123157516910646)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3244315) (lf 15435907174))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 119311441764505) (lf 3342709)) (node (lf 118208171532423) (lf 7084382990303170461848) (lf 108807751456828358694338600) (lf 123155906297886)) (node (lf 18144022470673) (lf 56630687948871) (lf 1135043461982863540) (lf 131953878499386)) (node (lf 127005875298439) (lf 114912858316945) (lf 3359023) (lf 127005875298439))) (node (node (lf 792721505079361672) (lf 7852204085) (lf 9150593986187843240088) (lf 100065222246416)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 7315742763) (lf 13825761358)) (node (lf 53328528744465) (lf 5436416071) (lf 1024115) (lf 868419)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 3408193) (lf 15637749897)))) (node (node (node (lf 319495) (lf 1433647) (lf 14295916693) (lf 3342675)) (node (lf 12013756563) (lf 12416639143) (lf 15101198496) (lf 126454038577176)) (node (lf 12550660251) (lf 1581231) (lf 132506990739664) (lf 123156980039726)) (node (lf 7084274890716363292816) (lf 1679437) (lf 3227907) (lf 15033213024))) (node (node (lf 900812294115631238) (lf 97318524526737) (lf 118211594469526) (lf 3424615)) (node (lf 30238650327047) (lf 136901614297269) (lf 128108608643239) (lf 133051376877596)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 2007157) (lf 131953610063926)) (node (lf 1417385) (lf 1712209) (lf 3440927) (lf 138553901154406))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3449251)) (node (lf 1253401) (lf 4094124059) (lf 136904835915977) (lf 131951999451166)) (node (lf 35736342749209) (lf 127007486189767) (lf 1693419988130267224) (lf 12885450816)) (node (lf 1384489) (lf 132506252353743) (lf 3162419) (lf 1384489))) (node (node (lf 936845490254913672) (lf 12416622771) (lf 14161633435) (lf 117657408552976)) (node (lf 1269787) (lf 103916399665309) (lf 68727060930667) (lf 15033720928)) (node (lf 88521357631633) (lf 7047094345) (lf 942139) (lf 123159127523406)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3522881) (lf 90068884532266470469812234)))) (node (node (node (lf 11208302727) (lf 96768768688294) (lf 1098997070630109332) (lf 3490135)) (node (lf 46731190542357) (lf 828762948696850582) (lf 15436898466) (lf 136349643374616)) (node (lf 1286173) (lf 1532063) (lf 1085497268139327664) (lf 133052584837166)) (node (lf 352291) (lf 15906480331) (lf 3350935) (lf 133055940280416))) (node (node (lf 10403029131) (lf 132504104607917) (lf 53332287348761) (lf 3285391)) (node (lf 118207768879251) (lf 136901614297241) (lf 1044962122311188646) (lf 10940039198)) (node (lf 846764701413179532) (lf 696393) (lf 136905641320661) (lf 105565599039546)) (node (lf 1368103) (lf 62128917192781) (lf 3178789) (lf 16912449642))) (node (node (lf 5301854225) (lf 133602945163411) (lf 123709622493337) (lf 3219847)) (node (lf 101715094462613) (lf 103916399648923) (lf 136905372803241) (lf 11678277678)) (node (lf 53330676293663) (lf 127008023109831) (lf 136905641238745) (lf 12885729344)) (node (lf 7046897705) (lf 123709085556881) (lf 3359031) (lf 7046897705))) (node (node (lf 3422724115) (lf 12685090997) (lf 14094516378) (lf 133050571571216)) (node (lf 10404224881745549475850) (lf 139100906021021) (lf 132507057627309) (lf 16107462768)) (node (lf 123705863954577) (lf 14564270279) (lf 8389566525) (lf 131955220676686)) (node (lf 1417261) (lf 14430134419) (lf 3227973) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c423e6c3fd085d 0x19ca3e7c22b0466 0x1f3e3e7866d0452 0xd221d5c3b90755) (w 0xdf41d847d18706 0x198c31a47d3876a 0x16ce33185b28c6b 0x17b23eac1430bda)) (q (w 0x169c2fb47d78cc6 0x1f6632b86548bef 0xcbc2ac87db8be2 0x195432b86408fbb) (w 0x156c2d3865a8c83 0x11641a447df8b7a 0x1f8633185ce88b3 0x18a23f1c5b30ca5))) (q (q (w 0x123c3f2c6550cae 0x57c24747e78ab6 0x1fae26385568fd3 0x194a3f6c5b30c4d) (w 0x19542ad47ef8cc6 0x168c31c46558b42 0x173e3eb85ce8c73 0x13b23ebc7ef0bbd)) (q (w 0xe743e847ef83ca 0xd223f8c3b30fa3 0xa23f9c3cf07aa 0x169c2de47f5870e) (w 0x16f60e0821a8b4f 0xcba3fbc3b70765 0x32421a47f98452 0x1fc63f883b48ff7)))) (q (q (q (w 0x1ff60af815b0cf1 0x1ffe0d482610021 0xa322ebc65d0bad 0x190428548018552) (w 0x9dc13148038aba 0x125c20987d0900b 0x201e23e847b092a 0x15aa0e6c1cd0979)) (q (w 0x14f4298480988b6 0x203626e85629017 0x203e18c83170d81 0x18b2408c2bb01d5) (w 0x20562fa88138c5e 0x19143074817891a 0x16862d085e08c1f 0x422f0c7ed0919))) (q (q (w 0x1bac00846458e16 0x1bde37b80108dd7 0xeb2373c6e70021 0xf2c24b481986be) (w 0x1254232845f0692 0x20761c7847c9037 0xcb222cc44f08b1 0x168c2e9481f902a)) (q (w 0x20861e583488ba7 0x156a2efc6630bbd 0x177c2f648238fb6 0x1792413c291104b) (w 0x16ec14888298b4a 0x186e32b861a9057 0x20be213882d8b6e 0x194c30cc6630c31))))) (q (q (q (q (w 0x20c62d085b68cc7 0x1e4a371c6e30021 0x20ce3ad872d0552 0x1cbc396843d0e75) (w 0x20de30c8626906b 0x159a2d2c5a50b75 0xaa43d045bb88b6 0x1caa41cc72f0eba)) (q (w 0x16642ec483b9036 0x6f22ccc5c304ae 0x17ec1a046f38de6 0x1c2e38581bc907b) (w 0x167e0d7859f0b8d 0x159a2e3c39308f9 0x14f4297483f8a7a 0x1edc26887c49083))) (q (q (w 0x211629e85629087 0x1302423c4fb0a35 0xe4c23c484989aa 0x1acc17787be9097) (w 0x1b7e36f8010909b 0x29a377c6ef0021 0x6940ea427b84f6 0x7840f2851c83ab)) (q (w 0xe0c1c4851c909f 0x214e2d1864290a3 0x215638a843d0e41 0xeca42bc3630765) (w 0xfd4218485986c2 0x6dc0dd82d090b7 0x217e0f181d290bb 0xd22430c3610051)))) (q (q (q (w 0x7b41c6486387ea 0x16fc32e859090cb 0x7d4433c1af0006 0x11242ad41f583e6) (w 0x21ae20d80a690d3 0x1d8a1c5c38b006d 0xa436c7bd0552 0xdaa2c8c5930b22)) (q (w 0x941d9436b86fa 0x21be08886f68b27 0x21c614887d70ab9 0xdae1da836b0761) (w 0x1a7a439c2e50655 0x74a43ac2a70552 0xaa438841d3834a 0x45c23d48778e1a))) (q (q (w 0x21ee1c783b490f3 0x156a43ec3d30691 0xab4434487f855a 0x2206154832e90d3) (w 0x17ca441c4c70ab9 0x14dc2c245a38b46 0x7840f48860910b 0x168e2d18642910f)) (q (w 0x14dc321c2e50b11 0x222e15486c69113 0xa3a446c4190aa1 0x2246195888f904a) (w 0x1622449c4f51109 0x46423d48958a6e 0x162c1428584912f 0x226e20a84049133)))))) (q (q (q (q (q (w 0xeca44ec24300dd 0x1454281489f87a6 0x184e32e86128a2b 0x14dc2ad45fb8bf6) (w 0x228e1eb84909143 0x229638e82270cf9 0x2292453c2170452 0xab43b448a58f9e)) (q (w 0x22ae1ab83b29153 0x18da456c3550869 0xd7c1da46378cae 0x8c0138436915f) (w 0x22ce01383ae9163 0x13aa1d6c3550759 0x22d628b851b03d6 0xd2245bc4190691))) (q (q (w 0x10da45cc44b08a2 0x118c1a448bb86c2 0x22fe221855a917b 0x94612981b704a1) (w 0xb3a129c38f075d 0x10c1d848c183ce 0x9de13b82ce9187 0x158c2b381ed09d1)) (q (w 0x23161bf83b289d3 0x4da410c3d11041 0x42463c04b060a 0xf8c1a441b18362) (w 0x232e1c283489193 0x125224dc49b0a5d 0x1612466c4970706 0x207c24548cf8832)))) (q (q (q (w 0x23461e3848e903f 0x10ca469c62f0c8d 0x11643fd48d587fa 0x235e1fc847a8ff7) (w 0x158a46cc43f0915 0x159a46dc4e308ae 0x10ca46ec56303da 0x19ba46fc43706fe)) (q (w 0x238e38688e180ba 0x14942ccc599035d 0x20b421248e584da 0xff423c48e78286) (w 0x25c16f811c91d3 0x23b6057814291d7 0x6560ca83df092d 0x11ec23c80430729))) (q (q (w 0x23c6177832a91df 0x23ce13e85290aa1 0xfba47ac8230655 0xd1424884950316) (w 0x134428e48f7868e 0x20de41b848e91f3 0x23ee232845f0691 0x157411084c50a39)) (q (w 0x22f247ec2b3065e 0xf7446448bd88ba 0x1fb63f6848e9193 0x23fe332814f0d09) (w 0x18b2480c35f086d 0xf0c284462d91a6 0x20a430f44c98992 0x234e418828e9053))))) (q (q (q (q (w 0x50a3f6c7ed0285 0x240e05c882f905e 0x3aa302c6050681 0x203c38849058056) (w 0x241e0c9881a901f 0x158a484c3d70761 0x18bc30f490b8a22 0x24360c884988c3f)) (q (w 0x1b02487c05f0d81 0x17e42f34911863e 0x244e47e87108bcf 0x245621780250865) (w 0xda648a8369085d 0x143248bc2bd0ad5 0x114c24849198772 0x24761cf84789237))) (q (q (w 0xec248fc17d0d81 0x2e40a149218746 0x24961d184909247 0x247e02f891f0d11) (w 0x14ec30186250c99 0x78c2b549278682 0xd02494c4d9097a 0xd8c26145ff8bfe)) (q (w 0x12ec3f784c29257 0x24b626885628fdf 0x21dc15681930d11 0x14f42c2492f8e1a) (w 0x24ce05786889263 0x154a301c6030681 0x24d6296853504fa 0xd0249bc7e50aad)))) (q (q (q (w 0xa3a2fdc3f30bf6 0x29420f49398172 0x24ee2a18584883f 0x145a49ec35f085d) (w 0xa9c197493f89a2 0x250e08b890e9283 0x127a046c08d04f5 0x6940e8427b8356)) (q (w 0x127e0d584a083a3 0x7ea132c1a904c9 0x6a413341fb834e 0x98e0d4826284cf) (w 0x20120fec1a703f9 0xc9c45244a18352 0x217e0d2885e900b 0x14ea266c4a50999))) (q (q (w 0x67c0fb453b8952 0x133e25284ce83ef 0xfca12bc1a104ad 0x6740e143f38676) (w 0xd4e19c83528387 0x127219cc33906a1 0xd643fa41a38346 0x127625488e486a3)) (q (w 0xa0fac19f03e9 0x1674001459b8b36 0x16562ca80028b3b 0x6ba001c5970005) (w 0x17040d745978b7e 0x17062e181ae8b7f 0xd020d7c5c5035d 0x18041a045c38bfa))))))) (q (q (q (q (q (q (w 0x16c633085b08683 0x16aa2d4c6570b51 0x17e42d645ab8c5e 0x171632e86068b5b) (w 0x16522e6c65d0b99 0x197c2df45958cbe 0x170e32f85c28b7f 0x17fa001c6510005)) (q (w 0x18fc2e045f98ca2 0xd0631f83408b83 0x166a2fec6250c15 0x1894301459b8c4a) (w 0x172e2f585ca8bff 0x16722eec5eb0bb9 0x694008459d8bd6 0x6d60da8010834b))) (q (q (w 0x420d5c1ab0021 0x6a400841a7834e 0x6ce0d980108353 0x422f5c6bf0021) (w 0x1bfc00846018e06 0x181e35280108c07 0x42305c7070021 0x19ac00846258df6)) (q (w 0x2600481bc8023 0x6f2006c00d0379 0xcf40d1400f801e 0x105447941a38946) (w 0xcf61d18514837b 0x147224ec1a10939 0x141410781b709d6 0x150c2b887228947)))) (q (q (q (w 0x3400481a889d7 0x18be02f87128a2b 0xcb231fc4fb1169 0x168c28646518bee) (w 0x10ac1d94657865a 0x197e2cd85da8cbb 0x1092330c39108f9 0xec2335c55b0cc6)) (q (w 0x15e438746a5871e 0x1c4417a85888d7f 0xa3c2b882a70e46 0x2c421286210bce) (w 0x1bee12a825d0e1a 0x1bfe29784150a69 0x1412381c4b50765 0x1c1e28b851d041e))) (q (q (w 0xb843fac6bf0e35 0x1c6c275853108f6 0x84428144eb8692 0x13aa452c5850b12) (w 0x24b2275c34907f2 0x62c24b48e58a7e 0x1f6c2ae48f387be 0x88426287db865e)) (q (w 0x1b7a4a2c51b0a2e 0x251e006800f0012 0x252612a83f10a61 0x162a24dc2550935) (w 0x250c35f494b85ea 0x11f4389866d0e36 0x13ac1ef839d0796 0x11e41c7862e9287))))) (q (q (q (q (w 0x19b4360847107fa 0xd1c0ca81810326 0x162a4a6c491092e 0x82c125494f873e) (w 0x145c28d858b09aa 0x1a94317424b89f6 0x5f40c886c10cda 0x124424b834708e2)) (q (w 0x1c6a317c4eb1286 0x34436f49518ae2 0x25443914953819a 0x14dc17288f492a3) (w 0xe7c4a885850b16 0xff434484790566 0x2534388862f08aa 0x125c248814b0872))) (q (q (w 0x18be4a1872109d6 0x1c3a4a1c3f108f5 0xe7423c494d8636 0x239a4aac91b07fa) (w 0x45c35f4957815e 0x3dc38d89570d82 0x10e423386890296 0x11f424b849107e2)) (q (w 0x24c41cf83a308f2 0x18bc4aa871512a2 0x117447244eb89d6 0x25662fb832a8c5f) (w 0x251a335c0b10cd5 0x10a24adc2c30592 0x10542c4495d8696 0x2586058842492bf)))) (q (q (q (w 0x258e2c284f50a11 0x156a335c2ad0cd5 0x194c4b2c32b1112 0x188430c85f712cf) (w 0x25ae0c0890e92d3 0x13362df863b0999 0x1c6a4b6c11708f9 0x24436f496f8aea)) (q (w 0x11ec0218433122a 0x148c32a497188f2 0x195647689570b6e 0x23f24b9c4770761) (w 0x16dc2d987d90bda 0x25d613f894691fb 0x11ea4bbc5471149 0x25bc38f497981ee))) (q (q (w 0x16124bdc4eb12df 0xa142a8497d8a8e 0xe8c142c5850b16 0x25fe2a1852c8aa3) (w 0xa124c0c0c50865 0xe1428c48cf919e 0x88419749838a36 0x1574137853a930b)) (q (w 0x150c1fb852c84df 0x9be1378556930f 0x262612c85450a5d 0xfca4c5c4fb11dd) (w 0x20621184270102 0x203e0a9816b101d 0x121a4c6c1050291 0x32243c5f90c46)))))) (q (q (q (q (q (w 0x32421b45f98602 0x1c24c7c3650c47 0xff44b849918742 0x18f62cf863c92e3) (w 0x134c46f829d0981 0xe42c8429d86b6 0x265629b852e9327 0x265e26183810979)) (q (w 0xe7c4ccc2dd0b15 0xea423d847911de 0x1c3c2b887231337 0x21da4cec71b0af2) (w 0x57c4b4499f8636 0x1094189871110ee 0x1c3418f86c10172 0x215438a87210636))) (q (q (w 0x15e438785710e46 0x26764ce83f10e36 0x7ea4d0c5790e35 0x269610489a3808a) (w 0x14d44d3c2df0b15 0x32421b836504f6 0xd1c1cf872308ea 0x1c6c47785710686)) (q (w 0x268438781190dbe 0x25c423d84790086 0x12241d4896f07fa 0x17840a1499d933a) (w 0x268618987108bc3 0x26a623e80990809 0x25ea4d5c8c9092d 0x25ea4d6c49107c6)))) (q (q (q (w 0x26be4ce8717119a 0x1c5a4d8c4fb0509 0x247a4d9c99d12f6 0x19242fb832f0566) (w 0x1c8438887cf0a1a 0x19b40a5899d0e2e 0xe5423e491f92d6 0x23bc202800b0132)) (q (w 0xd141a183a912d7 0x13d448f49b59366 0xedc1a289af050a 0xf9433689ad0e3a) (w 0x25444da84510922 0xa164ce87171366 0x10e423289330849 0x3d404480a6923f))) (q (q (w 0xbf44a3408981e6 0x2226444832a9267 0x1bee1f885290df5 0x11417182f51225) (w 0x11f42fb8653072a 0x247c07b86210c32 0x1bec18f86c112ae 0x15e438788ef07e2)) (q (w 0x119438a86890e36 0xf8c4d6843908a2 0xd0c4a887210752 0x267438b828509d6) (w 0x243a1f1c9af0296 0x15e4387890f863e 0x12441f2866d0e36 0x267438b828509d6))))) (q (q (q (q (w 0x156c449850c9227 0x17c42f987d910a6 0x1f3c1de82b3065e 0x5fc0c0866d0e22) (w 0x25a438841818296 0xb8c18d82f5125e 0x3dc23e8395008a 0xfc448f89570df6)) (q (w 0x10e40a5834311de 0x119434484510e2a 0x15e4387871b09d6 0x1a240c086c10e36) (w 0x1c74489843908ca 0x254439083a907c6 0x267438b828509d6 0x167c3274181935e))) (q (q (w 0xef601381d0850b 0x12ea1f1c4fb0b09 0xa5c1dec4bd077a 0xa5e25e89290ad6) (w 0xd22228c4dd0691 0x12ea22bc457089a 0x11841a4446589ae 0x25e449146fb88d2)) (q (w 0x11e2489c3f11127 0x42423d491f9352 0x13142af8962925f 0x152417c858892c7) (w 0x26a626284ba933b 0x3ca4d6c30d0b15 0xd144bd49af8066 0x1a24058870c9367)))) (q (q (q (w 0x251a4dac2bd059a 0x1c24dbc30b061a 0xedc28e49b98296 0x26f620185349377) (w 0x9ea4dfc2110b11 0x2b40a149c189a2 0xff448e84569387 0x203c409848e938b)) (q (w 0xee44b186a70c8e 0x134426c871d136e 0x271449846478872 0xa3c05c89108d4f) (w 0xa8412a825d0e1a 0xa3c4a48424901f 0xcac2f685df0c32 0xaf4344870d02e2))) (q (q (w 0x251c38882cd136a 0x1594150827f12b6 0x162417282110c8e 0x14f421c87171262) (w 0x25bc4a886a70e2a 0xeac38e46478302 0xd24278893109f6 0x15942628389095e)) (q (w 0x18e42bc870f101e 0x188430e85e70c1e 0x14bc1f884130846 0x1c6413d834f0a5a) (w 0x1c6c35387150c8e 0x25bc21c89510a7a 0x1ba1d5c7170302 0x57c48844af809e)))))))) (q (q (q (q (q (q (q (w 0x183e487866c89e3 0x24ca30ec4fd0b0d 0x13ec498463984fe 0x19b61fc86478692) (w 0x24c42c4821112e9 0x254429e88dd0ace 0xeae0c0896f0756 0x1242388c3850921)) (q (w 0x6041d584eb08c6 0xf94307471992de 0x13ac2b9870f0e32 0x183e4b787230756) (w 0x183c29e87110ac5 0x25bc1d584eb08c6 0xe3c48f41818302 0xd142a384e88757))) (q (q (w 0x13ae21f896089d3 0xeaa307c9770691 0x25f41a443ab868e 0x108c00d83528e23) (w 0x1f94245401b884a 0x8b4118859e8e33 0x268238ec32f045b 0x11343f844f189e2)) (q (w 0x1f961fe852c889b 0x23a2407c3a312e5 0x60438989530726 0x244604b847a921f) (w 0x24ce3878313133d 0x10ca278c4f10fe9 0x14b23fac401019a 0xe7c28b49498a7e)))) (q (q (q (w 0x20661e684d11032 0xec443ec3cd10f9 0xf4c26e870692a7 0xf4c1d6495b8692) (w 0x25861fc852c875b 0x11aa4b1c1e70a39 0x128a4bac343068e 0x1c1a251c8b5073e)) (q (w 0xf4c1a183b30702 0x22d61ed83b28e0f 0x11ea4a6c5791299 0xfe42c4853305be) (w 0xf3435245338a86 0x267e2ff864c92fb 0x14244d0c62d091d 0x123c1a587f6936b))) (q (q (w 0x186440989c5884e 0x11ea32cc6530cb2 0x1fdc3f643fb87f6 0x24ae0e7892a938f) (w 0x1302497c403125d 0x227a4e4c1cf06c6 0xfe436f834906c6 0x11f423d8393071e)) (q (w 0x26404889009397 0x24de49b848e939b 0x15aa4d8c3471361 0x274626c89cf859a) (w 0xd22232c35708c9 0x271c36049d38746 0x273405486df019e 0x271e07b835f1202))))) (q (q (q (q (w 0x1c340a187e310d1 0x33c054890f0d82 0x25c1aa86df086e 0x14b429a84750a6e) (w 0x1a244e3827b130e 0x1c841c780f708b2 0x1a9c23c884b08f6 0x1c5c4b883fd0872)) (q (w 0x604389895112de 0x2074407891c8fc7 0x203e2c482110a06 0x1612487c53d1262) (w 0x22ac1a4480f901e 0x60438989718d4a 0x15e4499855a938f 0xedc24786290fb2))) (q (q (w 0x203c29b8543138e 0x1c6c38b890f0e42 0x604389896f12a2 0xd8c0e788489267) (w 0x9e436f8263128e 0x11ec29882dd012e 0xf4c4b946df9096 0xfe420183491396)) (q (w 0x162427e84fb0dbe 0x150c4b846df8b0a 0x24cc36f854310fa 0x25bc0c0871312a2) (w 0x14f4496890e8dbf 0x1c4c36f843910aa 0x25bc4a887170302 0xb6c35f46df8fc6)))) (q (q (q (w 0xd641d946bf8a5e 0x162435f871a9093 0x1b7c4a8896f04f6 0x196605c86588d7f) (w 0x156a36fc94d0e35 0xc7c43b86c10cb2 0x1c342bc870f0626 0x60438987170dbe)) (q (w 0x14dc3f187150e36 0x25bc35f853d0e42 0x18b4287465992a2 0xc3a35fc3c711a2) (w 0xb1416586390422 0x159c3448589136e 0x10fc29e893111ba 0x196438a843910aa))) (q (q (w 0x1c5c4a8896f0fc6 0x25ea165c71709e2 0x114c48f44f1918a 0x208427884908c73) (w 0x60438982cb1366 0xb2e2a485668303 0x13ec28b855f0b09 0xe240f584ec89e3)) (q (w 0x19661d080568abf 0x1b8a344c3610869 0xacc39d41018202 0x1b7e030870c8d83) (w 0x1fc2387c4770769 0xd84389c4350826 0x40c08047179176 0x1c6e2b987248203)))))) (q (q (q (q (q (w 0x165a390c0670e55 0x211a3f1c223044a 0x34371484787c2 0x14b242ac009001e) (w 0x1b0a43bc4190826 0x1c36386805f064a 0x243e36183190e4d 0x24ce23e809908f1)) (q (w 0x1b0a4a3c30b0b11 0xa1429d494d8632 0x11bc1a28472850b 0x9be4cf826e88df) (w 0x41e17f81070275 0x11ce182830110a9 0x1f6e11484c70fb5 0x2546105820f0b15))) (q (q (w 0x25be37187ff1379 0x150612d85410a5d 0x21524b9c20b0a35 0xd224bdc2c1058e) (w 0x14ea4cfc81d06ae 0x176c32682570ae6 0x5a435145db84da 0x26de1b083ae9367)) (q (w 0x130c26281bf10e1 0xe741f649c78976 0x209e413832e87db 0x14d24e5c3fd0a69) (w 0x27561fe852d04fa 0x14d24ebc20110cd 0x27661fe89d504c6 0x742413c2a7104d)))) (q (q (q (w 0x79625d84c303ca 0x10d2389c7131201 0x276e1b088bb0826 0x89c3ce83db0cf1) (w 0x45443749dd8452 0x277e1c484c090df 0xd22261c35f0985 0xd7c0f249e186b6)) (q (w 0x17362e6859693c7 0x1c4a4a0c2291281 0x173c10d471386be 0x17b42ef828c8b9f) (w 0x279e082847c93cb 0x227a3ccc1c10f31 0x235c1a4489f86b2 0x257e4af847a91af))) (q (q (w 0x277a4f4c4d10979 0x23ec24c49df86ae 0x27b616d858893d7 0x27be03080670cd1) (w 0x27bc365805d0ce9 0x26d61dc89b493df 0x10923ccc7990e5d 0x57433949f18172)) (q (w 0x122a4f9c75d0d8e 0x27bc0c049f5890a 0x1d6403386c693ef 0x34004860093f3) (w 0x3400486e693f7 0x342f549fd801e 0x14124ffc00f0012 0x280628c851d0746))))) (q (q (q (q (w 0xa238cc7190ab5 0x26fc2c24a0386c6 0x153e2c5854e937f 0xf1e1dd83c70efd) (w 0x4fa502c8c90a39 0x22503c497074a 0x3aa504c2c30592 0x30401780f310d6)) (q (w 0x10cc48a80d290d7 0xf7c1f283489417 0x283e263850a941b 0x134428c4a118452) (w 0x25ce27e89729427 0x47250ac5790da9 0x285e23c847b0086 0x12424b1c4df12c5))) (q (q (w 0x26ec2474a199192 0x5c419585f51026 0x79c17286c70d0e 0x162415082c9059a) (w 0x26ee21c84df0aca 0x286e36c85750da9 0x26ee4dd8a1d8a7a 0x1b3c45e83dd09e1)) (q (w 0x287446e44f19376 0x13c64ce89ff09e2 0x159c2a4827f0b11 0x285436249bb8a92) (w 0x1592278c4f1142b 0xf9c1a44a1d8592 0x2886086847a943f 0x19aa488c09b1221)))) (q (q (q (w 0x135c1a4466b8886 0x1d4c221868c9447 0x1cec221868a944b 0x28a61c284ec944f) (w 0x28ae21e84430d29 0x28ac34f843f0f41 0x1e1c22486928d3f 0xd141a383ee8f43)) (q (w 0x1a7c3d0879287df 0x1a4421f87748d3f 0x10bc1c083688f43 0x1e6c21f86989457) (w 0xf5c1f489ee945b 0x28c626f8a00945f 0x18924e1c14d1385 0xb0c504800d001e))) (q (q (w 0x5cc3674a098592 0x1623fec7fd0cd2 0x90c42a4a338082 0x238c3614a35847a) (w 0x28d451bc3170632 0x125c22588209473 0x28f645c84989477 0x3d251fc01d006d)) (q (w 0x15dc39c4a418146 0x15cc39e85890a8a 0x28e418987250666 0x152e2a583489473) (w 0x162c2c483a3116d 0x41409e48b78706 0x1bec1628a409487 0x9fc0a38136948b))))))) (q (q (q (q (q (q (w 0x51e0518a4101da 0x2f605e80c10dc5 0x291e1a1834708d9 0x196219ec20f0679) (w 0xc5451c46598082 0xae615c897a9473 0x2f23fec7fd13e5 0x3c28a40bd8186)) (q (w 0x145629285da8187 0x21aa2edc3831189 0x6dc518486b8372 0x51e0ba8146918b) (w 0x21aa22ec45d0c71 0x54c35d4639800e 0x154c297486b8f46 0x1c08e45538dfe))) (q (q (w 0xd3c3db46ff800a 0x1141b5497b8f0a 0x28c60b286ac93e7 0x13b625e899709d9) (w 0x133a330c66111ad 0xc3c2c4463d8c7a 0xe9e1d380589493 0x153e27e854f0c39)) (q (w 0x6aa02ac0550429 0x856004800d001e 0x1cb22f4c5c10bd1 0xff448a4a27944e) (w 0x3ec07c859c9497 0x293e086847c949b 0x1faa1d7c359075d 0xd3c36546638cc6)))) (q (q (q (w 0x110c0588870869f 0xb0c10a4871855a 0x85250ec565143a 0x1892528c2b7057a) (w 0x294e007800d0012 0x69e0078009034d 0x3c00680090ddd 0x1dec0e0872a8ddf)) (q (w 0x15942c185188ef7 0x15ac45b851c94ab 0x296612284df14af 0xd2452dc4fb0b15) (w 0x295c26e85890a8e 0x161c289856489bb 0x13441de451389ba 0x27ec2ba8a528b0f))) (q (q (w 0x14f452bc549001e 0x137411f8a590a26 0xbd42bb89fc89bb 0x854061884113f6) (w 0x13741818307001e 0x296629e85648a27 0x144c12284df14a9 0xc4c4fe44dd89ba)) (q (w 0xb0c27e8a530af2 0x2822289c4dd0592 0x6a442089fb0aea 0x137416182c9042a) (w 0x137416482c30012 0x137416182c9001a 0x137416482c3001e 0x14642b0861c8587))))) (q (q (q (q (w 0xb0c183823f09ba 0x7f402a42c38a26 0x19fc030878080ab 0x15dc2ba874c83fb) (w 0x2e4056869289bb 0x5a40b286648a27 0x4ec01f80568ac3 0x2bc396403f827e)) (q (w 0x19e202bc5130d16 0x27ea289c15502b2 0x17436a49fb801e 0x7043da4a098cf6) (w 0xf6c28e4a558e76 0x297e1fe847a94bb 0x29861be83830f99 0x275a531c0b90521))) (q (q (w 0x126a4ebc21b007a 0x156440084b10a6e 0x126e3ec85a10c6e 0xcaa258c2290659) (w 0x193a31bc2a702ae 0x1f3c3b245dd8bba 0x79c12647cf914e 0xb1416686ee914f)) (q (w 0xa9c447894094cb 0x299e04984329283 0x1b32534c41908e1 0x7da535c67700ba) (w 0x4da01ec21b007a 0x100c44b41f78092 0x29be08d85c694db 0xef2538c89f0691)))) (q (q (q (w 0x13442b243bd83c2 0x29d6233856694e7 0x1c0e1eb87030a39 0x29de47988fb0929) (w 0x243253cc6770d5e 0x29e43c3490d941a 0x52c0af815b02a2 0x232253cc1570d26)) (q (w 0x2dc2c8462f8c5e 0x29f629e858894f7 0x29fe3a285790f19 0x2122540c4d904f5) (w 0x2a161a48a8387aa 0x125a543c8210921 0x15b2544c495116e 0x16222b6c2cd09be))) (q (q (w 0x283213cc27904fa 0x9f624a849708be 0x11c2545c0670ee9 0x2cc53d48ab9156) (w 0x25862a1896094f7 0x21f2546c4fb0691 0x192c29d4a8f8a8e 0x287626c8a1c9523)) (q (w 0x166e03280630b35 0x1b32549c5430b11 0x166c0d74a9580ae 0x19de0308676952f) (w 0x2a66296840304c5 0x114233bc6770ee9 0x114628d851d09fe 0x114427fc3e1143d)))))) (q (q (q (q (q (w 0x91c12086f288a3 0x1574205853a943f 0xf9c28e440b8ab2 0x28bc24843e789a6) (w 0x2a6e2708348945f 0x12524dec25f1379 0x64413e4a9d917a 0x2a7e027813e84fb)) (q (w 0x95a550c2a90d51 0x89c440465f8cbe 0xc2d780fe9103 0x3fe03387848007) (w 0x197a2d7c3b700e5 0xcba32fc1a10106 0x248a117c2a5045e 0xbc2469c0b911a6))) (q (q (w 0x15bc3dd42f18bd2 0x18644f845e98ae2 0x8441058a129547 0x19d41dc867c954b) (w 0x15c43cd43c7878e 0x2aa62b8873c954f 0xd22555c05d0d01 0x1c843614aad80a2)) (q (w 0x21d4360868a955f 0x21d4454868e8d83 0x15c05886869153 0x340d34ab18842) (w 0x15241628566834f 0xcc16680f0858b 0x90412380c29567 0x2ade136865e956b)))) (q (q (q (w 0x2ae63be85750f01 0x19c36b4abb80ce 0x24661148918957b 0x22e045841d014d) (w 0x2afe24184810c09 0x12a625484a50aad 0x298a560c4d10ad5 0x1440384ac3904a)) (q (w 0xf3e37d83cf158b 0x2b1e0af8ac3065d 0x16062c0857d11e9 0xc34564c04f0279) (w 0x2b3605180ea9597 0xc2e051830b0275 0x26ba567c4d50a39 0xcc07549af8576))) (q (q (w 0x5ac0b9866695a3 0x1f142b887b895a7 0xaa421e855c95ab 0xbde17b86f295af) (w 0x1e0a550caa10d71 0x3d256cc72b0552 0x13642b24adb814a 0x3c3014565859a)) (q (w 0x2802007c00d0012 0x1ab256ec5190422 0x15e45294adf82a6 0x1eea571c9fd15c3) (w 0x137626e87510af2 0x1e44572c5750f19 0x2ba603386d495cf 0x19ea575c5750f7d))))) (q (q (q (q (w 0x15e43be4aed80ba 0xc0c10a4aef8e86 0xc0c5714af1860e 0x15e43de4af3860e) (w 0x5743334af58ea6 0x2af43bf4af782a6 0x1d362b9874c957b 0x2be62bc85710ea9)) (q (w 0x1cd2435c86b0db9 0x1b7257dc7250af2 0x19a257ec6d50ae2 0x1c2a4d9caf71366) (w 0x1f22385c9fd0ae6 0x1d422b9c5770ae6 0x15be2b987550ade 0x1a3a2b9c14f0d61))) (q (q (w 0x1a1a3a8c15f02b2 0x1a123aac15f02e2 0x1a8a4fec15902a6 0x5964fe868702ca) (w 0x1df24fec5790e85 0xb2a4fec9fd00ce 0x5bc33342b7856e 0xfca165c5610d0a)) (q (w 0x5bc34345618002 0x564332416f82ba 0x1d620b7c16f0cd2 0x8f419b4af780ce) (w 0xc044fd4aff8312 0x1d3657c874c9603 0x2bc4581c0c31081 0x14f453e89bf0606)))) (q (q (q (w 0x21dc271846c8607 0x1d3a578ca59107e 0x2c163dc874f8af2 0x1f22583c3b710ad) (w 0x1efa2f4c5e915d6 0x1eba3a6caf90e9a 0x24d23a5c74b0af2 0xc1457f47c990ee)) (q (w 0x12e625c843695d7 0x6aa57cc34708e9 0x17e2066c0cd01a2 0xe7c23e45f9860a) (w 0x2c26172813a95ff 0x2c2e1798189066d 0x11d2586c35f0869 0x2c3e219843706fe))) (q (q (w 0xcda0c4c1890275 0x2272588c1850bf2 0x9c0ea4b138066 0x1a342bc8698804f) (w 0x8ae11586be83ab 0x1a361798185066d 0xf1a35fc41701e1 0x1e321e3c3b70766)) (q (w 0x45452f4a2d945a 0xe9e10983a6962b 0x1f3a045c2870115 0xa2c5584287842e) (w 0x1f3e17a8af28517 0x153a31ec4a50c79 0x60c53b454f8376 0x9be254826e94ef))))))))) (q (q (q (q (q (q (q (q (w 0x1142558c5431149 0x8240d344518482 0x16244d8854a834f 0xd3e1a786d28413) (w 0x1d122a5c5370c39 0x5543334a25944a 0x23fe47f868695e7 0x2c5e36e814d0d75)) (q (w 0x2c6624b87d1123d 0x2bca58dc301066d 0x26aa579c8ff029a 0x1a624d5c49508be) (w 0x1faa58ec78d0886 0x1d1a320ca0f0c82 0x1a5a3a2c745087a 0x1b3a507c78b0886))) (q (q (w 0x15ce4d986790ae6 0x26ce3d1843d0f29 0x1ac258fc3210301 0x53435b4b21829a) (w 0x22e424a4b238d3a 0x5843344b2587be 0x23fe57988ff0d46 0x2c723a2c7450ea5)) (q (w 0x1d4e5128af50af2 0x1d1c512c5790f35 0x2c9e121833695e7 0x2ca63a887550d8d) (w 0x27f2595c31b0e99 0x4541b58a1500ce 0x9ec29a49fd8086 0xec2596c25f0806)))) (q (q (q (w 0x15f440f4045808a 0x60c0fb4b2f8afe 0x163627a858c83ef 0x2cc61aa881d0691) (w 0x1fe22e7c5cf0659 0x26842874b338bee 0x1cfc2bc87629343 0x2cde1918a14966b)) (q (w 0x3aa59cc3151669 0x2b8259dc0a10306 0x1b9c0d881b3036a 0x2cb659684dc95c3) (w 0x19ea56fcadf0d8d 0xfdc2984b3d8af2 0x2d060c18136967f 0x2d0e3b185750ecd))) (q (q (w 0x2b7c0b5815f0d45 0x3bc1c580ea95bf 0x1bac0af85ea8717 0x18fe31f8348968b) (w 0xeca5a3c3f510f9 0x15d434e4b4990fa 0x15d43d74b4b8d32 0x19c50d4b4d8f66)) (q (w 0x2d4618d84dc969f 0x2bbc59bc067166d 0xc6c23e81810726 0x6cc0d88ae296a7) (w 0xc6c5968b5316ab 0x9ec5a88b2b1312 0xc940c04b2b8642 0x25c04c8534965b))))) (q (q (q (q (w 0x6044fe8ae08133 0x11e24fecb2b0636 0x272c5a9c1a90086 0x9ec04c89fd07fa) (w 0x27f61908b2b16a2 0x19ca595c16b0c0d 0x5a656986ad02d2 0x124245ac34b1169)) (q (w 0x26fc52443d187a2 0x2b4e1c788bc9493 0x1a425abc8490691 0x150c59f4b5982ae) (w 0x2d6e44d88a4967f 0x11e25aec11b08f9 0x105c0764b5f8722 0xd1c1cf891e96c3))) (q (q (w 0x2d761c88b5c96c7 0x2d961c988c308f9 0x23ba5b3c3ff112d 0x8a42854b5f96be) (w 0x22e41d188ce8a17 0xc5c0c04b6988a6 0x2a41474b6b93de 0x2dbe1c788b896db)) (q (w 0x2a525b8c6a511f5 0x2ac44104a958516 0x2dd61eb8b738796 0x213c10e801f03a1) (w 0x134c28e84c1071a 0x2dde27d8944803f 0x199a5bcc1670cc9 0x1a125bdc16302da)))) (q (q (q (w 0xc7c53f4b7996f2 0x9ec42b81aa96fb 0x6940d884ec96ff 0x27864f087cc89db) (w 0x159c46e82770a5d 0x12f40f088c484ef 0x1252462c58709a2 0x44c3014b8182fa)) (q (w 0xdf4217410f821e 0x3cc14080a68227 0x2dec5bc4b8381da 0x22a6454872696f3) (w 0x199e0ad81510ccd 0x5bc34a85130d9d 0x1e6c0af876282df 0x1b1a36ac6d50a27))) (q (q (w 0x2dee356868f029a 0x271a342c1570d09 0x2b43ea49c7855a 0x137c48b47d58c6e) (w 0x2e160338b1e922f 0x14b25c3c1750291 0x60225ac563096a 0x5443424b8980ce)) (q (w 0x2e2e1ae87fa8d0b 0x1d7435881510d9d 0x20ac0a14adf95be 0x2e36360832e9057) (w 0x1a1434381630d45 0x5443b5468596f6 0x299c5054b7b8d76 0x2e3e0f184c094cf)))))) (q (q (q (q (q (w 0x126a346c2c70d19 0x70439b449b8552 0x16a42f847b18f62 0x2e4e18f8ade9723) (w 0x2e5635181670cd1 0x60224dc1c10935 0x1b0a574c31d15d2 0x2c0a5cbc72f02be)) (q (w 0x1bc4f74b03842a 0x199e3338b949733 0x2a5602b8a950d85 0x2b4e1eb8ad30761) (w 0x203629e880d0c8d 0x602416c82d0851 0x81c31e4b9580ba 0x1ba103c50f0a1a))) (q (q (w 0xc740c0463d81ce 0x2e7618c87669737 0x123a5cfc0611659 0xe7c1a44815902a) (w 0x1a2606886889743 0x3625d1c19900dd 0x27ea5c8c7f91722 0x151c4964ba589fa)) (q (w 0x24fc10788f8974f 0x36403e81429753 0xe3c4db407d8156 0x2b5e2628ad68157) (w 0x57c36c831f09b9 0x4c444e89fa9757 0x2e725d6c3050602 0x90c4fd4b9d9756)))) (q (q (q (w 0x37c051806f15d6 0xb044fd4baf81ba 0x2ece5d7813e9763 0x13d426086410f65) (w 0x14dc20c854d119e 0x157c08682670512 0x291407a87c70872 0x90c3e089fb0582)) (q (w 0x13c5d682210492 0x99e35b812d00a2 0xcdc144c2c71761 0x2eb45d9804f04ce) (w 0x31c011801d004a 0x1d9c048810b0c02 0x7635b867f0d3a 0x99e19b83090add))) (q (q (w 0x153602782891616 0x27ec05183010311 0x1adc027854d0486 0xc0458989fa8313) (w 0x6245d78137060a 0x1a7433f801d0d6e 0x1b640ac815d02a6 0x2eac3b3814b173a)) (q (w 0x13c182813c803b 0x90c34682668313 0x62414480a313f6 0x4dc0198b0084cf) (w 0x624144826701d6 0x4d459389fa84cf 0x27ea2a6c2890146 0x3ac01980691636))))) (q (q (q (q (w 0x62414482670a9a 0x5740a9867f0d6e 0x1d9c0a583190db2 0x3aa0c4c01d1756) (w 0x4c4096833700d2 0x2bac31e813e84cf 0x153611e804f060a 0xc040978ad113f5)) (q (w 0x28c09f412f8512 0x4bc19b824313f6 0x1adc2a6828904ce 0x52c0ae81530cfe) (w 0x62400e8bab0ece 0x4be18c86d8803b 0x765d58767003a 0x7434e8159025d))) (q (q (w 0x4fa00ecbab0ece 0x28842b7418980d6 0x99c18488b684cf 0x52c24a8a0d0826) (w 0x52c24b801d0f3e 0x4ba133c01d0f3e 0x1a74133867f02aa 0x99c591812e84cf)) (q (w 0x1e7c0a58496825f 0x117c24a4267803a 0x1e7c0a582671192 0x7f2133c12f003a) (w 0xc4c2b741fd8796 0x119c2a888fa8513 0x9f424b849507de 0x52c144881b04ce)))) (q (q (q (w 0x4be097801d0f3e 0x99e00e827d0f3d 0x125c24a81fd11f5 0xc9438f801d0f3e) (w 0x19fc0ad86d90296 0x7f6097876704ce 0x4e2133c2e50b19 0x11ea144c0490206)) (q (w 0x125c5068413020a 0x1b6433f86b7092a 0x1a740ab816d02c6 0x1e7c097876703fa) (w 0x1b6200ec14b003a 0xee440a412f863e 0x1f642f6896483fb 0x259a1e5c5b70b66))) (q (q (w 0xefc49343ef8bda 0x132c597840f04ea 0x15742ad848f0916 0x17c42fa87d91026) (w 0x8a415987f91722 0xcb4133891884eb 0x18c431585f710a6 0x99e1dc8229091e)) (q (w 0xefe29d85dd04ad 0x1374265c2dd08f5 0x153620c85890826 0x154622188fd11d9) (w 0x10922afc2ef0961 0x20a4213456f8c32 0x18f627886da8bbb 0xec40398041074d))))))) (q (q (q (q (q (q (w 0x190618e8b948083 0x1a360fd800513e5 0x22a235bca950285 0x4ac18746c18d82) (w 0x1b6650684968257 0x3dc473417f82fe 0xe7c48e847d07e2 0x1ece0c584948e3f)) (q (w 0x158a0e6c1cd0301 0x242a40ac92d1456 0x13f44d648298a8e 0x211424f89289153) (w 0x2a942c548cf89be 0x152446786ef09fa 0x11941a448ed925a 0x2ea449f821509f6))) (q (q (w 0x233c2a488ed10fa 0x27ea2a4c92d174e 0x258c52b48ed8aea 0x145c2b5856309fa) (w 0x210447648fd908a 0x23b610a80c314a6 0x242e47e84df09fa 0x23f647e84df11d9)) (q (w 0x242c47e89730b15 0x15d431248fd9376 0xf4c388490b8c02 0x158a1e6c8fd079a) (w 0x23f41e685110b06 0x162c414887c879b 0x16121e6c8fd079a 0x245c15b86ef09fa)))) (q (q (q (w 0x15dc18d8742856f 0xf3415b853d0f02 0x187417e8262856f 0x14bc1628a650136) (w 0x20fc29e82770a5a 0x9ec55c83cd056e 0x209a13bc549079a 0x50a15bc0ad02ae)) (q (w 0x15260a8806314f6 0x1d622b1c1570fa9 0x2bc212457795b2 0xf6c28d461d8886) (w 0x1c4618f8a6a8ddf 0x29e453f831f0d99 0x1e061898a7e8e87 0x26e23a1c7430eb6))) (q (q (w 0x31c40847d58056 0x43453f4811805e 0xbde17d82f6904f 0x1e217dc38d1559) (w 0x1e521f0c05107c2 0x6c42be80a1020e 0x1e2c3ec88570ab6 0x20cc19787db0be2)) (q (w 0x12402886fb0f26 0xedc1dc80710eea 0x60c3a1848f0916 0x1d6c0198a770f0e) (w 0x1c541108a7f0626 0xf3c3ba41078476 0x17dc3fc80671066 0x60c3a181070c62))))) (q (q (q (q (w 0x29fc189875b0066 0x41e11d87150d9a 0x1d0c3fc856b1065 0xbec03843cf8eb6) (w 0x17d4409848f076e 0x28406a8025079e 0x41c07a80f3014a 0x8ec0f381eb0e2a)) (q (w 0x29dc3c381830e86 0x41e53f83130066 0x143c15084c5079d 0x1d6c3a182290ff2) (w 0xa406f81f085f7 0x6c41c2837d038a 0x71605280a10692 0x5c13985250cbd))) (q (q (w 0x1f9c14782910076 0x2a419587930fda 0x3d407682a1059a 0x1db417d8181038a) (w 0x17dc169872d0e86 0x18ac42986310bce 0xc4c3ad83b70fd2 0x2c2419541c594fe)) (q (w 0xd2441980a505f7 0x17dc0e283830df6 0x12402887e90c62 0x41c03b806f076e) (w 0x29dc3c381830e86 0x29fc189875b0066 0x2e6a083c6cd104e 0xf6c3ba81c580ce)))) (q (q (q (w 0x41c3c78a1f00ee 0x29fc01981b90306 0x20c00141078d9a 0xa3c14880170076) (w 0x17b42d985df0286 0x3b415080a905f6 0x1d0c3b686f101ea 0x60c08f82d30e5a)) (q (w 0x29fc189875b0066 0x41c21c86cd104e 0xd241be80288107 0x1bc02480510362) (w 0x60c06f81e703c6 0x47e05080a50066 0x1bc0f880511195 0x1c543f98a8a85f7))) (q (q (w 0x35401182fb0476 0xcc0c1811f01e6 0x29408384390d9a 0xe3208fc0830142) (w 0x6c41a482fb804a 0x7ac024805101e6 0x47c03b807103ce 0x10e404180a50142)) (q (w 0x2df40198183020e 0x20c17b8ac88107 0x41e0c1882714fe 0x41c37980a30275) (w 0x209c53f808305ee 0x8a415b40838306 0x47e37d883e820f 0xbde25984c90671)))))) (q (q (q (q (q (w 0x1e3419cc4f309de 0xa4405985950c12 0x177c31a88530436 0x1fe42f685f30fc2) (w 0x7043a1876d0de2 0x8a4033806500c6 0x214c0d182f6879f 0x17cc0f982030c6a)) (q (w 0xbb425885cf0bda 0x165431981af0c12 0x19403180670b36 0x9ec42041a38452) (w 0xa4c2af82550f2a 0x16dc2d985a10bda 0x68c07c80b30286 0xa941518ae50f22))) (q (q (w 0x20c35783cf1066 0x1e243ad81070d26 0x12ac3a1876d0de2 0x1b34535872d0382) (w 0x29fc189871516fa 0x1e4c41987da8107 0x64424c843908ce 0x41c3ba869307b2)) (q (w 0x1c4418f86cd00ce 0x20c3c383130eb6 0x1cb40e0874314fe 0x45c40340838e2a) (w 0x80e2b8878c8347 0x2ac217bc7f312e1 0x1dd417b83cf868e 0x1e2c38a850700ce)))) (q (q (q (w 0x1e545be86cd0106 0x2df45358ae70406 0x64440d40838e2a 0x13261dc848e8967) (w 0x20e53f831d0105 0x26aa266c1dd0999 0x287c53544f3830e 0x88426287dc8afb)) (q (w 0x29aa319c51b0a2e 0x13fc33b4693822e 0x1d0c2c1863310fa 0x13fc28e46338a6e) (w 0x20cc26f8a588cef 0x2b9c041878f0542 0x13fc28f46af8f02 0xbf427e858a8a3f))) (q (q (w 0x29fc041878f0d9b 0x14a4170847a8de3 0xb8c4d1847c8e23 0x1a4c50f86768edb) (w 0xd2427087110eda 0x150c379858b09f6 0x2b9c041878f0a8a 0x1bc453f831d0e2a)) (q (w 0x214454646778b12 0x14c40f384130a32 0x14f426f8a59108a 0x235c1f38a6a8d27) (w 0x15f428c827b09f6 0x2b9c041878f0a5e 0xb7418e8715063e 0x19dc53f82f905b6))))) (q (q (q (q (w 0x18ce2a186328afb 0x131426a849b0f15 0x1a4c3c986330afa 0x1bcc357832b0be2) (w 0x19dc17282f905b6 0x1d6c18e87150de2 0x1e3c39687430f02 0x20e53f8ae70106)) (q (w 0x20e04182030f29 0xf4152819f0b99 0x80e0e0832f0b7a 0x126e39d88830e65) (w 0x108c20485230101 0x24ec41045238c2e 0x81413888668afb 0x1f406c81db002a))) (q (q (w 0x20f20edc0db065e 0xcaa138c3c1078a 0x5443b141db83b6 0xaa43fc43c18d66) (w 0x185e39c87670f8e 0x86a319c7510eb9 0x10ac23c421b8452 0x168e2d189188cef)) (q (w 0x1e42349c2130b15 0x20b40a146af8e26 0xed407b83f10696 0x1aba378c47d08f2) (w 0x23ba357c0a90172 0xe744c846f387ea 0x1c5641b84248e27 0x3c22d1c5a30961)))) (q (q (q (w 0x23dc1f5472d8062 0x25404780f087d7 0x1bec1668809080a 0x138c1a28343006a) (w 0x1d461a18b8a8e87 0x6223adc187092d 0xa9c148406d80da 0x15223bac0ad0313)) (q (w 0x1e06032883d149a 0x1e23c3c3ff0361 0x55c3194789831e 0x18ce59486950d9e) (w 0x1e2e479818b1539 0x1daa3c6c3a11465 0x1d8a3c7c7c50452 0x14243c7822909ee))) (q (q (w 0x50c36b44f78a1e 0x14262fb85a70ff2 0xb3a3c8c31d11c5 0x14fc4728a7308c2) (w 0x11460db81bb08a2 0x11b2317c62f1751 0x23e420c88511192 0x109a3c9ca731582)) (q (w 0xeca3cac43f0162 0x2d643654027804e 0x14240a186c68f8b 0xf444b545098b4e) (w 0x270a1e8c349117a 0xf2c49147dd8796 0x20a618e84dc904f 0x2812416c27904c9)))))))) (q (q (q (q (q (q (q (w 0x153451748339536 0xbe417e89fb1066 0x1374414831f0302 0x214450c48338bd2) (w 0x228c47748378692 0x20cc2c4854d082a 0x20ce2f489b1106e 0x209a3b3c3130ecd)) (q (w 0x11d2413c2a9087a 0x245406488510a9a 0x180441380831176 0x225c477884b01ee) (w 0x1f1c00e873908f6 0x286c4d888330f3e 0x2d0c2f48b51063e 0x2aea419c4dd0626))) (q (q (w 0x46423b889b075a 0x6f420a876d0692 0x6042c4854f1066 0x20a418f8a1b1362) (w 0x1021d6c5e909ba 0xf6c3778a5d03de 0x27ec55d805d0cfe 0xeb417c82fd05fe)) (q (w 0x17a426e831f1436 0x2e22020c8290302 0x19c13b43ad9052 0x2a3c27f89ee882b) (w 0x16242a384df0a3a 0x20a40c08041063e 0x162c5d285e909ba 0x13742f48041133a)))) (q (q (q (w 0xf4c46d896a8a9f 0x153420a476d868a 0xe8c2c1876d0692 0x27ec26f851d0a32) (w 0x286c4ce854f05fa 0x137402082c3063e 0x10641481810bd2 0x2d341ab85870411)) (q (w 0xc6c39c82b70382 0xecc5a189fb05f2 0xf6c1248241048e 0xeb455c805d0cfe) (w 0x6042f484dd093e 0xeb641480410442 0x2d3457381c1158d 0x824154835706aa))) (q (q (w 0xbe441481810f8e 0x9da104c4dd0bd2 0xc6c39c82090df6 0xec45a189fb071e) (w 0x904123879f0766 0x19fc13e83db0492 0x1374033805d1572 0x10411081810bd2)) (q (w 0x1061d6869d1052 0x9dc37d845b0755 0x8262f482c31572 0x4ba120c99f0765) (w 0x1802020c4dd0082 0x1fcc1d942778236 0x17455c867f06b2 0x13745cd834500ce))))) (q (q (q (q (w 0x2d3a097c4dd025e 0xeac2028ab910f2 0xb0e00384dd068e 0xeb60038b5b08f5) (w 0x16cc2f683130c2d 0x286c1d680f71246 0x604161860f063e 0x1f0426e8ae71052)) (q (w 0x17a4097801d0082 0x1fcc05542c38e72 0x19c02e8ab90cfe 0x286c16180ab868e) (w 0xeb60c084dd063e 0xd241fa84191229 0x137416e8589075a 0xb7616185e9025e))) (q (q (w 0x11ec1fa80ab0691 0x60418f8a1b05ba 0xc74161812f09ba 0x9da055cb5109ba) (w 0x27943fc412f8232 0x180404d889684ef 0x2a5a161c4dd0156 0xb7615182a503fe)) (q (w 0xb942e7806503e9 0xa8c16e81fb05c6 0x1ea43b88701054a 0x1374097801d0f76) (w 0x1043e08229042e 0x180403d8b510e72 0xce43cf41fb8156 0x9f42de8a630c12)))) (q (q (q (w 0x177c31a88530b2a 0x18c032867f0fc2 0x1742f685f300ce 0x41c34e81fb0ff2) (w 0x1eec3b887010382 0x1043e08229003a 0x180403d8b510e72 0x1abc148407b8156)) (q (w 0x17b403385df1572 0x1043e081fb0ff2 0x7ee5a88739003a 0x183c5b3881d06cd) (w 0x7940fd81bf132e 0x286c161807b169a 0x10424f8601063e 0x4bc2f48b51042e))) (q (q (w 0x183a03dc4dd0156 0xdfc14b41fb96ba 0xb8a14bc1e509ae 0x273a161c2fd03f2) (w 0x11a4162800d09c6 0xc7c50d81070d3a 0xa5c5a681c10f82 0x1374020807b03f6)) (q (w 0x127c05582170bd2 0xb0a083cb510e72 0x2c08381bb04ca 0x2ac09785e900f6) (w 0x16f203dcb5109ba 0x41e1148a1109de 0xd6c23d8b5d10c5 0xd0c1a2896a84cb)))))) (q (q (q (q (q (w 0x2ac097826506ce 0x127c53781e509ba 0x2d3410b84dd0156 0x1f842f98853020e) (w 0xc9c00e86170bda 0x2d4439c807b0f8e 0x9963dd80410f82 0x286c55d83fb133d)) (q (w 0x99430081e5063e 0x1f844298107169a 0x1f1c30b85ed0be6 0xc9c5a8873900f6) (w 0x1043e087bb093e 0x1374055812f003a 0x2e6c26e8767042e 0x2d8c1e8401d89ba))) (q (q (w 0x1062c485470b16 0x122a03dc5470b11 0x10f424740ab887a 0x1ee428f867a820f) (w 0x1afa097c229044e 0xd641a4847b0826 0x79640e802f0052 0x2ae2132c3f508f5)) (q (w 0xf7c3794297969e 0xc7c0cb83d9141a 0x11243cd84950922 0xbfc17a80d7163a) (w 0x742ba85e909ba 0xf7c30742c38872 0xc7c0cb83e907ca 0x1df216ec4950922)))) (q (q (q (w 0x19c33d8b4d05ee 0x286c3ba805d0382 0x1ef446e8547063e 0xbf452984390586) (w 0x20a40c085df05f2 0x1cd4153832b0bda 0x2d0c0b182e516a2 0x137417f86b305ea)) (q (w 0xb0e00e85750bd2 0x158c056812301b1 0x17c42d4831f1436 0x2d4439a82a70656) (w 0xbd45a1816305ca 0x17a426e82ff0d66 0x48e161801d0aea 0x117450d838f1575))) (q (q (w 0x1e6c16e831f117a 0x204c06b81230916 0xcac41481810bea 0xb945a88735054e) (w 0x1acc17a8b4302c6 0x15d42f484dd05fe 0x2d32091c2c3003a 0x20040df81c1097a)) (q (w 0x23d42ae8525098a 0x60416181230f7a 0x17c42ef87d91052 0xa9c0b1832b0bda) (w 0xbd45a182e5093e 0x17a426e82ff0d66 0x742ba8b510e6a 0x2d342618aba8247))))) (q (q (q (q (w 0x200404181bf0382 0x17b444885df0172 0x54447a832b0a4a 0xbfc35982e5093e) (w 0x15d45a887350552 0x17a417a8b43003a 0xc7c50d42c389ba 0x13740c082c305bb)) (q (w 0x15d426e87bd063a 0xc7c5a742c3803a 0x1a6426e82090302 0xce600e85750246) (w 0x2afa1d6c8290586 0x123c50d83c30f02 0x120c2d98813063e 0x207c2f685f50902))) (q (q (w 0xeb43dc82290962 0x1e940b588290302 0x2d0c172876f0df2 0x137417f86b305ea) (w 0x15d45a887350bd2 0x190450d43ad803a 0x9f424a867b02fa 0xb0c1d6879b08ce)) (q (w 0x15d4091869909ba 0x9f433d42c3803a 0x1acc0b581670f36 0x19ec02e8a1a875b) (w 0x20a40c0827d063e 0x15d426e81230d32 0x17416e43d1803a 0xb7626e88290302)))) (q (q (q (w 0x221c02c85af0919 0x20f43be83970906 0x152431280670152 0x3dc08c811b0286) (w 0x1acc3b786f90f4a 0x20a40c08b510e6a 0xbfc17a8b43075a 0xbe417e8a530066)) (q (w 0x48c34c84dd0bd2 0x2aea02cc01d0aea 0xe5e41481811662 0x19c3be85c70f0d) (w 0xe5c21784350192 0xc7c50d805904ca 0x16cc40982dd0cf6 0xcac04185ed0bea))) (q (q (w 0xaa421e8447088a 0x6045a8873505ca 0xeb441483d10f36 0x48c34c82c30872) (w 0x2d0c17c82fd14a6 0x15d426e82ff05ea 0x2aca02cc5e9003a 0x18940cd80a70192)) (q (w 0x2240fd831f16ce 0xce427484e303de 0xbd441483d11012 0x1ef44e882cd05fe) (w 0xbe417e8a5300b2 0x48c34c84dd0bd2 0xb0c21c801d0aea 0x464047847a83f7))))))) (q (q (q (q (q (q (w 0x15b4307408f814e 0x9961a283470a8e 0x2acc077831f0335 0xeac14b42dd859a) (w 0x9940c08349063e 0x20a402c87bd03f6 0x48c34c82c30872 0x15d417c82fd14a6)) (q (w 0xa5e2f484dd003a 0xe4c3f982fb1215 0x247c4b588970336 0x1d0c01a8089063e) (w 0xb7414b834309c6 0xb340fd8265011e 0x10e41e880590f7a 0x294c09186990586))) (q (q (w 0xbfc17a82f905fa 0x17a400e857509ba 0x16dc3ec88be80b3 0x2c741598654811f) (w 0x3dc00e85751696 0x2b9c26e81171436 0x364092832a8247 0x10645b48b188337)) (q (w 0x1ef20fdc495092e 0x114c5a586c10fba 0x1cd42f4843908aa 0x54407b832716a2) (w 0x742ba810d0d66 0x99626e81171436 0xa5e50683d90de5 0xb0e218836111dd)))) (q (q (q (w 0xb0c1fa8b8b0691 0x124414b81970192 0x45c1938265124a 0x46408d8625021a) (w 0x16240fd84dd0b16 0x17a400e857500b2 0x228c11987b8832f 0x9f447d832f0cf6)) (q (w 0x16cc09182a90bda 0x2d8c49187bd11de 0x65c57380411136 0x46407b8b510e6a) (w 0x15d408686b302a2 0x162c08b8a1b003a 0x17a402c858909ba 0x8a415182028083))) (q (q (w 0xc740ff81810ff2 0x137416987b90a06 0x742ba87350f4a 0xa9c0cd88d88247) (w 0x48c1048b4b145a 0x189c1a48465169a 0x1ec2d485d30bda 0x16dc2dc85b30752)) (q (w 0x2e449188ef0f7a 0x2b9c44d8b63104e 0x3dc5a88735093e 0x43435981510232) (w 0x13742c581171436 0x1e6c2f480590b12 0x1ee00e85750082 0x10c2091c4570799))))) (q (q (q (q (w 0x1314064851d168e 0x1cd443485590d32 0xd8400e857516a2 0x2a43878430832f) (w 0x65a0fdc0f70286 0x16cc3ec85ed130a 0x1acc0a881fb0b6e 0x14dc08b8a1b021a)) (q (w 0x1e6c2f480590b12 0x46c31283610082 0xaa403d84dd0232 0x742ba8b510e6a) (w 0xf2c4e18b4a832f 0xaa40cb843908b2 0x1cd42f481230f7a 0x1acc0a880f716a2))) (q (q (w 0x286c00e8575021a 0x48e03d84dd022e 0x742ba8ae909b9 0x137408b81231572) (w 0x2e2c0168ba28247 0xb648a83f50692 0x19ec01684571119 0x25440dd818100ba)) (q (w 0xc9c0918503063a 0x45c50d81190c4a 0x1642c583a70b12 0x1374086811b0bd2) (w 0x1ec00e85750082 0xec455d8180805b 0xe8c08b8a1b063a 0x13742c5802d073e)))) (q (q (q (w 0x662016c5e900b2 0x10603a80730056 0x1ee171831d1349 0x11f403d809b1059) (w 0x17a4016858b08f6 0xb65a8805909ba 0x137401683130ec5 0x1d1200ec01d0aea)) (q (w 0x155453f843d144a 0xff425c827a805b 0x1d0400140599396 0x26e00a81210dca) (w 0x36c06c82d70076 0x169c2d6832b00fa 0x239c21286210bee 0xa08bc0af02ae))) (q (q (w 0xec00a81210dca 0x1f406d80d905ae 0x196c2d385ad0286 0x14f457a855b11ea) (w 0xfc419d85310a6e 0x1d3400e80af022e 0xc6c1918a1502ae 0x564a784788007)) (q (w 0x48658784331172 0x36401c82d70135 0x2a4066814301b6 0x169c2d6807d0242) (w 0x156c47a865b05ca 0x14c429b853d15ea 0x29fc4e583fd167e 0x7459a81570006)))))) (q (q (q (q (q (w 0x7541918a150e9a 0x2d7a04dc2a10636 0x1f3413d81ab06be 0x272c1fe87f51496) (w 0x26fc52840cd803a 0x3343a988410a7a 0x7418a809b0872 0x1c7a04dc31b0e9a)) (q (w 0x29fc59a80af02ae 0x1a9c26c8303114a 0x14f421c827b1262 0x7441f8a591082) (w 0x7541918a150e9a 0xa057c09b0636 0x29fc3a980038566 0xc5459a8af503aa))) (q (q (w 0x2c12090c31b015e 0x17dc19081810ff2 0x10e429b855b0cb6 0x4841fe80cd0a62) (w 0xc5459a81570566 0x285400e80af15ea 0x2be18d81d50646 0x11e41a482e5129d)) (q (w 0x14c429b829d11ea 0x272c1fe8b3f04f6 0x2bc00e800314fe 0xc8c50a81570e9a) (w 0xe18d81d50566 0xc6c21c80cd0ea5 0x3340018b38819b 0x2102001c31b15ea)))) (q (q (q (w 0x2bc0018a591382 0xc6c3a6801d0136 0x2a456f871e8007 0xc0c14f8ae3128e) (w 0xd2425b84d9137e 0x11a413d8a7f1262 0x16ec53a843908c2 0x20fc52c88410a7a)) (q (w 0x28543a6801d057e 0x26e001831b0646 0x2be2a183f90a61 0x336114874f025d) (w 0x144c0af85790e8d 0x2cf43384121966a 0x19c57782f70247 0x2854097c27b00ba))) (q (q (w 0x1d340578323032f 0x7419081810636 0x7ee41088ee8333 0xc840c0831b166d) (w 0x194c4d4855683ff 0x2074461811c8407 0x20843ad849111f6 0x82627e8b04823b)) (q (w 0xb942fb858b0ff2 0x156c47a8ae30cb6 0x8ce3a682a10576 0x6940e781c7004d) (w 0x174091402796ca 0x9c132c7f3039f 0xc840c08a15053e 0x26f405481ff15de))))) (q (q (q (q (w 0x6643a68323015e 0x2624119831b003a 0xc840c08b350a6e 0x7fc577811d005a) (w 0xc05789bd0a5e 0x272c57a874d0646 0x26c18a801d0332 0x9940c040278636)) (q (w 0x8cc0ff8aee8467 0x1d340578323142a 0x8ce190831b003a 0xa8414f88490349) (w 0x11f42ad83490726 0x186407b8653103a 0x474016842511ce 0x285411981ff15de))) (q (q (w 0x2bc57a80030646 0x14bc29b89bd0e9a 0x272c53f853507e2 0x26c18d801d0332) (w 0x3dc120411d804e 0x2bd401689fd11ce 0x38c24841a594fe 0x69606381a51036)) (q (w 0x38e24880e3092d 0x19c1b383810399 0x27f421286190406 0x69457780e3005a) (w 0x38e0638a7f15ea 0x29fc579802d0e29 0x2bbc02f8122834b 0x6940e6c821141a)))) (q (q (w 0x9c08e80e3076e 0x2bd40018323142a 0x272c3a680af0136 0xfc429785370636) (w 0xe00e81990a6a 0xc54091815b1669 0xc540904027941a 0x26c01384968137)) (w 0x285405780030296 0x7418d874d0646 0x9e057801c8007 0x9b8e9a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1499314),(4,98967590600839),(6,98967590600843),(7,1080962878159519856),(8,657604719695413264),(10,139102315454652),(13,846849518089030855946956030024),(14,242),(15,72846304000435343800713398),(19,16980287666),(22,1008923976758403161),(30,747805852612901954708832616486),(31,61662153550824910076674192),(32,4543774792309250200229201235247239),(34,114363102224523),(42,39216363952735839507381492535377657994),(43,963870386016215063),(44,1094492918897762454),(54,7711585796857854591121),(61,8744671025029327503514),(62,708186330525489717430808944659),(64,103375628089503363965288518),(65,14362787926),(68,534854176828936409132123234440),(69,134700644655253),(70,116560246309013),(71,10588976097641707798553),(76,133605830647955),(77,14295711922),(85,12987052816778924843040),(87,139104530112690),(94,716156463526002742),(97,98968060395688),(102,4868362682700463396139129754755119),(127,1135020364116910111),(128,6715331001493094449206),(131,12987052816778589241376),(135,8855279415932480438384),(137,972895731106586825),(139,460540294192295783837110362137),(143,9335174031208602861721),(144,1008911882129776671),(145,12483428368),(149,58035413048530560877863067),(151,1022433676128280607),(163,65288672696703320975310984),(178,711654513232846881),(180,864776900026572833),(183,1008893188151312417),(191,123709286506641),(192,1425454),(196,11437274089914821189654),(202,123708817023121),(203,1022433676129189935),(205,53174799136369103457312189370161373206),(209,123707608793247),(210,554661821993933521875865174038),(211,130304208887976),(212,98416089710726),(213,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(222,136355885244595),(225,10847144907794660253702),(226,12550004767),(230,1013426478418182175),(231,102264245444639),(232,819750800968704134),(233,1035927981531660455),(234,12483493912),(237,239478555724302879372056982676053456799775627191435274),(242,512562793087596885874910085255),(250,2170465435547780508135207559380998),(251,56825306493165181198278795),(253,1013426478485479628),(254,11843318655411645177888),(259,500915584819723041118006952914951292125218),(260,1139541010336292976),(266,124806650757288),(269,11142342363015744405542),(277,34155991763778151293124625),(278,123616834470152191827386402),(279,11806208971389213605905),(293,626470506182366823995866988688),(296,1080969475564880016),(297,114363102503110),(299,11289920815357093109778),(305,837769598330101906),(307,5132053778618777351656581466808352),(311,62476231120297846563851675032787419202),(312,117269494288329120636485649),(314,1349350272047792569611518550783156927389179926),(315,279794095989347741577211330592),(316,16980025523),(317,1884387),(318,15100747921),(322,2515308503280075497716417898545186),(323,1080969473349263407),(324,5903674262249404506251),(325,711652309847171095),(334,8892371093253520957623),(347,2398324453952576544793),(348,869296444452053046),(354,1139547609419391129),(357,702645114417979425),(376,2515266397298923014271456770277404),(379,127007821783185),(385,1139547611231428776),(389,9334867740801054752921),(414,15906513073),(416,14794739153262386675778),(423,8486430102296889712670),(424,7711671378445518160007),(425,12027736546106405347334),(436,8486475169637500305608),(437,1035945575932575878),(453,455612715245090992391564951686),(471,936862535504175239),(478,70126220951324129169359015),(479,307044495029234019142147137554),(480,864776897475911711),(483,1080972771884539985),(485,86749762154834878104272928),(486,1139547611097399503),(487,139104530333909),(496,72845344589573134576918664),(497,139104597450957),(499,1085494517279621265),(501,594276508710496062912792690845),(502,8265082710607321956496),(503,124528694017792039813840928),(505,1522279351851835410),(517,931043344219167655751412285492),(527,9002984002601855721625),(550,1121515618656968902),(552,616567590700032046229385224337),(555,136903762043084),(556,119311441690777),(567,1117015867454570648),(569,7121294492848293650486),(579,307039356319737415769300418588),(589,931005871429744064899861381174),(590,4316799350066922192914),(592,837771247731761298),(593,76171477306276165937881288),(596,206716307021912),(599,6494033124652764766344),(600,11806425149670160719904),(601,123708950913169),(602,75264635376620353927921863),(609,1040455773166624934),(612,12987016787981637378080),(613,14094409915),(614,2271889873848535090615370587144226),(615,13282196222757367775272),(629,12618009843415447429145),(630,74962256293718157952106630),(632,9335174030106943537182),(633,132506251927705),(635,911200040095977512602188775471),(639,132505379938449),(644,8782877627634299040958023794376726),(645,13577312604388730609711),(649,1008911876761067551),(650,1819518576525467666),(657,15054083459546891345990),(665,1139544311555858619),(669,13724936101522781667380),(672,1121529913046163637),(676,64639512227615910957281337215088304154),(677,1139543209493766261),(680,4888575734109611359928573638164505),(681,9298276039463032750258),(687,96718677764131256539545629),(688,1522279351851835399),(689,2398346975798534291481),(690,1121530463137374361),(695,1860035030454779926),(697,1008893188419747873),(699,9150512907648506642489),(702,9335147005763957432527),(704,37783396393906147640672288),(707,75264524642109965081100456),(710,139104597016685),(712,14351864145614343323654),(713,114363102060679),(715,14315123789751604543522),(716,2312442300355490579888528234397714),(717,14942159963120948469778),(718,15089733908562725388294),(719,15089887040847405711394),(720,3449143),(721,279807093454649707523289243680),(722,3514655),(723,3547423),(724,3449113),(725,3514649),(726,3547417),(727,792713258406576209),(728,3416349),(729,3383583),(734,11142297321521979711530),(735,14499591230488700059682),(736,14794739135668052885538),(737,14499591248083033849922),(738,3187015),(739,13892796555),(741,3350823),(742,11031603344631304355874),(745,3481903),(747,3186995),(749,14564319433),(750,1400667868462891030),(751,3383607),(752,29319845686869884500394006),(755,3547447),(757,711649014735487006),(763,3547457),(764,869298643206905995),(765,282280555201983913344918634514),(766,3318087),(767,14942313105852063088706),(769,1080944184179867760),(770,15052993570294320398402),(771,702641815480746012),(773,1116972981198831736),(775,1139547611030192328),(777,3187027),(780,3383639),(781,3449175),(782,12618117929806504124441),(783,3514711),(785,968389381894381703),(786,80273610948714),(790,3023201),(791,9187573055923462873261),(793,1008911880251703329),(795,11806208974138932191257),(796,55616823422433217888854151),(798,9335137963375833579550),(799,76473708761179823500034248),(800,12549611537),(801,16980541501),(802,1134987379708313724),(803,9335174031211086119112),(808,1950094376806252576),(811,34156139261156903793066016),(812,111611974123661),(814,977399330801057999),(815,282270278373146871828672757766),(816,133604085809291),(817,12655011433898922795096),(819,711654512695713825),(821,4464634531228745654297),(822,9335174031211086110920),(827,119311441674439),(834,864778000343957537),(836,972895730905047175),(838,8486466158037782855851),(841,139100838797453),(847,1117015867252736089),(850,13960339661),(851,1139547611231625431),(859,708166386717913395039578611738),(864,1116998272919207993),(870,139104395681965),(874,1008911880251326497),(876,123709286514833),(879,819750794995089425),(881,819735405792378934),(883,837749804301860922),(885,864771402066083904),(887,1085497266461343889),(888,7637861821471386755094),(891,1008886590141939808),(893,136903761952921),(895,837756402579759239),(897,8892371099851597406384),(899,138554640031945),(901,1135009372759752872),(902,819698566514982929),(904,134706483388595),(905,923349534779777160),(907,118211392749703),(908,36574286124867380446691360),(909,102266796220470),(910,8296297843674519892463142905856032),(912,927841582420713503),(918,65289410679054060817121415),(933,15436562534),(934,2064570),(936,118210990121095),(937,1117010367815549017),(938,711652310518341665),(954,11437274089914821238809),(957,8486430115490425069607),(964,62871263855890825760309384),(965,136904298438801),(966,111611974221965),(967,9298239982621621100591),(968,842273195540529183),(969,75264524642103368145567896),(970,12618009843414642122777),(972,8486511180284925698087),(976,7896134288640320413774),(984,8855473083357954695207),(985,123709554925713),(994,7600770210677578539041),(996,9298276039463033053394),(999,139101174472872),(1000,119311240405195),(1001,13893189833),(1002,7674534665130150518817),(1003,3088695),(1004,3449209),(1005,299615645461891771489036132384),(1007,1292599621294161976),(1008,3383599),(1009,117269494144196338226946082),(1010,134156727894231),(1011,36574286124865180886564896),(1012,12986944725439260139551),(1013,13872496542763753201752),(1014,29319698112917294823981078),(1015,9150666051479267770566),(1016,119311240388806),(1017,116562259992721),(1019,13893156945),(1020,11806425149669892284448),(1021,968386083359498375),(1022,1008911880251637793),(1023,1094477525801844870),(1024,11437526296992653131814),(1025,36574175493949131160223792),(1026,1080959577744744497),(1027,15100805274),(1029,1139547611231568050),(1030,9335174031211086151892),(1031,139104597442767),(1032,6752269527285920596103),(1033,3514721),(1034,75264635367604908268863694),(1035,1445708812874547232),(1036,9187564043225576104141),(1037,123708950970521),(1038,13893214362),(1039,29319845722916825407553568),(1040,123709286916303),(1041,1445722008624758840),(1042,2629943),(1043,5131749240533040831172977608613914),(1045,16926990787607296603275286),(1047,26599578080260235488083990),(1048,2547999),(1050,9150593984536427307062),(1052,9150593972441799458873),(1053,8301854576272678174774),(1054,14315123807345938333762),(1055,1139547611231617208),(1056,1139547611231699122),(1057,9298280537558256320614),(1058,1139547611231748312),(1059,1139543210634641553),(1060,114363102470279),(1061,14094557323),(1062,1134992875118403645),(1063,132505111175335),(1064,132505715417264),(1065,3481969),(1066,819754099772031030),(1067,127007553347719),(1068,118211460325511),(1069,972895731307823254),(1070,1116998273120780461),(1071,1035929631336022183),(1072,7933032288087505436807),(1074,65289669010057027776749704),(1075,2028404384168011861222355525255174),(1077,9298167906338033598497),(1078,1116998267818156087),(1079,1008893738108371040),(1080,4464580488031405129753),(1081,1441255788969918496),(1082,1116976274834137143),(1083,133605831155925),(1084,14094393503),(1085,13893214406),(1086,132505379938511),(1087,13872496542762075086873),(1088,96718529974000387191210001),(1090,16980476021),(1092,11807055682205630529568),(1093,7084261359569871495198),(1095,1445686270402904086),(1096,19647258430258388293386262),(1097,10552483413916058386463),(1098,16980082805),(1100,16980476085),(1102,7121204408759574691976),(1103,132505044328583),(1104,1693488158186602552),(1105,132506252411087),(1106,139104597442764),(1107,8855301948225745174700),(1108,139104395567261),(1109,614088082958482176057200468120),(1110,972895730905194646),(1111,127008023109834),(1112,118211594215559),(1113,936862535503896711),(1114,132505043869767),(1115,139102785249468),(1116,123709622509772),(1117,968389382498336903),(1118,136904298930380),(1119,13872496542762007986201),(1120,7084382990303170535576),(1122,76171514199764864320585902),(1123,58337054090517623562469515),(1124,132506252378321),(1126,15101141152),(1127,9335174030110903435433),(1128,12987016787981636993041),(1129,26296202859679909463449626),(1130,133605160050838),(1131,133604354621594),(1134,136905573990569),(1135,118211594494102),(1136,819734300642893855),(1137,819750799357165599),(1139,26599578134303431016529942),(1140,16309215434),(1141,6973675491067398676618),(1142,1139547607003398312),(1143,14094549196),(1144,11806479192865420607517),(1145,123708816728209),(1146,36574286084320138514333728),(1149,123709622419609),(1151,711654513233231905),(1152,1040449725517127830),(1153,26599578080272879938953242),(1154,55616491349509745386070151),(1155,123708951240857),(1156,132506252337354),(1158,1013428677642494097),(1159,100059853537310),(1160,1466515),(1161,10551929468962868559903),(1162,118761685926023),(1165,136904298914000),(1166,15906521293),(1168,130306021105866),(1169,10551929453568162258970),(1171,2515308503280075497729613917339700),(1173,1040455772629557383),(1174,1121530463808970968),(1175,16308740243),(1176,139104933011692),(1177,1654931),(1178,9298276039463033012434),(1179,36574286156395326617550880),(1180,11437373169657520209951),(1181,139104530301141),(1182,1040450275608510671),(1183,1121528814205984976),(1184,279794095952431733781381193750),(1185,1261651),(1186,596758433233301074223644999712),(1188,1121529913046376658),(1189,139104060186811),(1190,106115086336030),(1193,132505379922122),(1194,1121529912979284173),(1195,26599578134303431016529945),(1196,1950094376806318112),(1197,9298280541962209190092),(1198,1540340479806816278),(1199,139102516641946),(1200,139104530219221),(1204,103674723629439686550159392),(1206,13557522591),(1207,73450582312183234219262006),(1209,1139543210836074669),(1210,1117015867454570701),(1211,1139547611030266060),(1212,1720347),(1213,9298194954321929101383),(1214,16174932173),(1215,1139544311555858642),(1216,972895731106177177),(1217,132506990485680),(1219,1139544311555875029),(1221,1139543212782403790),(1222,87971601817750),(1223,1040449725516685447),(1225,14352192925980401221638),(1226,133605830836341),(1227,127008761258150),(1228,139104060137627),(1229,139102315307087),(1230,139104932552885),(1231,1040448076048294042),(1232,34155991763778153507848224),(1235,1139540460647637147),(1239,65288746528717261354746001),(1241,9298167937122211668057),(1242,34156139369260888915304480),(1243,968388282987135111),(1247,16980541613),(1249,10551785325185745502233),(1250,871613158451873708387380494358),(1251,571996609764109550677863374870),(1252,1044962121035997319),(1253,133605831139506),(1254,1040449725315375251),(1256,1121523315305160857),(1257,130306356682952),(1258,133605831139509),(1259,3367548648892260790728930442054176270729756678),(1260,8966135551548611543186),(1261,968391031765778567),(1262,67707557569739948162424879),(1263,1040450824827379878),(1264,8966158070098450612428),(1265,69823804979453883109982342),(1267,13557293213),(1268,1121528813870399654),(1269,1013424279059169433),(1270,139104597008563),(1271,113260302041135),(1272,12617969311018801094687),(1274,12987070831177165439005),(1275,113261375897744),(1276,927847086958313519),(1279,810742502202261534),(1280,1135039612819210412),(1281,8523328098446211088519),(1283,8301958174457740894356),(1284,86871083139119),(1285,65289927304997658451706002),(1286,123709286916241),(1287,8486466127797655748697),(1289,1121528814205984944),(1290,12483543070),(1291,945858186933665938),(1292,132506252411092),(1294,75264635322574957832405161),(1296,14094393501),(1297,1121524415823773900),(1299,9150548930945954291766),(1300,1117024664621293736),(1304,7084252339176946802713),(1306,7121262966551994310710),(1307,106115087073334),(1308,12953460790),(1309,1013429227600076960),(1310,1013428127618662560),(1311,900812294585450633),(1312,65288783476248604570755208),(1313,846764701547470988),(1315,1008925627905581208),(1316,9335151485171711508636),(1317,133605160050823),(1318,123615100178952994481725446),(1319,13557522589),(1322,9150620988537844391975),(1324,1139547611231748280),(1325,139104395829436),(1327,16309215386),(1328,133605092892873),(1329,11437373169657520111647),(1331,65289927304997659861041304),(1332,9150688561780017922200),(1334,16308986003),(1335,13893066891),(1336,1085484072322039943),(1337,1121530463808970936),(1338,1121530462734844057),(1339,123705595469969),(1342,139104933011644),(1343,14362820694),(1344,136904835883177),(1345,113812943544455),(1346,954876934147416199),(1347,123709555376335),(1348,139103321948320),(1352,14757953769650516557876),(1353,139104530112700),(1354,963870386419859479),(1356,73753441132027985081565363),(1359,6936754982421794029713),(1360,9150404801458388541468),(1361,15237406969485557424159),(1363,15033409632),(1364,138550679789622),(1365,1116971880478531615),(1367,927841589400092719),(1370,1085466478256726161),(1371,289712426013869455805281026054),(1374,1080977170870698031),(1375,123314123386407213708361757),(1376,1121528813870317752),(1377,11843201539279130247199),(1378,7674768860558251925640),(1381,9334831712004035788945),(1382,55617266144289887205113992),(1383,1085494517749383337),(1385,1121528813467672783),(1386,16913399920),(1387,113647623771502378138214455),(1388,9150512902143969075257),(1389,65289853400915678606860424),(1390,1135039612819316912),(1391,1008911880251736097),(1392,102264380407942),(1393,102266662387880),(1397,869295894763380881),(1398,79171951124511),(1399,13825949774),(1400,5132066197314019215469570044534936),(1401,15033909344),(1402,16644522104),(1403,927847080649941023),(1404,9150593986187239162008),(1405,12483739702),(1406,16912728094),(1407,15906480282),(1409,9335174031206992150696),(1410,16107651184),(1411,127007485648977),(1414,1040450275608486038),(1415,74961665925842512922214550),(1416,58337459990950886725853323),(1418,133605092483211),(1419,9297870667660967288857),(1423,1499182),(1424,8264843959342521901081),(1426,1013428127685410961),(1429,47153494035810483368894497),(1430,1302574),(1433,15975389310328250949664),(1434,12886425664),(1437,55616380669045303061651592),(1439,1139544310817661106),(1440,56825306493165181198278796),(1442,58034269170230913495998497),(1444,132505379922118),(1449,945854338441560198),(1450,837768496536436870),(1451,954877484105040007),(1454,13758849163),(1455,14094549131),(1456,65289853522512868277403784),(1458,13960339595),(1459,14429937811),(1461,113262650966160),(1462,1396198901371297842),(1463,1013429227600077003),(1464,1013429227130314905),(1465,9335147007962980688079),(1466,1139544311488717007),(1467,5132046379694514500566031740108832),(1468,702645114417717281),(1469,9298023790048297885727),(1471,1022431478515122314),(1472,123709554942105),(1473,534854175943384603354314457224),(1474,12281569311),(1475,716158662750707862),(1476,11677589535),(1478,96723215973969593341706272),(1479,1044962120432033961),(1481,1008911882197893153),(1483,8264961087019841667105),(1484,62266173684730159453765679),(1485,1531950),(1487,10670956561),(1488,130306356633800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c071c6390361 0x1d3415082a9166a 0x48c5cf8a14823b 0x208450681cd15de) (w 0x214440641998136 0xe8c19e85030692 0x14f449880af137e 0x28520e6c74d003a)) (q (w 0x80e59a81ff8632 0x8ce091817302ba 0x1d34452824189fe 0x2240ea42658746) (w 0xc6459a885d02e2 0x2a8a14bc14b1486 0x156c477865307e2 0xcdc09182a10fe6))) (q (q (w 0xa5c50a812102ba 0x160c12085030426 0x10f413285370a8a 0xe0c1c38a610106) (w 0x741d1833d0692 0x2bd45798afb0296 0xb1c04442418e9a 0x1f3c18481d50113)) (q (w 0x1d340a5812102b2 0xfc4477426595e6 0x754165866b0fe6 0x52c3e783090112) (w 0xd241c383830e9a 0x13fc06681808113 0x17dc1948221064a 0x5cc2ad81230cb6)))) (q (q (q (w 0x28540448b350552 0x2984041843d04ca 0xd241c18387070a 0x22645798afb003a) (w 0x161429b858b05ca 0x1f3c16840898e9a 0x2a407680ef0066 0x156c3298619084a)) (q (w 0x279c08a80a7023a 0x2bec33581d50e9a 0xcc3e740cd95ea 0x33450a812104ca) (w 0x2bcc21e874d0296 0x2bd457d866b03aa 0xb1c08a80e2819b 0x2cd450a87cf0612))) (q (q (w 0x334091817302ba 0x11ac1f8866b03aa 0x11e4499847d0106 0x2241a1839d11d2) (w 0x22642c585850a6e 0x1d340a5801d0482 0x26c57a8af315f6 0x2260cc8003039a)) (q (w 0x33635585790d65 0x5ac59a815303fd 0x90c163833681c7 0x1e24073813e823b) (w 0x2b8c11e821315d6 0x162c2c48545023a 0x7fe3a6801d0612 0xd241ca88490361))))) (q (q (q (q (w 0xcc03880510092 0x2b2c1fc830b15c6 0x285408289e708f6 0x12240a581ff0242) (w 0x38c066801d125e 0x80a071c2330e9a 0x38c0ea817102b2 0x48424b8af28243)) (q (w 0x11f2044c14b0112 0xbfc086858b00f6 0x7fe17a8b928243 0x80e18f831315bd) (w 0x2240a584970242 0x1b1c0a786728467 0x1a1413e86670d5a 0xbd40ff81a30483))) (q (q (w 0x274a0d1c1210296 0x23342c4858b0a86 0x7409081a30406 0x68e04482330296) (w 0x19120ffc3130111 0x1d8a101c6250ae2 0x57c3d142338ae2 0x99628985710ed6)) (q (w 0x47214bc53d0a59 0x5dc144411d831e 0xa264258b5e82ef 0xfaa14fc4a50999) (w 0x58c0cd42bf868a 0xb0e0af88268337 0xafa13ac44904e9 0x8cc3b542bf868e)))) (q (q (q (w 0x9940a588068467 0x7fc044831f15fa 0x15c41e042cb8346 0x2bf4165810d16f6) (w 0x2240d181ff063e 0x68e22a8a4a8113 0x158c34c827d15d9 0x20a0ffc0f70e6a)) (q (w 0x10e42d98a4b1246 0xb2e196881f0bda 0x4a424680470b5d 0x17bc2fa85b11026) (w 0xdd41cd85fe808f 0x4a4245848d081a 0x16cc2d88627024e 0x6bc3f185490b6a))) (q (q (w 0x894023832b0546 0xac16582210446 0x1e6c242805d0cf6 0x1be418e818103fe) (w 0x158c34c876f0f4a 0x1cd408686b305de 0xd9413d404781ee 0x272c094c437024f)) (q (w 0x50c04180a907fa 0x224001801d1246 0xb2e22d8a4a83ff 0x743b180470f7d) (w 0x46410180890006 0x25ea023c74d0236 0xfc423b84290de2 0x22400e827b0a6a)))))) (q (q (q (q (q (w 0x80c0ff85b70c36 0x3dc3a6811b0232 0x15c416bc73d0172 0x280216ec003008e) (w 0x1e3c421868308a2 0xc740c08229044e 0xc11082dd0956 0x11c2b8876b0e9a)) (q (w 0x215c3c242dd803a 0x15c428783b700ce 0x202177c5b910a6 0x133c19f837106f2) (w 0xbbc18e872285f7 0x12ac5608ad505f6 0x464101801d0a42 0x15542db861b0236))) (q (q (w 0x18ec2e086150542 0xcb417682eb0b7e 0x1eb43a6810d0d76 0x17b419782a50e12) (w 0xbbe2b8876b0b66 0x2afa16bc00305ad 0x1e8c24587ed06de 0xbbc21c8467105e)) (q (w 0xbac152859f05ae 0xb74196832f05da 0x22416580830172 0x43435d87730ed6) (w 0x189c2f687ad0e12 0x15c439e81ff0b66 0x4641018003008e 0x7407b874d0236)))) (q (q (q (w 0x10e403f80d885af 0x20c2ec8a4b04ae 0xbac0ec82dd0b82 0x2b4147832f040a) (w 0x1a8415386370eea 0x22400e852105ae 0x43435d876b05a6 0x16842d487ad0e12)) (q (w 0x7fc2d985ed0b6e 0xc02385710e7a 0x1d3408d81190406 0x10e445042d781ee) (w 0xb761fe8a4b0a62 0x12b414f82290385 0x21c4f884290882 0x192c2e482570816))) (q (q (w 0x7642e085bf0bb2 0x20c05c8a6311a6 0xcac10282eb05ba 0xb5c3e582a9065e) (w 0x1f642d0861b0bda 0x1eb40ff85b70b66 0x1dac35d873d0e12 0x148400180470ae2)) (q (w 0x3dc1698089003a 0x4641018013021a 0xd4a023c74d0236 0xa4c25681c300ce) (w 0x18542e283f3010e 0x2afc1a0883d0b96 0xdc42458483080e 0xb1c1608008853f))))) (q (q (q (q (w 0x1d34189804685af 0xb765548734808f 0x60402e890d0d05 0x187435042ef863a) (w 0x27c421c89b305de 0xbbc35042fb8842 0x108421c89b30886 0x156c00b8ab685df)) (q (w 0x5e01d8a631272 0x5c15483130ed5 0x179c329892305de 0xbec31086190b4e) (w 0x1f2c23d83f107f2 0xb4c044801d0a42 0xc16e80470e9a 0xe7424840178ee6))) (q (q (w 0xbee023847a85df 0x1864185c95d0765 0x256c56a84b10bda 0x1a0c07f87f30d4a) (w 0xc740c080b900ba 0x3fe3a683130ed6 0x11f4341838f1509 0x1a340fc81b300ba)) (q (w 0x19c3c282f7063a 0xb94171805d0d06 0xfc420183f901fe 0x5c18e818105f6) (w 0x10843a68089003a 0x5e00182dd008e 0x80c07fc3590691 0x1fcc02283b30d4a)))) (q (q (q (w 0xfe420180670efa 0x1fcc1854045803a 0x19c2f6877d0c32 0x11417182e5065a) (w 0x22400e83f107f2 0xb7405c80470e9a 0x11ec00b85710006 0x8442824045808e)) (q (w 0x1bbc1d8838f00f6 0x2b54033877d07b6 0x1d8c02282210452 0x5c2b880470e9a) (w 0x15c4576874d0626 0x5e3a68b9b002e 0x5c04183fd05f5 0x1e8a00bc01d0006))) (q (q (w 0x15c43e54045954e 0xc7c57e40478f7a 0xefa00bc74d002e 0xa3c136841100fe) (w 0x2c4156887f01b2 0x18842f385ad0886 0x156a03dc6190ca6 0x4145c341f9912a)) (q (w 0x304193830f05c7 0xdfc01442fb836e 0x78c060849708d6 0xe0c235430b8c72) (w 0x304076830b0332 0x1f640fc430b8136 0xc940c088810be2 0x5f40bd802d0246))))))) (q (q (q (q (q (q (w 0xbec17180a70616 0x30400380170112 0x2bec57a82a90136 0x234410441f98006) (w 0x17d44ba881300aa 0x48c053888101e2 0x5ec0ba8af3005a 0x304003800502fa)) (q (w 0x290a02ac21715ea 0x15407580a70d26 0x156a02ac0c1000e 0x1f6421c8209910a) (w 0xcac05385f101e2 0xb8e172830d0422 0x10e4128854b0ab5 0x3c607580f102f6))) (q (q (w 0x3c405381751485 0x83419785f10fb2 0xc940c080550442 0x7e41688ae305c6) (w 0xc9c21080170112 0xaa404d80c1000e 0xc18f8afb15ea 0x17c43ec820880ab)) (q (w 0x10e45c0802c81e3 0x3c44408b2c82eb 0x48c57183490a02 0x154018802b005e) (w 0x2bec154809b0112 0xc7c57a81750006 0x125a02ac0170842 0x215c57740f182fa)))) (q (q (q (w 0x2cb43ed82670e96 0x22641d180f115e6 0x2241a483e3160a 0x15140018afb0552) (w 0x3aa0bec017003a 0x11f413f8283028a 0xe5400e85450b12 0x3040028503113e)) (q (w 0x226401883430376 0x26c0ba805502fa 0xc7c210801715ea 0x2bbc1db8b7e80ab) (w 0x17d440984c9091e 0x51600380050ff2 0x14f433684691259 0x7345bf8aee82eb))) (q (q (w 0x1c002808904ce 0x5d458283250302 0x14f4298884104f6 0x2e020bac01d002e) (w 0x26fc10a417d88ce 0x5d421c82c513a2 0x14f413d817d15e6 0x5c00e80551082)) (q (w 0x9fc4604055863e 0x29cc49688510b12 0x10fc0a28b050cda 0x14f457d81d5054e) (w 0x9ec1928181064e 0x10e42b74145803a 0x73419584910bda 0x514579858905ca))))) (q (q (q (q (w 0x210429e853107e2 0x2c400b8089003a 0x2bec02a81d5054e 0x17020a2c003063e) (w 0x95c2fb85d9045e 0xbb4174865b0e92 0x33445f88f505d6 0x67404381050a6e)) (q (w 0xa44147847b0a62 0x10942ef812307e2 0x14844b483ef02fe 0x2c400b8089003a) (w 0xc57d81d5054e 0x5143a9809b15ea 0x26e2108055063e 0x11ec0cd81050199))) (q (q (w 0x196c1f885f70b5a 0x2c445f866b0e32 0xb541474175854e 0x1ec2fb85e70656) (w 0x14c41f884250c42 0x26c57981750a6e 0xa9c0a28af50ea6 0x148402a81d50162)) (q (w 0x5c2bd8089003a 0xc18f8afb0842 0x6bc3a085fe80ab 0x9ac1cc840f06ee) (w 0x15740ce81d905aa 0xa3c24584a90ab6 0x179c31386530522 0x69421286210c32)))) (q (q (q (w 0x81421e84890842 0x5164c985968137 0x18920bac6e50dce 0x5d42bc86f9028a) (w 0x5d61128b2c828b 0x1b9c066810b170d 0x1d220bec2e705d6 0xcba0bfc7a50af2)) (q (w 0x18842fb832b0136 0x26e21e82a9084a 0x66e3b785790e81 0xdbc1cc840f124d) (w 0x108c2ad848b091e 0x17d430c87d91026 0x69621e85ed0be2 0xcbc10281750289))) (q (q (w 0x7429081a50656 0x6aa0a2c19b02fe 0x181425f859d0072 0xdbc26283990e96) (w 0x123c0df84ad0696 0xa34211855d0916 0x177c30c87d91026 0x17c42fa853904da)) (q (w 0x5f419588f50bda 0x2ec0ea8145035a 0x26c05480b1016a 0x15ec00e83f10806) (w 0x10f4154819b02fe 0x33417486e68073 0xa2423d81050222 0xe4298853711ea)))))) (q (q (q (q (q (w 0x5c044801d087a 0x2bec57a82a900aa 0x2d5201cc003063e 0x11ec14485450222) (w 0x2ee00b801d0a62 0x1092078c19901e1 0x1d4c058814592d2 0x2ec1f880f103aa)) (q (w 0x2bd4154803915e6 0x2bec21080170112 0xe602a831f0006 0x18842fb887314f9) (w 0xa8457981d509d6 0x211452c84630df6 0x454330834309ae 0x9ec1f884030356))) (q (q (w 0xe4420853d0a62 0x5c044801d00aa 0xe618f800315f6 0xc0c13d89bf1439) (w 0x5c00e88410a7a 0xdcc03f85fa80ab 0x36c06c828f0f2a 0x194c2d685e70c32)) (q (w 0x156c1cc84070cb6 0xab429b87e70e32 0x742908af50a62 0x2c40cd817f0112) (w 0xfc421f800315f6 0xb1c1608ae28177 0xe418c8b3481e3 0x66424b4039863e)))) (q (q (q (w 0xc5c097818082eb 0x150c00e8535025f 0x18644f883f10a62 0x2bd421e848f0c4e) (w 0x22400e83b700aa 0x2bec01c8a15002e 0x5f60ba8af30006 0x1ec16c85e71271)) (q (w 0x2ec4f889570c42 0x15ec044801d0a42 0x28540018afb002e 0x5a05dc5550072) (w 0x1d41e341998b12 0x109c27e82130696 0x156c329858b0c32 0x3c40cc85370fce))) (q (q (w 0x22421e80bb03aa 0xe450a80b9002e 0x5d4579800315f6 0xcd419882a102fa) (w 0x1d402a8af480eb 0x2bc097852e80eb 0x5c01c8a15003a 0x100c42b81b081e3)) (q (w 0xd2401a80ea825f 0x285c045838f0122 0x1d2a01ac47b08f2 0xfc409789f10cc6) (w 0x19c5778b65006a 0x160c199851b160a 0x14dc00e87cf0612 0x285421e83170302))))) (q (q (q (q (w 0x22e08e81ce806b 0x22c571823d039d 0x742a28035066e 0xd650a83170302) (w 0x754045c2ad0175 0x2bd421e80f1006a 0x5f4057807500aa 0x7457d817515e6)) (q (w 0xc4c01c80170006 0x1d621e8718806b 0x156c0ef8561053d 0x123c24082710c26) (w 0x155c4f884270916 0x1f642d0861b0c4e 0x33444985b70b66 0x14840c781850246))) (q (q (w 0x2e40cd817f003a 0x22c57d40bb887a 0x15457a843d0006 0x1644138408b8626) (w 0x122c247805b0902 0x3e430c86e50c4e 0x239c21280fd01f6 0x14dc05d405b8172)) (q (w 0x33402d83f10a62 0x7540c781850246 0x22400e843d0116 0x5fc0018afb006a) (w 0x2bd401c8a150336 0x23a02dc31300aa 0x7429888930a6e 0xab401c8a150112)))) (q (q (q (w 0x16c579819303aa 0x2bec02a8af5006a 0x1ea045c0030626 0xfc4473842501fa) (w 0x7543a980cd0116 0x16c5798193031a 0x285405c805515ea 0xc01a831315f6)) (q (w 0x15ec044801d0a42 0xd601c8421002e 0x2bba02ac443022d 0x10e4248882100be) (w 0x7540c88123028a 0x26c579817500aa 0x22400e83f107f2 0xe450a80b9002e))) (q (q (w 0x2cd40018afb0552 0xe740fd405b806a 0x10e401684790922 0x108402d85310a86) (w 0x219a045c01d002e 0xec00c819d04d6 0x109c10281d9010a 0x248c148828f13e2)) (q (w 0x169c2f38619065e 0x156c32d86530bee 0x14c429b808b11ea 0x22400e82a900b6) (w 0xd459a819b02fe 0x2bec01c8a150172 0x1324577405b8006 0x47c5798b05103a)))))))) (q (q (q (q (q (q (q (w 0xa840ea8a7514e6 0x1624172832b0c6e 0x188430c85f70c4e 0x2e4473842501ee) (w 0x2b8a042c01d0a7a 0x1624498827f0422 0x21421c883f11ba 0x14f4298827b07e2)) (q (w 0x2cd402d8af51082 0xc00e8afb142a 0xd401c80170112 0xbf417c821480b7) (w 0x2374045c589010b 0x5c00e88410a7a 0x1fcc555408f80b6 0xec41c78b568137))) (q (q (w 0x29bc305809b0177 0xc740c083f90806 0x10e404780390db6 0x2e243c1801d00b6) (w 0x10e404786db063a 0x182a078c05b0072 0xecc1a4839306b2 0x1e0c04d881d08fa)) (q (w 0x239c07b8b9b00ce 0x1cec05c840307f2 0x224001801d0db6 0x3c41f8805b0072) (w 0x3f6166808a81f7 0x45e2fb86430655 0x3f454a84250c42 0x22a07ec4210542)))) (q (q (q (w 0x3f452c811f89b2 0xe404480030d8e 0x3c41f8805b006a 0x3ec420827b0a7a) (w 0x47a07ec017003a 0x29f400b411f8a7a 0x2bfc2c2412f803a 0xdfc473834901ee)) (q (w 0x78c16684c1152a 0x47c52c812f010a 0x23c13d841301fa 0x3c407d88410a7a) (w 0x224001801d07e2 0x16c01c8421002e 0xd0c3f888ee810b 0xbc0f8408f86fe))) (q (q (w 0x11ec48e899881e3 0x14c42a1834900b6 0x3ee00e8017010a 0x1b6c07ec1c500b5) (w 0x21400b880b0072 0x26c1d9411f803a 0x1e0c1ab831d0302 0x14d413d80fb023e)) (q (w 0x150c01c86db00b6 0x5c042880b0a62 0x222c3614085803a 0x5c4cd805a8137) (w 0x47e0e2809a81f7 0x18c43f385f71111 0x27da097c4c90772 0x5d6367827d063a))))) (q (q (q (q (w 0x1b1c1d486d7025e 0xc7412588fa825f 0x5f64648a1904fa 0x12ec12385270115) (w 0x13ec1a484d307ce 0x18c20c7c4ff128a 0x1f9c2478537022e 0x1b3c0c786690776)) (q (w 0xd2c1a7812f02fa 0xa2c1f786190846 0xfe41f883a9028a 0x5d434341178d8e) (w 0x1b0c08b8443087a 0x5c044800301fa 0x21402d80350072 0x3ee00e80fb0752))) (q (q (w 0xd402d8039023d 0x3ee001808501f6 0x3f64518b730921 0x156c2ab82ab053d) (w 0x16cc3ec85a10c4e 0x248c48180130b6e 0x14dc35680f70dd6 0x14c4510847b0512)) (q (w 0x1d5c044852107e2 0xc39380b90ebe 0x16c5368085087a 0x19ca08bc01d006a) (w 0x47e01a805b0c82 0x248c36084390fbd 0x14dc07b827d01fa 0x45c298847b0eba)))) (q (q (q (w 0x5c044801d07e2 0xc39380850aaa 0x47c01a80fb0eb2 0xf5442486ea822f) (w 0x207423e88d70726 0x2e404488e701ee 0x29b408f80030e4e 0xd407d875900b6)) (q (w 0x1d7208bc117003a 0x45c21c843d01fa 0xd400b801d0eb2 0x19e208bc0fb010a) (w 0x16c42487f30c82 0xe4c37b8085087a 0x11ec23e88d707f2 0x3f402d8a6d103a))) (q (q (w 0x10f400e80170872 0x12b41a9411f810a 0x4bc0438428825f 0x193c2eb840b04ae) (w 0x6bc2cf85970bfa 0xcbc13582ed03b2 0x1f6430d85ed0656 0x1ac42db85b30026)) (q (w 0x248c469882b0dee 0x47c07b811b021a 0x1bd441a88390172 0x148400180fd0f2e) (w 0x108400b857b0112 0x3ec2aa82d3006a 0x110421e8439022e 0x7402d8a6d010a)))))) (q (q (q (q (q (w 0x9f43208674810f 0x10f404387770d22 0x3ec042805b0886 0x5141e58912810f) (w 0x23d2097c0b9023f 0xec29b865f04d6 0xfc449c80190a62 0x25a40a285df084e)) (q (w 0x7429082c307de 0x16c16980170112 0x4ba00cc0b9010a 0x224001872b15b2) (w 0x3ec0428555002e 0x1c72097c087022e 0xbac1e18abf0bee 0x23d43f380750cb6))) (q (q (w 0xbb432841758ab6 0x9bc116859f0cb6 0xe6424083c30c0a 0x1faa0bec0ab091e) (w 0x5f431487d9132a 0x148413d8733098e 0xabc2bd8089003a 0x16c0908aa10562)) (q (w 0x1b843948555002e 0xaa400187370e62 0xbdc471417d810a 0x21c0be831d015e) (w 0x5c00e805b025e 0xc04281170552 0x5f60138016815f 0x63e00b89210b09)))) (q (q (q (w 0x22439b80af02e9 0x1cc43708729010e 0x63c29b81210d52 0x45c40e80f70586) (w 0xc02d8017010a 0xe3c4a9812f071e 0x1b8a0c7c12f02fa 0x64643e8b65113e)) (q (w 0x2bc452853702e9 0x1cc435481910e6e 0x22400187290dc2 0x29b40438117010a) (w 0xd2402d8121003a 0x4bc00b817d031e 0x51419d8018815f 0x22405780b90552))) (q (q (w 0x21c08b8085002e 0x2e4154811e8033 0x45c04280170112 0x23ec35b40af810e) (w 0x11e423d838f01ee 0x15c12988fa823f 0xfc421184250696 0x10844b483cb023e)) (q (w 0x15c5b886c080af 0x2bc39780fd1042 0x74043812f0032 0xe400b80890006) (w 0x5f40428555006a 0x20944004019822e 0x9b4256832b00af 0x20429d801b05d6))))) (q (q (q (q (w 0x1714309864d07e2 0x20f42ff84870a62 0xe6420783770a6e 0x2ac247855d0ab6) (w 0x148431086310cb6 0x5c2bd8089003a 0x1b2436386c301f6 0xd400c809b0da2)) (q (w 0x21421e80030072 0x184411783c88103 0x2afc2e1822d0b3e 0x1b5a043c4810732) (w 0xf0c1a48669108e 0x123c043836d078a 0x1b4436486bd0156 0x2002043c221087a))) (q (q (w 0x6c05a84ad093a 0x148c1f88371084a 0x14dc2cf85310c1a 0x1f642ae855b03ba) (w 0x21c31386290c32 0xb4c00b801d05d6 0x1af4361817d00b6 0x179c21e80fb0da2)) (q (w 0x17dc195832f040a 0x6404d86c70102 0xc01c8035010a 0x2ec2f5401b8112) (w 0x1b3c536882116ca 0x1b2c09086a30036 0x7407d817d0032 0x6602d8039002e)))) (q (q (q (w 0x6e29b83fd0a61 0x20c32980358ab6 0xe600e80030032 0x70c255827b1395) (w 0x16642e4828d0432 0x6404185210b7e 0x162a02dc01d0006 0x14c410f8545034e)) (q (w 0x8940c083fd00b2 0x2cc05b805b03ae 0x16cc2ef81430152 0xbac17682210072) (w 0x224195832f05ca 0xc00c8083002e 0x1f6401a4039803a 0x6404180390be2))) (q (q (w 0x6aa01ac01d0006 0x7fc52f811b0232 0x196c2d389cb0073 0x20c01a87490952) (w 0xd600e80030032 0x224174801b11e9 0x7400180190106 0x1661b281aa8037)) (q (w 0x297c21b811b0232 0x196c2d381430152 0x14c413d85370ab6 0xd439283fd1396) (w 0x6404180890036 0x6aa01ac01d0006 0x11ec23c83910122 0x292c219827b13c2))))))) (q (q (q (q (q (q (w 0x5c59f83fd1396 0x7400180190106 0xd601a843900b7 0x46c08c81ff0355) (w 0x1b9452f85a51396 0x1be440085790bca 0xd40d0819d0dc2 0x7400180190106)) (q (w 0x2d9c4c781aa806b 0x16c13d845916ba 0xaa457d83fd1396 0xc00c80830d82) (w 0x2061938555003a 0x10dc08d83650bd5 0x1162042c3fd14be 0x14243438669108e))) (q (q (w 0x17240e180d9044e 0x16642df800100fe 0xc9c148828f03b2 0x8842f385ad0872) (w 0x212000c6d10d7a 0x40548a5f0232 0x12ac290831f0d86 0x10dc08880588003)) (q (w 0x1661fe8b1514be 0x76406c807f0b31 0x314148828f03aa 0x285437280590152) (w 0xcbc0008afb02fe 0xbb42fb85ad0bce 0x156c47a865b05d6 0x9ec21c85370036)))) (q (q (q (w 0xff44e5805b0a62 0x20c00b80890a42 0xd400e80030032 0x45423d40018102) (w 0x16406780cb0356 0x20c1fe89cb04f6 0x6e00e80030032 0x7fc49782890355)) (q (w 0xff457d8a15019a 0xc00c80831396 0xe43544035803a 0x169c01a81210d46) (w 0x10e429b855b0cb6 0xff44e5805b0a62 0xc00c8083002e 0x400d8081003a))) (q (q (w 0x23c5d0858a8003 0xff402d8b3f11d2 0x7400180190106 0xff400dc4cb002e) (w 0x7400180190106 0x60418c8196806b 0x272c01a8b35062e 0x20c00b8b3f0002)) (q (w 0x600e80030032 0xff4405801b15e9 0xc00c8083002e 0xec2000c001003a) (w 0x130200bc7d313a6 0xd626a801b909e 0x20c1fe89790001 0x600e80030032))))) (q (q (q (q (w 0x12d2001c18d0929 0x2c8434a40398a7e 0x98429a405982ca 0x844061405b8802) (w 0x1fe4208a7d1262 0x2060a5813d15bd 0x1f0a042c09b0db5 0x21e39b87650552)) (q (w 0x24c2044c23913ed 0x2cea047ca7d0422 0x7ac28b4091817e 0x150c4f6409b8a36) (w 0x1244217837d0692 0xaa42ef83ee815f 0x44437540b39002 0xc8c3fe40b5822a))) (q (q (w 0x2ee38d873c816f 0x74000827b1531 0x1d740b38678818b 0x3b2065c1690d62) (w 0x2bba07dc02b02f6 0x38c26289b5101e 0x2bcc1d18a59160a 0x119c37d82cd0c8e)) (q (w 0x24c427a846908c2 0x9e406188dd0872 0x1d3429e808f0002 0x4ac24b40e3803a) (w 0xe8c578831508fa 0x183c13d80c5073e 0x29641c484df09b2 0x23743538a7d1262)))) (q (q (q (w 0x23c00082790186 0x38c00e874d0a7a 0x1284497830e818b 0x30c06282c9057a) (w 0x29f4047800104f2 0x1a12062c74d003a 0x201a071c2f505fe 0xac25740fd821a)) (q (w 0x28341f482be822f 0x47e4798a3d1172 0x47c47983d91479 0x4865698490823f) (w 0x3b2095ca270935 0x2372097c0f30502 0x95400041698a7a 0x1c9c0ad866e82eb))) (q (q (w 0x5fe0b48b0282fb 0x9420c7c2290a19 0x1d620c8c20d00e2 0x10ec55f41938f8a) (w 0x20cbc48d0fd2 0x27ba0ccc01d04b6 0x9fc58141a18fe2 0x69653e883f02d2)) (q (w 0xff4458829d03a1 0x2144260884f043a 0x296c1a4835b09a6 0x58c35841a7916e) (w 0x2fc06486ea835b 0x69604781a4835f 0x27a450981e10b0d 0x5f60be86c28377)))))) (q (q (q (q (q (w 0x3b2060c0c10291 0x106c07f41c38826 0x20444d7802912ea 0x1dc0c8824d03c2) (w 0xc5401584b3018e 0x64618d80c481ff 0x73618a83230c65 0x1fec3f98713136d)) (q (w 0x52c0e8c02b06c2 0x2da0ebc0c713b6 0xad456640b7862a 0x1fcc052806c83b3) (w 0x12bc027820b00e2 0x2941ac846a83bb 0x71c40889af0052 0x2b7c0ec81dd0012))) (q (q (w 0x2dc01581d70646 0x31c0c883150296 0x11ac1c18848816f 0x3cc20d88610322) (w 0x31c0e382bb1022 0x7441b081a083af 0xc8c063868913b6 0x9420d0c3210302)) (q (w 0xe343f983510396 0xd640c8831509ce 0xd240eb80c7113e 0xd241ac87f1071e) (w 0xe0c1d741cb871e 0x9420e8c19108d6 0x254c18a81dd0642 0x7440978b830012)))) (q (q (q (w 0x75c06380070396 0x163c3a641a18342 0x10740e5c20f0416 0x31c09780ed0012) (w 0x7460d0831b03ae 0x3ac15a81cb0011 0x6840e8841b0832 0x68618d81d7018e)) (q (w 0x15420e1c4170385 0x48c1ed847b01ee 0x29fc02a83f100ba 0x28540ab82b30e2e) (w 0xc840c083230536 0xc6c59a8af503aa 0x1560c883150002 0x21f428d8ab5039d))) (q (q (w 0x400e84fd1276 0x26a0e5ca150e9a 0x29c204dc93b10fa 0x7ac4e4827b12c2) (w 0x25fa0e7c09b09f6 0x74646b834908ee 0x147456784e104f6 0x75e04d84fb0762)) (q (w 0x73c0eb851103e1 0x72c571802f0136 0x6041918299052a 0x96412e874d0642) (w 0x15600e800100aa 0x6441c28a0309c9 0x162a04dc1ef038e 0x1cb407980a70266))))) (q (q (q (q (w 0x140c49d83490712 0x31c04d83b1071e 0x7bc3a68055000e 0x96412e8ae303da) (w 0x1d4a04dc01d0002 0x1574099c4390d12 0x55c3fc85f10fb2 0x285404d81d50566)) (q (w 0xc5459a84c50646 0x154582819115ea 0x26e00e800104ba 0x412e81910265) (w 0x15f424b4133803a 0x1f6c27a814b039a 0x75415981331006 0xc5459a82290e9a))) (q (q (w 0x2c140c88af5098e 0x15400e800104ba 0x72c15d80f08397 0x60404d89c90e96) (w 0x97457181c70642 0x26e00e800104b2 0x9440c1827d0341 0x31c0f283210dfe)) (q (w 0x7a40f38315038e 0x2c7a063c1eb1392 0xc8c3a580c70396 0x2b8c04d81eb1392) (w 0x412e825900aa 0x2ccc32d409b803a 0x131450a855d02ae 0x72c3a589c90646)))) (q (q (q (w 0x2cd40ea81330566 0x2c140c88af5062a 0x974190818100aa 0x2dfa063c01d0002) (w 0x144e4892b1452 0x26c0db8191000e 0xc41c640f180aa 0x206c05b413386b2)) (q (w 0xb44d040b78296 0x741db8b7315e6 0x2c1459a82290e9a 0xec41c781d08343) (w 0xc5434481a10266 0x139c13d83210302 0x3c43a584c7036e 0x154582819115ea))) (q (q (w 0x1d3404d80c7016e 0x4ce00e800104ba 0x1bfc4df81bd08f5 0x48c07f817b0306) (w 0x23ec22c8af30456 0xc840c083b1071e 0x64457a874b098e 0x31c05b8055160a)) (q (w 0x412e874d0136 0x3c400e81330872 0x2dcc4d08af28137 0x4cc21c809b076e) (w 0x3c43a584c7016e 0xc840c08229018e 0x2cd43a68af5160a 0xc5400e800104ba))))))))) (q (q (q (q (q (q (q (q (w 0x268202ac0550322 0x97c000409b8452 0x7402a831b15c2 0x9640de8a4880ab) (w 0x11f408580010e9a 0xc6c062831508f2 0x15600e80550726 0x1fe205bc7c91229)) (q (w 0xef425e40c783fa 0x278c011871681e3 0x44c1b440238986 0xd2401c842e81ff) (w 0x62c08f403988ae 0x47e15682908227 0x16cc30d86271389 0x15c434c41238b6e))) (q (q (w 0x1c442c441338d42 0x5ee00e800105b6 0x1a640bd85710d41 0xa6c131419183aa) (w 0x9e421980af0126 0x28641ee8b3f07ee 0xc7c0ea40938922 0x68653e801c815f)) (q (w 0x2be34a80af0ea9 0x7520dec9cb0039 0x71e057868f0626 0x413c891104c5) (w 0x73605681908397 0x2a220e7c5350039 0x202c00e41d18612 0x75e3ff801c83ab)))) (q (q (q (w 0x76600580070002 0x23c20eec18d01f9 0x115424a41df8d82 0x7a61208ade83cb) (w 0x7ae3c285710ef9 0x15c43d741ed80ce 0x2be057868e83e3 0x28c1c38a3f01dd)) (q (w 0x19920fcc1b91482 0x1a1a0fdc66902ae 0x56e0fd816d02b6 0x720fdc3fd0039) (w 0x14ac00e41fd8a62 0x81629e801c83ff 0x72104c5430039 0x100c00e420d87f2))) (q (q (w 0x846294801c841f 0x72109c53f0039 0x24c400e4219926a 0x87e49d801c843b) (w 0x72113c3cf0039 0x261c00e422d92aa 0x8e6353801c845f 0x72120c66d0039)) (q (w 0x14cc00e424b90ee 0x9464ec801c849b 0x72129c9d50039 0x235c00e42578a82) (w 0x96e4b7801c84b3 0x7212ec8410039 0x292c00e425f8aa6 0x99e3f2801c84c3))))) (q (q (q (q (w 0x72135ca590039 0x2bc400e426d94be 0x9c658a801c84df 0x72140cb3f0039) (w 0x23a400e40998132 0xa2e4f0801c8507 0x72146c2970039 0x18bc00e42958e22)) (q (w 0xa66290801c852f 0x7214dc2cb0039 0x23c00e429d9292 0x5fe0bf801c811f) (w 0x7203fc07f0039 0x16c00e416982d2 0x69e0d3801c80b7 0x7214fca930039))) (q (q (w 0x68c00e40398072 0x6960d2801c8347 0x72155c8d50039 0x2dd400e40b7816e) (w 0x76049801c855f 0x24e1848a9f0571 0x19ba158c34315f1 0x28e419b42b384fa)) (q (w 0x5e40828806856b 0xaf655781808577 0x2bea15fc13500dd 0xe7447742c3863e) (w 0x243a162c28303f6 0x243a164c15902e2 0xb2e3548163029a 0x59c159c2b30e5d)))) (q (q (q (w 0x53c15942cd82d6 0xb34393894d02a6 0x1c402480bc859b 0x39c25742d18292) (w 0xb0404982b9146a 0x2e5c3938309056a 0x24e161827d0296 0x24e04982cd0d51)) (q (w 0xb0e04982cb0d15 0x1c9c0b882bb0e5d 0xb0c049868b0632 0x1cbc0e887268597) (w 0xb2c361815902ae 0x52c049868b0586 0x23ec0748a068127 0x1a2c3978495056a))) (q (q (w 0x5f40aa815d0612 0x24c337814b0d86 0x1b7a15ac31903a3 0x1cbc345883b064a) (w 0xad4393817302da 0x24c337814b03a2 0x53c0b3890e82db 0x24c337816d0d52)) (q (w 0x5b64b680ba8127 0x54c0a782b30d15 0x1aa418c86c3029a 0x58c13e868a829b) (w 0x5ac39781670cde 0x536354814d0e4e 0x2f45cb8a390e4d 0x1c9a0a7c14b01d6)))))) (q (q (q (q (q (w 0x4b451a82d1172e 0x1244f5814f0146 0x52c038807700a2 0x3045cb414f829a) (w 0x28419b86e30e4e 0x1240a58135025a 0x4c423d4167829a 0x2e5c2098727066e)) (q (w 0x3ac1c180bd0692 0xe940a5816701ea 0x1ae035814d0092 0x1ac47d8adb1419) (w 0x1ae0a6814b074a 0x2f2098c3011469 0x1c9c5cb816782ee 0x52c075806d0262))) (q (q (w 0xc7c05d4131829a 0x28d4393816b972e 0x1bc53b81310146 0x24c0a5814f00d6) (w 0x11cc09f406b829a 0x3a40a6814b058e 0x1c427f88a68263 0x9fc42a414f80de)) (q (w 0x217403c813f03ce 0x5340a5878b141a 0x82c0364079868e 0xc940378071029e) (w 0x52c1a38079172e 0x1c9c03580e9029a 0x1e647d816a80db 0x1b6393809300da)))) (q (q (q (w 0x1c9c036805100f1 0x4c2036c14d0126 0x53403682b9009e 0x304371406d80d6) (w 0x2f407680a1025a 0x534024806d0296 0x1e453b8b9680f3 0x53402782b90e4e)) (q (w 0x79c037407980d6 0x217409f827f10aa 0x3060a6814b0f16 0x51c5a0820b0621) (w 0x2f4081806f063e 0x52c19380c1172e 0x1e4036814d0126 0x1ba060c06b01be))) (q (q (w 0x52c16080e9946a 0x40c06087268207 0x2e5a035c07900d6 0x1e40388a0d131a) (w 0x52c03580ed014a 0x1c9a038c14d00da 0x1ac097807101d2 0x1ae0a5806d00f2)) (q (w 0x59a036ca770299 0x2e5c080814901ba 0x5340a584730e4e 0x1b403580330056) (w 0x3740fb80bc80e3 0x5340a581010292 0x1e6038806b0056 0x28c0738a35066d))))) (q (q (q (q (w 0xcda05ec14d0296 0x4fc02780690572 0x1e45cb8727017a 0x52c035806d00e2) (w 0x1ae51b8069829a 0x125c22f87d102d9 0x5f40b9872f1702 0x24c0a5806b0e4e)) (q (w 0x1b0a034c0690cde 0x1a2c39381570576 0x2ea035c14d00d2 0x534049806b03ba) (w 0x1a4164868a80d7 0x2882034c06b0e5e 0x1ae3d98a0d0826 0x283403582270175))) (q (q (w 0x1ae0c5849707d2 0x5e454a814505b9 0xfc439386c101fa 0x289c57d8a2103ba) (w 0x1b639d80690106 0x293c1fa8b6f150d 0x28ec00140719442 0x1c457d4003831a)) (q (w 0x1b04439406d80da 0x18438640718e4e 0x186395806b0cde 0x31403681871035) (w 0x1b0c035879100c2 0xb6c13140618576 0x24da035c2790b12 0xa0c57a8af3005a)))) (q (q (q (w 0x23241f684c50196 0x14641db887d09fe 0x82c29b898312e6 0x22a436689bf060e) (w 0x23c27e821f0b16 0xb04163800c805b 0x1bdc0ae801080db 0x1e60b881ac8023)) (q (w 0x2bc03c8a310eb9 0x24e0b286ce80f3 0x94404cc09904d9 0x24744d3847a815f) (w 0x7ec22988b90432 0x99a05dc24b037a 0x2f605781bd052a 0x1cdc24283b90bc1))) (q (q (w 0x11d410e893f0e7a 0x30636180690912 0x1a418981df0e4d 0x252c038858a81cf) (w 0x16cc2f680e70e7a 0x1cbc22980690286 0x10dc05480c90182 0xe74395827b06ca)) (q (w 0xd0c1a3891d071e 0x11ec07b8283017a 0x1b0c51086a904c2 0x1fb2038c1fb10f2) (w 0x3dc4778857076e 0x2a413d80c188f6 0x1b0c21c80bd00d2 0x22e439781fb10f2))))))) (q (q (q (q (q (q (w 0xaf2038c26100e2 0x21e403888bb063a 0x7ec094407183f6 0x132439b40e7817a) (w 0x2474158872b127e 0xedc13d80c110ae 0x16cc39786270fda 0x1b0c50b814300c2)) (q (w 0x39c05480c9019e 0x1c130843900e2 0x11ec07b80bd00d2 0x76457d406183f6) (w 0x11ec02180610dc6 0x1baa021c1fb0506 0xbc07540619656 0x1a63d08776805f))) (q (q (w 0x2602038c2a90655 0x2d1437b40bd88aa 0x39e402832c8183 0x2bb402e85710d05) (w 0x1d32074c18115fa 0x2292074c0e9063a 0x21f407480010422 0x942c9887b041a)) (q (w 0x9602a809501aa 0x1fca074c31315e5 0x3542c98025041a 0x4e2012c055012a) (w 0x442f54101830a 0x960fd80248023 0x9e413141038646 0x25418f80010e9a)))) (q (q (q (w 0x1fc2012c103004a 0x11fa04ac42d089e 0x10ba081c3930216 0x940814129804a) (w 0x13408581388207 0x61406a80e108b2 0x38618a800501a6 0xcc098c10316d5)) (q (w 0x4e618a800501a6 0x12c0248317049d 0x4e458885f9026e 0x14069818501ca) (w 0x231c0364139862a 0x34c0c2813901ea 0x3860708315000a 0xcdc11a8aeb13ed))) (q (q (w 0x4740444139830a 0x61419b8139001a 0x38405180df0206 0x22618a800501a6) (w 0x17e409a889d0261 0x61407080dd0112 0x42c18a800501a6 0xcdc1848adc8113)) (q (w 0x3760c282c7048a 0xd241b4841701e9 0xf844f740df88b2 0x135427081ef01be) (w 0x614163824501ba 0x4da06ec3170302 0x116402680df8216 0x28c00280371482))))) (q (q (q (q (w 0xdc1a1803e806f 0x92411f800d0146 0x362fc81851622 0x1b411f804b1731) (w 0x60406e800d01ca 0x6140818089062e 0xc5400280d501a6 0xde058811e801b)) (q (w 0xfe49e80251619 0x4ea025c81908ae 0x5ec3b9404d8212 0x2e3c135406d8ae2) (w 0x5fc0ea84d90856 0xbf417c82db11da 0x66c036876e8113 0xfc1af844c80db))) (q (q (w 0x34e106829c8163 0xd7c01f844b0fe1 0x3761ff847a81ab 0x1b1a070c3db10b1) (w 0x56c347867302aa 0x9bc540826a81cb 0x1e8c089868281eb 0x1b7458b815902aa)) (q (w 0x16840ba828e8207 0x25c1b28b52823f 0x40fd826d086e 0x4d621f848e8263) (w 0x4de14788310285 0xc740c0831f1579 0x51618f86d68273 0x46608c811b0c05)))) (q (q (q (w 0x83c23d80970001 0x51e3eb855a812f 0x121a0a6c06d03e9 0x1b41a0415580da) (w 0x596036860482b7 0x275a0b3c06d1499 0x1b42cd416b80da 0x5c6036865e82db)) (q (w 0x76a0b9c06d04e9 0x1b40cb417780da 0x5e608c826c80db 0x189c06c81250915) (w 0x270c2db85b30b52 0x57c15380ad0ac6 0x8ec129800e824b 0x10413d8181046e))) (q (q (w 0x11e433e83a1157a 0x1dfc1b2805f058a 0x32422c88bb086e 0x43435a81250d36) (w 0x1d940a0826d01ee 0x98421c879d0626 0x5140fd831b0e6e 0x11fc1c98138801f)) (q (w 0x7ec00781190c06 0x21d408f400f812e 0x3442db84530e6e 0x4640a182610346) (w 0x1d940a8826d01ee 0x3c51086b50626 0x11ea020c0a903f6 0x10436b80cf021e)))))) (q (q (q (q (q (w 0x49c05d404183f6 0x1040bc82ab086e 0x162007c1fb001e 0x2c00640418282) (w 0x3602080928017 0xdaa020c50709ed 0x1541c98005015e 0x16613d85c70236)) (q (w 0x15cc17b820d0511 0x1642e381150216 0xf6448388fe80bf 0x45408581e900be) (w 0x17e1c985c70762 0x171c08a811b1429 0x240c21e8af28127 0x2bec0628af5055e))) (q (q (w 0xec408d80f70e9a 0xd2c02a88af0106 0x171c1c98059076a 0x2ba02cc09300be) (w 0xac389405b80b6 0x42434182830c8a 0x11543d1886b02ba 0x52c13682ab08b2)) (q (w 0x17e08186a10dba 0x1b12049c0670325 0x2b3a05dc73f02be 0xac09740d1848e) (w 0xc4c50a41038192 0x71c18c8159021f 0x3a608980e90912 0x52c24a81951171)))) (q (q (q (w 0x3618c80e9001a 0x5bc47f800313dd 0xc6418b8181001a 0x360a581e50007) (w 0x3a6064800b0361 0x24407482bf01d5 0x90c08e8033058e 0x2ba019c14b0006)) (q (w 0x6ca048c315042a 0xc1438540af822e 0x3a601983090602 0xcdc16080330121) (w 0x3ae001814b01d2 0x13c057810b0279 0x52c074800301d6 0x2bc050804c815f))) (q (q (w 0xc4c0a5800301d2 0x3a60648904815f 0x37a026c0a30099 0x3a402681b50092) (w 0xc4c04882c10146 0x8f4019814b0006 0xc04048404d815e 0x2bc11e804d05e6)) (q (w 0x2d8421940338066 0x34579404d9706 0x2440a980cc8123 0xce189810f0066) (w 0x216405f800b0369 0x28c16081f901de 0x25438b838a8017 0x60405189ef0016))))) (q (q (q (q (w 0xcc2b982c10372 0xc5c0a58003001a 0xb5c01780088017 0x424008402f8192) (w 0x11f2008c5730216 0xbc00881010cb2 0x15cc001814b060a 0x246005800d0066)) (q (w 0xc4010885b0691 0xbc029845901da 0x4ec09f80110192 0x15cc001814b0122) (w 0x46005800d0066 0xc5418982630001 0x15cc00580110142 0xe001800d0066))) (q (q (w 0x2e0d581a904bd 0x32a001c3190005 0x52c0678149020a 0x11545c0400d8006) (w 0x53c062885c8023 0x3cc02681c3025a 0x1c001898101f6 0x44006802b0292)) (q (w 0x33c191831f064a 0xe9403740078296 0x1c4c141402180ee 0x34015800708b2) (w 0x125a003c14b0022 0x584356400d964a 0x6440828b790ce6 0x33c0a480070006)))) (q (q (q (w 0x41403c40118296 0x52c0a48011001a 0x1e00380cf0006 0xd24004835d10c9) (w 0x1ff2006c051009e 0xc0a587d50932 0x124c3194011800e 0xc0a58011005f)) (q (w 0x52c0174011800e 0x32017c0070006 0x40c07980ed014a 0x32424987fd0056) (w 0xc0a58011005e 0x126456f400d800e 0x1c001814b001a 0x4605d8746801b))) (q (q (w 0x2b7c3fe802b1589 0xc0a5845508b2 0x392006c00d000e 0x18cc017c6850226) (w 0x1c001800d0067 0x3940f287fc801b 0x13600380030296 0xac31981130d09)) (q (w 0x1360038003009a 0x7940038003005d 0x15c436a404f8296 0xe8c002858b00be) (w 0x3cc0f380090416 0x1d441a480210206 0x13406480ed014a 0x1ff40068adf0c66)))))))) (q (q (q (q (q (q (w 0x1c027814b0006 0x113c3e88676800b 0x340278633000a 0x18ca002c003000e) (w 0xc003804f0c46 0x372002c00503f6 0x52c24a40078222 0x58c05e81908013)) (q (w 0x45408280b50c0e 0x1c002800308f6 0x184437400d83f6 0x237c1a44021820a) (w 0xce0018032809b 0x414136404f801a 0xc019804f00f2 0x9b413880208067))) (q (q (w 0x340028003000e 0xcc22a8008800b 0x442bc86d4800f 0x160018005000e) (w 0xc56f810d04d9 0x35c0174007800a 0x642001c003000e 0x1c0a5800303ca)) (q (w 0x22ea001c005063e 0x2a409840058192 0xe41a2828a800f 0x56c548400988ae) (w 0x27c04e837b0732 0x122c4fa887f0aba 0x194c06c80db091e 0x17942ef85ab1026)))) (q (q (q (w 0x414c8255051e 0x5da006c449055a 0x462d585a50bda 0x8621c8b771171) (w 0xbe038811f0be1 0x7ec4c582c50a35 0xe61db85928067 0x41a027cb8515dd)) (q (w 0x86c37e4053960e 0xf4c00f405f833a 0xe40d5401f86ae 0x10e407b89cd0fda) (w 0x248a01cc0a9007e 0x9b2030c0b90246 0x15402740398072 0xa0a027c74d0396))) (q (q (w 0x72c3a6405596de 0x1e60c586d880df 0x11ea048c0f704d9 0x25617285890422) (w 0x21f45a483550c7d 0x18fa04ec27b045e 0xa240d4409f9092 0x9f434140a1839e)) (q (w 0x1c1c25189088147 0x22b41a440a587ae 0x151c1a440af88b2 0xa94118832e816b) (w 0x81411c88148177 0x8b400440bd83f6 0x16401c400983f6 0x5c201cc1fb1202))))) (q (q (q (q (w 0x194149829104d2 0x2ba01dc03b0382 0xd241aa84590252 0x179c01d8142815f) (w 0xedc09a40bf8b4e 0x32e2638870818b 0x13b2066c3d70241 0x85c0e940cf8356)) (q (w 0x36e10b885e81b3 0x231206ec2170b0d 0x85c0dd40df842e 0x8e10b802281d3) (w 0x39a075c21701e1 0x2d42b340e7842e 0x209449c40b589ae 0x118420f40ed8656))) (q (q (w 0x15aa077c213041a 0x183a05ac6fb016a 0x13d410e40f1903a 0xb940d040f38b46) (w 0xe7c00b40f381e6 0x3ee22d803e802f 0x1b3c36b80f30d95 0x3bc17b41018d8e)) (q (w 0x7cc11185bc81df 0x2d422b87928207 0x3ac27d88cf03c6 0x134425e80e901ba) (w 0x3764be895a816b 0xd1c4bb40e981a6 0x3a613d80e881d7 0x1bc191804f1429)))) (q (q (q (w 0x7ec07f891a809f 0x23c278406f88a6 0x3fe169804e811f 0x13a082c1d7009d) (w 0x43402741098236 0x43616f804e8217 0x13a087c2ff009d 0x2e6c02741118636)) (q (w 0x45618f804e8227 0x13a08bc2e1009d 0xb6c02741198626 0x4764ce804e8237) (w 0x13a090c999009d 0x95c0274125849a 0x4a612d804e824f 0xf2096ca21009d))) (q (q (w 0x3fc178403d81fe 0x4d614a804e825f 0x1ea09cc4cb009d 0x664027407b81fe) (w 0x3f607e804e8277 0x13a045c08b009d 0x22402740e381c6 0x4f6527804e8113)) (q (w 0x13a007c00f009d 0x3fc01d404f838a 0x2fe07f80be8077 0x3fe2b882a90ed5) (w 0x16c12980b70015 0x54026400b83f6 0x13608681a0802b 0x2e0fd82890015)))))) (q (q (w 0x162c108891d11dd 0x42408588eb0b12 0x2de2b8876a80b7 0x97207fc0ff10d9) (w 0x4ac39b404d809a 0x4fe561832a8257 0x44a02bc05700e1 0x19c2bb407193f2)) (w 0x283 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178),(1,1761313),(2,968389382498361479),(3,15503908887),(4,136904701649111),(5,1135043460707573942),(6,299611716231468458128246513686),(7,16107888752),(8,4784070647042639330752900292227786498428289034),(10,9335020891779244720278),(11,130306356666573),(12,1458263),(13,8892375605649107108009),(14,1139543211977146583),(15,8892371093803075444918),(16,42041723984551054370327053848675811360),(17,8523413693780991590447),(18,14161666199),(19,16980287666),(22,16980517037),(23,36572404390318882435629078),(25,1139543211305975984),(26,1085494517749563561),(27,11437526309087280939033),(28,69823841872942024823668767),(29,767557282543071790373213003798),(30,91284894117780385517895718),(31,127008090284239),(32,111230473428312291529064495),(33,14429896758),(34,16913268832),(35,16913465464),(37,1121528813870309583),(38,139104932872347),(39,647199),(41,871579610760550557356235874336),(42,123709622509775),(43,36572404390318332344320032),(44,1695883),(45,1139523967436177563),(47,11142914320168420458531),(48,512536495962291888944903872538),(52,8265105228602035347534),(53,1139544858358603922),(54,67797767440828522424378891775988981789),(55,1121522766153703630),(56,113262583857216),(58,36574286124867380379582496),(60,123709286490257),(61,849264348114804446112893894681),(62,708186330525489717430808944659),(63,1139547610090471592),(64,67706930294907139951525921),(65,14362787926),(66,9150449851754554531870),(67,9150666030035837517881),(68,1139547610426302653),(69,139104597336232),(70,116560246309013),(71,1139547611096924190),(72,1761307),(73,62266763971530014127824927),(74,139100234661949),(75,147),(76,15168364691),(77,279805884528870633537433624608),(78,9335169526511208947919),(79,626472622171585114112280617095),(80,124258907996294),(81,1135030811424161808),(82,9298276038363789926607),(85,12987052816778924843040),(87,968390482010407065),(88,136904701567183),(89,626434233131365482820077404192),(90,76473745654668521614262319),(91,138551350878272),(93,11806425149669825126432),(94,1139547611097391310),(95,1072090532207275337998464704534),(96,67706930159792552986853409),(97,98968060395688),(98,12987449133545797451801),(99,279803768576604373966018437152),(101,36574175471421784959795225),(102,136905372737743),(103,9150666051473898553478),(104,1085494517749325969),(105,16711958741),(106,127008694264015),(108,1035927981128998959),(109,1035929631335964719),(110,1135044011469996239),(111,76171514199764864320585775),(112,1085485721588998279),(113,1139514620178006049),(114,864778000075456545),(115,96722920654879799057440800),(116,1135044011470143695),(117,139104932987093),(118,215421214094086426220741001247),(119,9187518994031270109329),(120,9335174029559536877722),(121,626472919680074483022367678496),(122,76473745578097979281449112),(125,1121523315238363289),(126,15100805277),(127,9298276011418438803511),(128,42041886280968200050322748693662662686),(129,91277847448042775972798509),(130,12013617286),(131,12987052816778589241376),(132,1269899),(133,1286299),(134,12685041819),(135,16980091037),(136,183),(137,46),(138,159),(139,1466523),(140,193),(141,1548467),(142,16980582581),(143,231450956193814),(144,16980476059),(145,86748064946293707244830742),(146,16980394197),(147,16711958709),(148,1017913580605980726),(149,7626800101776549271042559341690934),(150,1720477),(151,307039355139001662269479469084),(152,15503909014),(153,16912678936),(154,2007219),(155,16926990841650492131721238),(156,1720509),(157,181),(158,1654941),(159,215421214094086426219935694879),(160,74961001739456565005901855),(163,1400686012351053880),(166,264949393471234821048244518918),(170,37480390175749196260900892),(178,1837523629186318408),(179,15089589791726120427526),(180,139104932790441),(181,411077715827796721407849408258558233034758),(182,1823983689890258962),(185,20106885910746344471045829746059583510),(186,51),(191,1139547609419382956),(196,11437274089914821189654),(199,13577312604387119996975),(200,1245208),(208,16980582588),(209,123709487784071),(210,16980582616),(211,76473450461719648668385468),(215,7932964726946336424000),(222,15168364722),(230,83566574952471),(234,139104932741298),(244,105563720744993),(245,16913121358),(246,138552289910815),(248,15436062822),(253,1761491),(254,16376283314),(255,15235440819),(257,138548264124550),(258,16980582645),(259,500915584819723041118006952914951292125218),(260,16980549845),(262,1745107),(264,16443400371),(265,16712114389),(269,11142342363015744405542),(275,16980508885),(277,34155991763778151293124625),(278,136904298913997),(279,139103389278421),(281,16913006656),(288,1139547611097358536),(300,13691846810),(302,139104932872370),(306,1135030264284848159),(307,16376414423),(310,1761434),(315,279794095989347741577211330592),(317,1884387),(318,15100747921),(320,139102651064498),(321,1761482),(322,2515308503280075497716417898545186),(323,1080969473349263407),(325,1040450275608527052),(326,139104932872402),(331,1121528813870391469),(332,115),(333,136903627317383),(335,16980287676),(343,139103322120399),(347,2398324453952576544793),(366,16912924726),(375,123709555318987),(379,127007821783185),(486,1139547611097399503),(497,139104597450957),(499,1085494517279621265),(555,136903762043084),(567,1117015867454570648),(600,11806425149670160719904),(629,12618009843415447429145),(633,132506251927705),(639,132505379938449),(645,13577312604388730609711),(650,1819518576525467666),(687,96718677764131256539545629),(690,1121530463137374361),(699,9150512907648506642489),(704,37783396393906147640672288),(710,139104597016685),(719,15089887040847405711394),(720,3449143),(722,3514655),(724,3449113),(729,3383583),(734,11142297321521979711530),(742,11031603344631304355874),(745,3481903),(749,14564319433),(750,1400667868462891030),(751,3383607),(757,711649014735487006),(763,3547457),(775,1139547611030192328),(780,3383639),(783,3514711),(790,3023201),(793,1008911880251703329),(798,9335137963375833579550),(799,76473708761179823500034248),(811,34156139261156903793066016),(814,977399330801057999),(847,1117015867252736089),(864,1116998272919207993),(885,864771402066083904),(893,136903761952921),(897,8892371099851597406384),(912,927841582420713503),(918,65289410679054060817121415),(957,8486430115490425069607),(966,111611974221965),(972,8486511180284925698087),(984,8855473083357954695207),(1004,3449209),(1008,3383599),(1014,29319698112917294823981078),(1015,9150666051479267770566),(1016,119311240388806),(1017,116562259992721),(1019,13893156945),(1020,11806425149669892284448),(1022,1008911880251637793),(1033,3514721),(1035,1445708812874547232),(1038,13893214362),(1041,1445722008624758840),(1045,16926990787607296603275286),(1050,9150593984536427307062),(1052,9150593972441799458873),(1059,1139543210634641553),(1062,1134992875118403645),(1065,3481969),(1067,127007553347719),(1078,1116998267818156087),(1085,13893214406),(1086,132505379938511),(1095,1445686270402904086),(1096,19647258430258388293386262),(1103,132505044328583),(1106,139104597442764),(1109,614088082958482176057200468120),(1113,936862535503896711),(1114,132505043869767),(1115,139102785249468),(1118,136904298930380),(1129,26296202859679909463449626),(1136,819734300642893855),(1139,26599578134303431016529942),(1160,1466515),(1169,10551929453568162258970),(1180,11437373169657520209951),(1184,279794095952431733781381193750),(1185,1261651),(1196,1950094376806318112),(1199,139102516641946),(1212,1720347),(1227,127008761258150),(1231,1040448076048294042),(1251,571996609764109550677863374870),(1256,1121523315305160857),(1262,67707557569739948162424879),(1263,1040450824827379878),(1271,113260302041135),(1272,12617969311018801094687),(1279,810742502202261534),(1284,86871083139119),(1285,65289927304997658451706002),(1287,8486466127797655748697),(1297,1121524415823773900),(1300,1117024664621293736),(1315,1008925627905581208),(1322,9150620988537844391975),(1325,139104395829436),(1331,65289927304997659861041304),(1332,9150688561780017922200),(1338,1121530462734844057),(1345,113812943544455),(1354,963870386419859479),(1364,138550679789622),(1367,927841589400092719),(1370,1085466478256726161),(1386,16913399920),(1387,113647623771502378138214455),(1403,927847080649941023),(1406,16912728094),(1411,127007485648977),(1415,74961665925842512922214550),(1462,1396198901371297842),(1478,96723215973969593341706272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x12c410085cd0079 0xf611480bb0436 0x17e0cf805f0dd1 0x51a0a2caaf0225) (w 0xde01b8443055a 0x1e9a0a3c823065d 0x52625284a70a16 0x44a051c0a30d41)) (q (w 0x28a442b414f95ee 0x44c05a80de82a3 0x1dec0c48690816b 0x54e08d81a081bf) (w 0xa7c03c415983aa 0x1e60f480e501c6 0x38e34882a70e55 0x2502072c13500d5))) (q (q (w 0x2ad4019415b82ea 0x56c3bf80010276 0x1cac056805d0cea 0xce089804f0d22) (w 0x3d403fc08b00fd 0x45c12c408b840a 0x1dfc55a884707ce 0x56c00c813b0cea)) (q (w 0x13c348872b00ba 0x44c0198083152a 0x7aa019c0710c66 0xce01980f5809e) (w 0x38c05680911055 0x13c348872b0ef6 0xcc03886330226 0x177c031801082bb)))) (q (q (q (w 0x38c03480df0bca 0x1de437686910e56 0xcc0ae8a95009e 0x4603886330226) (w 0x4019c11704d9 0x45c4a184ea80c7 0xb431e801900f6 0x56c57e86d70af6)) (q (w 0x1b0c0318083152a 0x1c400886870d9e 0x4608982990c66 0xfa43c180210039) (w 0x56c33a800f017a 0x1cac07181cd00ba 0x440c88113009e 0x224200ec0f5029e))) (q (q (w 0x6412a805b012a 0x3d4027872b01c6 0x7454a808300e2 0x9b200ec1130126) (w 0x1622010c00100b6 0xbc1728019026a 0x1b5c04786db054e 0x840418a9502b6)) (q (w 0x2bf436186870226 0x8403c8afc8043 0x444008801d0d8e 0x22f40d24011822a) (w 0x56a00ec20507c6 0xc34a872f000e 0x177414740038226 0x1da40e080ca800f))))) (q (q (q (q (w 0x1a3c39387650ec2 0x1f40b685148043 0x1b4c34b84250812 0x29540e08a0f028e) (w 0x17c095828f0522 0x177c30c87d90b52 0x17b42f885b30fc2 0x8454a82290ff2)) (q (w 0xa02017c0830d82 0x2240d0405b8236 0x1b1c01c875c80c7 0x204c3fb848e80d3) (w 0x1a43fc80030bea 0xd7c0898023001e 0x444360803f0872 0x18c06a80038022))) (q (q (w 0x81413340638022 0x1572034c06304f6 0x2fc26384490cb6 0x1d743b08769015a) (w 0x44c363868f0e4e 0x1f614c81110d82 0x7ec2ef8b6d161d 0x42f682550086)) (q (w 0x1b04089807d0ff2 0x154533407d8222 0x1a403e800103f6 0x3c031827b045e) (w 0x202ac0110222 0xe433c80e1020a 0x44c088802300ba 0x16c45b402380b2)))) (q (q (q (w 0xfc1af83b310fa 0xa3201fc0550022 0x8bc43e83cd0cba 0x15401f827b013a) (w 0x291c307403f8022 0xb3c0f1816913be 0x47400881110116 0x22f400b858480ab)) (q (w 0x81402a8227034a 0x4b200bc011007e 0x344f886ad07e2 0x1c9c3ae876900f6) (w 0x444363875f0d1e 0x25e409b400d8af6 0x15600c825503fe 0x1cdc39781730e75))) (q (q (w 0xa6408987310d16 0x1a1c0ad86d680b7 0xecc26d8a2880c7 0x4141b184bb0fde) (w 0x15600c805900aa 0x1a7c006805b00c6 0x1b040898a950106 0x44088803f002e)) (q (w 0x22ac248400d8532 0x5c00682af044e 0x2292006c03f0022 0x8140268017903a) (w 0x16e008800d04f6 0x27c420482730509 0x1ec01b8223044a 0x1ec415b813f0886)))))) (q (q (q (q (q (w 0x1a6c3d386fd0f86 0x8401786d70e6e 0x44c006805b0d82 0x44401f80830af6) (w 0x104c0ac400d8532 0xf3400e85db08da 0x76008800d007e 0xd2412c8117004d)) (q (w 0x13ec090881c8043 0x11bc00f80218042 0x44401f801d001a 0xd5c3f8401f8022) (w 0x46c0fe402f868a 0x11c453484130b12 0x7c1578491005e 0x7e008803f003a))) (q (q (w 0x16400c889f0209 0x20c092887d0c7e 0x44400f827b001a 0x3600e803f0022) (w 0x3600680790c65 0x2b5200ec0b10021 0x7e099811302b6 0x159c2b582131445)) (q (w 0x44400f82dc805f 0x7401bca950466 0x8ca00ec00d0222 0x7fc23d403f801a) (w 0x2d400c805b822e 0x74088804b0106 0xe3c141401d8022 0x7ec04c8a0b08ae)))) (q (q (q (w 0x44413d80370222 0x3a400e800d0022 0x7600e800d0022 0x7406a80230005) (w 0x41c4ee40038022 0x88442b8703076e 0x18a41b18b8d138e 0x110c08f81050be2)) (q (w 0x7c02381330032 0x2a5416e81110226 0x3402c80030106 0x44088801d0d82) (w 0xe0068afd007e 0xc006827b0015 0xeca011c111003a 0xd2c0228813018a))) (q (q (w 0x24e400380a50bca 0x4cc00c844304aa 0x2a5416e801f008e 0x1b0400680230106) (w 0x44400e8003007e 0xe0068afd0022 0xc00681570265 0x4540068afd007e)) (q (w 0x360f887b68007 0x2562001c1190005 0x122c03a86310afe 0x248a008c43d0b02) (w 0x16cc2ef80198076 0x7605c82990226 0x7e24288170abd 0x17542d085a50031))))) (q (q (q (q (w 0x2e414c81130ba2 0x8142b2807e8033 0x2dc011c003023a 0x5c03840378ec6) (w 0x2dc13d8205009a 0x11a412040178ec6 0xc016828d02fe 0x5c05b803b824e)) (q (w 0x20a00bc27b0ec6 0x5a01fc0b904da 0x3ec07a4017806e 0x7a01bc0230006) (w 0x7e3df86b3160e 0x13e4409859f00d9 0x195c2fa82a50546 0x12e05c832d1122))) (q (q (w 0x102031c88f065d 0x167c262806d0c5a 0x18c15082a50ad2 0x84c02582eb05da) (w 0xedc1ea86fb0692 0x17442b887b0d06 0x15c43d687090d76 0x1640828363003e)) (q (w 0x2b5412a822903da 0x8c08980030002 0x11401b80830172 0x16c000401f8046) (w 0x1a0a00fc01f016a 0x44c001805d01de 0x3bc33d40378046 0x7ac01b857100ba)))) (q (q (q (w 0x8c089800300ce 0x54c12e401f803e 0x7ec050403784f6 0x10604b80030536) (w 0x15c449180f9025d 0x1694258816b03e6 0x17b402f85bd007a 0x7400c85e50292)) (q (w 0x2fc149864900ca 0xa8c02080830172 0x7041148277054a 0x40068ad504aa) (w 0xdc089827b0532 0x15c40974037803e 0x16f401e84b103e6 0x640a485ed00be))) (q (q (w 0x192415282a3003a 0x70405f822904ee 0x40068ad504aa 0x3d200ec1130532) (w 0x34c01b803b01ba 0x5e00b801f04f6 0x7e39a80231551 0xd6401880db0051)) (q (w 0x9409484690e5a 0x234395805901e2 0x974146804d01e6 0xc08985710e7a) (w 0x34c39a872f0e4e 0x682018c73704f6 0xc416e8037821e 0xec06e87208063))))))) (q (q (q (q (q (q (w 0x7c13d80d30062 0x2bf200bc113002e 0x9da00fc0170046 0x3c4234872d0542) (w 0x244401285eb014e 0x3ac01b804d04aa 0x40412e828d00b2 0x9ec09386c70006)) (q (w 0x1b5c08986d30382 0x23c57e402395fa 0x5c361801f0046 0x13c02c8758802f) (w 0x7e0018131035e 0x265c25d81c902a1 0x20744bc825903fe 0x1bac1b1806101ee))) (q (q (w 0x10f4033875900b2 0x404b801f0106 0x7e3ae87690226 0x18c08280590aed) (w 0x8a405480c9009e 0xc089800f0262 0x504031400f84aa 0x2e400082550452)) (q (w 0x8c027877e8047 0x214c10340238226 0x1fb402585b90876 0x4b407b86b91246) (w 0x1fcc1ea820d04b2 0x215c43d8681076e 0x1eac382822900ba 0xa8c154808706c6)))) (q (q (q (w 0x154067886d054a 0x20c05c802300b2 0x25c08984ab001e 0x20a011c00104aa) (w 0x18c05480b90262 0x8c3ce88390452 0x7c089800104aa 0x16340c7401f802e)) (q (w 0x215c17b83b70412 0x214c25888e105ca 0x14c318862b0bee 0x16439b8097019e) (w 0x1cec0218083155e 0x5c39787270226 0x3c000401f803e 0x8a4031400f8466))) (q (q (w 0x2b5415482550047 0x2e4018c0470002 0x44c119800f0106 0x3e00b801f05ba) (w 0xd200fc4ff01a1 0x7c4f7899f10fa 0x45c08d80c312be 0xb408980010276)) (q (w 0x69c52d828a806b 0x7ec01980270272 0x3e01a800e804f 0x44c005803903d9) (w 0xd607f80468067 0xd2c0f587f7020d 0x47c00380670c52 0x20c05c843d006a))))) (q (q (q (q (w 0x402282550066 0x3c00b8113008e 0x52007c00f05ba 0xce054803f021a) (w 0x19c2bb8091026d 0x9ec0de82550226 0x6f411781fb0066 0xce007801704f6)) (q (w 0xcc02c80050209 0x9ec00181fb037a 0x59c4914005801e 0x17940aa81650b4a) (w 0x4c203834d0732 0x109c05581070526 0x18c412a86eb13e2 0x404b80590c42))) (q (q (w 0x2bdc21e81c1017e 0x1d7c3ae87690ec2 0x2e414c81130dd2 0xde21e80b28067) (w 0x19c3bd87830eee 0xe6089800104aa 0x12c409780f90299 0x17b4081821b1246)) (q (w 0x17942ef80190b4a 0x9dc14982a50546 0x1c143de87c314aa 0x2e408987ab0f6a) (w 0x27c200cc00104aa 0x179407b861f1286 0xaa421e893911a6 0x412a857b0032)))) (q (q (q (w 0x49443e809e8033 0x41400980190077 0x6602c827b0002 0x9dc12c889f0f39) (w 0x3dc12a8105103a 0x1e6441c882b0002 0xcc01c80590032 0x44c00280830172)) (q (w 0x162bd8017001e 0x207412c4019828a 0x239c01480f706b2 0x50a012c3f1004a) (w 0xce23d80f70246 0x1cc03b81830f19 0x36445981e1036e 0xe6001802b0226))) (q (q (w 0x1aa012c0250065 0x4941a440338422 0xd640198479071e 0xe401280a90052) (w 0x8ac1db866f0056 0xc08984c70136 0x1ccc39d872f04f6 0x25c02188350106)) (q (w 0x9602c8001020a 0x414012803b0e6d 0x1c9c007827b0002 0x6402c8005002e) (w 0x1e1445a8682800b 0x19c008805d000e 0xd4018843d04aa 0x2e40238001008a)))))) (q (q (q (q (q (w 0x20c16e81130466 0x3c13d80050016 0x2a40114005802e 0x44c01381310dae) (w 0x7c4f740078d86 0x27fc08b811b12be 0x1b2c06386d7005a 0x1302005c43d0226)) (q (w 0x17c40df87d915ae 0x6a007c7f904ee 0x844ff84d307a6 0xd8c00786d7005a) (w 0x20c00580590bd6 0x9543618113000e 0x5406480a0800f 0x2e092800303f6))) (q (q (w 0xb9400580370105 0x9ec36981c100ae 0x4ec04b8255000e 0x1b1c36181130002) (w 0x1b3c57e86db010a 0x160888017000a 0x25c085803308f5 0x140f482650002)) (q (w 0x9645418394800f 0x20402480510182 0x1ff4087813d012e 0x2bf400281e90216) (w 0x2002c111000e 0x11e2003c09701ca 0x29d4017821105de 0xa5c14380630542)))) (q (q (q (w 0x9f404180c30172 0x44c233800913a2 0x80a004c2550006 0xc13681a30212) (w 0x15c4426400b812e 0xc402e84f30146 0x2c04180b901da 0x35c0898009006a)) (q (w 0x95409d80050006 0x1c11982dd0002 0x8b4057806e8013 0x2e13d80d30006) (w 0xbac07c80130299 0x50c50480e70176 0x7414382030b7a 0x174c2d285ed15aa))) (q (q (w 0x177c06680590292 0x7ac32485e30bca 0x2e402780bf0526 0xa6413e800b0106) (w 0x95404b80050006 0x340e082330002 0x44c00382dd0012 0x19c05281ea8007)) (q (w 0xc01a827715aa 0x8cc004800d0382 0x14089800705ba 0x2bf2001c00104aa) (w 0x404b800301ca 0x7a40a580fc8003 0x45408880050002 0x232))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h61 h95 h97 h109 h110 h114 h117
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1081 18),Z2106,Z3637⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),Z2342,Z3916⟩,⟨Z645,Z1538,Z2799,Z4011⟩,⟨Z813,(R u98 Z1828 98),(R u61 Z3187 61),Z4111⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2170,Z3724⟩,⟨Z486,Z1394,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3939⟩,⟨Z677,(R u127 (R u95 Z1597 95) 127),Z2912,Z4032⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3333,Z4139⟩⟩,⟨⟨(R u65 Z227 65),Z1224,Z2231,Z3828⟩,⟨Z543,Z1432,(R (R Z2645 u119 119) u123 123),Z3963⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2995,Z4051⟩,⟨Z935,Z2026,Z3489,Z4162⟩⟩,⟨⟨(R u7 Z310 7),Z1280,Z2265,Z3875⟩,⟨Z595,(R u95 Z1485 95),Z2692,Z3983⟩,⟨Z788,Z1790,Z3112,Z4073⟩,⟨(R u82 Z997 82),Z2053,Z3575,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1109 82),(R u34 Z2125 34),Z3644⟩,⟨(R u65 Z434 65),Z1337,Z2435,Z3922⟩,⟨(R u109 Z651 109),Z1542,(R (R Z2880 u55 55) u64 64),Z4015⟩,⟨Z817,(R u98 Z1839 98),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4116⟩⟩,⟨⟨(R Z139 u71 71),Z1191,(R (R Z2196 u47 47) u59 59),Z3760⟩,⟨Z512,Z1401,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),Z2948,Z4036⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z3434,Z4147⟩⟩,⟨⟨Z275,Z1228,Z2242,Z3832⟩,⟨Z547,Z1438,Z2653,Z3967⟩,⟨(R (R Z772 u71 71) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3004,Z4057⟩,⟨Z953,Z2034,Z3500,Z4166⟩⟩,⟨⟨Z391,(R u18 Z1290 18),Z2269,Z3897⟩,⟨Z607,Z1503,(R Z2696 u114 114),Z3987⟩,⟨Z792,(R Z1795 u97 97),(R Z3121 u123 123),Z4077⟩,⟨(R u82 Z1008 82),Z2057,Z3602,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1120 82),(R u34 Z2137 34),Z3690⟩,⟨(R u65 Z443 65),(R (R Z1366 u31 31) u59 59),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3928⟩,⟨(R u109 Z657 109),Z1548,Z2897,Z4019⟩,⟨Z821,(R u109 Z1887 109),Z3317,Z4121⟩⟩,⟨⟨Z176,Z1200,(R Z2218 u111 111),Z3764⟩,⟨Z522,Z1412,(R (R Z2616 u55 55) u59 59),Z3952⟩,⟨Z705,(R u95 Z1633 95),(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨(R u82 Z901 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3452,Z4154⟩⟩,⟨⟨Z288,Z1232,Z2254,Z3854⟩,⟨Z558,Z1442,Z2678,Z3973⟩,⟨Z780,Z1768,(R Z3015 u114 114),Z4062⟩,⟨Z964,Z2042,Z3539,Z964⟩⟩,⟨⟨(R Z401 u71 71),(R u18 Z1305 18),Z2273,Z3902⟩,⟨Z615,Z1525,(R u61 Z2717 61),Z3995⟩,⟨Z796,(R u34 Z1802 34),(R u63 (R u61 Z3126 61) 63),Z4097⟩,⟨Z1021,Z2064,Z3616,Z1021⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),(R u98 Z2157 98),Z3716⟩,⟨(R u65 Z450 65),(R u95 Z1378 95),(R (R Z2486 u111 111) u128 128),(R Z3935 u117 117)⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1589 95) 127),(R (R Z2907 u119 119) u128 128),Z4028⟩,⟨Z826,(R u34 Z1916 34),Z3324,Z4135⟩⟩,⟨⟨Z194,Z1213,Z2223,Z3789⟩,⟨Z531,Z1426,Z2636,Z3959⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1663 1) 34),Z2981,Z4047⟩,⟨(R u82 Z907 82),Z2019,Z3464,(R Z4158 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1265,Z2258,Z3863⟩,⟨Z588,(R u61 Z1466 61),Z2682,Z3978⟩,⟨Z784,Z1779,(R (R Z3093 u59 59) u64 64),Z4067⟩,⟨(R u18 Z971 18),Z2046,Z3559,(R u18 Z971 18)⟩⟩,⟨⟨Z405,(R u82 Z1319 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3909⟩,⟨Z619,Z1533,Z2757,(R Z4007 u117 117)⟩,⟨Z807,(R u34 Z1813 34),(R u63 (R u61 Z3139 61) 63),Z4106⟩,⟨Z1057,(R u109 Z2096 109),Z3620,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1083 18),(R u109 Z2109 109),Z3639⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2344,Z3917⟩,⟨Z646,Z1539,(R (R Z2802 u114 114) u117 117),Z4012⟩,⟨Z814,(R u98 Z1836 98),Z3221,Z4112⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R (R Z2191 u47 47) u59 59),Z3745⟩,⟨Z497,Z1395,(R u34 (R u18 Z2551 18) 34),Z3940⟩,⟨Z678,(R u127 (R u95 Z1598 95) 127),(R u61 Z2918 61),Z4033⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z3335,Z4140⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2233,Z3829⟩,⟨Z544,Z1433,(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z2997,Z4053⟩,⟨Z940,Z2028,Z3493,Z4163⟩⟩,⟨⟨(R u7 Z314 7),Z1282,Z2266,Z3881⟩,⟨Z598,(R Z1498 u125 125),Z2693,Z3984⟩,⟨Z789,Z1791,(R (R Z3118 u123 123) u128 128),(R Z4074 u117 117)⟩,⟨(R u82 Z998 82),Z2054,Z3577,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),(R u34 Z2131 34),Z3649⟩,⟨(R u65 Z437 65),Z1341,(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨(R u109 Z653 109),Z1545,(R (R Z2881 u55 55) u64 64),Z4016⟩,⟨Z818,(R u98 Z1840 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4118⟩⟩,⟨⟨Z172,Z1192,Z2198,Z3761⟩,⟨Z513,Z1403,Z2594,Z3945⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2958,Z4038⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),Z3437,Z4149⟩⟩,⟨⟨Z281,Z1229,Z2250,Z3847⟩,⟨Z551,Z1439,Z2664,Z3969⟩,⟨Z777,Z1746,Z3010,Z4059⟩,⟨Z960,Z2039,Z3506,Z4167⟩⟩,⟨⟨Z395,(R u18 Z1293 18),Z2270,Z3899⟩,⟨Z612,Z1512,(R Z2697 u114 114),Z3988⟩,⟨Z793,(R Z1796 u97 97),(R (R Z3122 u123 123) u128 128),Z4078⟩,⟨(R u82 Z1009 82),Z2058,Z3613,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1121 82),(R u98 Z2145 98),Z3697⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R (R Z2483 u110 110) u111 111),Z3929⟩,⟨Z658,(R u127 (R u95 Z1583 95) 127),Z2898,Z4022⟩,⟨Z822,(R u109 Z1893 109),Z3318,Z4122⟩⟩,⟨⟨Z184,Z1202,(R (R Z2219 u111 111) u123 123),Z3773⟩,⟨Z524,Z1413,(R (R Z2620 u55 55) u59 59),(R Z3956 u117 117)⟩,⟨Z709,(R u95 Z1634 95),(R Z2963 u125 125),Z4044⟩,⟨(R u82 Z902 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3460,Z4155⟩⟩,⟨⟨Z293,Z1233,Z2255,Z3858⟩,⟨Z559,Z1447,Z2679,Z3975⟩,⟨Z781,Z1769,(R Z3017 u114 114),Z4063⟩,⟨Z965,Z2043,Z3540,Z965⟩⟩,⟨⟨(R Z402 u71 71),(R u18 Z1306 18),Z2274,Z3903⟩,⟨Z616,Z1529,(R u61 Z2718 61),Z3996⟩,⟨Z797,(R u34 Z1803 34),(R u63 (R u61 Z3128 61) 63),Z4101⟩,⟨Z1027,(R Z2089 u45 45),Z3617,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3719⟩,⟨(R u65 Z452 65),(R u95 Z1379 95),Z2488,Z3936⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1592 95) 127),(R (R Z2909 u119 119) u128 128),(R Z4029 u117 117)⟩,⟨Z827,(R u34 Z1918 34),Z3325,(R Z4136 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1214,Z2228,Z3794⟩,⟨Z532,Z1428,(R (R Z2641 u119 119) u123 123),Z3960⟩,⟨(R Z720 u110 110),(R u34 (R u1 Z1668 1) 34),Z2990,Z4048⟩,⟨(R u82 Z910 82),Z2020,Z3465,(R Z4159 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),Z1268,Z2259,Z3864⟩,⟨Z590,(R u95 Z1474 95),Z2683,Z3979⟩,⟨Z785,Z1780,(R (R Z3094 u59 59) u64 64),Z4068⟩,⟨(R u18 Z982 18),Z2047,Z3560,(R u18 Z982 18)⟩⟩,⟨⟨Z406,(R u82 Z1322 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R Z3913 u117 117)⟩,⟨Z620,Z1534,Z2793,(R Z4008 u117 117)⟩,⟨Z808,(R u34 Z1815 34),Z3177,Z4108⟩,⟨(R Z1072 u117 117),(R u109 Z2097 109),Z3632,(R Z1072 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),(R Z2114 u97 97),Z3641⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2345,Z3918⟩,⟨(R u109 Z648 109),Z1540,(R (R Z2804 u114 114) u117 117),Z4013⟩,⟨Z815,(R u98 Z1837 98),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4113⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R (R Z2193 u47 47) u59 59),Z3756⟩,⟨Z498,Z1399,(R u34 (R u18 Z2557 18) 34),Z3942⟩,⟨Z690,(R u127 (R u95 Z1599 95) 127),(R u61 Z2919 61),Z4034⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),Z3337,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1226,Z2235,Z3830⟩,⟨Z545,Z1436,Z2647,Z3965⟩,⟨(R u95 Z753 95),(R u98 Z1736 98),Z2998,Z4054⟩,⟨Z949,Z2029,Z3495,Z4164⟩⟩,⟨⟨(R u7 Z317 7),Z1285,Z2267,Z3895⟩,⟨Z599,Z1500,(R Z2694 u114 114),Z3985⟩,⟨Z790,Z1792,(R (R Z3119 u123 123) u128 128),Z4075⟩,⟨(R u82 Z1000 82),Z2055,Z3578,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1114 82),(R u34 Z2132 34),Z3651⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3924⟩,⟨(R u109 Z654 109),Z1546,(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨Z819,Z1850,(R (R Z3228 u110 110) u125 125),(R Z4119 u117 117)⟩⟩,⟨⟨Z174,Z1197,Z2205,Z3762⟩,⟨Z518,Z1404,Z2604,Z3946⟩,⟨Z702,(R (R Z1630 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4039⟩,⟨(R u18 Z887 18),(R (R Z2005 u111 111) u119 119),Z3439,Z4151⟩⟩,⟨⟨Z282,Z1230,Z2252,Z3848⟩,⟨Z554,Z1440,Z2670,Z3970⟩,⟨Z778,Z1754,(R Z3012 u114 114),(R Z4060 u117 117)⟩,⟨Z961,Z2040,Z3517,Z961⟩⟩,⟨⟨Z399,(R u18 Z1297 18),Z2271,Z3900⟩,⟨Z613,Z1514,(R Z2699 u114 114),Z3993⟩,⟨Z794,Z1799,(R Z3123 u128 128),Z4081⟩,⟨(R u82 Z1011 82),Z2059,Z3614,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1126,(R u98 Z2151 98),Z3703⟩,⟨(R u65 Z447 65),(R u95 Z1368 95),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3931⟩,⟨(R u109 Z659 109),(R u127 (R u95 Z1586 95) 127),Z2901,Z4023⟩,⟨Z823,(R (R Z1901 u97 97) u117 117),Z3319,Z4123⟩⟩,⟨⟨Z187,Z1210,(R (R Z2221 u111 111) u123 123),Z3784⟩,⟨Z528,Z1423,Z2623,Z3957⟩,⟨Z714,(R u95 Z1637 95),(R (R Z2964 u123 123) u125 125),(R Z4045 u117 117)⟩,⟨(R u82 Z903 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3462,Z4156⟩⟩,⟨⟨(R Z295 u66 66),Z1235,Z2256,Z3860⟩,⟨Z564,(R u61 Z1454 61),Z2680,(R Z3976 u117 117)⟩,⟨Z782,Z1777,Z3071,Z4064⟩,⟨Z966,Z2044,Z3542,Z966⟩⟩,⟨⟨(R Z403 u71 71),(R u18 Z1308 18),Z2275,Z3906⟩,⟨Z617,Z1530,Z2753,Z3999⟩,⟨Z804,(R u34 Z1810 34),(R u63 (R u61 Z3135 61) 63),Z4103⟩,⟨Z1039,(R u109 Z2091 109),Z3618,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u95 Z1160 95),(R u98 Z2163 98),Z3721⟩,⟨Z471,(R u95 Z1384 95),Z2513,Z3937⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3327,Z4137⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1222,Z2229,Z3800⟩,⟨Z539,Z1429,(R (R Z2642 u119 119) u123 123),Z3961⟩,⟨(R Z721 u110 110),(R u34 (R u1 Z1669 1) 34),Z2992,Z4049⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2021,Z3467,(R Z4160 u117 117)⟩⟩,⟨⟨(R u7 Z308 7),Z1274,Z2261,Z3866⟩,⟨Z593,(R u95 Z1476 95),Z2690,Z3980⟩,⟨Z786,Z1781,(R (R Z3096 u59 59) u64 64),Z4070⟩,⟨(R u18 Z983 18),Z2051,Z3561,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1323 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3914⟩,⟨Z621,Z1535,Z2794,Z4009⟩,⟨Z810,(R u98 Z1826 98),(R u61 Z3183 61),(R Z4109 u117 117)⟩,⟨(R Z1075 u117 117),(R u109 Z2102 109),Z3633,(R Z1075 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),(R u34 Z2122 34),Z3642⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),(R Z2354 u45 45),Z3919⟩,⟨Z650,Z1541,Z2859,Z4014⟩,⟨Z816,(R u98 Z1838 98),(R (R Z3225 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R (R Z2195 u47 47) u59 59),Z3758⟩,⟨(R Z510 u66 66),Z1400,(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨Z694,Z1606,Z2946,Z4035⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3339,Z4145⟩⟩,⟨⟨Z247,Z1227,Z2240,Z3831⟩,⟨Z546,Z1437,Z2652,Z3966⟩,⟨(R u95 Z762 95),(R u98 Z1739 98),Z3003,Z4056⟩,⟨Z951,Z2031,Z3496,Z4165⟩⟩,⟨⟨(R u7 Z320 7),Z1287,Z2268,Z3896⟩,⟨Z605,Z1501,(R Z2695 u114 114),Z3986⟩,⟨Z791,(R Z1794 u97 97),(R (R Z3120 u123 123) u128 128),Z4076⟩,⟨(R u82 Z1007 82),Z2056,Z3579,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1115 82),(R u34 Z2134 34),Z3684⟩,⟨(R u65 Z441 65),(R (R Z1364 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3925⟩,⟨Z656,Z1547,(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨Z820,(R u109 Z1880 109),(R (R Z3229 u110 110) u128 128),Z4120⟩⟩,⟨⟨Z175,Z1199,(R (R Z2217 u111 111) u123 123),Z3763⟩,⟨Z519,Z1407,(R (R Z2615 u55 55) u59 59),Z3950⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4041⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2006 u71 71) u111 111),Z3445,(R Z4153 u117 117)⟩⟩,⟨⟨Z287,Z1231,Z2253,Z3849⟩,⟨Z556,Z1441,Z2671,Z3972⟩,⟨Z779,Z1763,(R Z3013 u114 114),Z4061⟩,⟨Z963,Z2041,Z3536,Z963⟩⟩,⟨⟨(R Z400 u71 71),(R u18 Z1303 18),Z2272,Z3901⟩,⟨Z614,Z1516,(R u61 Z2709 61),Z3994⟩,⟨Z795,(R u34 Z1800 34),(R u63 (R u61 Z3125 61) 63),(R Z4093 u117 117)⟩,⟨(R u82 Z1012 82),Z2060,Z3615,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1129,(R u98 Z2152 98),Z3706⟩,⟨(R u65 Z449 65),(R u95 Z1372 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3934⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1588 95) 127),(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨Z824,Z1905,Z3321,Z4133⟩⟩,⟨⟨(R Z190 u66 66),Z1211,(R (R Z2222 u111 111) u123 123),Z3787⟩,⟨Z529,Z1424,Z2624,Z3958⟩,⟨Z718,(R Z1658 u128 128),Z2965,Z4046⟩,⟨(R u82 Z906 82),Z2011,Z3463,Z4157⟩⟩,⟨⟨(R Z296 u66 66),Z1260,Z2257,Z3861⟩,⟨Z565,(R u61 Z1457 61),Z2681,Z3977⟩,⟨Z783,Z1778,(R (R Z3092 u59 59) u64 64),Z4065⟩,⟨Z970,Z2045,Z3553,Z970⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1316 82),(R u109 Z2320 109),Z3907⟩,⟨Z618,Z1532,Z2755,Z4000⟩,⟨Z805,(R u34 Z1811 34),(R u63 (R u61 Z3137 61) 63),Z4105⟩,⟨Z1048,Z2093,Z3619,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1178 u71 71) u119 119),(R Z2166 u110 110),Z3722⟩,⟨Z472,(R Z1391 u123 123),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3938⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),(R Z2911 u128 128),Z4031⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3328,Z4138⟩⟩,⟨⟨(R u65 Z225 65),Z1223,Z2230,Z3823⟩,⟨Z542,Z1430,(R Z2644 u123 123),Z3962⟩,⟨(R Z723 u110 110),(R u34 Z1720 34),Z2994,Z4050⟩,⟨Z917,Z2025,Z3488,(R Z4161 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),Z1277,Z2262,Z3868⟩,⟨Z594,Z1479,Z2691,Z3982⟩,⟨Z787,Z1789,Z3111,Z4071⟩,⟨(R u18 Z985 18),Z2052,Z3572,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1325 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3915⟩,⟨(R Z643 u45 45),Z1536,Z2795,Z4010⟩,⟨Z812,(R u98 Z1827 98),(R u61 Z3184 61),Z4110⟩,⟨Z1076,(R u109 Z2103 109),Z3635,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
