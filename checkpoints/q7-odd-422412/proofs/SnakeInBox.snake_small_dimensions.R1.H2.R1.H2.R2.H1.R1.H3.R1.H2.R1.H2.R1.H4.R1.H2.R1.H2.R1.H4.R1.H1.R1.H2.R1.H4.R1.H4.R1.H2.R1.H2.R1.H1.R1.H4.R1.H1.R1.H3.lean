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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548875) (lf 1581231) (lf 10939924496) (lf 548875)) (node (lf 12684894365) (lf 136903762043093) (lf 100067235512366) (lf 12684894365)) (node (lf 8486322021408760414342) (lf 132506990739632) (lf 136355683172466) (lf 8486322021408760414342)) (node (lf 12416622771) (lf 3440943) (lf 12416622771) (lf 12416622771))) (node (node (lf 86321394720907) (lf 811075) (lf 102264782405656) (lf 86321394720907)) (node (lf 53328528793625) (lf 193520556769312) (lf 126456051843126) (lf 53328528793625)) (node (lf 12550758539) (lf 1693419988130267192) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558553) (lf 3440961) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 47832447000599) (lf 1843345) (lf 117658213859356) (lf 47832447000599)) (node (lf 123708011454623) (lf 1908841) (lf 123158187999296) (lf 123708011454623)) (node (lf 96768768688294) (lf 68727329366077) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184537) (lf 3440993) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 119309428007061) (lf 16443449557) (lf 131951999451166) (lf 119309428007061)) (node (lf 1859747) (lf 1851562) (lf 131955757547606) (lf 1859747)) (node (lf 132503030849705) (lf 3162391) (lf 132503030849705) (lf 132503030849705)) (node (lf 68723839311901) (lf 3457393) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1335435) (lf 1532063) (lf 105562780467216) (lf 1335435)) (node (lf 846764701413179532) (lf 136904298930389) (lf 117659421818926) (lf 846764701413179532)) (node (lf 11342766217) (lf 134156727894194) (lf 11342766217) (lf 11342766217)) (node (lf 12416622741) (lf 3326259) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154370571) (lf 1892567) (lf 123155503644696) (lf 3154370571)) (node (lf 18143888220177) (lf 16309346531) (lf 138550679928886) (lf 18143888220177)) (node (lf 7315234859) (lf 136905574121656) (lf 7315234859) (lf 7315234859)) (node (lf 66524816023605) (lf 3547567) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 47830836371463) (lf 16174915729) (lf 133051376877596) (lf 47830836371463)) (node (lf 123708011454621) (lf 66528037642281) (lf 136352327729216) (lf 123708011454621)) (node (lf 62125695688749) (lf 16980541628) (lf 62125695688749) (lf 62125695688749)) (node (lf 4094124075) (lf 3260771) (lf 4094124075) (lf 4094124075))) (node (node (lf 7969822190145161576584) (lf 188022394642454) (lf 11678277678) (lf 7969822190145161576584)) (node (lf 1482915) (lf 16175177933) (lf 126458870415456) (lf 1482915)) (node (lf 132504104607913) (lf 3440927) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100906021037) (lf 3252619) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1122439) (lf 864793395251757214) (lf 131951059927056) (lf 1122439)) (node (lf 1319071) (lf 1008925627905638552) (lf 136351119769646) (lf 1319071)) (node (lf 15637881001) (lf 136905641320661) (lf 15637881001) (lf 15637881001)) (node (lf 1396146674501828630) (lf 3506487) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422724115) (lf 15436791942) (lf 136349643374616) (lf 3422724115)) (node (lf 53328528777233) (lf 958565) (lf 123157785346106) (lf 53328528777233)) (node (lf 11879686315) (lf 1024059) (lf 11879686315) (lf 11879686315)) (node (lf 106115288719513) (lf 3359063) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 100615985504407) (lf 1990871) (lf 95668115193886) (lf 100615985504407)) (node (lf 7084274890716363292816) (lf 136905372803241) (lf 827459) (lf 7084274890716363292816)) (node (lf 62126769446959) (lf 3293443) (lf 62126769446959) (lf 62126769446959)) (node (lf 12685107371) (lf 3457383) (lf 12685107371) (lf 12685107371))) (node (node (lf 1532061) (lf 1777753) (lf 12886237248) (lf 1532061)) (node (lf 98967590600866) (lf 139104396091565) (lf 138553498501216) (lf 98967590600866)) (node (lf 32439284424723) (lf 3178789) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115557073053) (lf 3506553) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 92919001325703) (lf 1441187618913386528) (lf 85772107743256) (lf 92919001325703)) (node (lf 35736342749213) (lf 1843297) (lf 12214362166) (lf 35736342749213)) (node (lf 32438747488267) (lf 139104933028053) (lf 32438747488267) (lf 32438747488267)) (node (lf 1515577) (lf 3522875) (lf 1515577) (lf 1515577))) (node (node (lf 116560313417877) (lf 1843405) (lf 95667980976156) (lf 116560313417877)) (node (lf 53330676293657) (lf 196819561537574) (lf 136351925076026) (lf 53330676293657)) (node (lf 15906250925) (lf 8389566525) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184565) (lf 3539287) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1253401) (lf 7852433429) (lf 10603749406) (lf 1253401)) (node (lf 811043) (lf 15906660523) (lf 16912449603) (lf 811043)) (node (lf 62126769446953) (lf 3482023) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738222026797) (lf 3309933) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 102265185861770) (lf 66526963769429) (lf 14362632278) (lf 102265185861770)) (node (lf 56628540203047) (lf 1657386792527921200) (lf 138553901154406) (lf 56628540203047)) (node (lf 837769598330101922) (lf 3162411) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 139100905906333) (lf 3383707) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 9518817198302440800262) (lf 1581215) (lf 95667175669776) (lf 9518817198302440800262)) (node (lf 10537312397) (lf 119311441764505) (lf 102266258800686) (lf 10537312397)) (node (lf 1384489) (lf 1990771) (lf 138554706460786) (lf 1384489)) (node (lf 12685058227) (lf 3457327) (lf 12685058227) (lf 12685058227))) (node (node (lf 95118293082253) (lf 11953940565911115726914) (lf 105563317338136) (lf 95118293082253)) (node (lf 35736342749201) (lf 15101264032) (lf 131953610063926) (lf 35736342749201)) (node (lf 6862972516324592599178) (lf 1693419988130136120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66524816023607) (lf 3473729) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 30238650327059) (lf 1974417) (lf 123155772080156) (lf 30238650327059)) (node (lf 123705863938201) (lf 66528037642343) (lf 126456722931776) (lf 123705863938201)) (node (lf 1450033) (lf 139104664527037) (lf 1450033) (lf 1450033)) (node (lf 9150449853405433594024) (lf 3490145) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 6789122479188201341064) (lf 1761367) (lf 133051511095326) (lf 6789122479188201341064)) (node (lf 434221) (lf 1941613) (lf 133055269191766) (lf 434221)) (node (lf 106114751766673) (lf 3522841) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115557187741) (lf 3506545) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 10872766598) (lf 1499311) (lf 9664225296) (lf 10872766598)) (node (lf 1302559) (lf 123709622493337) (lf 123156980039726) (lf 1302559)) (node (lf 12416589993) (lf 2007157) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 3359031) (lf 16443220149) (lf 16443220149))) (node (node (lf 3154370567) (lf 1761415) (lf 126454038577176) (lf 3154370567)) (node (lf 35736342732825) (lf 133056343859362) (lf 105565599039546) (lf 35736342732825)) (node (lf 4094042157) (lf 136905573990584) (lf 4094042157) (lf 4094042157)) (node (lf 66524816023593) (lf 3227973) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 47832447049751) (lf 16175079569) (lf 136349911810076) (lf 47832447049751)) (node (lf 123705863905425) (lf 136905372803303) (lf 138551351017536) (lf 123705863905425)) (node (lf 35737416622121) (lf 16980476092) (lf 35737416622121) (lf 35737416622121)) (node (lf 3959840811) (lf 3342691) (lf 3959840811) (lf 3959840811))) (node (node (lf 10671595659) (lf 22951944214) (lf 12214255651) (lf 10671595659)) (node (lf 1417385) (lf 16980484301) (lf 131956428636256) (lf 1417385)) (node (lf 8855301943827497320616) (lf 3473695) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139100906021021) (lf 3375481) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1237127) (lf 1581121) (lf 133050571571216) (lf 1237127)) (node (lf 1318945) (lf 1117012018962530456) (lf 138550143057966) (lf 1318945)) (node (lf 15637749897) (lf 136905641320629) (lf 15637749897) (lf 15637749897)) (node (lf 1396146674501730326) (lf 3522871) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10182981059645284720658) (lf 7315628109) (lf 138548666662936) (lf 10182981059645284720658)) (node (lf 53330676293661) (lf 1892455) (lf 126456320278586) (lf 53330676293661)) (node (lf 12684992683) (lf 942139) (lf 12684992683) (lf 12684992683)) (node (lf 136901614297257) (lf 3424599) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 118207768879239) (lf 16242098388) (lf 100066161770526) (lf 118207768879239)) (node (lf 319523) (lf 131957033582760) (lf 15435874371) (lf 319523)) (node (lf 62125695688721) (lf 3326211) (lf 62125695688721) (lf 62125695688721)) (node (lf 1532075) (lf 3506535) (lf 1532075) (lf 1532075))) (node (node (lf 1302667) (lf 66526963769431) (lf 548899) (lf 1302667)) (node (lf 1368103) (lf 1135039063399170220) (lf 16643981413) (lf 1368103)) (node (lf 63225878470707) (lf 3309861) (lf 63225878470707) (lf 63225878470707)) (node (lf 139101174472877) (lf 3539321) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 92919001391241) (lf 1441187618644951072) (lf 86871619387416) (lf 92919001391241)) (node (lf 53328528793629) (lf 193520556802136) (lf 117659958689846) (lf 53328528793629)) (node (lf 10994466657705893576714) (lf 1135043461982863540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 35737953558581) (lf 3350935) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1237015) (lf 1974477) (lf 100066027552796) (lf 1237015)) (node (lf 53330676293649) (lf 196819494387750) (lf 138550948364346) (lf 53330676293649)) (node (lf 15906349229) (lf 8389501021) (lf 15906349229) (lf 15906349229)) (node (lf 136901614280857) (lf 3244381) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 48930482233367) (lf 1777877) (lf 117658348077086) (lf 48930482233367)) (node (lf 1368227) (lf 1933538) (lf 123159664394326) (lf 1368227)) (node (lf 62126769446929) (lf 3514795) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738222026781) (lf 3285391) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1286173) (lf 66526963769417) (lf 15033720928) (lf 1286173)) (node (lf 88859811120682653817520134) (lf 202317723697200) (lf 133057014022256) (lf 88859811120682653817520134)) (node (lf 1089973376486105250) (lf 3309867) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 7084401006900703232156) (lf 83572547584016) (lf 7084401006900703232156) (lf 7084401006900703232156))))) (node (node (node (node (lf 1138823) (lf 1532087) (lf 100065222246416) (lf 1138823)) (node (lf 12684861589) (lf 123709622509721) (lf 105564793733166) (lf 12684861589)) (node (lf 7046832169) (lf 16443662563) (lf 138555109113976) (lf 7046832169)) (node (lf 16443154611) (lf 3522863) (lf 16443154611) (lf 16443154611))) (node (node (lf 2080514059) (lf 1745101) (lf 10201096216) (lf 2080514059)) (node (lf 53328528793617) (lf 1859683) (lf 133053121708086) (lf 53328528793617)) (node (lf 4094009387) (lf 1693419987324829752) (lf 4094009387) (lf 4094009387)) (node (lf 66524279136297) (lf 3506497) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 47830836371475) (lf 16175079629) (lf 126454307012636) (lf 47830836371475)) (node (lf 106113677893777) (lf 66527500754985) (lf 131954281152576) (lf 106113677893777)) (node (lf 35737416622125) (lf 16980541676) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963))) (node (node (lf 7969714099905612644488) (lf 22951952471) (lf 136350046027806) (lf 7969714099905612644488)) (node (lf 10773348927599370633250) (lf 13429788191944442740780) (lf 136353804124246) (lf 10773348927599370633250)) (node (lf 132504104607917) (lf 3391773) (lf 132504104607917) (lf 132504104607917)) (node (lf 139101174472891) (lf 3277173) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 188423) (lf 1499295) (lf 117657408552976) (lf 188423)) (node (lf 2214846487) (lf 136903762026649) (lf 131953073193006) (lf 2214846487)) (node (lf 11879653513) (lf 112434676543674628493180980) (lf 11879653513) (lf 11879653513)) (node (lf 1499191) (lf 3424567) (lf 1499191) (lf 1499191))) (node (node (lf 97316510998665) (lf 1892487) (lf 131951596797976) (lf 97316510998665)) (node (lf 53328528777241) (lf 827491) (lf 12482797626) (lf 53328528777241)) (node (lf 7315267629) (lf 136904768684216) (lf 7315267629) (lf 7315267629)) (node (lf 66524816023577) (lf 3293509) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 84023517438318590189256710) (lf 1761493) (lf 138548935098396) (lf 84023517438318590189256710)) (node (lf 123708011454617) (lf 132506789404841) (lf 14362001475) (lf 123708011454617)) (node (lf 62125695688745) (lf 3162371) (lf 62125695688745) (lf 62125695688745)) (node (lf 1414163272303001642) (lf 3359079) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1302685) (lf 1777879) (lf 12215148598) (lf 1302685)) (node (lf 1482921) (lf 16980484269) (lf 133055940280416) (lf 1482921)) (node (lf 1466419) (lf 3490079) (lf 1466419) (lf 1466419)) (node (lf 106115557138589) (lf 3424633) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1368199) (lf 1441187618913452080) (lf 136349106503696) (lf 1368199)) (node (lf 18144022470681) (lf 68725987057693) (lf 102266795671606) (lf 18144022470681)) (node (lf 1400875) (lf 139104664576213) (lf 1400875) (lf 1400875)) (node (lf 1396146124410372118) (lf 3359035) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 99516339658901) (lf 1941709) (lf 86871887822876) (lf 99516339658901)) (node (lf 35736342700049) (lf 196819561537634) (lf 131953878499386) (lf 35736342700049)) (node (lf 15906218155) (lf 2072701) (lf 15906218155) (lf 15906218155)) (node (lf 136901614297241) (lf 3473751) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 118208171532423) (lf 6241853525) (lf 102265185058846) (lf 118208171532423)) (node (lf 352291) (lf 136355080093864) (lf 16107044931) (lf 352291)) (node (lf 35737416605713) (lf 3350935) (lf 35737416605713) (lf 35737416605713)) (node (lf 1548349) (lf 3539303) (lf 1548349) (lf 1548349))) (node (node (lf 1532063) (lf 53332287348761) (lf 1335363) (lf 1532063)) (node (lf 30239724216359) (lf 1974385) (lf 133056342933606) (lf 30239724216359)) (node (lf 92487031319405306755432466) (lf 3326245) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139101174472861) (lf 3187075) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 352267) (lf 12953559217) (lf 95667712540696) (lf 352267)) (node (lf 18144022437905) (lf 1585320401323098144) (lf 123157516910646) (lf 18144022437905)) (node (lf 10994520700901422022666) (lf 1135043461982617780) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66524279136309) (lf 3375425) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 30238650343447) (lf 1679505) (lf 102265050841116) (lf 30238650343447)) (node (lf 88521357598865) (lf 15638257891) (lf 12885450816) (lf 88521357598865)) (node (lf 1433647) (lf 8389500989) (lf 1433647) (lf 1433647)) (node (lf 106115288604825) (lf 3318163) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 84628054252200188107210772) (lf 2007253) (lf 123155906297886) (lf 84628054252200188107210772)) (node (lf 1400995) (lf 15839543466) (lf 14362124374) (lf 1400995)) (node (lf 132503030849709) (lf 3547567) (lf 132503030849709) (lf 132503030849709)) (node (lf 68723839311931) (lf 3375473) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10478020867438799912972) (lf 66526963769369) (lf 16241680498) (lf 10478020867438799912972)) (node (lf 127005338443943) (lf 202317723664432) (lf 136355548954736) (lf 127005338443943)) (node (lf 7852171315) (lf 3359023) (lf 7852171315) (lf 7852171315)) (node (lf 1581243) (lf 85771570872336) (lf 1581243) (lf 1581243))))) (node (node (node (node (lf 1335431) (lf 1532079) (lf 102264245534736) (lf 1335431)) (node (lf 12684861581) (lf 136903762043033) (lf 11677491246) (lf 12684861581)) (node (lf 12416524455) (lf 16443662515) (lf 12416524455) (lf 12416524455)) (node (lf 12685090997) (lf 3309875) (lf 12685090997) (lf 12685090997))) (node (node (lf 3154370577) (lf 1736908) (lf 117657945423896) (lf 3154370577)) (node (lf 53330676293663) (lf 13060808269526108487714) (lf 136351656640566) (lf 53330676293663)) (node (lf 3020251149) (lf 136905574121688) (lf 3020251149) (lf 3020251149)) (node (lf 66524279136281) (lf 3522881) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 30238650327047) (lf 15101173905) (lf 131951865233436) (lf 30238650327047)) (node (lf 123705863938193) (lf 66528037642313) (lf 133053792796736) (lf 123705863938193)) (node (lf 26941189365777) (lf 139104597409980) (lf 26941189365777) (lf 26941189365777)) (node (lf 4094124083) (lf 3539297) (lf 4094124083) (lf 4094124083))) (node (node (lf 7969822186296669536392) (lf 188022394642454) (lf 138549069316126) (lf 7969822186296669536392)) (node (lf 1417379) (lf 16980517101) (lf 138552827412566) (lf 1417379)) (node (lf 106114751733905) (lf 3359007) (lf 106114751733905) (lf 106114751733905)) (node (lf 139100906021045) (lf 3342709) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 319495) (lf 1433759) (lf 123154966773776) (lf 319495)) (node (lf 157232310509590) (lf 136904298930329) (lf 133052584837166) (lf 157232310509590)) (node (lf 15637815465) (lf 139104933028083) (lf 15637815465) (lf 15637815465)) (node (lf 1396146674501828646) (lf 3473719) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 792721505079361672) (lf 15503908999) (lf 133051108442136) (lf 792721505079361672)) (node (lf 35736342732817) (lf 893029) (lf 117660227125306) (lf 35736342732817)) (node (lf 7315365933) (lf 1024115) (lf 7315365933) (lf 7315365933)) (node (lf 136901614297269) (lf 3342661) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 87421443301511) (lf 1990869) (lf 10940039198) (lf 87421443301511)) (node (lf 123708011454609) (lf 136904835915945) (lf 15033172035) (lf 123708011454609)) (node (lf 35737416622097) (lf 3187075) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548475) (lf 3424615) (lf 1548475) (lf 1548475))) (node (node (lf 1286283) (lf 1761431) (lf 12483584058) (lf 1286283)) (node (lf 1482925) (lf 139104396091597) (lf 136354475212896) (lf 1482925)) (node (lf 32439284441139) (lf 3522847) (lf 32439284441139) (lf 32439284441139)) (node (lf 139101174472885) (lf 3449251) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 84122371432583) (lf 1441187618913452064) (lf 138548129792016) (lf 84122371432583)) (node (lf 18144022470673) (lf 12839492372788570325020) (lf 105565330604086) (lf 18144022470673)) (node (lf 32438747504683) (lf 139104664576181) (lf 32438747504683) (lf 32438747504683)) (node (lf 12416639143) (lf 3391803) (lf 12416639143) (lf 12416639143))) (node (node (lf 117108525703317) (lf 1679501) (lf 10940022812) (lf 117108525703317)) (node (lf 53328528744465) (lf 1612345848116297766) (lf 133053390143546) (lf 53328528744465)) (node (lf 12685025453) (lf 8389566557) (lf 12685025453) (lf 12685025453)) (node (lf 106115288703129) (lf 3490135) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 963870386419851398) (lf 6241820693) (lf 105563719991326) (lf 963870386419851398)) (node (lf 417827) (lf 136355549880488) (lf 16643981379) (lf 417827)) (node (lf 35737416572945) (lf 3449251) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738222026805) (lf 3244397) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1532043) (lf 66526426882073) (lf 14362001443) (lf 1532043)) (node (lf 56628540153895) (lf 202317723697256) (lf 136354877866086) (lf 56628540153895)) (node (lf 133602945179827) (lf 3326247) (lf 133602945179827) (lf 133602945179827)) (node (lf 139100905971869) (lf 3416479) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1400971) (lf 869298094524989600) (lf 100065759117336) (lf 1400971)) (node (lf 35736342749209) (lf 193520556802080) (lf 12214640694) (lf 35736342749209)) (node (lf 11745452171) (lf 2039929) (lf 11745452171) (lf 11745452171)) (node (lf 35737953558569) (lf 3408193) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 47830836387863) (lf 1974497) (lf 105563585773596) (lf 47830836387863)) (node (lf 123705863954585) (lf 127558852821158) (lf 117660629778496) (lf 123705863954585)) (node (lf 1360113478899417126) (lf 8389369917) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 136902151184553) (lf 3375457) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 101715094446217) (lf 1745045) (lf 126454441230366) (lf 101715094446217)) (node (lf 1466531) (lf 1933482) (lf 126458199326806) (lf 1466531)) (node (lf 97318524493969) (lf 3178773) (lf 97318524493969) (lf 97318524493969)) (node (lf 68723570860061) (lf 3441009) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10478164998020239958028) (lf 123709622509781) (lf 16643981347) (lf 10478164998020239958028)) (node (lf 6715398561535624495238) (lf 16175177961) (lf 138554572243056) (lf 6715398561535624495238)) (node (lf 7852236853) (lf 3408175) (lf 7852236853) (lf 7852236853)) (node (lf 1581239) (lf 86871082516496) (lf 1581239) (lf 1581239))))))
set_option maxRecDepth 65536 in
private def p2574519 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1212157c2af05c9 0x1022283c15302b6 0x141e283840302a2 0xd9a1e6c3f90799) (w 0x14261ce836787f2 0xfbc1c0450b811e 0x13a416184ee8a1b 0x14461fc839c8a1f)) (q (w 0xfb21d3c35d074d 0x14561d0851387de 0x145e1f683ef07bd 0xf0228cc3f906f9) (w 0xefa1e0c3ed07de 0xfe41f543ed86ce 0x14761e683ea8a37 0xf421cac3f90729))) (q (q (w 0x14441be43d186b2 0x144628d838a86fb 0xdba28dc23d044d 0xfa41eb436f86ba) (w 0xb9611182e50756 0xb6a1ebc0f9027d 0x14641ee451f860a 0x148e0a8821a8a43)) (q (w 0x149605380a3081d 0x63a293c0df0015 0x77410a45298346 0x14ae0a8813f06fa) (w 0x12ea296c18102f1 0x12aa0f1c4cb03c6 0x78e0f181f503d6 0x14be101820108a1)))) (q (q (q (w 0xf0a298c4790015 0x14d61d28533878a 0x2a1abc3570719 0xfdc1cb453780de) (w 0x1c42378536872f 0x11c6238800a8a6f 0x2a23dc47b0015 0x8e4113446f88de)) (q (w 0x14ee151828b0a73 0xe0a141c283044d 0xfe41c5438386b2 0x14f628a83228717) (w 0x64c29fc38b0739 0x64c1ad83908a83 0xfbc1d9435b86da 0x9a41d9c36906db))) (q (q (w 0xec61fc83b08a87 0xe121fcc46d0015 0x68c272438586ba 0x129a236c4bf0936) (w 0x151624e849b04e6 0x13ba2a3c3b1077d 0x152624e84c10346 0xdd223cc47901e1)) (q (w 0xcaa1aac0e506aa 0xc3c1844375861e 0x153615482dc8a97 0x11321c6c50d0719) (w 0x12da0eec1dd03b6 0x2a286c44903b6 0xb54180446988d2 0x153e1ac83e085ab))))) (q (q (q (q (w 0x154624482730921 0x154e099813b05bd 0x70a2aac23505e5 0xd320e1c0eb01de) (w 0x394001837107ea 0x156616083208aaf 0xa2adc27d0645 0xc921a6c34f069a)) (q (w 0x10c21a7c1930a22 0xe62288c1a10346 0x69c191435d86ba 0x156e0d3855a8733) (w 0xaaa2aec0f90575 0x7c17042ab81c2 0x158616183248abf 0xe8a16ec2e705b9))) (q (q (w 0xc2c1a2435986b2 0xd661ac83e08ac7 0xf8618581d50691 0x115a2b2c2e70689) (w 0x14fc0c845678346 0x9c2074569842e 0x62c1a2456b88ba 0x974129456d8696)) (q (w 0x15c6171834a8adf 0x10422b9c0f9031d 0x4f40a8848d029e 0x15de1d883dc8aeb) (w 0xf3a2bcc1a70991 0x77c21f43cf87de 0xfbe130822683bf 0x4fa2bdc27f044d)))) (q (q (q (w 0x60c0fd438d871a 0xcac08882d28307 0xd5c0c8457d864e 0x5bc0b885568aff) (w 0x160615283088aaf 0xcaa1f1c3c507c5 0x10122c1c3270222 0x161e2408585804e)) (q (w 0x85a2c4c543011d 0x5a4180453d8a7a 0x163614582268b17 0x89a2c7c289044d) (w 0xfb41504245848a 0xfec04b84188b23 0x165617582da8b27 0x23a1e1c3e30785))) (q (q (w 0x26c21c43e38b22 0xebe1d782228b2f 0x165e0388597011d 0xc9a2ccc52f0909) (w 0xf141db42ff85fe 0xede1988482864f 0xe4a1e2c20908a1 0x29c22843938752)) (q (w 0x15de2bb82648b37 0x89a2cec04b011d 0x1686127859f846a 0x89a17fc25d05fd) (w 0xb0c15a45a3849e 0xafc083832c856b 0xeac11142cf859e 0x169618783448757)))))) (q (q (q (q (q (w 0x169e05280bb0b31 0x74c1db45a98806 0x88e1d682228b57 0xd12096c12d05c9) (w 0x68410d42e5862a 0x5ee06f817a875b 0x48a07fc0db01fd 0x36c080412381ba)) (q (w 0x40606f817881b7 0x46a06fc0df0a59 0xac4186411b81aa 0x35606a811c82f3) (w 0x3ea06bc0d702e9 0x36415340d381a6 0x4761a8800281f7 0x392001c3530005))) (q (q (w 0xdcc072417586e2 0xa9e1fb836481cb 0xd82158c3a906c5 0xfd41bc430d87ea) (w 0xd4e1f483aa86a3 0x4721b0c3db0791 0xef4111411d877a 0xd8e1cd83768447)) (q (w 0xa1b2c39b0711 0x3a400540038736 0x386070800a81d3 0x2a06ec0dd0015) (w 0x11d400540e781ce 0xdce227800a86e3 0x2a1bbc47d0015 0x10040054379886e)))) (q (q (q (w 0x1e00380f08017 0x3ea004c00901e1 0xb7a078c2ad0442 0x16ac16f40fb803e) (w 0xb6c18283450926 0x1c29342ad8b42 0xd6417d43898012 0x974184439b8432)) (q (w 0x90428382fa8753 0xef628a83248757 0x1c23443c98436 0x5b42c043db8012) (w 0xc2c0ea853c87d3 0xfc2c443f58696 0x10061d3821687ef 0xd2221bc509042d))) (q (q (w 0x4d4179444f84ba 0xc8a179c2db05c2 0xe9c1f5821707c2 0xeaa1f0c3b90762) (w 0xb8c10c83a30a9e 0x124c1a4834503aa 0x1214283825d065e 0x9dc20e80cd0196)) (q (w 0x1234156848f044e 0x93411343ab8126 0xe741d8826488d3 0x124c1a481d50432) (w 0x3342428507065e 0x11d624682410126 0xcbc24983e104c9 0x11440608485035a))))) (q (q (q (q (w 0x97423a841d07ee 0x24c23484890756 0xab424782270546 0x89c12d823f0922) (w 0xbb40c383da8183 0x160c19583450692 0xcbc24943ab8632 0x89c06082890756)) (q (w 0xd12060c2ad091e 0xd6417e42898632 0xd2a1f0c21b055b 0x151c13244758316) (w 0x12360fa834a88fb 0xb6a284c0b9042d 0xc5c184452d8552 0x2cc2cc417782ee))) (q (q (w 0xeec14b45478136 0xba416d429786a6 0xbf4119812c85d3 0xa72096c2c305ee) (w 0x48a1a9c2170a6a 0x168429643bb8266 0x16660e7834a8b03 0x94a2d0c1fd0909)) (q (w 0xcbc24745ab844a 0x16be0f483da8b5b 0x5615f801501fd 0xafc167832d032e) (w 0x65e140822681ff 0x89a140c01f0245 0x74c14042cf851a 0xbb42a9834a865b)))) (q (q (q (w 0x16c617582268aa7 0xcb417045b38696 0xbac2cc432d8aa6 0xbb40fc834a8b33) (w 0x30611280c08b6b 0x8960fb81f907b5 0x23a07fc2a901fd 0x8c01743db807a)) (q (w 0xf1605383c48b6f 0x16ba2dcc2f1068d 0xbbc2d245af830e 0x94a177c24f044e) (w 0x96c14845bb851a 0x16ee13685bb0b7b 0x1222091c1350245 0xeac12945bf8452))) (q (q (w 0x98c247832f0926 0x89a2dfc5bb0b7e 0xcb411a855505fe 0xaac16d82e1026a) (w 0xa26144822685ff 0xbfe2dd85bf05fd 0x8c4009801100cd 0x8a4155832c8023)) (q (w 0xa6a033c5ad0926 0x1544244855588fa 0x19e033848b05fe 0xada17fc3c10539) (w 0xd2207bc2c501ee 0x1682162c43903ea 0x99424443c1878a 0x8342cd8484878b))))))) (q (q (q (q (q (q (w 0x9441e2448583fe 0xa6e14d83bf0762 0x22c04d82c50421 0x19c14d848a858b) (w 0xaa42ca85a28537 0x11440258596878b 0x122410282090902 0xdbc198848304a2)) (q (w 0x122c0338493078e 0x120e11e85a288a3 0x120c20185a7053d 0x100e245806708a2) (w 0x100c18783c50af9 0x124414d827100ce 0xc7c12885508807 0x19c245829b0806))) (q (q (w 0xc7e11d82268537 0x168a07fc2cb01fd 0xa6c033823b8476 0xa6e166858a80cf) (w 0x122c165c47d0541 0x10e403883b6859b 0x19c2458493052a 0x9c41d5855080cf)) (q (w 0x19c24582cd04a6 0x19a1d5c2290912 0xcb61d582ab065a 0xcb21d5c17f0641) (w 0xb3424443b784a2 0xf0c17e42cd876e 0x4ec0fd44038542 0x8940dd81c10b5e)))) (q (q (q (w 0x160c195841d0692 0x154413a830f0b4a 0xedc166848904e2 0x8962458067065a) (w 0x1214297825d0589 0x1b410842c5844e 0xf04242823d058a 0x10e4245822500ce)) (q (w 0x16a424582250a8e 0x14e2033c2250916 0xd22033c0670182 0xc5c1a340c1862e) (w 0xb1611c858e844b 0x352166c2a90611 0x129a196c17506a2 0xaa417043b7835a))) (q (q (w 0x107603583f88783 0xd4a21cc3310929 0x5d21a9c27d035a 0xfe20a5c1450296) (w 0xb82228c0070012 0x8d416f44858556 0x114c10184968917 0x124e10184528923)) (q (w 0xf260a882c30791 0x1476192851d0571 0x4e609b81390695 0x151e0db81bd08a1) (w 0x86a2a8c0b10869 0x103a2a0c1a10a82 0x48c16d458b8486 0xb4c194412385c2))))) (q (q (q (q (w 0x166e1a881748b2f 0xeb22d0c1510a81 0xdf409f43ad82a2 0xe741c5818e86fb) (w 0x16a607c84e88b4f 0xd1a2d6c2eb0689 0x6041c482ed03d2 0x37e195858301be)) (q (w 0x37c0c0c25b044d 0x37e18783090b5a 0xb6a2d7c3310995 0x16a424e45bb846a) (w 0x115c05284088b53 0x15cc03345bf8982 0x2400383768ae7 0x24003846e8b83))) (q (q (w 0x1c00483728b87 0xbfe17f83228b8b 0xc6a2e3c2a9057d 0xb9c180431b8696) (w 0x172e11b80888b93 0x8522e6c30f068d 0x91c11345a78b4e 0xb9c23a85648b9f)) (q (w 0x1746199846288eb 0xca21a3c2e7068d 0xcc423345d3837e 0x4d609a852c8bab) (w 0x10822eac5d508a9 0x107a2ebc4b904ee 0x10a22ecc4a704ee 0x13ba2edc27304ee)))) (q (q (q (w 0x176e2ed843104ea 0x177626d827d084d 0x5ee0c2830702f5 0x6162ed85dd09c9) (w 0xf6a183c58108c5 0x2ec22e43db812a 0x1142292c52507fe 0x114a2edc16302ce)) (q (w 0x176c10082030b0e 0x9fe13f85388bbb 0xc5c2efc3330949 0x87419884a90692) (w 0x8762ee81fd092a 0xd2c1a4823507dd 0xfe602783f887df 0x151a10ec1ff0439))) (q (q (w 0x14942df41b18362 0x14602883f88a4b 0x11321a9c0b906a5 0xc221fcc4f10136) (w 0x1e218ec3a9063a 0xf2c07843a9800a 0x16fe056843e8a8f 0x14122eec2d7057d)) (q (w 0xca22f0c4f90586 0x14118418b8316 0xbc418d85b88bc7 0x1c00480e08637) (w 0x17662ec849a8b73 0xd3a2f2c2c30641 0xd3e0d382770082 0xca42e981b90b71)))))) (q (q (q (q (q (w 0x179e00380dc8ba7 0x89a194c30f0651 0xf421345e98492 0x1c23d45eb8096) (w 0xfc24d45ed8012 0x103a2f7c5eb083e 0x13da2f8c09d0142 0x118a2f9c4a701f2)) (q (w 0x17de20985f5804e 0x8522fcc04b0325 0xc2c1f4437d86fa 0xf3c1908529056e) (w 0x8621f4c51306ae 0x27c10b45fb82a2 0xd941f345fd8342 0x15d428384c486cb))) (q (q (w 0x5ae085816a87cf 0x116a130c2610525 0x1422149c40d004e 0x145410a4507874e) (w 0x4b6096829e8a13 0x15d609f801d01a9 0x3e09f800f01a5 0xd52069c129055d)) (q (w 0xbe2094c1a5033a 0x3a157c3210682 0x88c1b183d901a6 0xb1c13c8233075e) (w 0xbec150829f0592 0xe942a7853305fa 0x1634151400f8746 0x1034111c24701a7)))) (q (q (q (w 0xb2619884ae858f 0x29c05182c709b5 0xb1e04f84270126 0x5021a0c0470699) (w 0x11e21aac0f3022a 0x13821b1c1f703f2 0x11b40ad832905a2 0x12fc10b82190332)) (q (w 0x9ec119829685a3 0xa7c15082fb04aa 0xca42a7853309ca 0x42c1d183a509c2) (w 0xd8c10c8161021e 0x139c26e84cd03aa 0x11e203dc14300f6 0x5740b082338182))) (q (q (w 0x153c2b882fa82bb 0xc3c1a442558746 0x95410d846d052f 0x1ec0ae84e104ab) (w 0x12fc16484e70286 0xf661858558875f 0xd1418084e508da 0xb9c1a543018b4a)) (q (w 0x1a400980568ab3 0xd1202bc53d04e2 0x15c18582fb05c6 0x11b416883a30a9e) (w 0x1384194840d09ca 0x43c085815f021a 0x12fc0ea836302c2 0x57427340578286))))) (q (q (q (q (w 0x153c17d410d8592 0x12fc0a18254821f 0x15c086815d89c2 0x137a086c2c909ce) (w 0xbdc0afc2c3059a 0x11b410b83a30a9e 0x34a0b0c4bf09ca 0x4b426f40d385d6)) (q (w 0xe942a785330a9a 0x4cc13d82790746 0x11b40fd853d042e 0xc3c18b834309ca) (w 0x139c26e84cd0616 0x12bc22081db0592 0x16c2096c4db097e 0x9561a4834b062a))) (q (q (w 0x15fa03dc07b09b5 0x9ee0478369038e 0x43406183af09b5 0xd1417585a2821b) (w 0x137c07e85c6859b 0xc8427082c10586 0x85c1d085130602 0xc2c187834309ca)) (q (w 0xd8c0ea84bf059a 0x169417582ce81fb 0x11b4187832b059b 0x43412a80fd0332) (w 0x8ca07ec2c909ce 0x142c2fe410d86c6 0x109c0d085ef04f6 0x3f4257845b0936)))) (q (q (q (w 0xbec27040fd897e 0xe8c171854f08ea 0x9540fd82190ada 0x12fc0ed82c909ce) (w 0x4e4119c4af0882 0x3f416484e70286 0x103411e82ce8273 0x13840b0815b0656)) (q (w 0x7ec11981870aca 0x9541a282e30276 0x139c22084bf03b6 0xc020b0c4af0592) (w 0x11b427082170a2a 0x584187812d0686 0x110425f81db04aa 0x4b625782c909ce))) (q (q (w 0xb640a083a901b5 0x7ec07683090552 0xd2407e83450276 0x36e09c82c909ce) (w 0x4b406d83150a71 0x3f416484e70272 0x4b61f782a281b7 0x17f209cc36707b5)) (q (w 0x109c0ed8139073a 0x36c25f845b0882 0x36e24d84af01fa 0x12bc09cc33309c5) (w 0x9520b0c0db0283 0x1ee25f84e700f6 0x30c02b855902b9 0x15e273813900f6)))))))) (q (q (q (q (q (q (q (w 0x1fc03e82570065 0xdec08d80e3024e 0x741a6811d06be 0x7340478043008e) (w 0xe5415380570882 0x8641ce839f06ce 0x4f424d8477099a 0x50c02c845b097e)) (q (w 0x3b4080401d82da 0xb2427385b5021a 0x732019c1610282 0xe2c1ca852906aa) (w 0x13942368217073a 0x60a023c4bf0936 0xc3c2d283490276 0x139c0198139008e))) (q (q (w 0xb240b0801d02da 0x5ec1a4401d895e 0x139c0b0801d03aa 0x36c271401d8592) (w 0x126c257816d02e6 0x116c2f785688067 0x11e24d84270342 0x11c0ed80fd0881)) (q (w 0x12bc019801d097e 0x116c16384af0272 0xc2c2b2401d897e 0x76107801c8067) (w 0x1732023c1f308f1 0x15e19984e305da 0x84400ec2010039 0x1f6039812280f7)))) (q (q (q (w 0x52c186800d0099 0x63c0c9816f02e2 0xcc4273404d81f2 0x9c206407f895e) (w 0x3c408282b681b7 0xc1a683cb02ea 0x3e409f80290056 0x41612080da81fb)) (q (w 0xada086c0430681 0x151c07b411b81e2 0x3de0b885570006 0x72c07e8145027d) (w 0xf34294816f02e2 0xccc1ce85190716 0x3f607c80a7042e 0x13427080330ab5))) (q (q (w 0xe2c289813f02a2 0x3e41ce83a10a32 0x11dc26d84cd01fa 0x1b4220403389ba) (w 0x14a2026c2170166 0xe74019838b0396 0x11b407e845b009a 0x11dc26e84cd09ca)) (q (w 0x126c07c84bf09b6 0x3f6006811c8067 0x49e0a882ef09c1 0x13416081990651) (w 0x14641e7839d056e 0x1ec093813f0702 0x126c07c84db0396 0xccc27180df054a))))) (q (q (q (q (w 0x122403f84bf0066 0x109a026c4af003a 0x6640d08375059a 0x138c02681270b4e) (w 0x12bc07c80330666 0x1fc00e84890936 0xf142714033897e 0x137c03f84af0666)) (q (w 0xaa406f40338066 0xc241ec82be809b 0xe3429441278552 0xccc12a84e28277) (w 0x12bc01981d500fe 0x516101845a8067 0x1382023c1ef008d 0xb942f4414b85f2))) (q (q (w 0x51c270840d05ce 0xa40a241478292 0x138417382d48293 0x5242ab8103029a) (w 0x4fc0068143028e 0xacc23b84dd099a 0x5a42e4410381f2 0x50e16082c309c2)) (q (w 0x11c23c82e70449 0x50e161814309c2 0x9e41b083e502f1 0xadc190832501e2) (w 0x13840b285c8829b 0x50e16082c30286 0x57628983cf0299 0x40e07c81030325)))) (q (q (q (w 0xe2c1e883eb0299 0x5741c08103071e 0x3e427184e5066a 0xac0a2415d82de) (w 0x4fc0a481470aae 0x69423b84dd099a 0xf3c15c416189ca 0x57407c81610702)) (q (w 0xccc27181430396 0x122403f84db0066 0x126c27284af003a 0xe3c1e882b882bb) (w 0x122424d80f9031e 0xccc2718143003a 0x1fc01984e5095e 0xd740e6416182ba))) (q (q (w 0xf2c07882b707aa 0x137409f81470252 0x51e07c84e308ee 0x51c1bf83970399) (w 0x6540868144828f 0x3c415b83d50726 0x45c09481750796 0x6740d281470232)) (q (w 0x3e40a1815d02c2 0x126c23b84dd099a 0xcc03f801d0912 0x12bc19984e309ca) (w 0xf0400f8122821b 0x4340a3c4df0552 0x74257833309c6 0xac014811c821b)))))) (q (q (q (q (q (w 0x11c02b847882bb 0x602023c1b9037e 0x11c1ba85a505d6 0x12bc086833309c6) (w 0x4fa02bc03300fe 0x46a086c12b022e 0xd2208dc3030286 0x10c0a24161862a)) (q (w 0xf742ac814a82cb 0x4ac097810d0a32 0xeac0a6410d83aa 0xe3c1c583d107d6) (w 0x59407e412b831e 0xf541c981950292 0x4a407283cb0236 0x434095819d034a))) (q (q (w 0x137426680f90286 0x138c19a849b08ee 0x1fc00e8489028e 0x15c0e3803309b6) (w 0xce257833309c6 0x138c019829709c9 0x12bc02b81d50666 0x92c206403380fe)) (q (w 0x15e0a8814f09c2 0xf3407b800d0325 0xe7408c81170716 0x133402b821506fa) (w 0x3607c847709ba 0x3de02b8509024d 0x91207ec5ef08b5 0x36a086c2e705ca)))) (q (q (q (w 0x3cc07b40cf819e 0x72c006837d09be 0x15c19984e302da 0x137c154807c801b) (w 0x74244849b01f2 0x36e257833309c6 0x3602b800d0b4d 0x340e381c90275)) (q (w 0x1394236807b01b6 0x12bc25f80570936 0x3600e84890066 0x163c15180910421) (w 0x7400685a505d6 0x12bc03f833309c6 0xc2c0af400d8066 0x15e2718323064a))) (q (q (w 0xe141c98103028d 0xa8c138805707e6 0x126c0b681cb019e 0x434270801d0912) (w 0x34272833309c6 0x1ee257807f0066 0xc2c1a481ef0201 0x434270832300ae)) (q (w 0x12bc19984e3001a 0x165202bc07f0066 0x17bc26f858d0552 0xfcc1c981910ae6) (w 0x33c151827100ae 0x74244849b00f6 0x34272833309c6 0x76257807f0066))))) (q (q (q (q (w 0x334069851f0689 0x51202bc33309c6 0x126c27281a7003a 0xcc0068057084e) (w 0x163a00ec4af00fe 0x11c2d2837505d6 0xccc271800d003a 0x36257807f0066)) (q (w 0x48a00ec20d08b5 0x6cc23c40338abe 0x82c2444047835e 0x29c00e4057801a) (w 0x1fc172831e803b 0xb6a03dc07f05ce 0x1fc173807b0556 0x246154817680f7))) (q (q (w 0x1ec09c82e70a59 0x86203dc07f095e 0x12fc0a881d5055a 0x138c12a82c300ae) (w 0x137c03f84af0666 0x33e03d84e109ca 0x13341ce8519001d 0xacc006818d09ba)) (q (w 0x8640ea8254801f 0x13940a88335001e 0x1ec067813909c2 0x1fc25f84db095e) (w 0xbbc09c400f80ae 0xb8c2d2407b895e 0x33e19482c105f2 0x11c069c2ed0b49)))) (q (q (q (w 0x3419984e3019e 0x8641d1854f09c2 0x13840a884af03aa 0x15c25f800f00f6) (w 0xa5c09c404780fe 0x1fc0078047095e 0x12fc26d800d003a 0x834082845a801f)) (q (w 0x3c006820b0912 0x762c782a2801f 0x222023c0cb0445 0x55c10d40578046) (w 0x1fe013841080f7 0x32e28883b7083d 0x33e28885790845 0x98c2f780410835))) (q (q (w 0x3de00485e681b7 0x13fa080c0270825 0x138a081c44703c2 0x16142294105865e) (w 0x86c29f85f8821b 0xcdc29e4117814e 0x148c0814119867e 0xcc425a4103842e)) (q (w 0x6c031411b89fe 0x2cc05d83fc8037 0x6ec189832a824f 0x68c13983248253) (w 0x2400383788257 0x7e40fb85c2800f 0x42608480688013 0x12aa097c09b087d))))))) (q (q (q (q (q (q (w 0x4c407b413b8666 0x4c604d843c81ef 0x12cc25a85e50971 0x26c05283fc8287) (w 0x51e1fc8466828b 0x5160a2855107fd 0x140a0a4c09b011d 0x12da0a5c3330662)) (q (w 0x5360a584bb065e 0x11820afc0970885 0x284211407f80fe 0x2e420d4165814e) (w 0x26c20c4169814e 0x2b421a416f8142 0xa6a056c16f0836 0x4d41e0416f85ce))) (q (q (w 0x141414a844a826b 0x29405b841a82e7 0xffc05083fa82ef 0x58c10f417782ee) (w 0xe242a540c5818a 0x60e2de837482f7 0x3120cec2e705b5 0xcc428240c583e2)) (q (w 0x54c17e41a58972 0x54c20141af8586 0x6e606e82e082a7 0xf9a0e3c32f09cd) (w 0x63406d41cd827a 0x260f5800881b7 0xd12077c0ef0635 0xccc20341f384ba)))) (q (q (q (w 0xccc21042118826 0x2741fe4223885e 0x8ce2c9841a844b 0x89611980950449) (w 0x916151828b0489 0x12c212ac26b0999 0x10aa12bc4af04e6 0x117213cc4df04ee)) (q (w 0x57e0a2840f02be 0x110a145c20b00cd 0x15ec151429b812a 0x2a41ff42a7848e) (w 0x8961128233086a 0x1702119c5d108a9 0x13b2156c5c30666 0x12d215cc4b10666))) (q (q (w 0x12e2164c4fb0666 0xb4628082cd8666 0xb44139813904ad 0x95c25c41398572) (w 0xb660d683c885a3 0xbbe0b2816908ad 0x12aa05bc0b70811 0x108a17bc4cb0662)) (q (w 0x4bc22b40b7816e 0x47e08f82e0825f 0x4bc05980a70869 0x11c40538372825f) (w 0x1ee0d5807a8603 0x3a429382dd0639 0x10fa074c0e101ba 0x19a0d5c4cb052a))))) (q (q (q (q (w 0x2e41fd4295841e 0xccc26342dd8176 0x2c4204430d8956 0xea2058c127087e) (w 0x8b41554127841a 0xd22002c0050246 0x97c03243158102 0xc6e1008066862f)) (q (w 0xfea06dc0db01f9 0x2d41fe40fd815e 0x3f420c431d8156 0xca6104800c81fb) (w 0xa8a0dcc0e10371 0x1cc1bb4337817e 0x1a40c480388683 0xc7407e435580ca))) (q (q (w 0x33e067849681fb 0xc76051809907f9 0x5dc21485f108b9 0x108c04a845682ef) (w 0x27c20c435d887e 0x10a405a840e86bf 0x2641af42dd85ba 0x110c04c845c86bf)) (q (w 0x23a097c12f0982 0x6a40ba435b86b6 0xd8621b808e8353 0x2de16e80b70981) (w 0xd7c20d80ab0869 0x147c2be42dd86ba 0xd7e0d183e886bb 0xd8e21a80af07fd)))) (q (q (q (w 0xdce22380b309d5 0xde624e80a708a5 0xd8a0bdc5b902f5 0xdbc047431d863a) (w 0x17bc06d845286c7 0xdbe1d9826a81b7 0x19a1bec1ff0019 0x17c017437f804e)) (q (w 0xe3610380668713 0xa821cac203098d 0x1b422443978a6a 0xe7e05384630166) (w 0x6dc2e04395872a 0x4c1bb41bd837a 0x118c04d844900de 0xb40314395872a))) (q (q (w 0xb60438083043e 0x7c406283890111 0x1702011c1630046 0x6f40f680850036) (w 0x170401a80888037 0xb400d821f02ce 0x104c2248023037a 0x131c04980a50136)) (q (w 0x118a00dc395073e 0x131c00d80238406 0x284011401b873e 0xe7c263801b085e) (w 0xb612d85ce8037 0x13b404980358546 0x27401141638036 0x8e21781630826)))))) (q (q (q (q (q (w 0x6c27680930a75 0x104a011c02302c7 0x58c21780b5006a 0x6c2768023098e) (w 0x141a0401b8126 0x165411340238412 0xd9406b4035849a 0x7842fd416382f2)) (q (w 0x6f613e829c82f3 0x33a0f6c20706fd 0x31c15140cb8196 0xf404f8540819f) (w 0xd06104829283e3 0x116a1b2c1fd097d 0x84c163800f0412 0x12fc0fe837c858f))) (q (q (w 0xdf400742c7858e 0x62e0c3818a801f 0x35a0f8c15103e1 0xe2c2ba818f01c6) (w 0x544291839d0a32 0x35c181848481af 0x10c0ae837b070e 0xe2c09f8193022a)) (q (w 0x11dc291839d0a32 0x3e415982c7099a 0x97c008404382a2 0x11b411e82cf0a36) (w 0x12fc0f884270086 0x126c07c82b3038a 0x1224194845b0526 0x35e00681fd001a)))) (q (q (q (w 0xbca071c0bf0a75 0xcd408282a9047a 0x35e06b84df05ea 0x146c12e81cf0691) (w 0x35e00680d709ce 0xa4a082c22d0a61 0x35e244832901ae 0x340e280430935)) (q (w 0x10e24480d70332 0x10c26f80770209 0xd94006832908b6 0x10e0068207001a) (w 0xd2a06bc0c30489 0xfca082c1e905e2 0x90c1a0415d86c6 0x10e006804309c2))) (q (q (w 0x3402182070911 0x129c2b084a0801b 0x5540ab81a88087 0x12aa0aac219042e) (w 0x13020abc4b90346 0xbc416a416582ca 0x54409f40eb81d6 0x8e10780228353)) (q (w 0xdda03ec20f00f9 0x7241eb41cf800a 0x7261d383850432 0x23a0f8c22909c5) (w 0x75c072424586de 0x75e02581f081cb 0xa4e18f825d0ac9 0x174c09c42b3829a))))) (q (q (q (q (w 0x8a415e83e30ade 0x73c2af82ab03ae 0x7fc25282330036 0x52c10085530532) (w 0x4020e7c023096e 0x8cc0e784ed0482 0x73e100848f0046 0x138c15ec04b0489)) (q (w 0x48c10584a5006a 0x12dc0a5801b0abe 0x138a01ac0230466 0x6c0eb8229048a) (w 0x8c119820b094a 0x17ea091c0350556 0xb8c28682fb06b2 0x1407080fb00de))) (q (q (w 0x6c091848f02a2 0xacc27d81cf098e 0x8c2314005806a 0x48e22785b2806b) (w 0x88c01d801900c9 0xae405383f70b12 0xa8c2c181410272 0x204119825b049a)) (q (w 0xd0c29b806d010a 0x7cc004833503c6 0x2600283330246 0x94c2ca822f0555) (w 0xccc00482270a6e 0xe5c2fd4009800a 0x117404f81648033 0x72040c2ef0852)))) (q (q (q (w 0x13e200ec247018e 0x161a042c4b30662 0x10413440c7840e 0x108c1fb84be8247) (w 0x1dc1bb414188ae 0x59618c83488297 0xa820f1c2730539 0x27c2c441f384e6)) (q (w 0x25c204403f807e 0x11c18e843f08ae 0x73a119c2dd045f 0xc40b141cf83fa) (w 0x1740c8817d04b2 0x9dc02081a70732 0xfac1dc83930562 0x9cc17f40318762))) (q (q (w 0xfe13b803e80bb 0x58e0f481e70b71 0x78a0bec56708a5 0x32415141e38a6a) (w 0x3060f780c083cf 0x7a627883310961 0x7be056829b0851 0x6f622e81bd08c9)) (q (w 0x12520bec17d08c9 0x14cc14f415782ae 0x8641cd83a50676 0x78425d424782b6) (w 0x7ea0eec1dd087a 0x7860c382ad037e 0x7ea126c5df0929 0xd2c2b681330012))))))))) (q (q (q (q (q (q (q (q (w 0x9660a682eb05be 0x65a004c0090299 0x7c12982df05d6 0xeec16f425384b6) (w 0xab6175834b0537 0x89c12c820104a6 0xab2129c14d04b6 0xb7c12c801f0402)) (q (w 0xcaa12cc14d05d6 0xc640b282ed03c2 0x94c0a682270512 0x12a20f0c00904b2) (w 0x24402642538872 0x136076818b05a6 0x110c26080af081d 0xcc421040918162))) (q (q (w 0xcc420340b18866 0x80c2ea418b882e 0x12ac0e080b08513 0x16ba156c0a70142) (w 0x12c2c482ad014e 0xab60e081b504a6 0x132c0a380c5082d 0x10f40628406828f)) (q (w 0x2940a383310956 0x22c0f4809b014e 0x51e0f482ad0596 0xab600b82030121) (w 0x113422381cb0a55 0x9242b980f9087a 0x6ac04882530166 0x18c0cc81c1036a)))) (q (q (q (w 0x24c1078067055a 0xec41c983bf0542 0x13c13285550772 0x1b4039803901ce) (w 0xa3413881470baa 0xa3c0f48287001e 0xb3c0f08135010a 0x83c10085248073)) (q (w 0x9941d883bf0542 0x13e00781e9047a 0x13c11a828105bd 0xa3c14382710072) (w 0xc7c2cb4039859e 0x784296831301da 0xb3c01c81bb046a 0x8e41484039851a))) (q (q (w 0x98c01c825b044e 0xe4128800e8073 0xcc4226403983c2 0x167c1ae404f887a) (w 0xc7c0f0824f0072 0x7842c081e1049e 0x5c05e80648073 0x106c283845c810b)) (q (w 0x99c2c481410772 0x7ec036808101b6 0x34c0cc81bf0366 0x9c4076829703aa) (w 0x65c007858f059e 0xc3c2d282eb0b06 0x163c0c1803903c2 0xc3c2c182cf032e))))) (q (q (q (q (w 0x78401c85a505d6 0x2f4026817a817b 0x34c2d2829705ce 0xb7201cc1e10072) (w 0x1152026c1e503d6 0x176402140bd8666 0x1a40c480648087 0x3b6187858281cf)) (q (w 0x4d624b80a30809 0xbea0a0c0ed02f5 0x11c277414782a2 0x2bc0598431082a) (w 0x163419b41838156 0x3b40c3817a8313 0x108a0bdc29706ea 0x61e20c84290166))) (q (q (w 0x5ea0cbc0ab0885 0x4d4229417b81a6 0x814241830c826b 0xdfc22b41ab83fe) (w 0x6ac204820d0416 0x9c22c41ab83fe 0x6d612d80648367 0x6d20ddc27304c9)) (q (w 0xc141a241b584be 0x93c113859505d6 0xb8c049839a837f 0xd241a282a303aa) (w 0x84412e825b02b6 0x49a0adc2410a72 0x148a093c1bf0012 0x6fe0d68277077a)))) (q (q (q (w 0x1752093c205024d 0x82c033820d004e 0x49c102851b0316 0x49c102814d049e) (w 0xb820e0c0dd024f 0x38609381c101c2 0x56c0a381390aed 0xb8c164800f00ce)) (q (w 0x3ec14982290416 0x534186855f0556 0x384102803903fe 0x7c1e085e281f7) (w 0x38607d80e104a2 0x4ba07dc093054d 0x1772093c2dd045e 0xb5a088c2bf0222))) (q (q (w 0xd3c27741138226 0x1209cc49d0852 0x9cc0f84147840e 0xe5c291415b8a02) (w 0x131c0d680b9091e 0x15920e0c27d039e 0x46428182e707ea 0xce41a385028397)) (q (w 0xbfc1a9830b03aa 0x9f40e084fb0396 0x131c21780b9035a 0x81400241ad839e) (w 0x118c1ed8448800b 0xe741b3807500e2 0x129412184fb075a 0x6b42808039000a)))))) (q (q (q (q (q (w 0x131c21780b9091e 0x8c2fb4005839e 0x160028023891e 0x8c002824109d9) (w 0x8e05f85f4800b 0x2fe2c682850b55 0x11c15180230825 0x8e2478005017e)) (q (w 0x56c2c881d70291 0x13b401c80330556 0x38425280230036 0x3e40cc81168037) (w 0x97c27a801109c6 0x89c0a5822d0456 0x8c276823d0302 0x73c2638151000a))) (q (q (w 0x6c07084a5091e 0x11240388008800b 0x90c27d4005800a 0xd42478101000a) (w 0x9dc0914005828e 0x6e12882228023 0x7b41fd40238412 0x6c011841b0482)) (q (w 0x8e06f80048037 0x84c0b4806d030d 0x94400240358852 0x13ac1618138817f) (w 0x37e27785a909d2 0x4b2080c03d0035 0x4042f5411783ea 0x48e14282a28203)))) (q (q (q (w 0x4bc16e828f0545 0xd4211412d8126 0xffc04f83fa806b 0x2d4051841a8273) (w 0x153400241398272 0x5261848004828f 0x120a5c2a90009 0x93c002415b861e)) (q (w 0x61e188800482d3 0x120d6c3030555 0xb9400241c18b4a 0x3fe07f80048397) (w 0x3ba0e7c3030b55 0x173400240ef8606 0x7861e0800483af 0xae20a6c3030299))) (q (q (w 0x3a400241e58606 0x7ae1af800481d3 0x9620f6c5c70009 0x34c00241f18606) (w 0x5060a0800481a7 0x932060c0c10009 0x3b400241fb8606 0x26181800881db)) (q (w 0x12102c23b0009 0x5ec002416182c2 0x16094800482f7 0x402094c2fb08c1) (w 0x15c0d8420b819a 0xbac16f405783ea 0x54416184028423 0x88e02384048427))))) (q (q (q (q (w 0x6210ec21d043d 0x10ec2a280b303b6 0x7ec14c806d017e 0x82424b84950072) (w 0x161200cc4a30406 0x254248422f8486 0x127211dc43b0156 0x2cc05782238446)) (q (w 0x26c04b8222847b 0x8f611e84970926 0x6c42ed805f0b6d 0x7d410e81b700ae) (w 0x11c0498379092e 0x83c00c848080af 0xdc2f48047093a 0x114408580628033))) (q (q (w 0x1ac0fb81f900a2 0x6601780190112 0x20c04383ef0109 0x640108051083a) (w 0x6400b841c8033 0x10ea00cc09300ae 0x107a00cc019047a 0x1b4010c0190476)) (q (w 0x127408b849680a3 0x14422980a1013e 0x24c00c841f0042 0x163403085ca8033) (w 0x107c24e82a3043a 0x4d404e80a503ea 0x64202809308a6 0x14ec20f40218406)))) (q (q (q (w 0x125c05d80b5093a 0x6420280930042 0x25c05784908043 0x6420280210876) (w 0x25c111841e8033 0x80c22980950136 0x11c20f40218876 0x127405784050156)) (q (w 0x10ec01084970166 0xbc2f4816a8043 0x64038825280a3 0xb406740198042) (w 0xd2413082a28043 0x114a016c0c903ea 0xb424b806d007e 0x94c006841f094e))) (q (q (w 0x7ec05f402d80e2 0x15e13f81e6807f 0xb60168071007d 0xb401fc0c30a75) (w 0x114c01080c70072 0x4dc075402180da 0x4cc0a382f10696 0xb606982f10696)) (q (w 0xb7a02fc1050071 0xb402f80ef0266 0x60c225402d85e2 0x2e40cb405f8992) (w 0x1842df84c080c3 0x2b422e4035806a 0x7f404d81e480c3 0x18c199843c80c7))))))) (q (q (q (q (q (q (w 0x2cc222406383fa 0x85a035c4e90986 0xe9c10a40878346 0x256039846e8113) (w 0x25e0ee81df0995 0x11ea043c1e3010d 0x77425540a18602 0x3e42d04097812e)) (q (w 0x9bc135800c8157 0x12c12a40af8076 0x82422c40b5899a 0x52c17481808173) (w 0x30e14984d88177 0x12b2063c3330409 0x1d40d940c98666 0x121a03ac2430816))) (q (q (w 0x30a03ac075040e 0x1d603a84ad0662 0x2e2061c2210ab9 0x2360d18193011a) (w 0x102c26780470849 0x11e05180a7013e 0x29c205801d099d 0x12f422c812d0146)) (q (w 0x30c11484d2803b 0xec405a83a307a2 0x544023821b073a 0x68c05c807509aa) (w 0x8a405a409f89ae 0xf3406184d30762 0x89a053c0b90147 0x59419784d90b32)))) (q (q (q (w 0x1364023821903aa 0x1d426a8151065e 0x116424380a3073a 0x12f404f8209097a) (w 0x74c0f04047890e 0x494196409f808e 0x86c10c819b033e 0xe9c1c283d7003a)) (q (w 0x27c26980c307aa 0x423984d10412 0x135425e8151038a 0x148a00ec48700ea) (w 0xf541d38393011a 0x135411080f9056a 0xc8204fc1a300ea 0xb040bf82f90a2e))) (q (q (w 0x3cc07a81ed02ea 0x1d426a847309a2 0x234087838e8147 0xb8c03a84d502a2) (w 0x121c04f84d3028e 0x35417183510146 0x408a8125028e 0x1d426a8151038a)) (q (w 0x121c04f84d30346 0x109408381088003 0x9c402d81ed002a 0xc2c19083230582) (w 0x63c01d816d0292 0x24c0a5818d0326 0x136200ac3570a26 0xabc19082e30ac6))))) (q (q (q (q (w 0x3cc0f682c105f2 0x146428983dd002a 0xee03a84d50702 0x1a40c8805b0849) (w 0x9c40a480af02da 0xdb419083250616 0x52c0c6851306ae 0xf7c17e405b8126)) (q (w 0x444160811300b6 0xec09f80f303da 0x1d426a81510002 0x27c269814b0346) (w 0x16a000c48709ae 0x7b408882c10226 0x8541d0801501e6 0x1d426a81510002))) (q (q (w 0x27c269814b0346 0xe72000c48709ae 0x68c000821b014e 0x12f40a8801d09ae) (w 0x11c243807509aa 0x562dd82f28003 0x324000c1fd0001 0xee0a58032803b)) (q (w 0x121c00e80c309a6 0x11e1da83d10002 0x109202dc01d017d 0x133412a804101c6) (w 0xe2020c04700b6 0x2fc26640018002 0x11c00084d70376 0x602084cf003a)))) (q (q (q (w 0x7402380bf0169 0x81c000c00108b2 0x1061078000803b 0xad426b82070071) (w 0x116405a83b507a2 0x411080bf0082 0x10603a84d509a6 0x10400ec01d0191)) (q (w 0x47c11683708083 0x10400e80010296 0x407084988003 0x7605d80fe8003) (w 0x372020c48b08d1 0x53402081210456 0x11e11481ac8083 0x2403c405b8066))) (q (q (w 0x23611581b880eb 0x23402d8047023d 0x115a023c08d00ee 0x4e42118409013a) (w 0x7b41ec814880b7 0x64c0b680f30296 0x2361ab85130322 0xa04ec0010239)) (q (w 0x41a640038002 0x18404581ee8003 0x117c0d7846480c3 0x7a204fc46107fe) (w 0x28e0c585d5014a 0x157c2f181ad017d 0x26c15184b0814b 0x534108843d0302)))))) (q (q (q (q (q (w 0x24c03b801f0666 0x7c0f040a780de 0x29c05e40af814a 0x29e0398077015e) (w 0x78403b80730179 0xaf200fc0a5003e 0x8a4006801f014e 0x2bc0fd80a501c2)) (q (w 0x6e400fc0e100ee 0x29617182fa80ef 0x39a053c229001d 0x1152057c053002e) (w 0x7f400440b58262 0x2b610180bf015a 0x2e605f81c50011 0x2b405c81fd0961))) (q (q (w 0x3ec03040ad8482 0x892030c203015a 0x80c030817700ae 0x2fa02bc0930246) (w 0x2fa030c1fd0012 0x26c2f640ad8666 0xd52003c0070b8a 0x18c05f409b862e)) (q (w 0x2d2031c05700c2 0x117403081fd015a 0x6b202bc05700c6 0x15a030c19d02de) (w 0x1b404840578406 0xa1419b406380ae 0x14401c81c28173 0x1a404d81b50106)))) (q (q (q (w 0x18c00b8057010a 0x834104820f0172 0xba028c09300aa 0x7c405f402f846e) (w 0x14610480510506 0x3f420480a9087d 0x15c05b801b00da 0x1b401a405580a2)) (q (w 0x15c0498055054e 0x90402d403580a2 0x149202ac08100a3 0x15c049805b0246) (w 0x9040404063806a 0xd402b8063002e 0xd402b8050802f 0x122a031c0930246))) (q (q (w 0x2bc034810b01ee 0x19401b8227005e 0x4bc040801700a6 0x18c04980570a4a) (w 0xa8a00bc26d006a 0xccc04a402f8126 0x115201ac0bf002e 0x15201bc43d0132)) (q (w 0xba029c03500ae 0x4ea017c053050a 0xde0048333006e 0x49c017806f0141) (w 0x5e00b8057006a 0x5c02b8071025d 0xbc02c8050805f 0x48c00d403580ae))))) (q (q (q (q (w 0x8240178093006a 0xbac0e04017802e 0xf2a017c2cf0037 0x392001c0f10006) (w 0x2740aa807b03b2 0x12c05340018002 0x14e1168076806b 0x14e403c825d0629)) (q (w 0x14e202bc01f0546 0xfc028405982d2 0x22c00f8074807f 0x15e0c0805680a3) (w 0x18e29181eb0741 0xc92000c0250001 0x9ec1b0402582ba 0x2fc15e800e80cb))) (q (q (w 0x8e402b4069894e 0x1d60b4851a80df 0xe9c0008077880a 0x1bc24e81f3078e) (w 0x11424a849f08d6 0x3c12280490096 0x1440708069017e 0x2fc00740018116)) (q (w 0x68c03280458096 0x425d85050952 0x21a000c05101c2 0xb4408c82ff0672) (w 0x12600784b90962 0x175a032c051017d 0xdb4133814301ae 0xda404b83390a26)))) (q (q (q (w 0x124025859d06c2 0x12540ab8065001e 0x14c0708001066a 0x125a000c0010662) (w 0x2fc00781ab057a 0x17a2000c00100a2 0x1d2024c2e70396 0x40458525006e)) (q (w 0x22c0008127007e 0x67c0ac821a8003 0x7940e78056806f 0xfb4047403f829a) (w 0x15e166805183e6 0x15c114808b007d 0xe401a8229001e 0xfe06682a2806b))) (q (q (w 0xd60ff803503f5 0xd402bc2010075 0x12c400480b4806b 0x60415140098116) (w 0x19600b8093039e 0xd403283330011 0xd616282a28013 0xa004c00900ad)) (q (w 0xccc022400381b2 0x13dc2f982ba80af 0x3c0198051054a 0xf3c01c8067015a) (w 0xa032c08f06d2 0xadc015802902e2 0x13ac2d4850f032a 0xf3c032833309d2)))))))) (q (q (q (q (q (q (q (w 0x15c047836906ae 0x24100806703fe 0x54c03b40038072 0x2fc16180298a8a) (w 0x128424e84a3094e 0x19c19980390006 0xe00481ff0402 0x7d424681610b61)) (q (w 0xccc045815f0146 0xe19980750006 0xa015c29304a5 0x90c2034003818e) (w 0x11c0074057804e 0x7fc00184950096 0x7fc022849480cb 0xca022c00300ca))) (q (q (w 0xd8c1ea4065835a 0xcc15282b700d3 0x12cc03bc06701f2 0x12e425a82c3008a) (w 0x7fc24a82010072 0x11600480030966 0xadc1e9832704d1 0x19c07c8033054a)) (q (w 0x12cc25a82c30402 0xe416884b90012 0x125400b82c70096 0x116001804503fe) (w 0xc100805700cd 0x48c0074003808a 0xc02581010416 0x15e0ff8495008b)))) (q (q (q (w 0x7fc24a820100ed 0x12cc01c84b90586 0x15e00484b500ae 0x7fc022802100f1) (w 0x1160458003003e 0x9dc12981a70049 0x17840c0803f0162 0x1bc11c811b034a)) (q (w 0x240ff80bf001e 0xccc02283310072 0x26045800300ae 0x26004823f0005) (w 0xc15182390301 0x1712001c0090126 0x31410f81670182 0x54c297400983ea))) (q (q (w 0x1d413982c307fe 0x117c149800f08c2 0x119405e8307017e 0x80c22e80390006) (w 0x9600182890006 0xd3a01fc0030179 0x7c03c40458586 0x19e05e830680af)) (q (w 0x72019c13d0065 0x4f414d401d827a 0xee09e803a80ef 0xb1a032c13d00c9) (w 0x2402b4079802e 0xfac04f83250332 0xa9415b83cd07ba 0x24c18d80f90066))))) (q (q (q (q (w 0x1184161807904e6 0x117401f845f08ca 0xc2ea80250006 0x1c03080488013) (w 0xb9c246856d028a 0xc22e8025005a 0xe400180090baa 0x80c00180670406)) (q (w 0x7fc0018492800f 0xc2ea806f000e 0x1d429240038406 0x4ac1f8853303e6) (w 0x11740c680bf001a 0x117c161800308ae 0x42328461017a 0x42ea82930006))) (q (q (w 0x6b403e40078006 0xa540034009800e 0x55c03184aa804b 0x12e41618003031a) (w 0x95c28e402d81f2 0x9407c802d002e 0x12d425c81570586 0x24001818d0966)) (q (w 0x10241398152805b 0xc05f8075097e 0x6d428d403f8586 0x8c404882ad0026) (w 0x1e41a7842300da 0x3e401f8093002e 0x130426282c3052a 0x2400184c30992)))) (q (q (q (w 0x11f40f94013800e 0x2fc006801784e6 0xf82004c009031a 0x24275850f02a2) (w 0xfe01280130346 0x1ac16180f90a39 0x1260d1800300da 0x9cc024806d06e5)) (q (w 0x2241ea404980f2 0xa9422182b703b6 0x143c0a8803300da 0x12427484eb0b52) (w 0x6340d18025007e 0xfe009802d000e 0xcc1ea82a50575 0xce27e81510392))) (q (q (w 0x17cc019806d00bd 0x4c01f84f7004a 0x1c0c68003005a 0xc17b40138526) (w 0x1b402740258026 0x240f4402d8166 0xb401240098026 0x7a40048013000e)) (q (w 0x1e00981a50026 0x4003806f0ba9 0x162004c2950006 0x1e003800900ca) (w 0x1a004c55d0985 0x1da003c0530072 0x4e175834b00e6 0x4003828b08a5)))))) (q (q (q (q (q (w 0x9601c82950006 0x1272016c00703f5 0xb0c00c80250052 0xa600380bf094e) (w 0x6fc0148189083d 0xb405f8013001e 0x128419882c30952 0x6425184a708a6)) (q (w 0x40038497092a 0x3e07080250006 0x400380e108a5 0x1c01540018006) (w 0xe000820d001e 0xc012802d0075 0xc10680008007 0xe0e280018072))) (q (q (w 0x2003c0710001 0x824000400f871a 0x660e980008027 0x2012c1fd0001) (w 0xc2ba402983a2 0xb60b180008057 0x2001c0030061 0xc0084001809a)) (q (w 0x460c3857c8007 0xaa018c0430945 0x12a2015c1250b36 0x1040e38467057a) (w 0xaf40064033865e 0xac2fd4039808e 0xae0a880370352 0xb8c1eb852105f5)))) (q (q (q (w 0x54417082db022a 0x9422b819d08c2 0x6b4007803908be 0x5c25340378066) (w 0x9040148165093a 0x161400682e10a36 0xcc01b8453008e 0x5e02981ad001e)) (q (w 0xa60288173053d 0x7c11682430015 0x5e07080168017 0x8cc00b8007025d) (w 0x5e0128007002e 0x10cc21681790831 0x5a019c1030342 0x16b42c740178026))) (q (q (w 0x40b085ce806f 0xffa000c01700b6 0x5440a784610496 0x5ea01cc00f0a82) (w 0xde00b815b006e 0x167201dc017017d 0x125c26082750a86 0x36c00684570846)) (q (w 0x6c0c0403f81c2 0x9a200dc01702f6 0x106006839d0762 0x148c230805109f9) (w 0x36c00680df0082 0xfc00d80cb030a 0xec02980e1001e 0x132407c80448037))))) (q (q (q (q (w 0x108c24b84c50986 0x3e413c8266807f 0x144c01881930be6 0xe741d0838b0762) (w 0x32c01f80db0a46 0xc27e4031801a 0xdc01884a3085a 0x3c01d800d0036)) (q (w 0x14c19a801701c2 0x404040038526 0x52c00a40018006 0x6e00b80010007) (w 0x6c00b801d001d 0x125c03480088037 0x26070800f08ae 0x3c003850b0065))) (q (q (w 0xc613a83e2803b 0xd4120802101a1 0x7420f8031093a 0x8ac06d8009001a) (w 0xa94070801f0372 0x8600d8001002a 0x114c23080ab08bd 0x36c00480210836)) (q (w 0x5415281b90456 0x3c00f800101c2 0x5c10240098036 0x1672004c009002b) (w 0x38424b808d06d2 0x32c114800d002e 0x125c01e80090992 0x6e22b842301c2)))) (q (q (q (w 0x6c26180f906b5 0x115c2118497007a 0x38400480cb001e 0x5c00580028037) (w 0xc1c000800f004e 0x8ac0744003802e 0x8fc0c285888017 0x7600e80e1001a)) (q (w 0xb6424e823f0945 0x128425385d900a2 0x384006801d083e 0x36c0018001001e) (w 0x6c07080090076 0x14cc08c81bc803b 0x64c22e839104fa 0x8623384650072))) (q (q (w 0x3e401080bf01b5 0x7420d845308be 0x24065801b0006 0x400b80e1001e) (w 0x16a2000c01300aa 0xa2001c5f300a2 0x260038367077e 0x75a000c0250001)) (q (w 0x3b40a0802d05da 0xbc0008017000a 0x1600080170046 0xdac16f854f0149) (w 0x4a200dc59d0032 0xcfc19e829f0786 0x115c23383ff048e 0x146c0e6856b0036))))))) (q (q (q (q (w 0xec006800f0022 0x1600b800500a6 0xb3c11a801905bd 0x1403f40018002) (w 0x14c00080110a36 0x146c086800f002e 0x3c00b80010022 0x6070801500a6)) (q (w 0xe0c1ce819b0055 0x13f41b5836706b6 0x167426484f308fe 0x16025800f00a2) (w 0xc002854906b5 0xec006800f0096 0x119413983c88007 0x5f422e845f08c2))) (q (q (w 0x84c250400588ae 0x127425385450946 0x340028003092e 0x4029800f0076) (w 0xf1c19c84008007 0x1608c829d00ba 0x2e00b801f0015 0x2602580090b39)) (q (w 0x3c00480270b15 0x26005800d0526 0x119423382730009 0x2422b817d08ba) (w 0xc005800d0526 0x8bc22940018002 0x38400780030002 0x400b80588003)))) (w 0x400381268003 0x250026 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574519 : (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) p2574519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h95 h97 h103 h109 h110 h114 h117
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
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
  have u104 := (R (R (R u103 (R (R Z2008 u71 71) u101 101) 103) u111 111) u119 119)
  have u99 := (R (R (R u103 (R (R Z2010 u71 71) u101 101) 103) u111 111) u119 119)
  have u40 := (R u104 Z2011 104)
  have u105 := (R (R (R (R u109 (R Z2323 u101 101) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2326 u101 101) 109) u110 110) u111 111) u125 125)
  have u73 := (R u105 (R u77 (R u65 Z450 65) 77) 105)
  have u13 := (R u77 Z618 77)
  have u35 := (R u99 Z1746 99)
  have u100 := (R u104 (R u99 (R u98 Z1826 98) 99) 104)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R u95 Z1588 95) 127),Z3899,(R u1 Z14 1)⟩,⟨(R u77 Z700 77),Z2252,Z4017,(R u77 Z700 77)⟩,⟨Z967,(R (R Z2907 u119 119) u128 128),Z4165,Z967⟩,⟨(R u82 Z1316 82),Z3539,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1669 1) 34),Z3924,Z275⟩,⟨Z784,(R (R (R Z2460 u40 40) u47 47) u64 64),Z4044,Z784⟩,⟨(R u117 Z1069 117),(R (R Z3093 u59 59) u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1400,Z3616,Z1400,Z1400⟩⟩,⟨⟨Z522,(R u104 (R u103 Z2046 103) 104),Z3950,Z522⟩,⟨Z813,Z2647,Z4070,Z813⟩,⟨(R (R Z1178 u71 71) u119 119),Z3195,(R (R Z1178 u71 71) u119 119),(R (R Z1178 u71 71) u119 119)⟩,⟨Z1439,Z3760,Z1439,Z1439⟩⟩,⟨⟨Z607,(R u98 Z2157 98),Z3977,Z607⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z4120,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,Z3422,Z1215,Z1215⟩,⟨Z1516,Z3829,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u95 Z1595 95) 127),Z3903,(R u65 Z29 65)⟩,⟨(R Z723 u110 110),Z2261,Z4023,(R Z723 u110 110)⟩,⟨(R u82 Z999 82),(R (R Z2960 u123 123) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1328 82),Z3561,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u7 Z314 7),(R u103 (R u99 Z1789 99) 103),Z3931,(R u7 Z314 7)⟩,⟨Z788,(R u117 Z2525 117),Z4049,Z788⟩,⟨(R u18 Z1083 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1407,Z3620,Z1407,Z1407⟩⟩,⟨⟨Z530,(R u104 Z2053 104),Z3958,Z530⟩,⟨Z819,Z2665,Z4077,Z819⟩,⟨Z1186,(R (R (R Z3226 u110 110) u125 125) u128 128),Z1186,Z1186⟩,⟨(R u61 Z1456 61),Z3771,(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨Z616,(R (R (R Z2195 u35 35) u47 47) u59 59),Z3982,Z616⟩,⟨(R u82 Z903 82),(R u117 Z2782 117),Z4135,(R u82 Z903 82)⟩,⟨Z1226,Z3463,Z1226,Z1226⟩,⟨Z1535,Z3854,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u95 Z1600 95),Z3914,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u95 (R u77 Z753 77) 95),(R Z2271 u100 100),Z4032,(R u95 (R u77 Z753 77) 95)⟩,⟨(R u82 Z1011 82),Z2994,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3578,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R (R u99 (R Z1796 u97 97) 99) u100 100),Z3938,(R u1 Z414 1)⟩,⟨Z792,(R u34 (R u18 Z2561 18) 34),Z4056,Z792⟩,⟨(R u82 Z1103 82),(R u63 (R u61 Z3128 61) 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1426,Z3716,Z1426,Z1426⟩⟩,⟨⟨Z544,(R u109 (R u105 Z2102 105) 109),Z3963,Z544⟩,⟨Z824,Z2691,Z4087,Z824⟩,⟨Z1191,Z3325,Z1191,Z1191⟩,⟨(R u77 Z1481 77),Z3789,(R u77 Z1481 77),(R u77 Z1481 77)⟩⟩,⟨⟨(R u109 (R u77 Z654 77) 109),Z2223,Z3988,(R u109 (R u77 Z654 77) 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2794,Z4140,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1247,Z3488,Z1247,Z1247⟩,⟨Z1540,Z3863,Z1540,Z1540⟩⟩⟩,⟨⟨⟨Z175,(R (R Z1630 u31 31) u64 64),Z3918,Z175⟩,⟨Z780,Z2435,Z4036,Z780⟩,⟨Z1037,Z3003,Z1037,Z1037⟩,⟨Z1394,Z3596,Z1394,Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u104 (R u103 Z2039 103) 104),Z3943,(R (R Z510 u66 66) u73 73)⟩,⟨Z796,(R (R (R Z2619 u35 35) u55 55) u59 59),Z4063,Z796⟩,⟨(R u82 Z1115 82),(R u61 Z3184 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1433,Z3724,Z1433,Z1433⟩⟩,⟨⟨Z565,(R u34 Z2137 34),Z3967,Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 Z2733 117),Z4101,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1200,Z3335,Z1200,Z1200⟩,⟨Z1502,Z3816,Z1502,Z1502⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z2235,Z3996,(R u77 (R Z665 u73 73) 77)⟩,⟨Z935,(R (R Z2881 u55 55) u64 64),Z4157,Z935⟩,⟨(R Z1282 u73 73),Z3517,(R Z1282 u73 73),(R Z1282 u73 73)⟩,⟨Z1546,Z3881,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u127 (R u95 Z1589 95) 127),Z3900,(R (R u1 Z18 1) u2 2)⟩,⟨(R u77 Z702 77),Z2253,Z4018,(R u77 Z702 77)⟩,⟨Z970,Z2912,Z4166,Z970⟩,⟨(R u82 Z1319 82),Z3540,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z287,(R u34 (R Z1729 u2 2) 34),Z3925,Z287⟩,⟨Z785,(R (R (R Z2484 u110 110) u111 111) u128 128),Z4046,Z785⟩,⟨Z1070,(R (R Z3094 u59 59) u64 64),Z1070,Z1070⟩,⟨Z1401,Z3617,Z1401,Z1401⟩⟩,⟨⟨Z524,(R u104 (R u103 Z2047 103) 104),Z3952,Z524⟩,⟨Z816,Z2652,Z4073,Z816⟩,⟨Z1182,Z3221,Z1182,Z1182⟩,⟨Z1442,Z3762,Z1442,Z1442⟩⟩,⟨⟨Z612,Z2170,Z3978,Z612⟩,⟨(R u18 Z894 18),Z2753,Z4121,(R u18 Z894 18)⟩,⟨Z1222,Z3439,Z1222,Z1222⟩,⟨Z1529,Z3831,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u127 (R u95 Z1597 95) 127),Z3904,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z724,Z2262,Z4025,Z724⟩,⟨(R u82 Z1007 82),Z2965,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z3572,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u7 Z317 7),(R u103 (R u99 Z1790 99) 103),Z3934,(R u7 Z317 7)⟩,⟨Z789,(R (R Z2538 u97 97) u114 114),Z4050,Z789⟩,⟨(R u18 Z1087 18),(R (R Z3120 u123 123) u128 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1412,Z3635,Z1412,Z1412⟩⟩,⟨⟨Z531,(R u104 Z2057 104),Z3959,Z531⟩,⟨Z821,Z2678,Z4078,Z821⟩,⟨Z1187,(R (R (R Z3227 u110 110) u125 125) u128 128),Z1187,Z1187⟩,⟨(R u61 Z1465 61),Z3774,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨(R u77 Z646 77),(R (R (R (R Z2196 u35 35) u41 41) u47 47) u59 59),Z3983,(R u77 Z646 77)⟩,⟨(R u82 Z906 82),(R u117 Z2787 117),Z4137,(R u82 Z906 82)⟩,⟨Z1230,Z3464,Z1230,Z1230⟩,⟨Z1536,Z3858,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z1606,Z3915,(R u99 (R u65 Z129 65) 99)⟩,⟨Z777,(R Z2273 u100 100),Z4033,Z777⟩,⟨(R u82 Z1012 82),Z2995,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3579,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z483 u2 2),(R u34 Z1922 34),Z3939,(R Z483 u2 2)⟩,⟨Z793,Z2594,Z4059,Z793⟩,⟨(R u82 Z1107 82),(R u63 (R u61 Z3137 61) 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1429,Z3719,Z1429,Z1429⟩⟩,⟨⟨Z547,(R u105 (R (R Z2114 u73 73) u97 97) 105),Z3964,Z547⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2696 u100 100) u114 114),Z4091,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,Z3327,Z1192,Z1192⟩,⟨(R u95 (R u77 Z1487 77) 95),Z3791,(R u95 (R u77 Z1487 77) 95),(R u95 (R u77 Z1487 77) 95)⟩⟩,⟨⟨(R u109 (R u77 Z659 77) 109),Z2229,Z3989,(R u109 (R u77 Z659 77) 109)⟩,⟨Z917,(R Z2805 u114 114),Z4149,Z917⟩,⟨Z1248,Z3495,Z1248,Z1248⟩,⟨Z1541,Z3864,Z1541,Z1541⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1631 u31 31) u64 64),Z3919,Z184⟩,⟨Z781,(R (R (R Z2456 u40 40) u47 47) u64 64),Z4039,Z781⟩,⟨(R Z1046 u53 53),(R Z3013 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1395,Z3613,Z1395,Z1395⟩⟩,⟨⟨Z512,(R u104 (R u103 Z2040 103) 104),Z3944,Z512⟩,⟨Z797,(R (R (R Z2620 u35 35) u55 55) u59 59),Z4064,Z797⟩,⟨(R u82 Z1120 82),(R u61 Z3185 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1436,Z3745,Z1436,Z1436⟩⟩,⟨⟨Z572,(R u105 (R u98 Z2145 98) 105),Z3970,Z572⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z4115,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,Z3337,Z1202,Z1202⟩,⟨Z1503,Z3823,Z1503,Z1503⟩⟩,⟨⟨Z671,Z2240,Z4000,Z671⟩,⟨Z941,(R (R (R Z2883 u40 40) u55 55) u64 64),Z4162,Z941⟩,⟨(R Z1286 u73 73),Z3524,(R Z1286 u73 73),(R Z1286 u73 73)⟩,⟨Z1547,Z3895,Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u95 Z1592 95) 127),Z3901,(R u65 Z24 65)⟩,⟨(R u77 Z703 77),Z2256,Z4019,(R u77 Z703 77)⟩,⟨(R u18 Z983 18),(R u105 Z2946 105),Z4167,(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),Z3543,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u7 Z302 7),(R u98 Z1739 98),Z3926,(R u7 Z302 7)⟩,⟨Z786,Z2488,Z4047,Z786⟩,⟨(R u18 Z1081 18),(R (R Z3096 u59 59) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1403,Z3618,Z1403,Z1403⟩⟩,⟨⟨Z525,(R u104 Z2051 104),Z3955,Z525⟩,⟨Z817,Z2656,Z4075,Z817⟩,⟨Z1184,(R (R (R Z3224 u110 110) u125 125) u128 128),Z1184,Z1184⟩,⟨Z1447,Z3763,Z1447,Z1447⟩⟩,⟨⟨Z613,(R (R (R (R Z2191 u35 35) u41 41) u47 47) u59 59),Z3979,Z613⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2778 u53 53),Z4122,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1223,Z3452,Z1223,Z1223⟩,⟨Z1530,Z3847,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 (R u95 Z1598 95) 127),Z3907,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z729 7),Z2265,Z4030,(R u7 Z729 7)⟩,⟨(R u82 Z1008 82),Z2990,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1341,Z3575,Z1341,Z1341⟩⟩,⟨⟨Z391,(R u103 (R u99 Z1791 99) 103),Z3936,Z391⟩,⟨Z790,(R u34 (R u18 Z2551 18) 34),Z4051,Z790⟩,⟨(R u18 Z1089 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1413,Z3639,Z1413,Z1413⟩⟩,⟨⟨Z534,(R u109 (R u105 Z2091 105) 109),Z3960,Z534⟩,⟨Z822,Z2680,Z4081,Z822⟩,⟨Z1189,Z3317,Z1189,Z1189⟩,⟨(R (R Z1468 u13 13) u31 31),Z3784,(R (R Z1468 u13 13) u31 31),(R (R Z1468 u13 13) u31 31)⟩⟩,⟨⟨(R u109 (R u77 Z648 77) 109),(R u105 (R u99 Z2198 99) 105),Z3984,(R u109 (R u77 Z648 77) 109)⟩,⟨(R u82 Z907 82),(R u117 Z2788 117),Z4138,(R u82 Z907 82)⟩,⟨Z1235,Z3465,Z1235,Z1235⟩,⟨Z1538,Z3860,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z1628 u31 31) u64 64),Z3916,(R u99 (R u65 Z130 65) 99)⟩,⟨Z778,Z2345,Z4034,Z778⟩,⟨Z1023,Z2997,Z1023,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z3589,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z497,(R u104 (R u98 Z1943 98) 104),Z3940,Z497⟩,⟨Z794,(R (R (R Z2615 u35 35) u55 55) u59 59),Z4061,Z794⟩,⟨(R u82 Z1109 82),Z3177,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1430,Z3721,Z1430,Z1430⟩⟩,⟨⟨Z556,(R u34 Z2128 34),Z3965,Z556⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2697 u100 100) u114 114),Z4095,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1196,Z3328,Z1196,Z1196⟩,⟨Z1500,Z3792,Z1500,Z1500⟩⟩,⟨⟨(R u109 (R u77 Z660 77) 109),Z2230,Z3991,(R u109 (R u77 Z660 77) 109)⟩,⟨Z922,Z2859,Z4155,Z922⟩,⟨Z1260,Z3496,Z1260,Z1260⟩,⟨Z1542,Z3866,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u95 Z1634 95),Z3922,(R u7 (R u1 Z206 1) 7)⟩,⟨Z782,(R (R Z2458 u47 47) u64 64),Z4041,Z782⟩,⟨(R Z1048 u53 53),(R Z3017 u114 114),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1398,Z3614,Z1398,Z1398⟩⟩,⟨⟨Z518,(R u104 (R u103 Z2041 103) 104),Z3945,Z518⟩,⟨Z808,(R u99 Z2623 99),Z4065,Z808⟩,⟨Z1129,(R u61 Z3186 61),Z1129,Z1129⟩,⟨Z1437,Z3756,Z1437,Z1437⟩⟩,⟨⟨Z588,(R u105 (R u98 Z2151 98) 105),Z3972,Z588⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4116,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,Z3339,Z1212,Z1212⟩,⟨Z1504,Z3826,Z1504,Z1504⟩⟩,⟨⟨(R Z692 u13 13),Z2242,Z4012,(R Z692 u13 13)⟩,⟨Z950,(R (R (R Z2884 u40 40) u55 55) u64 64),Z4163,Z950⟩,⟨(R u18 Z1297 18),Z3536,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3896,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u95 Z1594 95) 127),Z3902,(R u65 Z26 65)⟩,⟨(R u77 Z705 77),Z2259,Z4020,(R u77 Z705 77)⟩,⟨(R u82 Z998 82),(R u105 Z2948 105),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z3560,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z3929,(R u7 Z308 7)⟩,⟨Z787,(R Z2513 u53 53),Z4048,Z787⟩,⟨(R u18 Z1082 18),(R (R Z3118 u123 123) u128 128),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1404,Z3619,Z1404,Z1404⟩⟩,⟨⟨Z529,(R u104 Z2052 104),Z3957,Z529⟩,⟨Z818,Z2664,Z4076,Z818⟩,⟨Z1185,(R (R Z3225 u125 125) u128 128),Z1185,Z1185⟩,⟨(R u61 Z1454 61),Z3764,(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩,⟨⟨Z615,(R (R (R Z2193 u41 41) u47 47) u59 59),Z3980,Z615⟩,⟨(R u82 Z902 82),(R u117 Z2781 117),Z4123,(R u82 Z902 82)⟩,⟨Z1225,Z3460,Z1225,Z1225⟩,⟨Z1533,Z3849,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 (R u95 Z1599 95) 127),Z3909,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),Z2268,Z4031,(R (R (R Z747 u13 13) u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2992,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3577,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z400 u71 71),(R u99 Z1792 99),Z3937,(R Z400 u71 71)⟩,⟨Z791,(R u34 (R u18 Z2560 18) 34),Z4054,Z791⟩,⟨(R u18 Z1094 18),(R u63 (R u61 Z3125 61) 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1424,Z3641,Z1424,Z1424⟩⟩,⟨⟨Z543,(R u109 (R u105 Z2096 105) 109),Z3962,Z543⟩,⟨Z823,Z2682,Z4085,Z823⟩,⟨Z1190,Z3318,Z1190,Z1190⟩,⟨(R u95 (R u77 Z1476 77) 95),Z3787,(R u95 (R u77 Z1476 77) 95),(R u95 (R u77 Z1476 77) 95)⟩⟩,⟨⟨(R u109 (R u77 Z653 77) 109),(R u105 (R u99 Z2211 99) 105),Z3986,(R u109 (R u77 Z653 77) 109)⟩,⟨(R u82 Z910 82),Z2793,Z4139,(R u82 Z910 82)⟩,⟨Z1236,Z3467,Z1236,Z1236⟩,⟨Z1539,Z3861,Z1539,Z1539⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1629 u31 31) u64 64),Z3917,Z172⟩,⟨Z779,(R Z2354 u45 45),Z4035,Z779⟩,⟨Z1025,Z2998,Z1025,Z1025⟩,⟨(R u95 Z1372 95),Z3591,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨Z498,(R u104 (R u98 Z1944 98) 104),Z3942,Z498⟩,⟨Z795,(R (R Z2616 u55 55) u59 59),Z4062,Z795⟩,⟨(R u82 Z1113 82),(R u61 Z3183 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1432,Z3722,Z1432,Z1432⟩⟩,⟨⟨(R Z564 u73 73),(R u34 Z2135 34),Z3966,(R Z564 u73 73)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2699 u100 100) u114 114),Z4099,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1199,Z3333,Z1199,Z1199⟩,⟨Z1501,Z3813,Z1501,Z1501⟩⟩,⟨⟨(R u109 (R u77 Z664 77) 109),Z2233,Z3995,(R u109 (R u77 Z664 77) 109)⟩,⟨Z926,(R (R (R Z2880 u40 40) u55 55) u64 64),Z4156,Z926⟩,⟨Z1265,Z3506,Z1265,Z1265⟩,⟨Z1545,Z3875,Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R Z1658 u128 128),Z3923,(R u77 (R u65 Z237 65) 77)⟩,⟨Z783,(R (R (R Z2459 u40 40) u47 47) u64 64),Z4042,Z783⟩,⟨(R u117 Z1065 117),Z3071,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1399,Z3615,Z1399,Z1399⟩⟩,⟨⟨Z519,(R u104 (R u103 Z2045 103) 104),Z3946,Z519⟩,⟨Z810,(R (R Z2642 u119 119) u123 123),Z4068,Z810⟩,⟨(R (R Z1151 u31 31) u55 55),(R u61 Z3187 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1438,Z3758,Z1438,Z1438⟩⟩,⟨⟨Z605,(R u105 (R u98 Z2152 98) 105),Z3975,Z605⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z4118,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1214,Z3412,Z1214,Z1214⟩,⟨Z1510,Z3828,Z1510,Z1510⟩⟩,⟨⟨(R Z695 u13 13),Z2250,Z4013,(R Z695 u13 13)⟩,⟨Z964,(R u104 Z2897 104),Z4164,Z964⟩,⟨(R u18 Z1306 18),Z3538,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3897,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574519 ok2574519)
