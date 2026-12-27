import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 15906611405) (lf 136904835801273)) (node (node (lf 43433863553039) (lf 16107724912) (lf 43433863553039) (lf 43433863553039)) (lf 16174669997) (lf 66526426882073) (lf 3391803)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 9298167940976811344028) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 175926223011896) (lf 1062978719843958954) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 15369420854) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 1728595) (lf 1135040162709586106)) (node (node (lf 1204243) (lf 16912449614) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 136903762043033) (lf 3211591)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 8929278099347788546210) (lf 102264245534736)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 925743) (lf 119857371365406))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (lf 96218878664843) (lf 8929206034056095482002) (lf 3547567)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 8929061901273685835922) (lf 1558296054712582170) (lf 3318163)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 128108608643239) (lf 10200834072)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 1666395641519685682) (lf 12886237248))) (node (node (node (lf 13624369291) (lf 136352327729216) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 1761367) (lf 3227941)) (node (node (lf 30238247673875) (lf 16108003440) (lf 30238247673875) (lf 30238247673875)) (lf 9002857885867424759956) (lf 105180088500219139439820828) (lf 3260781)) (node (lf 120407060603027) (lf 106115557187765) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 811043) (lf 58829979639883) (lf 139104933028083) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 133052584837166) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 647183) (lf 136904768684216)) (node (node (lf 96216999387275) (lf 16912449603) (lf 96216999387275) (lf 96216999387275)) (lf 16174817455) (lf 66526963769417) (lf 3350935)) (node (node (lf 100615985488019) (lf 138555109113976) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 6510288929) (lf 3391869)) (node (lf 121506572230797) (lf 12953559225) (lf 139104396091627) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 63227757748243) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 15369683030) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 136904298930377) (lf 3162451)) (node (lf 119307280507029) (lf 106115288604825) (lf 958565) (lf 117657408552976)) (node (lf 87421510402190) (lf 1679561) (lf 843855) (lf 126454441230366))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 6241853525) (lf 3227925)) (node (node (lf 15944596496403) (lf 15033213024) (lf 15944596496403) (lf 15944596496403)) (lf 4094107701) (lf 990912328639266970) (lf 3490145)) (node (lf 50031738724379) (lf 12550824107) (lf 127558852821158) (lf 102264782405656)) (node (lf 35736342732825) (lf 963880284776317062) (lf 16443662515) (lf 1335374))) (node (node (node (lf 9887797121270329483274) (lf 14362001475) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417357) (lf 1540279456911376406) (lf 3309867)) (node (node (lf 30238247673863) (lf 16912449637) (lf 30238247673863) (lf 30238247673863)) (lf 1396146674501730326) (lf 123709890977949) (lf 3359091)) (node (lf 120407194820755) (lf 103916399599773) (lf 7315742819) (lf 86871887822876)) (node (lf 1859747) (lf 1679437) (lf 136905641074869) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 6510207053) (lf 2072795)) (node (node (lf 96217938911371) (lf 15033172046) (lf 96217938911371) (lf 96217938911371)) (lf 16174653585) (lf 123709622509781) (lf 3506497)) (node (lf 118208171532423) (lf 106115288719541) (lf 15101296856) (lf 3539325)) (node (lf 990878240020267148) (lf 614467) (lf 139104396091565) (lf 95668115193886))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 1908905) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 9150593986187843240136) (lf 3490135)) (node (lf 828746454143238280) (lf 7084382990303170461848) (lf 2007269) (lf 126453501706256)) (node (lf 87421510402190) (lf 1876173) (lf 925805) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 8633913990596238000266) (lf 14832804051) (lf 3490077)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 12685058227) (lf 68725987057755) (lf 3260771)) (node (lf 50031738740763) (lf 1548349) (lf 108807456308923179341512744) (lf 10201186328)) (node (lf 53330676293661) (lf 7047159881) (lf 16309182643) (lf 14631067738))) (node (node (node (lf 112710479093899) (lf 15033172035) (lf 112710479093899) (lf 112710479093899)) (lf 3154468903) (lf 118761685926086) (lf 3326259)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 100617327796375) (lf 139103322218709) (lf 3539315)) (node (lf 120409073868947) (lf 139101174472877) (lf 59930564976683) (lf 102265050841116)) (node (lf 1384611) (lf 5167996941) (lf 9298276040562678857908) (lf 105564793733166)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 6510206993) (lf 1990843)) (node (node (lf 1187857) (lf 15704342606) (lf 1187857) (lf 1187857)) (lf 16174817425) (lf 136904298930391) (lf 3195205)) (node (lf 7896026202252887867526) (lf 106115288719513) (lf 1859683) (lf 86871082516496)) (node (lf 990895282651824268) (lf 1663171) (lf 9298240007367613317292) (lf 10603749406))) (node (node (node (lf 110512261243017) (lf 119859250413626) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 133605092909203) (lf 3293443)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 51133398278171) (lf 3440987)) (node (lf 972878684850667656) (lf 9150449853405433495704) (lf 7047274567) (lf 136349106503696)) (node (lf 53328528793629) (lf 47834058006599) (lf 1990771) (lf 12214255651))) (node (node (node (lf 10403045515) (lf 126456722931776) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 16443449557) (lf 3440927)) (node (node (lf 954862087250813074) (lf 15436914790) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 68725718605853) (lf 3309929)) (node (lf 87421711769739) (lf 33539064438813) (lf 136904835915977) (lf 10201374744)) (node (lf 53330676293649) (lf 15638143177) (lf 66528306159701) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745419407) (lf 1777753) (lf 3424567)) (node (node (lf 100615582834835) (lf 133056611369066) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 139103322218653) (lf 3375481)) (node (lf 8043618171440365453450) (lf 9298023808194401697948) (lf 13355929156955920744490) (lf 117658213859356)) (node (lf 1482921) (lf 7315628109) (lf 1693419988130267192) (lf 117659421818926))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 14832738445) (lf 136905574121688)) (node (node (lf 43432789794827) (lf 16241942642) (lf 43432789794827) (lf 43432789794827)) (lf 12953444521) (lf 66526963769429) (lf 3440955)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558553) (lf 9298167940976811278492) (lf 3187075)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 1941613) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 50033618231379) (lf 2072701)) (node (node (lf 1543675923) (lf 119861129461846) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 136904298930389) (lf 3342663)) (node (lf 84628054252196339615170568) (lf 106115288703129) (lf 827491) (lf 105562780467216)) (node (lf 1288047087694561294) (lf 1646787) (lf 876647) (lf 123155906297886))) (node (node (node (lf 2885787659) (lf 128655343566906) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 6241820755) (lf 3383707)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 1558295504352788506) (lf 3375457)) (node (lf 32437539397651) (lf 1414163272302936090) (lf 128108608413863) (lf 10939990040)) (node (lf 53328528793617) (lf 127008023060679) (lf 1666395090623021106) (lf 1335363))) (node (node (node (lf 13624500363) (lf 138551351017536) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 48934106587159) (lf 3162407)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 123709890978005) (lf 3309933)) (node (lf 102814874558603) (lf 106115557187757) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 1368227) (lf 50033081278475) (lf 136905641320661) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 5302214727) (lf 1121530463204868280)) (node (node (lf 87420906365063) (lf 16913031292) (lf 87420906365063) (lf 87420906365063)) (lf 16174669969) (lf 53332287234073) (lf 3375425)) (node (lf 118208171532435) (lf 66524816023605) (lf 1585320401323098144) (lf 3416479)) (node (lf 121506572181645) (lf 12953551032) (lf 132507057873101) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 92487031301390908245950482) (lf 123709622395033) (lf 3359063)) (node (lf 101715094462601) (lf 136902151184553) (lf 1876195) (lf 119856431841296)) (node (lf 10671571094) (lf 1745097) (lf 843823) (lf 128653464518686))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 6862972516324592599178) (lf 7852466261) (lf 3424537)) (node (node (lf 29139004497941) (lf 15369764960) (lf 29139004497941) (lf 29139004497941)) (lf 7852171285) (lf 1810525) (lf 3514795)) (node (lf 32437673615379) (lf 12550824091) (lf 127558852591782) (lf 105563317338136)) (node (lf 53328528777241) (lf 1035937878814244998) (lf 134706483716275) (lf 14362001443))) (node (node (node (lf 86321394720907) (lf 14362894422) (lf 86321394720907) (lf 86321394720907)) (lf 1941677) (lf 1540278906820018198) (lf 3326251)) (node (node (lf 47832447000599) (lf 16913309820) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 121510733455517) (lf 3391859)) (node (lf 102815008776331) (lf 106115557138589) (lf 7315742795) (lf 10940022812)) (node (lf 368681) (lf 630859) (lf 9298276040563618513108) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 6510207049) (lf 2072763)) (node (node (lf 96217938911367) (lf 827470) (lf 96217938911367) (lf 96217938911367)) (lf 12953395345) (lf 136903762043093) (lf 3522881)) (node (lf 118209782210711) (lf 101717107974297) (lf 1843420) (lf 3383707)) (node (lf 990895282651873428) (lf 680003) (lf 139104127393965) (lf 100066161770526))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 118211795902611) (lf 3162371)) (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (lf 102816485367955) (lf 8265118743802991411352) (lf 3539287)) (node (lf 972861642219094152) (lf 9150449853405433594024) (lf 1892455) (lf 128652524994576)) (node (lf 18144022470681) (lf 1876181) (lf 925801) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (lf 8633913991695749628042) (lf 16443416787) (lf 3522845)) (node (node (lf 99516339626131) (lf 133055940280416) (lf 99516339626131) (lf 99516339626131)) (lf 12148170901) (lf 53332555816989) (lf 3309923)) (node (lf 50031738707987) (lf 35738222026781) (lf 136905372803303) (lf 117657945423896)) (node (lf 35736342700049) (lf 14564270279) (lf 1099011914909499570) (lf 15033172003))) (node (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 3154468879) (lf 118761685926038) (lf 3391797)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 828762948696850582) (lf 123709890928797) (lf 3309941)) (node (lf 120409073868939) (lf 139101174472861) (lf 7181459531) (lf 105563585773596)) (node (lf 1417379) (lf 761933) (lf 2039929) (lf 11677491246)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 7583948817) (lf 1925339)) (node (node (lf 9731956873) (lf 16107044942) (lf 9731956873) (lf 9731956873)) (lf 864786797510852752) (lf 123709622509721) (lf 3227973)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 1302559) (lf 1728707) (lf 925803) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 8929206034056162730178) (lf 3326211)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 51133398212635) (lf 3490139)) (node (lf 972878684850651272) (lf 9150449853405299277976) (lf 7047274535) (lf 138548129792016)) (node (lf 18144022437905) (lf 56630687899719) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 11476787339) (lf 128655746220096) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 14564368533) (lf 3490079)) (node (node (lf 954862087519248530) (lf 15704342629) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 68725987057749) (lf 3359083)) (node (lf 102815008792731) (lf 68723570860077) (lf 136904835915945) (lf 15369175064)) (node (lf 319523) (lf 14564270217) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 66526963769431) (lf 3506487)) (node (node (lf 118207768879251) (lf 136355146301546) (lf 118207768879251) (lf 118207768879251)) (lf 100617260679318) (lf 139103053717661) (lf 3408249)) (node (lf 8043618172539877081226) (lf 9298023808194401632412) (lf 15906726115) (lf 119857237147676)) (node (lf 1876137) (lf 7315496973) (lf 1693419988130136120) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 647243) (lf 136905574121656)) (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 16174669993) (lf 53332287332377) (lf 3506491)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023607) (lf 9298154428528259072156) (lf 3219847)) (node (lf 103914386186389) (lf 175926223011872) (lf 68727060930667) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 1384615) (lf 63228026200147) (lf 1711436585663037532)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 63225878454323) (lf 123709622493337) (lf 3162443)) (node (lf 84122774184073) (lf 136902151184565) (lf 860261) (lf 13087408144)) (node (lf 1288046537603203086) (lf 1679555) (lf 876623) (lf 10604027934))) (node (node (node (lf 5033271307) (lf 131953878499386) (lf 5033271307) (lf 5033271307)) (lf 102816082649227) (lf 7852433491) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 121510733439131) (lf 3408225)) (node (lf 50029725442067) (lf 1414162721943142426) (lf 127008828350631) (lf 95667712540696)) (node (lf 53330676293663) (lf 118210990497927) (lf 16443662563) (lf 1597603))) (node (node (node (lf 7453250302387237781643) (lf 639043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 1540279456911474758) (lf 3309863)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828646) (lf 123709890977997) (lf 3342701)) (node (lf 120407060603019) (lf 106115557187741) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 136905641320629) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 5302214671) (lf 2072819)) (node (node (lf 96216999387271) (lf 14362001486) (lf 96216999387271) (lf 96216999387271)) (lf 12953428113) (lf 66526963769369) (lf 3408193)) (node (lf 118209782145171) (lf 66524816023577) (lf 15101296856) (lf 3441021)) (node (lf 121508719730837) (lf 1597507) (lf 132507057873069) (lf 10603487262))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 1515689) (lf 102157552558725185994768402) (lf 16980484317)) (node (node (lf 3422773267) (lf 128657222615126) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 136904298930329) (lf 3408215)) (node (lf 119307280507017) (lf 136902151184537) (lf 1908965) (lf 123154966773776)) (node (lf 10671571086) (lf 1876169) (lf 647215) (lf 131951999451166))) (node (node (node (lf 5033385995) (lf 13087801408) (lf 5033385995) (lf 5033385995)) (lf 8633913991695816810658) (lf 7852433429) (lf 3522841)) (node (node (lf 10182981059645553156114) (lf 126458870415456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 93091568025198314593337364) (lf 53332555817045) (lf 3539297)) (node (lf 32437673615371) (lf 12550758555) (lf 127008761233574) (lf 10201096216)) (node (lf 35736342732817) (lf 729161) (lf 134706483585203) (lf 14362632278))) (node (node (node (lf 112709673787531) (lf 14630469699) (lf 112709673787531) (lf 112709673787531)) (lf 12684992653) (lf 119311441748119) (lf 3162419)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957927) (lf 121510733389981) (lf 3424627)) (node (lf 120407194820747) (lf 139101174472885) (lf 7315742763) (lf 95667980976156)) (node (lf 434221) (lf 6241755211) (lf 9150688575524852891828) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 13087719478) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338427527) (lf 5302198289) (lf 1990891)) (node (node (lf 711647915559436422) (lf 1876046) (lf 711647915559436422) (lf 711647915559436422)) (lf 16174817449) (lf 119311441764505) (lf 3547567)) (node (lf 118209782145159) (lf 136901614297269) (lf 1843416) (lf 83572547584016)) (node (lf 990895282651873420) (lf 811075) (lf 9298240007368016167084) (lf 102265185058846))) (node (node (node (lf 92919001391241) (lf 12482887738) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 133605361377491) (lf 3187075)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 9150562459341049888920) (lf 3359067)) (node (lf 972878684850667668) (lf 9150449853405433594008) (lf 7047274595) (lf 131951059927056)) (node (lf 18144022470673) (lf 1026937276964864194) (lf 16175177961) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 123158187999296) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 14295916693) (lf 3359007)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 68725718605909) (lf 3342691)) (node (lf 50031738707979) (lf 68723839311931) (lf 132506789404873) (lf 119856968712216)) (node (lf 53328528744465) (lf 15638012103) (lf 2007157) (lf 15033720928))) (node (node (node (lf 112710479126669) (lf 1876163) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 118761685827734) (lf 3359031)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135846) (lf 139103322218701) (lf 3342709)) (node (lf 8043618172539944263826) (lf 139100905971869) (lf 7181459499) (lf 13087506460)) (node (lf 1482915) (lf 893005) (lf 66528305946681) (lf 13087653934)))) (node (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 8486322021408760414342) (lf 6510157841) (lf 1925307)) (node (node (lf 9731940489) (lf 16241279054) (lf 9731940489) (lf 9731940489)) (lf 1080959579624636560) (lf 136903762043081) (lf 3293509)) (node (lf 1253401) (lf 101717107875993) (lf 133606435250403) (lf 95667175669776)) (node (lf 17044242358287) (lf 1859779) (lf 925799) (lf 10603839518))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 8043744303020015894674) (lf 3449251)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 1558296054712647754) (lf 3539291)) (node (lf 1269787) (lf 1531963) (lf 6913024071) (lf 85772107743256)) (node (lf 35736342749209) (lf 56630687948871) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 13624270987) (lf 131954281152576) (lf 13624270987) (lf 13624270987)) (lf 7315234829) (lf 16443482325) (lf 3522847)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 68725987057741) (lf 3178861)) (node (lf 120407194837147) (lf 68723570860061) (lf 136905372803273) (lf 126454038577176)) (node (lf 352291) (lf 1044953874296258696) (lf 68727597867061) (lf 15704342563))) (node (node (node (lf 25840603766799) (lf 15705071722) (lf 25840603766799) (lf 25840603766799)) (lf 12953444525) (lf 53332287348761) (lf 3522871)) (node (node (lf 87421443301511) (lf 138554169589866) (lf 87421443301511) (lf 87421443301511)) (lf 1515577) (lf 139103053652125) (lf 3424633)) (node (lf 1286173) (lf 9298010295745849426076) (lf 15906726059) (lf 123155772080156)) (node (lf 1482925) (lf 14832738507) (lf 1693419987324829752) (lf 123156980039726))))) (node (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 647239) (lf 136905573990584)) (node (node (lf 87420906365067) (lf 16644595832) (lf 87420906365067) (lf 87420906365067)) (lf 12953444497) (lf 66526426865689) (lf 3522875)) (node (node (lf 118209782161559) (lf 138554706460786) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 1843297) (lf 3375485)) (node (lf 121506572230805) (lf 175926222979104) (lf 110016382146554406048989228) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 63228026216531) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 14362124374) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 136903762026649) (lf 3342667)) (node (lf 101715094462613) (lf 136901614280857) (lf 893029) (lf 9664315408)) (node (lf 87421510402190) (lf 1745091) (lf 876591) (lf 15369224222))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 5704933397) (lf 3195157)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (lf 7852171315) (lf 14698569883) (lf 3440993)) (node (lf 32437539397643) (lf 12685107355) (lf 127558852821190) (lf 100065759117336)) (node (lf 18143888220177) (lf 127008023044231) (lf 16443662547) (lf 639011))) (node (node (node (lf 42333143965709) (lf 1597518) (lf 42333143965709) (lf 42333143965709)) (lf 1548461) (lf 1540279456911474710) (lf 3244331)) (node (node (lf 47830836387863) (lf 16644874360) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501828630) (lf 139103322218715) (lf 3285391)) (node (lf 102815008776339) (lf 103916399665309) (lf 1925227) (lf 138548666662936)) (node (lf 1466531) (lf 120410282221707) (lf 139104933028021) (lf 16644333688)))) (node (node (node (node (lf 1597579) (lf 102266795671606) (lf 1597579) (lf 1597579)) (lf 127005875314855) (lf 5302181903) (lf 2072811)) (node (node (lf 96217938927759) (lf 14630469710) (lf 96217938927759) (lf 96217938927759)) (lf 16174817453) (lf 66526426767385) (lf 3440961)) (node (lf 100615985488007) (lf 66524279021593) (lf 15101296856) (lf 3506557)) (node (lf 846763051944411276) (lf 581699) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 1384585) (lf 120410953392339) (lf 139104664395965)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 100617462112403) (lf 136903761928345) (lf 3424599)) (node (lf 119309428007061) (lf 136901614182553) (lf 1941733) (lf 15369109520)) (node (lf 10671538318) (lf 1745101) (lf 1974385) (lf 133051511095326))) (node (node (node (lf 5033517067) (lf 12885540928) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 14564368595) (lf 3391773)) (node (node (lf 86321931657363) (lf 128657893703776) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 53332555817037) (lf 3162467)) (node (lf 50029859659787) (lf 846779546229620890) (lf 1908841) (lf 13087473688)) (node (lf 53328528777233) (lf 860233) (lf 16309313715) (lf 14630469667))) (node (node (node (lf 95118293049483) (lf 14631329882) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 119311441649815) (lf 3277107)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957911) (lf 139103053766813) (lf 3506547)) (node (lf 120409073901723) (lf 106115557073053) (lf 59930565173323) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 9298262528114529304756) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 12214452278) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 7584096335) (lf 1990875)) (node (node (lf 783705509597364358) (lf 15435874382) (lf 783705509597364358) (lf 783705509597364358)) (lf 16174620817) (lf 123709622509769) (lf 3178821)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 15101296856) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 1630403) (lf 9298226494919463764140) (lf 105563719991326))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 120410953375891) (lf 3227907)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 9150593986187708924056) (lf 3391835)) (node (lf 7969822186296669536392) (lf 9150418326558640242840) (lf 57731273482279) (lf 133050571571216)) (node (lf 35736342749213) (lf 1630279) (lf 16175169768) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 15369502784) (lf 13624254603) (lf 13624254603)) (lf 3020251149) (lf 14832836821) (lf 3408159)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 68725718605901) (lf 3211625)) (node (lf 87421711769747) (lf 33539064504349) (lf 132506789404841) (lf 123155503644696)) (node (lf 53330676293657) (lf 13490512009) (lf 68727597867123) (lf 1876131))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745452199) (lf 118211594469526) (lf 3408183)) (node (node (lf 87421443301523) (lf 131957099724906) (lf 87421443301523) (lf 87421443301523)) (lf 101167352135830) (lf 123709890863261) (lf 3252619)) (node (lf 8043618172539944263818) (lf 9298023808194401697964) (lf 7181262891) (lf 10469621788)) (node (lf 1417385) (lf 630797) (lf 1693419988130267224) (lf 11677581358)))) (node (node (node (node (lf 11208302727) (lf 12214640694) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 7584096273) (lf 1794235)) (node (node (lf 79724123619464) (lf 16643981390) (lf 79724123619464) (lf 79724123619464)) (lf 1080969475229286544) (lf 119311441666201) (lf 3342661)) (node (lf 48932092911641) (lf 136901614297257) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 1288047087694594070) (lf 630857) (lf 925775) (lf 117658348077086))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 8929206032956583854226) (lf 3514795)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3244381)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 128108608643271) (lf 86871619387416)) (node (lf 53328528793625) (lf 47834057990151) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 133053792796736) (lf 11476885643) (lf 11476885643)) (lf 1417387) (lf 14832803989) (lf 3178789)) (node (node (lf 17044108140563) (lf 16107044965) (lf 17044108140563) (lf 17044108140563)) (lf 16443220149) (lf 68725987057693) (lf 3244397)) (node (lf 102814874558611) (lf 68723839311901) (lf 136905372803241) (lf 128653061865496)) (node (lf 417827) (lf 50033081294923) (lf 112434528969722038816768052) (lf 15704809578))) (node (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 11745468561) (lf 66526426882121) (lf 3359035)) (node (node (lf 100615985504407) (lf 133057014022256) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813337) (lf 9298167940976811344076) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 15772442795) (lf 15369207836)) (node (lf 1876141) (lf 13758980237) (lf 136905641238745) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x240446a8417113d 0x16742cf88969217 0x23bc2d08802921b 0x16742d58806921f) (w 0x1c4c32a490f921e 0x67c489c68b1223 0x245e246875c922b 0x2404468848d0ec1)) (q (w 0x246e0a8819e9233 0xe1c349c6410d25 0x23cc48b88cc923b 0xe1c31f8690922f) (w 0x1bfc37e491f8cb6 0x17e4491c68f1243 0x14742a34925870e 0x24a624f83b4924f))) (q (q (w 0x1bf4495c6ff0d8d 0x24b648886c28dfb 0x1c4c37c492f8346 0x19fe389867e9263) (w 0x24ce2fd8923070d 0xbda498c9310ce9 0x8ac2b2493585fa 0x1976320865c926f)) (q (w 0x1e1249cc24704f5 0x246a49dc8c109a6 0xd4c3c2493d81ea 0x25060a881a0927f) (w 0x250e0e281c10e59 0x6c2336c7030cd9 0xc1417249458226 0xf542a18562928f)))) (q (q (q (w 0x252e1aa83809293 0xaea2f8c2db0be1 0x19fc34542bb859e 0xe0c4a7c33f129b) (w 0x16da4a8c1c506aa 0x1bdc32449538b12 0x1afc37b869a8c93 0x1522270c4e10742)) (q (w 0x128430446bf8426 0xe1448981a292ab 0x2566255851492af 0x256e384870b0d89) (w 0x6ba4aec4ad0a29 0x4040d5495f8202 0x21ac3e6801492c3 0x4ca4b2c09112c7))) (q (q (w 0x1c1a4b3c49b0202 0x1b2c36446438c86 0x182a4b4c6910d93 0x14c4473832d095a) (w 0x18f433c460b8a5a 0x195632186548c7b 0x19e6384870b0d19 0x1c4c35a496b870a)) (q (w 0x1a124b6c6c30d6b 0x1c2c340496f8c7e 0x1aea4b8c6570d03 0x1f4400a496f92de) (w 0x1ad438347d190de 0x1fac445801492e7 0x21343e0801492eb 0x1f5443980148f83))))) (q (q (q (q (w 0x20cc3df801492ef 0x25e60ab81590f7f 0xe2c4bdc26706f9 0x13d427883b492fb) (w 0x24a624a892892ff 0x5d24c0c4e70a25 0x520bac1770016 0x1c4c33a41778fae)) (q (w 0x1f5e49185fa8ceb 0x19ea4c1c6750d15 0x1bfc35749858c7e 0x11a44c4c659130f) (w 0x1aae38986aa9317 0x18f432c498d8df2 0x20543dd8014931f 0xc6407f81308f77))) (q (q (w 0x206418288b29323 0x84c17d499390a2 0x1c263858708932b 0x181a31fc63f0cb5) (w 0x9f4101465b8942 0x22a43e68202932f 0x266634b83a08f9b 0x1fae47587eb0405)) (q (w 0x266e19183290c26 0x26763d6859f0f39 0x267e42e859f109d 0x6aa4d0c0910359) (w 0x26960b389a381ee 0x265a4d3c5e10c0d 0x25a41c249978506 0x26ae21b84729353)))) (q (q (q (w 0x26b60f181e705f5 0x11da4d7c0910361 0x19da4d8c3970736 0xbac1a089b38d02) (w 0x26de0b481aa936b 0x1ab44dcc70b0d6d 0x191a4dec4bf1377 0x109c25f46478e0a)) (q (w 0x20341448902937f 0x22bc2a988aa9383 0x232c4cb87fc9387 0x154c40347d58faa) (w 0x8c410149c59006 0x99c303860905be 0x78c0f382f4938f 0x12b430589c71393))) (q (q (w 0x271e18c838b0be6 0xb7422f818d01b5 0x272e16882f4831b 0x22024c5c98b0345) (w 0x6324e6c8790b3a 0x4e4288818d8166 0x272c4cb49cf8276 0x36a4cbc9c90426)) (q (w 0x116c16e80b5030a 0x3fc4c889cf0356 0x1eaa4e4c3190716 0x152a4e5c7ad0b36) (w 0x84c13d49cf8426 0x1ea42d4879c93a3 0x1e742d287aa93a7 0xd541a9878a93ab)))))) (q (q (q (q (q (w 0x1e1c1a9884693af 0x214c213885e93b3 0x23f24edc61f0c32 0x213a4eec78306be) (w 0x27863f889df8b5a 0x278e1cb839d0a99 0x524f2c91f0345 0x523dbc7b70fea)) (q (w 0x36a4d6c9b1135a 0x279e05a845f030e 0x27a644685a91155 0x1f2643387c90029) (w 0x22da4f5c2d301b5 0x11ca4f6c77d0282 0x86a4f7c4950866 0x14c4302421b83c6))) (q (q (w 0x169c40349f18a5a 0x166c40249f391ee 0x202a4f9c9f30b42 0x233a4fac7f908f6) (w 0x27e63fe89f78b4e 0x1df446b84d9116d 0x1b6e38986da93f7 0x27f61ae823b0685)) (q (w 0xcd619c81f90669 0x1a0c19cc6ff0dd9 0x1c4e38986e88ddb 0x27fe0fb81fd0665) (w 0x1caa500c22d0535 0x19e41c14a03883e 0x19da503c629140b 0x190c3744a098e16)))) (q (q (q (w 0x1ba60ab81aa8c87 0x165a505c23507b9 0x1c2437d4a0d8a5e 0xe0c4a68340941f) (w 0x284e38186329423 0x17ea50ac54f0bf1 0x175c3d845d98bb2 0x1bae38586ea942f)) (q (w 0x4c250cc5830b6d 0x116c06d4a1b8136 0x287e1ed803a943b 0x288647d830510b5) (w 0x250bca170f65 0x1702319c6350c66 0x5a44bb46358bae 0xba449885fc9447))) (q (q (w 0x9ec12f8250944b 0x78c0f2827a944f 0xc143b24a27944e 0x25341a14a298606) (w 0x203a516c3831457 0x19043434a2f8606 0x1a1e2eb86288c83 0x1c9a518c67f0e0d)) (q (w 0xc141c34a33883e 0x28de20f889a946b 0x28e6102823704f5 0x1e5a4d9c9b305c9) (w 0xc144434a3b860a 0xa9c2e14a3d909a 0x17c02d81ac947f 0x290e22c85ec9483))))) (q (q (q (q (w 0x29161c1898305cd 0x291e513805f04f5 0x16da524c2a70681 0x1c0c3544a4b8aaa) (w 0x1c0c35246a98d2e 0x29362eb88a08d4b 0xba2527c54f0bf9 0x16143154a51840a)) (q (w 0x2956184886094a7 0x295e22784510a19 0xed252cc41b10b9 0xd743b94a5b89ca) (w 0x9c015847694bb 0x298622b83b494bf 0x158e2db82310ac5 0x298e24884970769))) (q (q (w 0xbf418482f91021 0x299e25483b494cb 0xed2504ca090d6d 0xb6c2f74a6988a2) (w 0x296a535c6030c12 0x12042fd4a6d89c6 0x9ea538c5d714df 0x89c10d4a738492)) (q (w 0x5253ac2fb05ee 0x27a3a1c74f0e86 0x284c34b4a77807a 0x63a34bc3a10002) (w 0x52509c06f06de 0x8b419b41f183e2 0x14c453543378716 0x21c0d64a798c06)))) (q (q (q (w 0xebc25a851494f7 0x2e40d74a7d8752 0x99c1c54a7f835a 0x2a0e20d88ae9503) (w 0x2a1645181490ef1 0xf2228fc52b0a3d 0x26a42854a8787a6 0x14041d785029353)) (q (w 0x140e4c183868a03 0x67a496c92d0a15 0xabc17b4a8981ce 0x2a3638586569517) (w 0xa9c25f8a0905cd 0xf8c34b4a09884e 0x25c41a14a8f87be 0x2a4e24c84729523))) (q (q (w 0xe0a54ac35f0705 0x10042cb47d78fae 0x1ade54686b68b2f 0x2a360a884c11236) (w 0x129625584a50769 0x299a54bc30d070d 0x50426044a38946 0x9ac2cb4a6787c2)) (q (w 0x4fc0cf4a998b6e 0x1c540da873c9537 0x2a7e26884c0953b 0x142a550c22504f5) (w 0x1bba4b6c4bf12da 0x2a8e35d85bd0d96 0x1a9a119c2330075 0x41f2863b0d12))))))) (q (q (q (q (q (q (w 0x2a9e04381a6954b 0xb9c4c2c9850d61 0x2aae2d488029553 0x67c4c7c98f05cd) (w 0x1abc495850a955b 0x119c4c481a28d5f 0x2abe20b88069257 0x155e10785570a91)) (q (w 0x27a558c48d0a15 0xe2a559c08700d6 0x1a7c1d04ab586e6 0x2ade01781308d3f) (w 0xe0c55cc6790c55 0x1ac255dc35503ae 0x1a4c54a46b18d96 0x1a5433e4abd8d9a))) (q (q (w 0x2afe1ae876c8cfb 0x2b06238802908e5 0x1432561c35d0681 0x19f41754ac588f2) (w 0x2b041e58470958f 0x2b2e23c850a9593 0x86a566c4990a19 0x2b3e17a82f7004e)) (q (w 0xbe2568c0f5033d 0x2f417b4ad3845a 0x1524113860895ab 0x83c2a44ad78ab6) (w 0xe8256dc55b15b3 0xac1e4469b8d36 0x153256ec5470a92 0x180a49bc547126e)))) (q (q (q (w 0xc6c17c4adf8aa6 0x2b8e115856095c3 0x12da572c1510981 0x2b9e2388477020e) (w 0xe8234ec69d0741 0x153c2db46a98d52 0x1aee36586ba95d3 0xe0a55ecabd0a15)) (q (w 0x115c28a4aeb9246 0x17da577c51315db 0x154c2db4af18a9e 0x6ac02c81ae95e7) (w 0x2bde18687d695eb 0x27aa57cc31b0c0d 0x7a428f49eb816e 0xafe0f382be8a3f))) (q (q (w 0x17aa10cc1e30431 0xe6c21e45eb8a62 0x17b629885ec887b 0x14822f7c5310bdd) (w 0xe5c1e4452183d2 0xaf60f382bc8793 0x92a21fc39b087d 0x794126424b83ca)) (q (w 0x9460f28250849b 0x10ea127c1e5049d 0xe6c220443b8736 0x8760f1821c8883) (w 0x2522160c1e70581 0xe5c1e549498a5a 0x17c629885f08797 0x1582129c1e504a5))))) (q (q (q (q (w 0x14b42b245618a5a 0x166629785988acb 0xaea2cac52f0b29 0x14c452142bb83ce) (w 0x2a1e1cb8a869487 0x154211ec1dd0479 0xe441f245518a4a 0x177e29485de87cb)) (q (w 0xaa2155c1df0555 0x149c2c341df83be 0x10b61c9842c8553 0xf02104c1db0411) (w 0x78428d438f871e 0x146e07d89ee8783 0x265a2c3c09114e5 0xc3453243898712))) (q (q (w 0x27be1c88aa4932f 0x2532c391151d 0x18ec00046398c72 0x631b80008c77) (w 0x7ba31bc65f03dd 0x19cc16641ef8cc2 0xe8634c83a0859b 0xb32327c70b0c9d)) (q (w 0x1bfc32542cd8e16 0x194636586508c97 0x194a326c6950c99 0x1c0c36746538d2a) (w 0x198638186628cbf 0x21d0c7050741 0x1bdc0f740018dee 0x198e37b869a83df)))) (q (q (q (w 0x1b82339c6e70da1 0x1b0431c46958dce 0x1a66360869c8c73 0x19c2335c6890cd5) (w 0x1a2431d46718d12 0x78e0f180148c77 0x520fac1f50029 0x79400a41e983d2)) (q (w 0x79e0f3801483cb 0x520f9c1f30029 0x1e3c00a46898f86 0x1a763ed80148d37) (w 0x52360c7e50029 0x1dac00a46cb8fc6 0x1b463f380148d9f 0x52370c7df0029))) (q (q (w 0x1c10140158e36 0x360068202800f 0x80a008c0110405 0xe541e042038f8a) (w 0x21d40bb43c18a46 0x147e1ce851e82ef 0x2522290c52b0a41 0xe740f446e78456)) (q (w 0xe361c6868883d3 0x1a6a101c8750405 0x21e434e46898f36 0x1a7644186c08d37) (w 0x1b3a360c8810d95 0x221c36846cb8eea 0x1b4643e86e08d9f 0x283200ac7250029)))))) (q (q (q (q (q (w 0x1bde2b186e184d6 0xaea37fc1491585 0x941e542bb85de 0x3400381e685df) (w 0x1c1627b85128e07 0xe0a385c4cb0a25 0x2afc314471b86a6 0x29d23b5c4cb09ee)) (q (w 0x6823c7c005017a 0x263423347c38d6e 0x4f40d647c58bf6 0x1f7e2d288048fb7) (w 0x642370c6e10b6d 0x1f8e0ac81ad00a2 0x185440285a50fed 0x1f9e26c8a668fcb))) (q (q (w 0x10f243acab90709 0xb7406c443d817a 0x6ac0c881950166 0xe1c49185fc9293) (w 0x29ce2db854f14cf 0x3400880070f6d 0x153c102854a8f6f 0x140bc4a8f876e)) (q (w 0xae408482f6954b 0x2b0e2a98a98957f 0x21d249ac2a11269 0x21d62a985b70b06) (w 0x11da57dc5b7100d 0x10ac5324afd878e 0x189257fc4bf0982 0x25cc25f4b018b06)))) (q (q (q (w 0x1f1607587c49607 0x18a2582c6b7097d 0x2c0e1ae81491606 0x12f42de856f0c49) (w 0x1ad425f456f8e12 0x200457683b4960f 0x18743ef4aed8fea 0x1bfc2dd84be9613)) (q (w 0xa9c5564b0b8c52 0xd7c4b58628961b 0x144a4b5c5d709b2 0xc243e24aed95da) (w 0xaa434c86e28f8b 0x2c4636b8550961f 0x2c4e232853d0b79 0x2a5a58ac08b035d))) (q (q (w 0x1f7a54bc9110d16 0x183c4f94b178c1e 0x2c6e1f789ee9633 0xa72581c4d91605) (w 0xe2a58ec38b04ce 0x167c4034b1f86a2 0xbf42ea86069643 0x13640a48b0a9647)) (q (w 0x50426c84be9617 0x1e3e061878e964b 0x12f2593c3390d71 0xc641c54aa39546) (w 0x2cae01284769653 0x1ae44908ae90bed 0x1b4c26a8698965b 0x102c1dc83c1097a))))) (q (q (q (q (w 0x1aac38984650b7a 0x153c29985f70df2 0x162c59685b70ac6 0x109c2eb83e90ace) (w 0x17dc507876a965f 0x16dc30e854f0fde 0x167c2d28807100a 0x2bb428985d70802)) (q (w 0x1f94404880b0fee 0x13d4289476b88f2 0x14543b5880d15da 0x1ede40087b68ed7) (w 0x1ae44c3840708c9 0x2cc420284bc9663 0x4042394b31884e 0x13ec27e83b49667))) (q (q (w 0x11d417781ae966b 0x2cde0eb838285df 0x1fdc59ccb171019 0x11c405e843e9677) (w 0x96c1544b3d88ea 0x2bfa59fc6250c52 0x151a57fc1a1002e 0x2d0e1e18b418aaa)) (q (w 0x17dc312854f1431 0x54457f891a9433 0x2bfc30e87ee95ff 0x1c44383865d0d6a) (w 0x10845998791167e 0x1b7c36983c11546 0x101420886630d32 0x1ed43f987ff0a12)))) (q (q (q (w 0x16a423c85a5100a 0x122420b8b3b0bae 0x12343a289f50906 0xe8458845099016) (w 0x17dc2fd84250446 0x1c3435a8921097a 0x109425e42238e0e 0x160c36f8b2d0cc6)) (q (w 0x10441118625167e 0x16942d484050826 0x1fcc3ff8b3b0bae 0x142420b88071016) (w 0x88c2688b388447 0x14261ea85b68447 0x20242d286151009 0x186c40242238446))) (q (q (w 0x1ed63fd86638b4a 0x2c421642238446 0x32216c5bf0b7a 0x45457e47ef86d6) (w 0x202e4ad850a8fff 0x25a428549f58c52 0x1b8c59f4aa38706 0x1aa42164afd8d32)) (q (w 0x4de4f58136885b 0x1aa62a683d50a91 0xe1a57fc3c708e9 0x2fc17b4b118d16) (w 0x2ce61ec86e0965b 0x14542bd83d30a8d 0x200c40385550b6e 0x18843b585a90b3e)))))))) (q (q (q (q (q (q (q (w 0x1f9411187fd0cc6 0x2c042db42239612 0x4e40c6813a8cc7 0x126c287418d8716) (w 0xeac1e18b3c8a1f 0xea42aa86e08ed7 0x1c244908a188dc3 0x88e58b82228fcb)) (q (w 0x36a15bc2b705e9 0x200e09c813b0166 0x286627684eb0769 0x199e0f786670479) (w 0x2bca580c11115fd 0x88c5578b098b12 0x151c0158218962f 0xb3c15f4b3b8a92))) (q (q (w 0x85c5a2c2fb05f2 0x162c2db4b47821e 0x10a4077846a9693 0x127424983b481df) (w 0x124e02f824a8853 0x2b725a5c11515fd 0xed25a6c54707a6 0x29aa253c4af094e)) (q (w 0x154c56f8b4f88ba 0xeac2ae8a6a96a3 0x2d565a4842896a7 0xe125abc3550705) (w 0xc543024b5986aa 0xc543034b5b8bce 0x2d7e16f85ee96bb 0x15ec2c68ad70f6d)))) (q (q (q (w 0x2b7c53585e90b6e 0x88c55788010aa6 0x1ff22c6caab0ffa 0x18222c6c58d162e) (w 0x2b5e2ad85e9863e 0x2d862af822d0c11 0x2aaa2c6c58d1555 0x2bb41d78a6b0aa6)) (q (w 0x88c2c6880116a6 0x167c4e2458d9642 0x132c28649c58b52 0x88c5848b2094d7) (w 0x2aba2c6caab0b1a 0x1f7a557c2230aa6 0x2d24402458d8b1a 0x105c40385530b4a))) (q (q (w 0x1fe43fa88010852 0x1ed426884791662 0x1ed62c682231012 0x2032402c3551351) (w 0x2bea403c7b5162e 0x2b6c3db84170b26 0x20043fa842916b6 0x1ed4406858d0446)) (q (w 0x2d342c64593955e 0x201c3fa8521155e 0x15241128b3a8f6b 0x201c29087b50b26) (w 0x2aac3fe8aaf0fea 0x1ed64e282228b27 0x20042518b491641 0x163411185930fea))))) (q (q (q (q (w 0x2d72111c7df0f6a 0x11b417b458d8bca 0x1ed61aa88748b27 0x88e3ef86150445) (w 0x198e26887070cc5 0x2c2a0cec19d097d 0x8c42b047df86ba 0x1a8c1cf838e8feb)) (q (w 0x134053863b13de 0x119425e84bf0036 0x1a941f2439f88ce 0x6c1c746a39332) (w 0xe7a1c7c46708ca 0x2bc4331439f884e 0x1b143f286c68cc7 0xfd457e47e58a16))) (q (q (w 0x1be433148018c4a 0x1aac3898b128cc7 0x201e21385d70cc6 0x2aae2df82a105ed) (w 0x142a068c0d10189 0xe8435046fd8dfa 0x189450785f68d43 0x16c62eb85b10b66)) (q (w 0xe2a557c0f50345 0x1bcc2ef4aed8636 0x43423946f38d32 0x10e42394af18872) (w 0x18603081ac95f7 0xe7a534c3fd14d1 0x142c36186ab0d6a 0x1f0e3e184be9617)))) (q (q (q (w 0xea589c5590c05 0xa9c5224b178136 0x113c21f4a4586aa 0x2d7635886ee9643) (w 0x2d8e2ad832f0c11 0x6a25b2c42708cd 0x109c2324b6782ae 0x2da62eb87d688cb)) (q (w 0x24ae07384271255 0x24ca5b5c1090355 0xd0a499c1d3061a 0xc345394b6d92de) (w 0x88e11187f696df 0x25fa3fbc5e70c0d 0x2dc628a85130952 0x2dce1da84010b6d))) (q (q (w 0x26d25bac0eb1411 0x154c2a34b77854e 0x2dee195860896f3 0x181c1c5845d16bd) (w 0x2d7e2c0862088bb 0x18145bec4590bdd 0x2e0626f89f496ff 0x27d626f81cf13e9)) (q (w 0x1da5c1c0ff035d 0x52425f43ff87fe 0x9c05e81e2970b 0x2e1e20c8816817b) (w 0x2e2641285a5102d 0x205a402c4d11009 0x55c3dd4b8b882e 0x2e3e20d8826971b)))))) (q (q (q (q (q (w 0x209a5c8c4191039 0x105c40e4b93883e 0x137c55e4b95904e 0xd7c26f89a8957b) (w 0x2e6620c871e972f 0x20aa5cdc59f102d 0x2e1c38f4b9d861a 0x2e861ae862a973f)) (q (w 0x2e325c5cb8b104d 0x2ae45ac4b8d82b2 0x12341868aa29747 0x52c0a6863a9547) (w 0xd545158b58974b 0x13dc27983b4974f 0x4400687ba89e7 0x13543504ba99042))) (q (q (w 0x1aac1cf838f09ae 0x16f21c7c4270d6a 0xa2c5cc439f8bae 0x12a45ccc81d0d43) (w 0x16b43f6859f104e 0x12ac49987469757 0x204438f8419103a 0x1fb423c82890516)) (q (w 0x2eac41585d70b5a 0x167c4138953105a 0x169441289271052 0xf641e985a91046) (w 0x13443f244ab902e 0x134c4b647e58bae 0x24ce0038ba8924f 0x2d242d485531045)))) (q (q (q (w 0x2d525d4c4a3102e 0x2cc441188190aa6 0x11e441088150b52 0x2d5640e84d1102e) (w 0x2eae2688b31102d 0x13444038b31071d 0x20421c7c5d70cc6 0x7540eb871f0532)) (q (w 0xe3c40c89290e8e 0x1c3449085f7079e 0x205426887e50c4a 0x207c3dc88131042) (w 0x205a1c7c5d708f2 0x144c40e466380fe 0x20b422b838f0e1b 0x160c2c58589076a))) (q (q (w 0x159c2558821102a 0x1c321c7c8291712 0x48a3f2c4cb09a2 0x1f7c187802d019a) (w 0x2bf40ef81ef01ba 0x10ac21282c508ee 0xf042de85bf0842 0x1b7c32f866d0c92)) (q (w 0xfa43a38b3f0dba 0x208440a8a630936 0x11e440f87b91026 0x175c314862504b6) (w 0x204414c8b9e805b 0x18a40168355103a 0x1ad438987090fca 0x1be437d864d0c82))))) (q (q (q (q (w 0x153c29985f70e02 0xe3c2eb85b70ac6 0x12ac23c88210be6 0x20b441485af0ace) (w 0x2e2430e880f0c1e 0x20ac24c8b54805b 0x183c4168829005a 0x2eac416402d9712)) (q (w 0x16a440b41238c1e 0x2ea440e41ef9046 0x11e441088150246 0xb440c88291712) (w 0x205c20584c28247 0x2a4369863902aa 0x16f42e0801b0782 0x1ad4389846508ce))) (q (q (w 0x14cc2fb86f90d56 0x175c2db85630a9e 0x109c091882b071e 0x20b4407802d1032) (w 0x204c410860f0c3a 0x159c25584790f72 0x206a00dc8291712 0x6e5c4801b0c36)) (q (w 0x6a016c5ad0fd9 0x2c2a00dcb890c2a 0x2e6c41340a989a2 0x1a1a00dc01b0247) (w 0x16843f642c586aa 0x2a8410e827a861f 0xe3e28c8578843b 0x26f2215c4570a25)))) (q (q (q (w 0x189a2bcc465084e 0x115c52d46498ada 0x19b6073898a8c9b 0x2e6436ecb490945) (w 0x209441088150aa6 0x209c2d488230b4a 0x205c2d687ed0b3e 0x167c35088268dbf)) (q (w 0x1a8640b85ad0fda 0x2da23f2c20d0a91 0xd543a3899703a6 0x204438f849b08de) (w 0xa2414588190a86 0x204c4108b2f1692 0x6c2558479103e 0x16b43f685a91046))) (q (q (w 0x1a8440e86df1056 0x183c416859f104e 0x1854414861d101e 0x1694412861b1036) (w 0x10ac1da401b902e 0x12ac41088150036 0x6b200dc6a1103a 0x2e4438f442b82b6)) (q (w 0x10f6227843c8957 0xe2a350c8211265 0x1fb61b586df8646 0xe2a403c01b0a29) (w 0xdac350481f86d6 0x2d40cc493386de 0x9423a498b832a 0x9b403b4997835e))))))) (q (q (q (q (q (q (w 0x27f24dec1910326 0xca43504a5b8292 0x5040d04afd8646 0x2cfe0e78768965f) (w 0x11d25a7cb4f0c05 0x28925aac471017a 0x151c2a6854f040a 0x2e465908474944b)) (q (w 0x79a5ccc11112ed 0x42c4db4b9b8176 0x11cc1e983ca936f 0x2ea621b8b9f88ee) (w 0xbe25d6c41b0e59 0x78c13d4baf8426 0x42c3e84bb183ca 0x8ac10c4bb38222))) (q (q (w 0x6ba115c5470a9a 0x7341c24bb58222 0x5b45114bb786a6 0x26ce4d983409447) (w 0x1d0a5dcc10b0355 0x6b25ddc7530216 0xafc17b4bbd82da 0x2d1410d81f9044e)) (q (w 0x2efe5c88476844f 0x239a5e0c2a70b81 0xa9c1724bc393e2 0x1a2c33a82e4978b) (w 0x43228068978f 0x1a659186288003 0x191611380231689 0x2c8e01180250a99)))) (q (q (q (w 0x2f2620f841b1121 0x2f2e087810912c5 0x2f36001800b0231 0xbe417a810f1735) (w 0x283e5078626979f 0x86a5e8c5530a91 0xbdc17a810f044a 0x2f560ac81ac97a7)) (q (w 0x3260a280c902fd 0x21540a2c417109d 0x204042871897af 0x1e7403e87268103) (w 0x12ac40b40818102 0x2f6607a84668957 0x1c8a5ebcbd710b9 0x2f6e42a87970386))) (q (q (w 0x1dda5cacb95102d 0x2f7641a879d027e 0x2f7e468859f1121 0x2f863d684170f39) (w 0x217a5f1c4171119 0x1a725f2c737050e 0x2f9e471800d000e 0x2fa6141827d000d)) (q (w 0x2fae141827d0e05 0x20fc00680070f7d 0x2fbe04981ae97db 0x5a44d14bf181fa) (w 0x2fd636486ee97e7 0x20d45fbc4190e41 0x2fb60088bec97f3 0xaf61a786190579))))) (q (q (q (q (w 0x13162628451087d 0x1e9c003800d0d11 0x17e25fdc7a70022 0x443e04a0f941e) (w 0x2ffe20d884e97fb 0x215c003800d17f9 0x300604987c097fb 0x300e048809303e9)) (q (w 0x3002602c5d71605 0x10644274c018122 0x17ea603c72310aa 0x5ac3e046fd8dfa) (w 0x1aa41e44c0982ce 0x30362138b029817 0xbea019c0330265 0x90c5134c0f817e))) (q (q (w 0x106451b424384f6 0x1344269878a946f 0x1c8420f883a9823 0x59c4bb4c13908a) (w 0x5e260ac83b02d6 0x72c3a24c17886a 0x105c3bb476d8eda 0x105c4604c198f0a)) (q (w 0x123439e4c1b911e 0x12343aa4c1d8f12 0x55c5dc4c1f918a 0x308e53185149843) (w 0x525dcc1671771 0x3096049808f0122 0x1cd20a2c14510b9 0x24c0d84c27882e)))) (q (q (q (w 0x107c47b4c298222 0x30b62eb86fc9857 0x1cca617c21105f5 0x105c3a84c318832) (w 0x30d620c87389867 0x137c4634c37913e 0x223a608cc110ef6 0x293444e4c398832)) (q (w 0x1cec2eb8736949b 0x2efe30c8bbe9877 0x30f61a780bb0579 0x2072357c6af16c9) (w 0x28740984c3f8a2a 0x287607e80310272 0x9ea620c3610715 0x8bc0984c43869a))) (q (q (w 0x64c2018076988b 0x2eb44684c47831e 0x10643944bad9122 0x309c3934c49911a) (w 0x2eb65d68a37946e 0x14161d483ab0a09 0x22624fdcc1113f5 0x14142894c278832)) (q (w 0x186429085489897 0xa045fd4c4d8c3a 0xf645714c4f850a 0x1822628c6050c0e) (w 0x17bc22c83ab15c6 0x9dc17a45ef98a2 0xa4414b8bfa95c7 0x315601b813298a7)))))) (q (q (q (q (q (w 0x179c31882d70c09 0x31661f084c098af 0x10fc59e80050795 0x8d41ec856498b7) (w 0x13443d046018c02 0x317e2d6879c98bb 0x1f12630c55b0a91 0x317c3c847c58902)) (q (w 0xde40fe837a98c7 0xdee18d82f486f3 0x319642484810e91 0x18225aac02b16a9) (w 0x11ec5e14c678636 0x12043ab4c699196 0x11f446a4c6b88f6 0x1d4a636cc6b0eca))) (q (q (w 0x2daa637c8a5091a 0xafa607c109181e 0x173616a85cd0186 0x31c60b4816d03c5) (w 0x31b66368c6f1165 0x223261bcc3711a9 0xbd2639c75108fa 0x26b44b14c7585aa)) (q (w 0x11c41ea8ac898ef 0xbd405d82be87ab 0xdac5fd4c7985f2 0x129428a4c7b86de) (w 0xa541478bfa98fb 0x2d945ae85c298ff 0x42c5d84b5d884e 0x320e2d488ec9903)))) (q (q (q (w 0x1a9a642c41710cd 0xf5c01d46a78cd6 0xf5e23a81390056 0x250c38c81d90f45) (w 0xa5414786a09287 0xa3414986a0990f 0x322e27485129913 0xb82646c4f718f9)) (q (w 0x18a406382a10baa 0x1a04384817f0682 0x1932063c35d0c9e 0x3f43dd464d892e) (w 0xe742904c8f81ee 0x2f61cd80bc8a43 0x131221ec46d0879 0x15c1ff446d8182))) (q (q (w 0xffe297859680af 0x2f2a262c5ad1389 0xc6457e45978226 0x250e4a18bda938b) (w 0x29a257ecc6b18dd 0x3fc6474a698736 0x1c0e00887029797 0x30ba5edc0fd1629)) (q (w 0xeb45a94c2f822a 0x2d1e0028b46875b 0x1a8a379c5290de5 0x27c462846a38722) (w 0x2e5e0e88b9696a7 0x1c0a50ec1f91439 0x187c5df47038406 0x28760028a1c977f))))) (q (q (q (q (w 0x1e2a551c1d71545 0x2fb2628c8d70372 0x845954bed907e 0x31ae1088b449657) (w 0x311a637c35f140d 0x2c1b580d302ae 0x2a960018aa481a7 0x311e45084190e75)) (q (w 0x86a647c4190e61 0xbda10dc2bf000a 0xf2c23a4c9185a2 0x325601082f89927) (w 0x2d4a64bc15716d5 0xae417d4b538426 0x72c3b94c998212 0x15fe2bf85209937))) (q (q (w 0x15962a486a90ac9 0x2daa64ecc0d0f41 0x27d2596c109165a 0x6aa4fac35d0bae) (w 0x8440f14c9f81fe 0x43c5d84ca1979e 0xb7c3024ca38212 0x329e04781ae994b)) (q (w 0x32a630282d505ed 0x2ec2655c35d0d0d 0x2fa40068cad8022 0x2fa613e82830406) (w 0x1c00680110d9d 0x302c2a64caf91ce 0x258c2cb89b09817 0x2d944524cb18012)))) (q (q (q (w 0x175c45a4cb3916e 0x114c2394cb59162 0x25ce4b98628996f 0x41c17b4cb9964a) (w 0x32f627b8a629977 0x239c47185d711d5 0x25d42eb8be691d7 0x1c00680110d9e)) (q (w 0x440f448eb91d6 0x32fe2958007001a 0x1c0a660c2130ac9 0x440f14cc3855a) (w 0x240c2eb88fe998b 0x1e2426c88c4998f 0x1e1c26c88c29993 0x33362eb882a9997))) (q (q (w 0x2982667c4190f45 0x11cc23b89b107a6 0x33462408b6494c3 0x9ea011c0231929) (w 0x8c42b24c958422 0x335608682f699a7 0x1a1a66bc21305e9 0x256c34346438c86)) (q (w 0x2dfc633495b8a16 0x182266cc55f16ff 0x6325bec60516fa 0x18120c6c511045e) (w 0x84c6054cdb8656 0xb9a66ec521168e 0xc9465f4cdf854e 0x32fa66dc60519b6))))))))) (q (q (q (q (q (q (q (q (w 0x1a1a670c315063e 0x2eea671c3850cf2 0x1d0a672c4610222 0x1c3ad800d0022) (w 0x1c3684ce78eb6 0x33a646e8011001a 0x33ae008800703c9 0x4400680070f91)) (q (w 0xabc17a4ced912a 0x16ac2d388ec99df 0x1dea679c22319e3 0x6844a08cf5827e) (w 0x210c2d1884099ef 0x154c3078cf299f3 0x33a267dc2890c0a 0x154c59d4cfd8b4e))) (q (q (w 0x1edc3078cfc99ff 0xa541448cfb0bce 0xa243db4cfb851e 0x34062d18ce88f6f) (w 0x340e296852f0b6d 0x34162df83390cb1 0x22da2f0c5e10c09 0x33d2683c89107c2)) (q (w 0xf845464cf582a2 0x342e2d5869a9a13 0x1c686c5ab11b1 0x33ec19583251a16) (w 0x342c686800c9a17 0x342e67d83250656 0xc946858d0d0021 0x9bc67f8cfb0656)))) (q (q (q (w 0xc941958cbf0636 0xcac19287b719f6 0x3943a9432b99f6 0xa3c1954cfb81ea) (w 0x4400389768657 0x73c00a4d0b801a 0x72c38a4d0d8d96 0x245aa4d0f839e)) (q (w 0x5443b44b558006 0x5043b84d118292 0x1e5407388369a27 0x6fc3964d158e92) (w 0x3400a4d178376 0x342e4658d0a9a33 0x3400880070d35 0x445f348d991b2))) (q (q (w 0x16b42d388989a37 0x88c68fc60f1a3b 0x169c47d4d218512 0x349668e82229a47) (w 0x17c2693c0f505d1 0x840d545f188b2 0xc0c0de83829a53 0xd04025823c9a57)) (q (w 0x16b44484d2d867e 0x17ae22c85ea9a5f 0x18a25e0c4271781 0x1c241a085c10972) (w 0x1bd225cc6810dd6 0xb1c15585df0ce2 0x14c429686028bbf 0x23f44a5885a8a63))))) (q (q (q (q (w 0x1bd655c894a8ce3 0x1de427b886b0949 0x32e255cc49b1152 0x33b265cc35f09b2) (w 0x1302197c327065e 0x1f40d04d3196da 0xaa269ac1511a67 0x136c34c46e38dc6)) (q (w 0x34e60ac89629a6f 0x34e40d64d3b97e2 0x137426d869e9a73 0x34de26e8d3689b7) (w 0x334a69ec5b918f1 0x10aa669c6bf0426 0x7ac1044d3f811e 0xa9c5e280191a5a))) (q (q (w 0x350633f867519be 0x258a104c0190411 0x1ac0c74d4382be 0x351e0ab89a29a8b) (w 0x16fa6a4c08f0359 0x2c8c6054bf597ea 0x353626f87789a97 0x29ea20ec41d161d)) (q (w 0x1c4c2164d4f82b2 0x120c24484d109ba 0xe0c5b48a070d16 0x35462d2888c885b) (w 0x181a6a9c5530c09 0x8346304d55895a 0x355e09f877898c3 0x22ba6acc5a31155)))) (q (q (q (w 0x35026adc88d0b3e 0x12c31c86650cd2 0x35762c18af29a83 0x1de46afc70518f9) (w 0x35466a888ac9ac3 0x7140db8d611149 0x35426b1c86b1152 0x358c3a94d658c2a)) (q (w 0x1a2c1c24d63837a 0x5441a0867f1acf 0x358c1aa861b1146 0x22c4153879f1aa2) (w 0x206442888371aca 0x29c00c8d409ad3 0x337c5e28341067e 0xe0c34586750cfe))) (q (q (w 0x351c3bc4d41854e 0x258c0e981cd0ea6 0x23c04980910e52 0x35b65f887529ad7) (w 0x22b25b3c0f716cd 0x15c42604d6f9ab2 0x34ec3bc45718c56 0x2e40e981cd0ea6)) (q (w 0x34ee6b581af035a 0x22342d285a91a81 0xd5413787cb10d2 0x21d46ad47cb9162) (w 0xd5445184d113d2 0x350430d8d509a83 0xc0c3a9895d114a 0x206442887cb1326)))))) (q (q (q (q (q (w 0xc0c6b689628f97 0x18f413d8cdf00be 0xd044da8683040a 0x6b406e813d0172) (w 0xa9c3e58d6b035e 0xd546b48d651162 0x1a0e41b881910a2 0xdf23e5c36f0f99)) (q (w 0xa246ad481985be 0x3506335823c9327 0x6923e5c36b0f95 0x264c3414d6592e2) (w 0x264e20d888c8d07 0x35a610280dd1369 0x22b26b6c0f10c65 0xa2c3944d718c2a))) (q (q (w 0xf3434b4d3b9a76 0x10422680a3002e 0x67c285862907ee 0x1c1c0c0817f0342) (w 0x19fc328863f0d92 0x4fc26f83410d0a 0xb3c3e6404186ba 0xfde2ea8a148147)) (q (w 0x287a226c269031d 0xb7409a8131003e 0x13e4289401f85ae 0x35d62698b849ae7) (w 0x22342d2860f1159 0x2592341c683116a 0x25960d581ad01ee 0x35de5b38bf11a71)))) (q (q (q (w 0x2594048815712c5 0x22924b2cbf11aee 0x18c5134be397c6 0x22941458c4880c7) (w 0x1a2c33f8a489893 0x264e4c988ae9aef 0x1f326bcc6811491 0x16b44464d7b86e2)) (q (w 0x17546ae86269afb 0x357645588af1aa6 0x1a0c6bfcd7d0ff1 0xc1c10382e48d07) (w 0x360637083b4840f 0x337a6b6c0ed1ad9 0xc941c549319262 0x361626886289b07))) (q (q (w 0x14526c3c5a1115d 0x144c2728d898946 0x144c27b8d889b17 0x4f406e81aa9b13) (w 0x18dc32f83c09b1b 0x197e4a783808c6f 0x22ac2d08b09115d 0x22b2584c5a7115a)) (q (w 0x16ac5844d8f8b4e 0x35ee1b68d7a9613 0x35526c8c5a10ff1 0x15c45d34d93865a) (w 0x22b445184d102a2 0x1a2c35a86150c2e 0x7141c1868d0e12 0x3656452883706aa))))) (q (q (q (q (w 0xd0c315856d1159 0x1a3433f87090c2a 0x2a140e88a950d16 0x2a8c3a989650ef2) (w 0xd5445288a309a2 0x2e0a542c617106e 0x22ca6b5c7531ad6 0x35fc6ca879f150a)) (q (w 0x14d41e04a85916a 0x189c2fc86d30ad2 0x122438489211a6e 0x2da4216868d0d1e) (w 0x10b60e28383140e 0x22945518d6b140d 0x34de341883706aa 0x1d4c63681d716d1))) (q (q (w 0x35326b5c8b3114a 0x1e7c4528d3712ca 0x22941aa88b1085a 0x35fc43488a7106e) (w 0x2a144588cb51ad6 0x22cc41b88b506aa 0x40c28e8c0a885b 0x16941098baf115a)) (q (w 0xbf4341888d13d2 0x35fc459830d0ea6 0x2ebc4f4451d885a 0x25966bf868301fe) (w 0x7141aa84d119c5 0x186c2908c0a950b 0x27a41098baf0206 0x22cc41b8a851146)))) (q (q (q (w 0x35fc34188a51162 0x2a144b2879e950b 0xbf418687530a3a 0x10b645a88b3085a) (w 0x2b9228ec5710685 0xc7c3e6496587c2 0x8ec19f4a85862a 0x1bcc0f682c7161e)) (q (w 0x18ac31483f50896 0x1a341e6867f0e12 0xd541c288050d16 0x56465041ed89a2) (w 0x357429989e8858f 0xe14542868d0e12 0x20dc45a83550502 0x1fe42d78683085a))) (q (q (w 0x1ec11b89d08897 0x35f42258d5a950b 0xb1c0d3444b90a2 0x35fc07f808f16ce) (w 0x1de43a987290642 0x7440eb81d90f3e 0x21ac216844b038a 0xb1e45288510d06)) (q (w 0x5444a08a850685 0x112e62488ae885b 0x112a542c0f912c5 0x1fd2225c7f917c6) (w 0x1fd64d385e107b2 0x179c2b083d90c0d 0x8d456c49a796b6 0x363c30782c695b3))))))) (q (q (q (q (q (q (w 0x16b43fc42c78896 0x156425786088897 0xb5c17a44af8642 0x161c2cb4be385a2) (w 0x10b4150879f05f6 0x1a0c10988370972 0x1a2c33f89110d1a 0x186c4588cb51146)) (q (w 0x354445988b50c2a 0x22d41aa89e916b2 0x35f43fc8851106e 0x12e60428940885b) (w 0x228c3ef8d890ef1 0x19fc43588a90c36 0x22c434687090d6a 0x10b45ac868b0c2a))) (q (q (w 0x20dc42888b5058e 0x3126307842d9aa2 0xbec116825f0145 0x35641098baf13a2) (w 0x250448d807b01ba 0x22b434188371222 0x16d416a86308147 0xbf417a8c7919a6)) (q (w 0x84c1c2838706a2 0x84c354897f0d7e 0x1a2c3068d590a42 0x22a462488ad0146) (w 0x10b4163868310d6 0x22aa051c8511146 0x28c3cf85a319ba 0x10b43068c49115a)))) (q (q (q (w 0x28e21686110d06 0x28c3fc8c491b1d 0x22ac4e186be8147 0x1834290859b0b46) (w 0x28c62488ad085a 0x2c243fc42c78d06 0x28e051842d058e 0x1e7a163c20b18f1)) (q (w 0x28c2258d631a76 0x28e6ad888d10a2 0xbca216c1cd0ef1 0x7e16881f9003e) (w 0xbce268892d1a69 0xfec021825d0001 0xd0c31580df01c6 0x19043848a9b0302))) (q (q (w 0x1b34362865d0ca6 0x2b3a000c13f06ba 0x37e18d85530512 0x227a071c5d70f15) (w 0xe0a225c8fb0b4a 0x169444e49c3860a 0x169442d4b0991f2 0x18d2669c84f1893)) (q (w 0x16b44504ce3884e 0x242426888c49a6f 0xd9c1b486a09a77 0x170621385c09a9b) (w 0x1b426acc07f113d 0x255a6adc69b0b46 0x16b43934d5d80f6 0x16b43bb471d8e3a))))) (q (q (q (q (w 0x272a6bfc2231ad7 0x169c3d549cb8c2a 0x365e2d382229b2b 0x263e07a898f15a1) (w 0x23fa02ac055032d 0x169443e4197882e 0x1dda6cdc8671b33 0xa2c1114d9d86be)) (q (w 0x368630a89d49b3f 0x226a6d1c5ad0445 0x1cda6d2c5a50b36 0x225a6d3c89d0832) (w 0x88c6d4c5ad0b56 0x36b62ad854a9b57 0x30e26d7c47b113d 0x1aba61cc50b09a2))) (q (q (w 0x168444d4db189a2 0x36d61118db38b5a 0x1d1a6dbc5a10ec1 0x1d2a5ceca29173a) (w 0x1d7a52aca2914aa 0x36ee3a88db98b4a 0x2c2a6dec5ad0ea1 0x227426885a70b56)) (q (w 0x228443287c7111e 0x1b426dfc2230b5a 0x346754dc18b4a 0x16843c24ceb8406) (w 0x37164c48b649b87 0x226a68dc8e31a35 0x16b468e85a10b12 0x371e0f182f48b13)))) (q (q (q (w 0x1caa6e4c5ad0f91 0x1eca6e5c73b09a2 0xd7c4814c5d98ba 0x5044604dcd8f0a) (w 0x9c41a24dcf8f0a 0x24446b34dd185d6 0x374e2d688349acf 0x375644781490eed)) (q (w 0x2e9a6ebc20f18f1 0x5446b3894104e6 0x14942fb4dd986aa 0x13445654ddb8a52) (w 0x37762a986089597 0x377e45180f51035 0x37861ce83970a8d 0x20024c1c9831a4d))) (q (q (w 0x2b1c3594d278e12 0x350e0b18d42958f 0x346600380111a31 0x378e001800502f5) (w 0x6426f2c151101d 0x35c0c84de780ea 0x79c6e344eb89d6 0x8a611482f89b8f)) (q (w 0xe7400483970455 0x37ae20984da9bd3 0x205a6f6c0fd0f91 0x76438b4def8b5a) (w 0x65c44e4df183a2 0x37ce07c8688832f 0x69e07e808b034d 0x37d61b4836717f5)))))) (q (q (q (q (q (w 0x161644c85851135 0x37de40b8305113d 0x3400380110d95 0x2a9e0ac8aa69bf3) (w 0x3400380110d81 0x37f60e887769bf7 0x37fe15384270b85 0x380647e84d1117d)) (q (w 0x9b61bb826d0321 0x354a2c4c58915e5 0x55431c4e038bca 0x38162c78af282ab) (w 0x552114c2290271 0x16ac42c415382a6 0x381e2f2860482ab 0x1a8c4f783bb01dd))) (q (q (w 0x12fc26184cd099e 0x6e43b940ef884e 0x38260b187c093df 0x255212fc25f19d5) (w 0x34d43934e0b865a 0x6e467b4e0d8f3a 0x223c3d0877b010a 0x70c38b4e0f9072)) (q (w 0x296c4624e118372 0x212447d89090f12 0x38565978e0e9c27 0x1b7a628cc510f65) (w 0x4dc65d4e1786da 0x2cfc38c4137820e 0x2143ca4b3f9c22 0x38543b84e19906a)))) (q (q (q (w 0x33b270dccf71c2b 0x6d43be4e1d8b5a 0x355e6ab88369c3f 0x33f2710c2951759) (w 0x18f46e84e2386de 0x18f632b86590d02 0x23426e8c5a10d81 0x70c1794e258b42)) (q (w 0x29422385de85e7 0x1bfc59287df0c52 0x1a044dc870902fe 0x6d459786570c9e) (w 0x1d2a052c35d00fa 0x1cfa223c1c5037e 0x1cfa2efc1c503ae 0x1d443aa87490972))) (q (q (w 0x3400387d09c4f 0x6e439e4e298022 0x72c3b44e2b837e 0x37ea715ce2b0e7e) (w 0x123444f4dfb91c2 0x246420b8e2d8ea2 0x38a645d8e289233 0x12e4717c48d1091)) (q (w 0x389e60f8e2d1c4e 0x106439c848d0e29 0x1ca2718c50b1c5a 0x3462719c75303aa) (w 0x75438b4e358e5e 0x2282687cd0f0e7a 0x12344844e3789a2 0x386470a4e398ece))))) (q (q (q (q (w 0x38bc3a44e158f2a 0x142c2688c469c5f 0x22843e380009c77 0x1b3432e84b90eee) (w 0x38c42688e388003 0xa3414c8dfa9c7b 0x38f671e8e3a9c7f 0x3872720c2991b65)) (q (w 0x34cc3cf4e43851e 0xadc5bf4d338e52 0xc5c0fc82250462 0x141c48c850a856f) (w 0x70c0ea873e9233 0x1c640df87149c8b 0x36fc4f44e459c8a 0x36fe23e875c93d3))) (q (q (w 0x391e3b081cb0f09 0x161645085850c55 0x22d44598cb50c51 0x65422f80d89167) (w 0x24b448d445f831e 0xdac676492d89a2 0x392e30d8d1c9c93 0x23f2726cbc30e05)) (q (w 0x38a2727c5a70c36 0x223a728c36f06d6 0x16b4496c835125a 0x6fc7258e539a6e) (w 0x183472ac0e708fa 0x39563088e549caf 0x39665b289891235 0x16b441a888f113a)))) (q (q (q (w 0x39c23e81bf1caa 0x395e30c8e559cae 0x23c272dc61f1ca9 0x23d43ec88770152) (w 0x380435740a9917a 0x169c30e88bf11f2 0x23046d888fe9cbb 0x39726d8c5a11206)) (q (w 0x11f40df8e571cb6 0x39543098e5501ce 0x11dc0158b9e9cab 0x2145ee4e5785f2) (w 0x35c272dc1a3033e 0x12e432b89b918b2 0x20dc446815109a2 0x158262cc8a3116a))) (q (q (w 0xc6c57c8605093a 0x385448d8e0e8ac3 0x2a326b8c6cd0cba 0x38a43f58bed09a2) (w 0x27ec6b88918951b 0x6747074d718a0e 0x1b0c32e86b51c36 0x27ec6b889190d9a)) (q (w 0xf84546419d8a0e 0x2a367148ced19d2 0x372c4638c1f1871 0x384a61cce311c7a) (w 0x244434086c31562 0x2ac628389fb0cae 0x3854707815112d9 0x141c4fd8ab11c4e)))))))) (q (q (q (q (q (q (q (w 0x25b26b8c1bf023a 0x32bc2688151091a 0x6fc71487eb17da 0x11361b7844c9b97) (w 0x24be040892f1871 0x24b64508e2d1259 0xbdc06e8e138b5a 0x17442c98af89c4f)) (q (w 0x15042e945938b8e 0x17fc2a34e3d8c0a 0x150c63345ff88e2 0x38f42e285ff08de) (w 0x17162c982f706f6 0x17fe178846f0a99 0x17fc17c854308ed 0x173c2e48af90c0a))) (q (q (w 0x389a2a1c5930b8a 0x15922c9c1bf023a 0x374178892f0532 0x662178c1bf023a) (w 0x2037c36f00de 0x386c70a8e0f00fa 0x67455889190726 0x1c0c147806f13f6)) (q (w 0x12dc1d9845b08ae 0x11dc23989ad0786 0x173c2e887ff05e2 0x150c2c982b10572) (w 0x185c62c811d0a0e 0x630a81bf1caa 0xa3c037c28d146d 0xc4430b84211b96)))) (q (q (q (w 0x2a320cec0010636 0x6fc08e892f051a 0x12dc22c85d285e3 0x11dc23983c30a8a) (w 0x474283819d05f6 0x3740df8e5518b2 0x4188831b05e2 0x1c0a0cec6170c2a)) (q (w 0x15942a4852d051e 0xc6c0ce85cf05da 0x1582000c0010622 0xac42e48e4d051e) (w 0x9bc2f9831b159e 0x6fc72a861718b2 0x37472b419d8002 0x2b3c15885d105e2))) (q (q (w 0x395430b8c5904de 0x6740008615037e 0x372c06c844c85db 0x297c21084311ae2) (w 0xbec53a80051bc6 0x395462c811d04de 0xbc406e8001037e 0x18540ce82ed0622)) (q (w 0x1bdc037445b8c2e 0x12dc1d983af0e06 0x11dc2398b9f078a 0xbc406e845b0ba2) (w 0x40ce82ed0622 0x316408e85070c2a 0x60df8e550c2e 0x41498295146d))))) (q (q (q (q (w 0x212c0a888c68003 0x67613789f280df 0x1f439581510e41 0x7a2176c1a3033e) (w 0x2178c10d022a 0x11e472940018c32 0x6fc6d9855318ce 0xc6c1378acf0c36)) (q (w 0x2bb222dc0dd1a3a 0x2ec15f856185a2 0x384a22dc00108b6 0x6fc06e845b0c36) (w 0xdbc3f7445b823a 0x116e22d8d1c8b27 0xbda2e2c5ab122d 0x39322b0c31b0ac2))) (q (q (w 0xbdc2f985611502 0x32a45bf45618636 0x383444745c98636 0x1b3432e85ad106a) (w 0x15840df811d1872 0x347414c861b08b6 0x2314179873888b7 0x36ca2b0c8491212)) (q (w 0x7e46eb445b88b6 0x243c14a845a8b9f 0xc5c000826f0b9e 0x187468e400188b6) (w 0x3362000c00108b7 0x33122ffc31703f2 0x1bde0068203000e 0x223a000cd1f0001)))) (q (q (q (w 0x67c0428e1902a2 0xf4c25b47ef8346 0x2c623ffc47308ee 0x32dc2f6491984de) (w 0xc6c2a145ed9486 0x60008c5e8a87 0x37ea497c5d50c61 0xdea521c7ed06de)) (q (w 0x1c52fc01103c6 0xdbc00682030e06 0x11bc5434a758fda 0x29d438a4a878052) (w 0x2a3657681c31c22 0xa4c673836b1c55 0x2ac61c582670e2a 0x384439787ed1a31))) (q (q (w 0xa643994c598386 0x210c47e88bf05e6 0x18542d389f30c2e 0x9ac14e4cb784de) (w 0x2dfc16f8aec998b 0x36da66cc5531aa6 0x355c6994d198002 0x197406e8e5a9a67)) (q (w 0x142c16886cd05ee 0x29d413389fb06fa 0x34644f8850715da 0x32dc2e7861b19b2) (w 0x2bb453a8dc29ae3 0x336468c8d710372 0x35c665b85cf13e2 0x1d5417982990e29)))))) (q (q (q (q (q (w 0x256a6e5c7490ece 0x1fac68d835109a2 0x1fb41c5836f1ca2 0x378e0408e1a9baf) (w 0x378a707c1411071 0x27ec28586cd0cba 0x173c28385611bae 0x32dc30d8dcb1ae2)) (q (w 0xdbc1c545618002 0xa642b08e1118b2 0x32dc2e780011b96 0x375c65745618c36) (w 0x36c44594dcb8fda 0xbdc65d870901ba 0xdf428582d10d8a 0xd441338dcb13f6))) (q (q (w 0x46db85070716 0x290e2d08a429b63 0x36c40dc838b1b86 0x186c6b885611b6e) (w 0x158665b85cf0002 0xe2a6b8c5a70ebd 0x370e3f68db19c46 0x23ec39989f50f05)) (q (w 0x169c727884311f2 0x35c414c8cd91b86 0x32dc2e780010c42 0x29d41c549f58ac2) (w 0x27d44f94cb793e2 0x2a2a2b0c26f0ac2 0x154c63340f981f2 0x32ec2e8847293eb)))) (q (q (q (w 0x11ec6914a8b820e 0x18546b88a8b1b1e 0x158423c89f50002 0x34d4693865698cf) (w 0xf5a66cc4d10386 0x32bc23d87cb020e 0x1fb41c58c7906de 0x4fc05243d788f2)) (q (w 0x212439c8789118a 0x32d466c40a59212 0x228c43488a7106e 0x102434c729116a) (w 0x20d443288930f8e 0x32ec15088a10eee 0x120c244847b10d2 0x27ec59f85ad014a))) (q (q (w 0x186c6de829907ae 0x428382e30ace 0x158423c89f50b5e 0x35c2453cc670b9e) (w 0x4da65ac8a70002 0x2d0c239803b085e 0x27f209bc1071696 0x355c41b86570d02)) (q (w 0x34cc4568779116a 0x2cfc09b8d2308f6 0x188465a82991b86 0x319c2e788a70a42) (w 0x4de2b0847913ea 0x290c1c5442f9a32 0x2062453c6150b9e 0x11e43038aed04ce))))) (q (q (q (q (w 0x158409b842f114e 0x361c2d68dae9033 0x99c1be82d11976 0x27aa453c8a70716) (w 0x32ec239813508aa 0x206445349eb820e 0x10be09b8561085e 0x4de21781370339)) (q (w 0x10be00085ab0eb9 0x2be423c84a113d1 0x2a341478e4d05aa 0x185430d85ff159e) (w 0x32da2b0c9f10be6 0x17fe3f68b7f0462 0x17be4f885ef18f1 0x18542f781f91639))) (q (q (w 0x4137842f0ac2 0xdac5764561826e 0x10439e8a8119ce 0x2ac41498acf0542) (w 0x1d043a687490ece 0x2b3a020c0990eb2 0xa3453a837d05a2 0x15840208aed0526)) (q (w 0x4dc000826f13e2 0x31641eb8dca8083 0x2661c5836f052a 0x23d439882f31179) (w 0x89a179c5ab1082 0x11cc17c802b0186 0x21a40838cbb08ea 0x11e4241848908f6)))) (q (q (q (w 0x2644fd80a505e6 0xb8c2d786150c36 0x10bc2b3850704de 0x9bc48781370082) (w 0x86c63c4041826e 0xa644874099959e 0x33c409b826f0082 0x36da020cc5f026e)) (q (w 0xc6418b8ce7051e 0x600080410622 0x10654d891b0ef5 0x622d8d1f0001) (w 0x4de10782310a91 0x365210dc77f1bf1 0x178c25942f38c3a 0x27d46a985430dc2))) (q (q (w 0xecc3ff43d78c2a 0xbdc15885d10e06 0x36c21d9c28f0226 0x10be30a8295103e) (w 0xd0c12b83fb0839 0x5240c0862b0846 0x1ad4384835d170a 0x1ccc45f86530c82)) (q (w 0x23f443d88db0f06 0x1b3436186c51086 0x27ec28585a71afa 0x185c2d7842f1a1e) (w 0x185414a83b318da 0xece28383d70002 0x33c21ebc29519f9 0x1aba1d9c6150766))))))) (q (q (q (q (q (q (w 0x34634872f03aa 0x3740898dc70f96 0x339c10187eb09a2 0xdbc72882f717ce) (w 0x325c40f838b057e 0x15ec5bc441d8a0e 0x44c25983d31496 0x154c6a985c908b2)) (q (w 0x1f7c447442f93ea 0x20d444e87771142 0x190435a87090b5a 0x38c436686c30d8a) (w 0xa5420e89fb1a1e 0xecc217861b168e 0xece68e85070002 0x10762d585ad0151))) (q (q (w 0x22ba1d9c3b31b51 0x92a217c76108fa 0x2c2c46044599482 0x168443f87e111fe) (w 0xecc51b45438b5a 0x150e2a18d868767 0x6bc0ac80231b8d 0x44c4d885618356)) (q (w 0x43c6e345c9992e 0x6722b0cabf0ac2 0x178e1d982990c2a 0x2f3a2f7c0871779) (w 0x1823a0cdc7042e 0x43c58a4061810e 0x325c6a78dd08e9b 0x41d9874d0532)))) (q (q (q (w 0x17bc0308b5e8eb3 0xe9c1d78dc70b32 0x44c2ac85410966 0x32445e986070c0a) (w 0x11641688be305be 0x2bb4146829906fa 0x391a030cb2d0e9a 0x169c2a144598b42)) (q (w 0x141c4fd8c6d08b2 0x44c2998dd10bde 0xdf41688c9117a6 0x1d341c5828d0532) (w 0x178c3ac8061165a 0x9bc28380010766 0xece1128cb680c3 0x8a609c82290075))) (q (q (w 0x12c457683b312f5 0x26b41d183a70452 0xbe40118dc70562 0x6bc02c8abf05ee) (w 0x4d2114c0ff0356 0xb4c1d183a70962 0x8c6e385c9057e 0x6ac0d7805905ee)) (q (w 0xece2ff8c9701fe 0xecc1c5801f12f5 0x3722114c0ff0452 0x6ac0d78059165a) (w 0x18407f822917b6 0x3472000c0010a0e 0x16404b40618c2a 0xece0b48b6a8453))))) (q (q (q (q (w 0x30e222cc7df1189 0x5640d544b18d86 0x15061888e428967 0x8a40d74543862e) (w 0x2114c1130356 0x38a2000cdb30a86 0xd2c0d8459999a2 0xd2e10b8b2305f6)) (q (w 0x3392000c45b0001 0xa4c71f445b8202 0x178e0078cb08b93 0x34a2ffc3151951) (w 0xca40c640d383fa 0x37e2af80de831b 0x7a3acc527161d 0xc6c5bf401f85ae))) (q (q (w 0x178e00985e28fff 0x2af237ac3550de9 0x5ac4d6481983a2 0x44c5dc81ab0696) (w 0x2cac0128b908697 0x229e1328cea90d3 0x2493c149124d 0x7543a4497b8c1e)) (q (w 0x25ec0ce49e98e42 0xa3c1b683d6833b 0xa3c67e43d78716 0x183c1eb83170622) (w 0x6000819d07af 0x16459680231359 0x67608981ab035e 0xcfa4bdc5a91121)))) (q (q (q (w 0x1bac2b749f584b2 0x44fb456f9372 0x9bc30789f893ef 0x186c64e87949483) (w 0x1da450b87ab0c3a 0x24ac4634a438f66 0x175c03e87671c9e 0x2d94447492b9876)) (q (w 0xbb61768659130e 0x1d542138b030ecd 0xbb40738d150e7a 0x16b468e861d0c36) (w 0xbb62d38a431256 0xbb4495c5ad1139 0x3194606875485db 0x169c3af861d0c36))) (q (q (w 0x1cf43b187670bae 0x22ca176c2ed0902 0xd7432b84d90e12 0x186c41b8d331146) (w 0x1de42d388ad0c3a 0xbb441bc8b50f3e 0x1e5452d87a085db 0x233a459c6190c2e)) (q (w 0x469748b58c1e 0x1d06596874094b7 0x389253ac13d160d 0x353c4bb4a8d8002) (w 0x2af61888c409563 0x2afe14a828f1a16 0x207c45b8c0d0ef9 0x99c4fb8d0b0c36)))))) (q (q (q (q (q (w 0xa5446b85d70716 0x150c0008abf1076 0x235445288d3151a 0x2bbc25a49f78002) (w 0x2a3662584b58a2a 0x6ba55fc5a111fd 0x2b3e07f89c90136 0x1dc257cc81f1519)) (q (w 0x1722583c83909b2 0x136410d4b0f8b42 0x6ac09e815b097e 0x1aac35a8cd101ba) (w 0x1f3453784270df2 0x339c4758caf1c52 0xbf41888d1b0fd6 0x33446c684be9697))) (q (q (w 0x1a1c38386ab0d6a 0x38a43e684d9084e 0x346c3f58ce7195e 0xd441b283610436) (w 0xea5a5cb4b0716 0x27240d7801d159e 0x2b3e14a80ff12b2 0xa54147861f1695)) (q (w 0x15041c54b4b959e 0x38725afcdb3052a 0x1dda5bfc267052a 0x2be45bf4b91981a) (w 0x27dc6d98b5f159e 0x2d7e1478cec95f3 0x150e57c85431b65 0x12d41ec861b1531)))) (q (q (q (w 0xdf410085150a26 0x2b3c1c582671916 0xa545a585430a82 0x1c5a2a0c9f71b66) (w 0x6d459745438376 0x1cec463878b00fa 0x2a7439f49f78f66 0x1ecc0d9878a953b)) (q (w 0x1eb40d98784959f 0xd8c1b08cae95f3 0x144c2728c7c9697 0x1da40e382ec96ff) (w 0x150439f871918f6 0x150a5decdb3052a 0xbb42a1ca9d0366 0x2ef65de82ed8a82))) (q (q (w 0x144c35584e90b31 0xbb40738a6f0df2 0x1f344758caf19ce 0xa3c63f8d0b1a36) (w 0xe2c14c82fd0622 0x36cc14a85410002 0x1ebc63d8a4285db 0xa3c72445998f3e)) (q (w 0x23ac5de889e91d7 0x36cc14a82ed0532 0xd8467642ed8b5a 0xc641c58267052a) (w 0x20d45c8888e91d7 0x37144634a438bae 0x1de24fbca4313ee 0x20de3948837036a))))) (q (q (q (q (w 0x11e406e8e4b13ed 0x7c081803b0276 0x23ac1be82dd12b2 0x20dc00082671122) (w 0x16b42d3838b0b32 0xbb418c8299052a 0x16b444e85411b66 0x15063f68cec803f)) (q (w 0x99c2a0801f113d 0x16b417683190716 0x297a00fcdb3052a 0x80c7268007001a) (w 0x27c42f98361056e 0x1ffa15bc2670636 0x1812176c1f90462 0xc6c16882df01be))) (q (q (w 0x1ffc2a9809881bf 0xadc1768db301be 0x9bc00f831b15da 0x2d941de88bc803f) (w 0x246400f409988d2 0x302a00fc01f07ae 0x12043af42b783c6 0x18400f43d7915a)) (q (w 0x1e040a488bc803f 0x15064bd88cc80c3 0x243447785a91135 0x1ffe1438bac8b33) (w 0x20de45584810eb9 0x23d2456ccc10445 0x23c2475c8fd0b46 0x228247cc8f90b46)))) (q (q (q (w 0x16a439849198b52 0x246447a497b80fe 0x27de188838a9233 0x33042958cbf0712) (w 0x1e8a1c4c27d0506 0x290e59f872d1c3e 0x88c1c4c3890b31 0xa241114a5f803e)) (q (w 0x7e00f8a5f167f 0x1e0a52fc4d10a15 0x22fa5c8c7810b46 0x1d825dec8bd0b46) (w 0x6cc3be4af995f2 0xe5c1d38ae697a7 0x2b9e20d8730874f 0x1df25f3c4d11179))) (q (q (w 0x7e41634c1d983a 0x30ee2d08222858f 0xd02620c3170b9d 0x2caa62fc35d027e) (w 0x305e02c8005182e 0x11dc2a285f10ba5 0x10e46078af10572 0x6bc02c8c1718ee)) (q (w 0x151623081130356 0x17c6481859f1141 0x36d260bc36b161d 0x2d1c11443898712) (w 0xc6424d89ea8453 0x203400088d68633 0x3196188881e901b 0x32ba633c5ab11b1)))))))))) (q (q (q (q (q (q (w 0xa541478b4b13ee 0x296e52d822293ef 0xd2a5a5c4d91955 0x8a21a5c61d0a42) (w 0x33f2114c34b0532 0xa5430e828f157a 0x68432a8b4a8697 0x2f7441a87770a86)) (q (w 0x223c450889d0f3a 0x2042d68d1d0c36 0xd2c52d83190532 0xe2400f8dab0452) (w 0xa3c6328e1c8697 0xd2e1c482950696 0x186c27184e51b01 0xb8c14c80a489c7))) (q (q (w 0x144c27184cb13ee 0x446a88e7110e 0x319465740a58712 0xd2c3d880a5051e) (w 0x36ac14a82290446 0x2cba052c389003e 0x20e43b8872100fa 0x29430a8cf280fb)) (q (w 0xd746838d308453 0x22dc4fd89ed0476 0x20343d1877d119e 0x611180011076) (w 0x34c431f83e11c19 0x22cc68884d90d0a 0x1eac3d0823b06ba 0x8ee3ca87690f66)))) (q (q (q (w 0x195c4dc87e71069 0x20e43b8884300fa 0x1a54337407d9096 0xfec16582ab0552) (w 0x32431586290472 0x13641a1818102fe 0x1e0c3af835d18be 0x1dea064c5a711fa)) (q (w 0x32446388bf13fa 0x193c340870919ea 0x1f603e8cf70cae 0xa3c63b8cbf1645) (w 0xc442a2815700b2 0x44c0ce81ab035e 0x8ea064c29508c2 0x1da439f8719038e))) (q (q (w 0x5fc2a1807c82ff 0x418c82990102 0x18542dc85af05c6 0x33f2000c6170446) (w 0x324000828f18ca 0x8a430c82950446 0xe2400f80a50c2a 0x7e2d288968003)) (q (w 0x320c44c407d8b46 0x29630e807d80fa 0x61c482890001 0x2a743b481c70e31) (w 0x11ec46840c98a86 0xe220bfc901115e 0x33520cec0011a42 0xe6c1d34229856a))))) (q (q (q (q (w 0x300c5ea42398746 0xaae15c8cd48477 0x1e5a165c10d1355 0x1c8a18cc4470bbe) (w 0x764612434b83aa 0x75c3a143899802 0x20bc0eb8748874f 0x3fc1c481ae89cb)) (q (w 0x15160838c768a87 0x177e268880b1b09 0x195617d80c31689 0x6e43b9815f1c11) (w 0x2a1234acc090f2e 0x3fc6f947e7820e 0x59c0ad86ca9017 0x22ce1a5874a901b))) (q (q (w 0x4c24d5cc9f14f6 0x202c0d549ed819e 0x1d2a405c7430d12 0x6bc3b980ff0396) (w 0x1e5a4fbc05902b2 0x11cc05149ef93de 0x26b24fec47908f6 0x1d0a4d6c1690b2e)) (q (w 0x1cf252dc0b90fce 0x1a8a542c15901fe 0x111626084bf088a 0x1cfc717891b183d) (w 0x1d0a351c0dd020e 0x16cc53345458a8a 0x7d408e833a8b67 0x8e42a28dc703e2)))) (q (q (q (w 0x7143b4423988c2 0x1e724f7c9ef03a2 0x1ea2533c84f038a 0x202a54ec859038a) (w 0x287c098480b83ae 0x7143444a1f826a 0x27bc34a815f157b 0x2af655e87c09647)) (q (w 0xe9e3e08543074d 0x25122a1c037013d 0x4bc19d4b2f8122 0xbec062820b05b2) (w 0xae421c82ab15e2 0xef444e42ab821a 0xef62d587fa8573 0x10fc1d5844f1925))) (q (q (w 0x21642d1885a8ff7 0x22f42d4888e97bb 0x168c2d488989813 0x7e00f88ec98cb) (w 0x11942de853d11d9 0x1b1435587130ade 0x175c213850b0d86 0x35bc47588f909a2)) (q (w 0x15be23d8d6e8a7b 0x1344616453d8a7a 0x22f2476c8eb11f2 0xae447843bd877a) (w 0x1a8a15ccb6508d2 0x1fec5cf46a38226 0x44c6ec87a88ff7 0x88c307822711ea)))))) (q (q (w 0x1ea62d588591082 0x22743e3815101dd 0x2a2077c5a9106a 0x274c07980ef191e) (w 0x376c15c80dd135e 0x1b1c35586b51242 0x28c23d8e3b0d86 0x68a01fc567007e)) (q (w 0x1b34496865d12f6 0x38b2054ce3b13a6 0x41c05489170b52 0xfc59787fb01ba) (w 0x36ac03e860f0516 0x2942cc8507033a 0x3f8016 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138555109679287),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,14564114486),(15,15705358438),(17,101167351849095),(22,100067235717174),(25,7969898747490334834823),(31,2765621836168703635225592173868009466802954272),(32,86446239585456102966550550),(42,66497856824778177679360139),(43,111611974123661),(48,8486484144393913065499),(49,70729650663315482233585806),(52,114857140314784724117061689),(55,9298140900131283918875),(62,1917158),(64,86871082655759),(76,846820508149126327687409426454),(81,117660630597718),(82,1884347),(84,23021416393462341562045533164307657105418465050646),(94,116009685147786),(99,69289822828910869351608530264234631194),(100,711654513233231905),(104,64383048328715367900954771),(105,7121258451406152687760),(111,9187564022333110149301),(113,9297861641219789971484),(124,828762948898070675),(145,16107618358),(155,127008761110697),(162,131954281029696),(169,122407096840672632358789126),(170,126456722620463),(186,981886983952629915),(187,125903880405126),(191,9150666047630171045977),(198,1013428676367556761),(203,133057014022241),(206,16644579511),(211,716157013416091783),(239,11289668611578937106450),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(246,1393959929388056814236432653625227009948246048),(247,15436529718),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(257,107214464712872),(259,11437526291494759424041),(260,10847144907794660253719),(268,819750800968704134),(269,810742502202245148),(270,8486322025257252274310),(273,1425454),(275,599232499111764944048062873734),(276,968376736571383955),(277,8523413684433464967302),(281,900821639964467334),(284,614085967264411779022424457350),(285,58639580760881554332467339),(286,10994736874783114616842),(289,6862977020473640075402),(293,837765199746654346),(294,1053944579064430763),(295,1053937981860438154),(296,1053944578930204810),(297,1053944579064422538),(303,125356406562984),(310,5111711971772919562686222809907348),(340,13429734148749316948012),(341,614091709662054948512950599827),(347,69823804974943134240817286),(349,837771247530205330),(350,56826413423925238221193362),(351,1089973376486105234),(352,1089973376620322962),(354,114852565094406981989965883),(355,8929061902373466005673),(357,986407080079843475),(358,126034796609696959604080660),(374,9298280542510689738921),(375,8486475169636828831894),(376,1022435325195247754),(377,102814940782622),(391,100067235995702),(396,864778000075071521),(405,139104932995265),(407,1121498023584800846),(410,1116998273120780440),(411,9150454358654328406168),(412,3449203),(421,7084198295981418356761),(444,1135012671898730652),(445,1121502422369714342),(452,58034896418080613427060769),(454,80273610948675),(455,13356465085861937627178),(463,13651153631026661310546),(464,14499591248083033849922),(467,3894675782851870500935372248981537),(470,9298280542513911234761),(473,120408805466259),(478,126458468352090),(480,194620672491619),(484,117661167575174),(485,126457260597382),(490,8597218685024632193218),(491,8634040080387332194393),(498,12175328513094859710474),(507,1693488165703065656),(511,1135037413930541228),(526,41875590779867242140303082551891058720),(532,9187505488733838868674),(533,102815008792718),(534,7895909072372920229905),(535,8855401009271242760281),(541,1089990970954121427),(542,119861331779735),(543,1089990970819895442),(544,1089990970954113170),(546,470970237928200221631537325737655631298570),(547,864774697848676383),(549,16644915320),(550,869289846375661716),(556,63145348291007673556275872826944610333),(557,968361341193633816),(558,76171514204262965718819000),(559,56826155056903920744022156),(562,12618090910408166268998),(566,133055739748507),(585,837765199746654363),(593,9187505493132019597506),(594,8412728726838417309849),(595,9187505488733100589209),(597,123157517303862),(599,1121523314298642585),(600,1020138763848355997006137401376),(601,87421711728779),(602,1117016417008943256),(604,86441553765684210439553055),(610,136904835448911),(621,123315045737123898500644930),(624,2028478672963555933725056765018140),(625,623994626103886146435678953666),(626,7084387477404552478753),(629,8080633257327412322444),(633,8412728729037172129949),(640,1135030266232520860),(641,170978420654112),(642,1135028616763613340),(644,132506990485703),(647,123709823836313),(653,118211795427475),(654,63145348290970494991996903881989120026),(655,15705358563),(656,16242262243),(664,16711983320),(670,5111766453829881984454318835327008),(672,15436873824),(673,905307647472943244),(674,64986514970218716728049688),(680,13282160193960348811304),(683,1085494518957400233),(688,73449401707052269091135626),(689,9150670557827942875336),(690,9150666051479267508390),(695,8634112172066230509657),(696,7708172341677700124820318760296474),(700,34760011924706101771681818),(703,16242204843),(706,114857251103395480815124540),(707,1058442130840871051),(708,1139547611097522223),(710,1121529912375042229),(713,8412584596254762442891),(714,1135039063399415980),(715,824246153117778006),(716,1966310),(728,4612231017211802386520),(729,4464621020978478514208),(736,13651113095329869389874),(738,9150621011629736402991),(740,106114952863856),(742,134704335896755),(743,8929264565456276480169),(748,13872496542212319518776),(751,37783211944481459865616416),(752,1139547611231748280),(753,107214665932886),(756,1121523865061089449),(757,1135043461982863577),(758,9150688575523980214422),(759,120407194738827),(760,16913399932),(767,1121523862846480534),(768,131957033476281),(773,1031448022679232632),(793,14351864145614343323654),(794,13651153631026661179442),(795,262474119626695491017844785186),(796,14942159955973048975366),(797,15089733908562725388294),(798,86742604520875811462660118),(799,3514655),(800,3547451),(801,13688047119174080364604),(802,599232499111764944048062873743),(803,3219733),(804,14020088509751536091179),(805,3449113),(806,68917073748282960992985282),(807,3416349),(808,3514653),(809,3547421),(810,8929174493463661822102),(813,1121530462063755417),(814,3547423),(815,2398346977999235465258),(816,3186983),(817,819684821075894287),(819,2150183021712667094620374800023562),(821,3350827),(822,26599578080260235488075790),(824,96723363782131356625494072),(825,3285347),(826,3383607),(828,3121473),(830,3547447),(831,3383611),(832,3416379),(833,117660227911766),(835,14020088512500852293692),(836,711649014735487006),(841,3547457),(842,58035339121917383789772833),(843,2028448957264014187361744988487686),(844,14942313105852063088706),(845,1035908187906162790),(846,1089951383434608754),(847,15052993570294320398402),(848,819754099772031030),(849,389324238247520598628920235367629267927064),(850,3187019),(851,2711851),(852,127008761258150),(853,3383639),(855,284755528881373903497283764246),(856,3514711),(858,3383643),(859,2842911),(861,3514715),(863,1044962122311065775),(864,1080944184179867760),(868,3514721),(869,702641815480746012),(871,1116972981198831736),(872,1053922586415644778),(877,3383659),(878,616566986015765833424005963970),(879,106115490029721),(880,1135039612953878729),(881,14905473674646081077292),(883,136355079839911),(884,87421711728787),(885,3416435),(886,3039547),(889,297140974714950986839901093940),(890,4612172457769041354808),(891,1026919682631073959),(894,36574286124867380446691360),(895,11585118278274758623261),(897,1026919683100868776),(898,15101173917),(900,3416445),(901,1843293),(902,120958493655094),(905,3383667),(909,11806208973589243494429),(910,11678122000),(928,8523269561548874702986),(929,684627416971264024),(934,100615985438855),(940,277331515939597768003812868140),(949,8929264583050610270409),(950,6420169582762187407393),(967,1035943925054292115),(980,22107832915286238450383182452631000273034091552800),(986,616566985867709920896671506464),(987,8892199937223676985390),(989,819735405792378934),(991,837749804301860922),(992,864771402066083904),(993,27808651527870649867649038),(994,4464634531228745654297),(996,80273610948686),(997,7896075762190894997590),(998,963869287847886934),(1000,981864992377716826),(1002,1008912431483453486),(1003,36574286084320138514333728),(1005,10671472667),(1007,940939013525403965817992208413),(1009,990879339733221515),(1010,1044962122311000233),(1011,6752197464743073595478),(1013,1135006073687965820),(1014,106115020071065),(1015,708167595791306904534069272598),(1018,9335174031211019157688),(1019,1139547609419415733),(1021,73148498570861897797746822),(1023,131956429299887),(1024,63140865388219903370051416335550316610),(1025,65289816507438526236926088),(1026,37782510941183410327478304),(1027,15100985398),(1029,3712062287131239905541005372563486),(1030,6899798441129537486876),(1036,4612122915974116999197),(1039,106115221594269),(1051,8486466127797655748697),(1076,73148055835457595490033799),(1082,616566985867709920896671514656),(1107,1067478468093370536),(1110,74962256293718160435380270),(1113,7084234350619175419937),(1114,139103254167648),(1132,1035926881885814886),(1141,138554170458236),(1142,41875590789774389785447292499229343776),(1148,133056612319346),(1157,136355549806712),(1158,1884273),(1159,16108011694),(1160,3383583),(1161,2629919),(1162,1445673074652561430),(1163,9150621011629736509529),(1164,16913318012),(1165,10551947470165694996502),(1166,238048629948448),(1167,157784281120800),(1168,3449209),(1169,3088705),(1170,4464634540573453647904),(1171,29319808829438023770046493),(1172,8412692696941886718105),(1173,16241279023),(1175,1139540462862303349),(1176,13909362977973501091862),(1177,7121294492848293650486),(1178,100615380738099),(1179,74962256293719262832951494),(1180,1058448728514674830),(1181,8855419025868775497821),(1182,86441553801713007995387935),(1183,8855139778499468304443),(1184,10551947470165694996494),(1185,1008911880251637793),(1186,968374535870169230),(1187,11437526296992653131814),(1188,66498742214450520209424524),(1189,1441220604597854264),(1190,2629947),(1191,1445688469694595114),(1192,309514328670813196232205615135),(1193,139104396075240),(1194,1121523864993988761),(1195,2398346963154150539278),(1196,15101141145),(1197,309521584070576447957808676896),(1198,16711950489),(1199,118208171548814),(1200,118208171557017),(1201,963850593868234838),(1202,104576031414278396255363103),(1203,8302003194510626160776),(1204,2892097),(1205,37783396492986988710068253),(1206,29319845736440270149648410),(1207,2842939),(1208,2580767),(1209,1562817797959680060),(1210,1134987379708313724),(1211,1008886590141939808),(1212,6862904954082770862138),(1214,9298028310144627409052),(1215,9335079445721964413122),(1216,16980386011),(1217,11843201539279130247199),(1218,2810167),(1219,3449175),(1220,2810143),(1221,990895282651816076),(1222,3088727),(1223,26296202859679909463449626),(1224,7121267458605139001480),(1225,131955757334545),(1226,1040432131183337622),(1227,972895727683551367),(1228,14315123807345938333762),(1229,7121285487298574753916),(1230,16107421726),(1231,16107700288),(1232,96217939001483),(1233,87421510426771),(1234,102815008759955),(1235,626472924366146514227314466984),(1236,3579082729848245288992),(1237,475424289308591641050827194401),(1238,542282723722025335263817941078),(1239,788217356300238987),(1240,14430003350),(1241,18136064262251954405949466),(1242,18136064257745605194104854),(1243,120410952949907),(1244,3416411),(1245,2842967),(1246,66498447057536491931697290),(1247,12765664863547799822362),(1248,1135013217291862062),(1249,11806461178467179749408),(1250,869296444452053046),(1251,1121520015226888345),(1252,8301904128513366237320),(1253,133606770196510),(1254,16108011715),(1255,1044962120432017583),(1256,1040432130981970062),(1257,15436333086),(1258,15704768542),(1259,1134992872366907451),(1260,8929061886975671803965),(1261,864793938631483456),(1262,9298212941231439749181),(1263,12885426223),(1264,12886327360),(1265,15503745190),(1266,2398328948755641057294),(1267,121508115734677),(1268,6862873421734660751393),(1269,7969961814929762910361),(1270,6789108968389319221384),(1271,864778000343506977),(1272,16711983288),(1273,16108044462),(1274,11585046203638290464813),(1275,475424289308596144650454564897),(1276,128657894260832),(1277,1135030266030686301),(1278,63475689917244338323857497),(1279,1116998273120780461),(1280,864792844959056016),(1281,981863891188064346),(1282,1715907196183052320),(1283,37783211921949166198521888),(1284,2332704912893443004169322554933270),(1285,7969898772231695442056),(1286,1135037413930401964),(1287,37783396497499936803749944),(1288,19647258443769736931311642),(1289,7121222421509420777611),(1290,1693481561117065272),(1291,9298275992726473170974),(1292,8412710713539151020189),(1293,6789090952341408063631),(1294,6789163014883785252999),(1295,55616786497414924738887814),(1296,9150639008432972570679),(1297,8265127720761850642528),(1298,571996609764109550677930729494),(1299,8633913992245169733770),(1300,1116976274834137143),(1301,1445688469694529562),(1302,19647258443769736394440730),(1303,6863008486290155315225),(1304,3121467),(1305,79172421296206),(1306,1441218405574565920),(1307,16107307105),(1308,96216797241383),(1309,7084261359569871495198),(1310,1116999922856960055),(1311,13651108582383788974135),(1312,139103254085679),(1313,1008893188419747873),(1314,309519768837001462063827255318),(1315,8633913992245169840270),(1316,11585073225236054728730),(1317,132506990731465),(1318,1135040155125456974),(1319,1693481561116835896),(1320,1396207697464320022),(1321,14020088508102268911676),(1322,1116998270905163831),(1323,15101239507),(1324,1080969468987310097),(1325,55314075418151553732362264),(1326,7084252354570109820987),(1327,12987070831177367224352),(1328,8412710711340798935190),(1329,8412728726839155589314),(1330,2028466290842674116885172300431366),(1331,864777996383928353),(1332,1026942225236975816),(1333,15101263965),(1334,8412728729038447247554),(1335,13872496542762007986201),(1336,113643639274792352479641625),(1337,72846488039968136470396960),(1338,1860071864429928530),(1339,60452489771367092628586630),(1340,9298280542513307254996),(1341,87421510361227),(1342,1117016417008984216),(1343,10671513742),(1344,12953518253),(1345,1080981564085100561),(1346,55314223010125689078906904),(1347,14564253847),(1348,10551929440923711389721),(1349,8966090515552203628697),(1350,76171477234211975232454808),(1351,127000640020519),(1352,1292566082363932698),(1353,1121520016703504534),(1354,11806479192865420607517),(1355,1292599617871151129),(1356,9298244509318241878237),(1357,10551803340134145040406),(1358,8486367051903113371681),(1359,12765709902292852490266),(1360,96218677321870),(1361,4464548965583463874585),(1362,981886983818403975),(1363,716158662482206859),(1364,1544765462205054998),(1365,111832427540413526741770338),(1366,16926990841650492131721238),(1367,10551929453568162258958),(1368,67705712670180088998838368),(1369,716158662146613384),(1370,139101174431901),(1371,6789090952341408063623),(1372,8302030247994227081244),(1373,309517654397557380915957006361),(1374,58034269170230913495998497),(1375,133057014022191),(1376,118761685926023),(1377,76171514199766513923948765),(1378,15101296729),(1379,1544764912113598486),(1380,8486475169637500256450),(1381,12987485177736650776608),(1382,136904298954967),(1383,9297870667660967288857),(1384,10551929453568162258970),(1385,100616656699542),(1386,950360688727310483),(1387,1121523315305275561),(1388,1040455771153162409),(1389,1121523315976364201),(1390,8560329705974331408578),(1391,1121530463808970968),(1392,1121502422369616022),(1393,828762948696924331),(1394,12765561280205473407007),(1395,1035907086716551247),(1396,16175169641),(1397,1697892797673570336),(1398,136902151209143),(1399,1843413),(1400,1094493471136735379),(1401,136905372827879),(1402,10671538315),(1403,36574286084320138514137113),(1404,8855148809893817745441),(1405,1094493471136465043),(1406,1008923974476701785),(1407,1040450275608019079),(1408,1040450275608092807),(1409,4612208486017445355549),(1410,1292583676697788442),(1411,8043618171438351753274),(1412,16242262130),(1413,1282437145588709876344517400990511179273355296),(1414,284744042757759830836367278102),(1415,106114952863791),(1416,226503757856800),(1417,1121530463137759433),(1418,87421241925767),(1419,900812294048522374),(1420,16980508846),(1421,269902967976462551764787347462),(1422,8855306451275415355536),(1423,12953518141),(1424,1089990971155439762),(1425,475425498197522270584937652257),(1426,12765709898993713274909),(1427,3039579),(1428,106115490046105),(1429,118211594018951),(1430,101167351980179),(1432,4243165518152600313935),(1433,972895731106177177),(1434,9335079443521531822237),(1435,11806353092076122865689),(1436,9298244509317235048649),(1437,8560329705972183711912),(1438,8929206035155875692742),(1439,16174817326),(1440,1085494518957547718),(1441,1085494518957662409),(1442,8929061901822569136274),(1443,8929264565456209174663),(1444,132506923630797),(1445,114852565094406981922807837),(1446,8560329705974532849858),(1447,76171514204269013838307544),(1448,623997044361412295409798979800),(1449,75264635363083714307678375),(1450,118761685573767),(1451,11806479192865622130720),(1452,1441220604597854240),(1453,1139547610493149365),(1454,34760233285634986286137366),(1455,1085473625149341774),(1456,136905372663977),(1457,1121523315305160857),(1458,12618090910408166268950),(1459,716158662683549838),(1460,309521584070535900715876286496),(1461,100615985512595),(1462,1562782060006162458),(1463,72846488039968136470200345),(1464,1139547610225057986),(1465,72846340947973834312057026),(1466,2332704912893443004169322554933273),(1467,34758831188952051053969430),(1468,1121528813870399686),(1469,1121523865061171369),(1470,9298280542513306992820),(1471,1026944424797028505),(1472,37783211944479808718897181),(1473,100615985504398),(1474,12765561280206010277917),(1475,100062068129809),(1476,15704965174),(1477,131953609941046),(1478,6715331001493094449206),(1479,1080963971429089297),(1480,128658296766492),(1481,1080963972637048849),(1482,131956429209654),(1483,563003285641371677),(1484,67707778714526292569571424),(1485,873796744135131270),(1486,1116992773347090489),(1487,1035946125889290374),(1488,14020088505352482938909),(1489,37782916774043986845720608),(1490,123615100291544634567647238),(1491,4611978784841578840090),(1492,8486488680432355401862),(1493,450647957474929413375727951926),(1494,16107962512),(1495,1040432681274695830),(1496,7158124910807975280774),(1497,8043748777478558138458),(1498,118208171458695),(1499,1441187618846122001),(1500,118210050646163),(1501,48060409819999336426815512),(1502,128658297274458),(1503,968382784086392978),(1504,111829918476942290041921591),(1505,15369437304),(1506,11437499272096421175334),(1507,1445686270402904102),(1508,15033311249),(1509,716156463526002742),(1510,963870386017198219),(1511,7158165463547197513866),(1512,1121528813870399654),(1513,8264843959342521901081),(1514,87421711663243),(1515,131956429291584),(1516,12617969311018801094687),(1517,87421443252359),(1518,128658297061440),(1519,16107962464),(1520,131951999328286),(1521,103916131229862),(1522,1089967324742025232),(1523,8486484127351483146333),(1524,1026926829993582734),(1525,68915929924028158407205010),(1526,837768498281513018),(1527,96217938968711),(1528,96217938993287),(1529,120407194804371),(1530,1589834447854518322),(1531,837748702038319162),(1532,102264245854266),(1533,810742502202261534),(1534,864790096045736000),(1535,105560700092433),(1536,7084337941660231131200),(1537,7158151948349799022735),(1538,37783396492986989851140125),(1539,123158188392512),(1540,15436824666),(1541,1040455773099180166),(1542,37783212025546253091168285),(1543,100616455315603),(1544,1135026963334570077),(1545,1080987068354658362),(1546,8264857502583775559738),(1547,869298642468610095),(1548,131951865110556),(1549,131956025860186),(1550,9150593952648576835612),(1551,9150566928848098377817),(1552,118208171581587),(1553,1026944424528675010),(1554,788217355763310608),(1555,128649974784017),(1556,968370137823658119),(1557,1080992560543703057),(1559,968374537145409671),(1560,1053921484756230223),(1561,83570467807256),(1562,1116971880478941263),(1563,136354475409528),(1564,871585959134110364018242494496),(1565,1425521),(1566,56826413423925238221193367),(1567,118759470399542),(1568,8929264569304701395113),(1569,842269348727054478),(1570,828755250437603476),(1571,138548129792097),(1572,128655745998912),(1573,1135030815786868892),(1574,1044962120163614886),(1575,1085466477988134942),(1576,9298167906338033598497),(1577,1085466476847177758),(1578,7969898747490334834833),(1579,9335174027362191507637),(1580,477896845173195353846318374943),(1581,599232500292505206097327055048),(1582,9298140884736309698590),(1583,11585118260681968443421),(1584,1121523315976298665),(1585,11678236702),(1586,1917031),(1587,1035926881885814831),(1589,73146875099735434166681735),(1590,1117015867252736089),(1591,37783211921949165929889821),(1592,8080547694432385982598),(1593,963853889651286094),(1594,1103483076057931942),(1595,6752183951195412414550),(1596,8929061902373466046630),(1599,1085473625149259806),(1600,532372856252041408883350126726),(1602,13087154273),(1603,1085473625283657782),(1604,869294795721416758),(1605,15101288605),(1606,8412728729036769173657),(1610,824254950485901447),(1611,100615985537171),(1612,1094475325906346131),(1613,7084252339176946802713),(1615,100615985512601),(1616,58639691477383589835980938),(1617,58639654547857848767987850),(1618,1121523863249158325),(1619,96217938968721),(1622,4624869764775942602002249773301894),(1623,1116991675178483832),(1625,846818694760842776950768074774),(1628,37783211917454912755327005),(1629,968375087236792473),(1630,68917073748281861346967709),(1631,124806650757288),(1632,74962256293718160435437736),(1633,8412557571359201657000),(1634,1080994214375129232),(1635,9298249016208954138736),(1636,9150566931049000927325),(1637,8929206002164486258781),(1638,9150404784419448447030),(1639,1008893183251431441),(1640,103367622207080622914215958),(1641,15705047104),(1642,968375087236792467),(1643,1040432681274720431),(1645,9187577554575019221164),(1646,599233709697931143498830307487),(1647,11437499272096421175318),(1648,1121521114201645228),(1649,111830250545370408986271794),(1652,1053941280395296874),(1654,98967590600782),(1655,828762948898177171),(1657,15705358510),(1658,981870484633411611),(1660,128658297012282),(1661,963853886832238615),(1663,75264524642109965081100456),(1664,1053941280395296871),(1665,1974501),(1666,1292596872448065586),(1668,264946977058585753522872246294),(1669,1008905284121591904),(1670,47153494062834282639663137),(1671,702645114417979425),(1672,711654509138894875),(1673,6862891406993494630427),(1675,1008885483583037465),(1677,1089970077414260850),(1678,1916975),(1680,16980517057),(1682,1917102),(1684,87421510344839),(1685,11806208974138932191257),(1686,777516413555760094553181634604),(1687,15033172015),(1688,27808651491857247890653210),(1691,16912449583),(1692,64683398121143515860746326),(1693,9298276025712023183453),(1694,6863017558368784269427),(1695,842269348257308817),(1696,15089914059146635075594),(1697,7896048723000072126550),(1698,6936682921528617214091),(1699,87421711753363),(1700,96217939001489),(1701,1040455773099180175),(1702,6973711533059362496566),(1703,87421711687819),(1704,15705227350),(1705,1121530463808970936),(1706,1121530462734844057),(1708,1116958680366063631),(1709,1053968766440915078),(1710,5276061572044207415318),(1711,1026944423119003801),(1712,68917073716744015410020380),(1713,963817603619627039),(1714,1418650926796947470),(1715,157784281153568),(1716,50478224155869445255217178),(1717,10469367836),(1718,117570471175457090184601610),(1721,16980385949),(1722,12765583798204147130397),(1723,11843327642267988451354),(1724,15385102504420222361626),(1725,9335016377732847435862),(1727,11678220316),(1729,136902151209141),(1730,14020088509750865256508),(1732,1121521666641903773),(1733,1121521666642108610),(1734,10670530583),(1736,117659422040150),(1737,1121530462734917785),(1739,1425515),(1740,15705071695),(1741,1917123),(1742,702630266581557309),(1743,16174424110),(1744,16308748318),(1745,1425487),(1746,1966187),(1747,133050571571297),(1748,1884207),(1749,1884334),(1750,1121523314097201318),(1753,1966127),(1754,1966254),(1755,131951596265496),(1756,128653061644312),(1757,15704719384),(1758,10200932376),(1759,8486186877131357364311),(1760,1053922586415644751),(1763,7158165463545855164550),(1764,80273610948655),(1766,9298239962829606625341),(1767,8855419025868774957083),(1768,1080944184179867695),(1769,12482723887),(1770,981870485908709403),(1772,37782289463144991374442527),(1773,206716307021912),(1774,1121528813870317752),(1775,8043744286519219970071),(1776,15571148995),(1778,6863008500583537827867),(1779,8117490716677812420753),(1780,127006680727726),(1781,123315045737123898500702274),(1782,5866753749205552021582),(1783,12214255663),(1784,702640713217089569),(1786,6973711525362110013470),(1787,1116992768381034553),(1789,1080962878159519856),(1790,702614873418768417),(1791,111829881506892948957519927),(1792,9298212975316300472413),(1793,9187573055923462537397),(1794,1139547611097522381),(1795,1121529913448792245),(1797,1121523864994062489),(1799,8043618117555973234715),(1803,139101174407321),(1808,123158255706256),(1810,131956428505135),(1812,981883686357368922),(1813,711654513232846881),(1814,1116976276981882958),(1815,9150422813660022513722),(1816,106394622395774242019573792),(1817,7895891089862395871265),(1818,810742502202146832),(1819,1134960438653182030),(1820,9298275989428407902297),(1824,12953198639),(1826,711652313672720417),(1827,8855139800492855271457),(1829,1794095),(1830,6789212565475876470904),(1836,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec475880517b9 0x245c2d1875e81df 0x168e30a807c8573 0x11ec20e403f807e) (w 0x177e1aa85de883b 0x24b647a89178bae 0x16ac42c884111e2 0x1e3c4fe497b8446)) (q (w 0x25ec2d5869b021a 0xfc307841d0146 0x159c0ce80a50446 0x1076679861519e6) (w 0x1efc34e891712e9 0x14e42fb478f8f82 0x1b1c355892108ca 0x175c268850b0d86))) (q (q (w 0x11ec42088471096 0x29342ef884e922f 0x25ee2d485df9142 0x674051891708f6) (w 0x24b442c4b2f814a 0x28c48b847b165e 0x2272496c0a5033a 0x24b4478c8f10b52)) (q (w 0x2aaa496c07d0c1e 0x17dc2fd853505fa 0x1b0c36387131242 0x212c26885d70a16) (w 0x23d229ac841108e 0x1c244bd8859058a 0x43429a850b0d8a 0x13444bd88f4858b)))) (q (q (q (w 0x4340ce8535058a 0x183c63242c591e2 0xb1400fc60f003e 0x141c01f8239014a) (w 0x2fb2162c92d033a 0x14d671783130502 0x13442eb8355140d 0xc4c14087ea92f7)) (q (w 0xbf4427897b1c72 0x21644bd88f49557 0xbf40ce8aab0b52 0xc4c1408d1a92f7) (w 0x12342cc897b0ec6 0xc4c68088d892f7 0x25ec140860f0572 0x195466a820b0a6a))) (q (q (w 0xb1424689fd0186 0x6744968239021a 0x107401f80a50a0e 0xc34537420b8b32) (w 0x14d630a8cf8858b 0x216446cc5a9109d 0x28c30a80ee925b 0x82c30680a50a6a)) (q (w 0xaac11c40a5833a 0xfc20e820b014a 0x18c201fc507033a 0x29615f82d505a2) (w 0x23aa01fc03f1811 0x1712077c8f912b6 0x20d2105c227020e 0x2b52155c8410b52))))) (q (q (q (q (w 0x186c03e441d8186 0xd7c5c8403f807e 0x304407788eb17ba 0x3be01f819d02c6) (w 0x2ef229ac53d1779 0x8e411482fd11da 0x141c0ce80ef0a6a 0x30744b5874a81df)) (q (w 0x41c3aa8e390ec6 0x6740b1856f08e6 0x123423c803f0a0e 0x296c239422981de) (w 0x11e401f82290a6a 0x8a6077848d08f6 0x23e4475896b1721 0x15140b18bdd177a))) (q (q (w 0x123411480c10882 0xfc0ce80ef08f6 0x41c48884b081df 0x1882114c7fb0d46) (w 0x1e3c3e840ef81de 0x5c40b98d5a8883 0x2f745cb8b9082e3 0x2e020b9c16511d6)) (q (w 0x2f745c885d713ae 0x58447c88eb19f2 0x5ce0b881731ab6 0x137c50382fd13d5) (w 0x2e4415c85d706aa 0x23e44758cf917ba 0x28c246850702ca 0x356c23c819d08f6)))) (q (q (q (w 0x11e423d80a30596 0x674077817102e6 0x5c630e80ef807e 0x16a442c880511e9) (w 0x28c60489170bbe 0x88a0b9c19d02e2 0x3bc00583bd0f52 0xae60b9819d02e2)) (q (w 0x44c08380a91811 0xae414587fb01ba 0x1664005817102e6 0x141c10582228153) (w 0x2a423d80a30016 0x8a2105c19d02e2 0x1234051820b0516 0x67400580a908f6))) (q (q (w 0x5ca054c1710b32 0x110406080b9173e 0xfc0ce81710152 0x27f4060823882e7) (w 0x11ec24680a314b6 0x141c0ce80a902e6 0x1f2201fc171007e 0x256a054c69b0b52)) (q (w 0x16a43bb417186ba 0x186c01f41738f02 0x26b201fc01f01de 0xfa077c46102da) (w 0x75c38a403f8b46 0x3fc53d820b83b2 0x71449642299356 0x202c3e0423993a6)))))) (q (q (q (q (q (w 0x66c5b581ab0452 0xae62d58a9c8453 0xfc0ce82230452 0x5ac0e8880c8597) (w 0x75c54243bd8d2a 0x1644fb81af03a2 0x5ca054c0a90883 0x2a40ab815503a2)) (q (w 0xb2c111819d007e 0x27bc0b18b228153 0x2a415c822282ab 0x1b2a054c03f033a) (w 0x236454e42b983a2 0xb2e0ce803f0452 0x8a416581c513a5 0x1c8a114c19d007e))) (q (q (w 0xb2e6f88773039e 0x2e40ab81af011e 0x8a411c8441074e 0xfe054803f033a) (w 0x2a63d381c510ad 0xd02114c5a9113d 0x1a443428383126a 0x8a611488f28473)) (q (w 0x186c5a28021144d 0x1400186170c3e 0x11065158bb6874f 0x21a2258c1bd0ea1) (w 0x7343654535800a 0xe6c1cb84708a7b 0xbec07f833a8a8b 0x7c40f181e71b8e)))) (q (q (q (w 0x4345d4456f83ea 0x171656c85ce8b47 0x29222e7ca050c4d 0xd7452445df8dda) (w 0x239c44383b48d2b 0x1c52351c499092e 0x44458a46ed839a 0x1ea60808ca68f1f)) (q (w 0x1c5a405c4810ea1 0x2bea406c1c903a6 0x1bb439e48598216 0x78c0f885648ddb) (w 0xd7c2eb8a068acb 0x27c134807890d3 0x236623c8a6a80f3 0x281a473c1d30029))) (q (q (w 0x182430182fd0baa 0x23b62a98b4c91d7 0x33fc2a982250a91 0x59c0b586c091e7) (w 0x29fc08c81ae91f3 0x24d60888996922f 0x32e06582a30599 0x1bb2151c16b14f5)) (q (w 0x7243b842cd901a 0x295440846ed8e92 0x265e6e087c892f7 0x20d44d5c5a51085) (w 0x36942cf88f6935b 0x27de561807c93d7 0x11d2502c6151a49 0x228252ac0250042))))) (q (q (q (q (w 0xbea52dc8fd0b4a 0x11cc23a85d10dce 0x1f2468487d08dcf 0x37408a86890da2) (w 0x17445aa82fa94ff 0x118453f847318ee 0x1c5a53fcaf10c2a 0x226238bc1c1036e)) (q (w 0x54425f4a859b4a 0x2b5603f873a9557 0x2b6648d86b71555 0xa0437982c319d9) (w 0x2014111848b090a 0xfa417e8a0703da 0x11442e384ff0c0e 0x23ac3da855f07aa))) (q (q (w 0x1d441aa8aa3113e 0x224c432888f109e 0x18342dc84cb1122 0x2a8a161c5af0a2a) (w 0x23ec3af83e986aa 0x1b9a379c8cf10b6 0x16943794af18226 0x233a58ac61515f7)) (q (w 0x29541e54b239862 0x2516089894508ea 0x29d2591c5a51645 0x2ccc34581ab0842) (w 0x37dc16183830202 0x1c9c42781d906aa 0x14542658891111e 0x29540ac8dc094eb)))) (q (q (q (w 0x2ccc0d781ab0872 0x252a597c6150202 0x1a2c4a54b4d8d26 0x2bee5978afa9703) (w 0x14042658af114ea 0x183430a8d031532 0x2f45134a758a2a 0xa6c601823b035e)) (q (w 0x2d540f140bd83fa 0x44c4a282fb02b2 0xcc408082ee8477 0x171c30380bd0476) (w 0x15741ea84390ba2 0x186453a8ac30abe 0x340c54c85150a02 0x33b205ec6150c1a))) (q (q (w 0xa24502423b8b4a 0x88a05ec0bd0537 0x116c68e82ef994e 0x213c44f83551546) (w 0x185457d84399122 0x2f414c89f71a9e 0x140430a84cb1a06 0x235a05ec60d0a2a)) (q (w 0x21644ba45d1988e 0x2f42e88d4f126a 0x2f630685150a02 0x28b435a857715c9) (w 0x54444c8df71702 0x132c4fb8355111e 0xc8437348599a06 0x213a49ac1071516))))))) (q (q (q (q (q (q (w 0x2c8c42cc79d10b2 0x28162d288be928b 0x1cfa4a2c9431289 0x1e8c3cb87b107d2) (w 0x29d649a8b14944f 0x1e943cc81ed0f2d 0x214a0f6cad90f46 0x2040f687a113ca)) (q (w 0x181c06e822305fa 0x10842e384750502 0x16341ea83cb001a 0x17cc561855f0aba) (w 0x24d400182c314ea 0x132c4a1894514fe 0x2a6405e85af0b72 0x185430685151a06))) (q (q (w 0x1d5c68b87a28103 0xa2469241ed9c8a 0x174430a80810797 0x367a040c5150c1a) (w 0x28142d2885b1bb2 0x185442c86151b42 0xf563068081017a 0x216a2aeca671121)) (q (w 0x214a2e3c8cf038a 0x16942e34859838a 0x157430a8da1128b 0x145405e83d5140b) (w 0x16341488bfa87ab 0x24d42658a270abe 0x18543068d031532 0x214c1f48754944f)))) (q (q (q (w 0x37468488b7118a 0x24d430a86e70de6 0x1634148800c87d3 0x29fc16183e90abe) (w 0x340c54c89350996 0xf5451386150c1a 0xb0e28a80bd0102 0xc6442a81bd0ead)) (q (w 0x2a6449a8a270586 0x145430a860d1a06 0xb0e1ea8081017a 0x1af432e84b91b3d) (w 0x218c1f081c515ca 0x1ecc47e88a1118e 0x20414c82c311ae 0x145430a84cb017a))) (q (q (w 0x76439340818c1a 0x1cca05ec891109e 0x1aec11c42c383b2 0xfa64f58a8487ab) (w 0x21643d044b98c2a 0x171e2e387aa8dcf 0x28da040c0810971 0x12e644887c91a9e)) (q (w 0x26b2379c36b1b05 0x186404087ab8c2a 0x1ad438485708103 0x28b45ab868b0d1a) (w 0x1d44279830d1baa 0x126c24b8355113e 0x2254447884f0932 0x132c44888991142))))) (q (q (q (q (w 0x185404085a50ae3 0x10045b748598c1a 0x126c53188fb0ebe 0x233c46e885b0932) (w 0x20442c84790c2a 0x15c430a89ea90b3 0x216430686150102 0x1d440e487768ae3)) (q (w 0x213c24d849709e6 0x1e0a42cc891112a 0x334c2d2875f0392 0x126c24b8d0309e6) (w 0x233a46ec0810c2a 0x185446e89358b4a 0x27ac040857110b2 0x2042b888590c2a))) (q (q (w 0x1e840db877a8ae3 0x1d2c0d9879690b3 0x6f439e48dd8ee6 0x5241ae8d30944f) (w 0xa6c2b843e187c2 0x10e22b8c61507d2 0x75c6a787510942 0x223c4278805017a)) (q (w 0x141c23c86151142 0x2d6462444398c1a 0x132c28586cd0d26 0x2f6c3994a2d88f2) (w 0x169c42d86d103b2 0x5640ab83890446 0x28de08081af0356 0x299e42d81d70ebd)))) (q (q (q (w 0x28b451b89f7096d 0x13fc1d883a90a02 0x23f21d8c4570a0e 0x10e41d884b78b4a) (w 0x141c28086150996 0xec630685710102 0x2f6c0d581570971 0x75c6a7875108b6)) (q (w 0x1c3c364850b017a 0x228442783550b0a 0x132c1d889eb0a0e 0x141c28084790c2a) (w 0xec630685710102 0x223c427855d1009 0x1e5a21cc5071142 0x2d64429885b12ca))) (q (q (w 0x1b3436186930d6a 0x141c30a8a050a16 0x12dc30684790872 0x11e430a84cb0872) (w 0xec430685710102 0x1eac30a83e90536 0x105c41d40818c32 0xec61848a248537)) (q (w 0x20221cc1bd1099 0x2aaa040c6151b36 0x39448a43d587aa 0xeac27f44b79a56) (w 0xb0c46743ab8752 0x1d5c0e9872c8587 0x75c4bb420b8416 0x22fc2d2888e8973)))))) (q (q (q (q (q (w 0x15c637388b689ff 0x16160a88b6d1555 0x22da373c55f0bd1 0x167c44747ab9836) (w 0x353c36849659182 0xaee05d82ba93ef 0x240a502c3211975 0x1fb43f54a2d8b3e)) (q (w 0x6dc5134a378526 0x24d649a8890944f 0x1fb413e8283197d 0x7ec2968b3a94eb) (w 0x299c467452b8a56 0x1df40db87a294cf 0x4ca4f7c9ef10aa 0x1caa53fc0cf01f6))) (q (q (w 0x7145f04a85839a 0x82c45988549517 0x9f4149821a9167 0xa1c0f64a999c2e) (w 0x2bc624b897e9547 0x217257dcdfd109d 0x2e741c3493f927e 0x2c8e14c81ec962b)) (q (w 0x289c39f81c90ed1 0x367445048dd91ba 0x2cbe24d8514944f 0x2582561cd031585) (w 0xa6c4224b3b82b6 0x8346d6429b906a 0xf1c10a854c841b 0x114422b8ac896ab)))) (q (q (q (w 0x2e0612482f096db 0x2e463b481cd0e31 0x234257dcafb1121 0x1e4a5d4c78503a2) (w 0x1fd25dbc81d038a 0x10f417b47f5845a 0x1c5e38b8b90887b 0x2045648b6d18b5)) (q (w 0x2936526889e96db 0x2d2e5a58a310dfd 0x2e462798cbd0ed5 0x28c61a08a310d0d) (w 0x1af432e84090341 0x7925dec4050982 0x2f7617d8c2f021a 0xbec17e82a11421))) (q (q (w 0x3252508c213175e 0x29b45b64be18042 0x157e2af8b7a96db 0x26d221ec43d0ba5) (w 0x29a423845d386ba 0x26264c4846a936b 0x29a63c0835d1081 0x344a5bdc96f1709)) (q (w 0x68a608c19f1236 0x8429a4c1b80fe 0x4e404d8b1c8a6b 0xcb4250810112be) (w 0x30760358190963b 0xcc25c8c4e91721 0x894626433185b6 0x244c5ab4c2d8aa6))))) (q (q (q (q (w 0x31d43034c659282 0xa41e44c69862a 0xc7c10684a9175e 0x14842a6420d95ae) (w 0x31ee1578cd48953 0x354a63ec22d058d 0x1a5a63ac31518ea 0x2bca057c443015e)) (q (w 0x55c34e426b84d6 0x110e5538bdb0356 0x1a5e04580870d39 0x1cda0c4c189013d) (w 0x7443c381d90886 0x7143d781d70ec6 0x3f46a7869c9907 0x1e1c39b8c8301ee))) (q (q (w 0x7440ec87af0ec6 0x369a641c1c503ae 0x3dc34e4c8f9a9e 0xa640cb4c9181fa) (w 0x324e1498d1a832f 0x1cdc641819710bd 0x323c648876303aa 0x32462d68808991f)) (q (w 0x1e1c0e781970e6d 0x65e641885f191e 0x202442f8299157d 0x346a404c73717ca) (w 0x202255fc3290646 0x320c0cb87af0386 0x202606a8c92832f 0x4c401a87ed1a35)))) (q (q (q (w 0x1e1c1468809157e 0x217c0e181b90e6e 0x369a404c1971906 0x324444e44438886) (w 0x73c39b8ca7157f 0x20243d784430f0e 0x1a5c0d74443832e 0x1cdc3c381ab02ae)) (q (w 0x6fc0ea81cb0f5e 0x65e0cb84430ec6 0x110e0cb851311a5 0x2afa34bc59f1139) (w 0x202634b88ff0512 0x4ca5f2c69711fd 0x25fa641c51113ce 0x220c4718c8f92b2))) (q (q (w 0x158a648c19711a6 0x3fc0d780590e82 0xbf41828829193e 0x2414252840112b2) (w 0x6dc3d78515095a 0x1a5c47f8d5f0f0e 0x238c441819711a6 0x17f2649c80910be)) (q (w 0xe04347892115d2 0xd7c48284011926 0x1e1c23c84ad094a 0x1a5c47f8d5f0a2a) (w 0x220c4718c91120e 0x202442f819711a6 0x28ac4a544018886 0x8dc6b9890706aa)))))))) (q (q (q (q (q (q (q (w 0x20a4013830304f6 0x328c423813d0d3a 0x329c69f8d490172 0x220c4958223011e) (w 0x74c39b81c90f0e 0x10043b181bd0f5e 0x65c469880910be 0x145427983db1566)) (q (w 0x74c39b81c90f0e 0x10043b181bd0f5e 0x65c469880910be 0x642200c8e31106) (w 0x144a0c8c06b02b2 0x65e0cb88d30802 0x1d2a000c9c70001 0xa0452c44018376))) (q (q (w 0x1a5e08a87c08887 0x33442eb898d14dd 0x24ae109854c9013 0x1f024c6cc430361) (w 0x11924e3c1110216 0x109c2614a2b8d62 0x177e2ef8bc094b3 0x130a559c2850445)) (q (w 0x1b7456f46b78d6e 0x1c6564ae98aa6 0x32461408c43801a 0x3782649c27b0445) (w 0x3ac4084c958aa6 0x9641a14c9d8e96 0x2e744bd425b84b6 0x2e7605c87c092f7)))) (q (q (q (w 0x88a654c2a705d5 0x13e42884cab8d7e 0x10ee62d843a995b 0x2b7262dc60f10f9) (w 0x5256ec5531bc2 0x2502658c00f0026 0x20e265ac1510d6e 0x2d12020c0411822)) (q (w 0x12da608c005021e 0x37dc42744b7837a 0xf94353823c996f 0x130c12a804f07da) (w 0x1aec1a283411556 0x170c37886ef0c82 0x6f454443ed82a2 0x1a9e0db87768b87))) (q (q (w 0x214266ac59f1bf5 0x10b61b08367085a 0x71c42886df0ea5 0xa640514cd9839a) (w 0x353c4d2896299cb 0x358c3cf4ce797b6 0x2f6c151896299d7 0x6dc151c79f134a)) (q (w 0x33c614c885119ca 0x35cc25a861d1671 0x357c28a8d890e0a 0x12d667288a910d6) (w 0x7143a98ce70f3d 0x339425a88a503ae 0x1d4a25ac29910a2 0x12d43bc81c919e2))))) (q (q (q (q (w 0x1d4a25ac29910a2 0xa1c11140018002 0x22bc1438d909673 0xa8c3a94ce5896a) (w 0x214405181c9036e 0x36cc3fc42a399ca 0x339405184b51a7e 0x214467582a30ef2)) (q (w 0x2d9c69c42a399ca 0x73c3bc81c30f3e 0xa8c4528e330e52 0x1a0c1b282bc896b) (w 0x258c02c805b193e 0x1e7c6a387ed096a 0x21440e787790386 0x2294719872903b2))) (q (q (w 0x61459444b58546 0x56c00e86831322 0x12d407e81ab035e 0x70c42887790f3e) (w 0x22940ec81cf1c66 0x144a25ac2a30e52 0x1fe60be84b51572 0x2a0a452c4b50a2a)) (q (w 0x1b7c19487cd051e 0x223415187290716 0x1f341948a1c8dbf 0x1a0c36f842d06c6) (w 0x3f40d7801d1392 0x7340da88510f3e 0xa8c39488a50ef2 0x34a421546df896a)))) (q (q (q (w 0x2bb40ce488d82b6 0x1e7c4468683114b 0x1de40e988510376 0x1ca436f8753038e) (w 0xc5c01149918546 0x165c0d789910f96 0x1de43cf888d0d06 0x74c0e381bb10a2)) (q (w 0x1ca400186df0ea6 0x36240ce43178546 0x27243a981c70ef2 0xa8c39488a910d6) (w 0x6322cbc22f096a 0x6ec3bc87530ff2 0x1ca42cb879f036a 0x20c6c4b50546))) (q (q (w 0x1f2c6bd8779038e 0x12d41518729031a 0x30f40d54001914a 0x6ec3bc879f02b6) (w 0xc943a9825f038e 0xa8c39488a9065a 0xe2c11680010d06 0x258c0b582bc831b)) (q (w 0x165e3418317134a 0xd3c22680b70579 0x1e7c0da87791a86 0xcdc3e6825f0b2e) (w 0xc5c15187291152 0xe2c11680010d06 0x34c08c40b7831a 0x6ec6a1879f0356)))))) (q (q (q (q (q (w 0xc8c66c87530ef2 0xa8c394838b016e 0x2de0008683062e 0xd8c3e682951325) (w 0x434180b7085a 0x1d4a000c2a30e52 0x21440e981cd1ac2 0xa8c39484b50002)) (q (w 0x682000c8a910d6 0xb5c65240b7923e 0x4661928e0681a7 0x63630183310c11) (w 0x1302151cc8f0a25 0x187434142bd89a6 0x153c49243179aa2 0x19cc33743318b6e))) (q (q (w 0x18ac2b584c086c7 0x337c2fa8bc0885b 0x1af433e80f517b2 0x109c35c8339130e) (w 0xe2c116825e889b 0x165e2d48822896b 0xaf2220c3530881 0x2e1c40e42bd8292)) (q (w 0x18265c681aa8c07 0x6aa2bcc4070af1 0x24c5da466f9796 0x2b3424c8b6c8ce7) (w 0x1b7e10985988d07 0x672394c61d07d1 0xa7a36fc6df15c2 0xe0a3a9c27b0112)))) (q (q (q (w 0x169444d4779922a 0x1b023e5c61d11ee 0x214a086c10d022a 0x13643c147cd90b2) (w 0xc1441747f991fa 0x54442248239092 0x111c42a48599182 0x1c24324833e888f)) (q (w 0x25c462f46498d02 0x22362cf872690d7 0x11a4452c98519bd 0x4fc6b248a981d6) (w 0x40c3f348f798be 0x24564cd838a8fcf 0xc7618e83131c51 0x247e14282810e05))) (q (q (w 0x6f422342ad855a 0xc6618c87570f46 0x111e1c286791b09 0x10fa217c42f11a1) (w 0x37341c2445388a6 0x114c303467990ba 0x31743d144539642 0x258e05488ca924b)) (q (w 0x23023b6c76d0ff9 0x134456c46af8d5e 0x1fd463c4991884e 0xc5470147f5844a) (w 0x179421e858c9327 0x220221ec3150562 0x3ac234458d992a 0x24324d2c47d1337))))) (q (q (q (q (w 0x2bb2486c89b0426 0xc6c4f88beb17c6 0x6741bd80bb10ce 0x2a6a05dc6df121a) (w 0x2ec6da46df90d6 0xc445f1838a8177 0x2bb406f8b5e8623 0x2ee05d819d052a)) (q (w 0x37e55585bb1b09 0x229a258c4b10f39 0x6d439145bb8a5e 0x1c5e38b87730f2e) (w 0x3e2351c4910d45 0x142d140f98626 0xf8626c83e08b47 0x2452435cc9515d1))) (q (q (w 0x151456448a786ca 0x14c62988b4e921b 0x138a3f7c19b0fdd 0x8441d344e389ce) (w 0x32e1ab80ca874f 0x199a48ac2031885 0xe4c057466783ba 0x11162948444815f)) (q (w 0x30b201fc5f3007d 0xbfc06549c9992a 0xbfe18a89a68197 0x1a476cc9511d9) (w 0x6aa4d3c3290646 0x11ec37e49f182ba 0x28ee51d87929507 0x1df225ac7ed0969)))) (q (q (q (w 0xa246d14a9b8292 0x2b2666489089573 0x1ec2570c05108bd 0x2ea574c7a119c6) (w 0x33d47074b298b5a 0x67418d87f4969f 0x178462047f583f2 0x156e0ce831b0ab6)) (q (w 0x2f0c72686f705e9 0x17860ce831b0be6 0x1eca2adc55b0fe9 0x2a1c25447f595aa) (w 0x7e43fb82ff0562 0x67418d82f906f6 0xb7c5a984c485ff 0x99c2f0831101a6))) (q (q (w 0x2ec0ce831b15da 0x12a62d488ee8623 0xa4c05d85a915cd 0x18142e58adb0952) (w 0x894176837b0462 0x2ec0ce83110636 0x2ea118c613033b 0x183c17f40bb9b46)) (q (w 0x2ec13e82130bc2 0x16640ce82310ab6 0x2ec5948b3e8177 0x676272883a8177) (w 0x8c67158bd30ead 0x5ec0ba80530331 0x9b6136819282eb 0xbb63a4830d1091))))))) (q (q (q (q (q (q (w 0x1e7444781511069 0xc461128ad285ff 0xc6e002800b0129 0x203a1bdca3b0f61) (w 0xc1448044a99046 0x2d5a262c82710ba 0x3ec4f644e5860a 0x172e4948a7e8ab7)) (q (w 0x2163d680851135 0x212a062c0fb0189 0x17864eb877106be 0x223a0bac1750325) (w 0x1fb452147f79c6e 0x2e8a4ebc1ed1047 0x5a43e049ed86aa 0xa844ca4a7f82da))) (q (q (w 0x2b4e3078902950f 0x200a56acccb120d 0x115c5b940398072 0x28c05d831688af) (w 0x21540e6872c8147 0x6ba165c2cb0efa 0x1d4a401c0fd003a 0x37ac28547538492)) (q (w 0x1cfc18687b095b7 0xbdc65d811315cf 0xfe42704aed85fa 0x2ca63828c2289c3) (w 0x2a5228ec35d0a39 0x2a563cb876911ba 0x9ac22b85e917f5 0x1e9c4e589930aa6)))) (q (q (q (w 0x115c5a845e98f36 0x17a44ce8b538aa6 0x17a63d3879b12fe 0x1e5c39f830d1529) (w 0xf041b181de952b 0x12f42de80ad0ae6 0x109c5748c05097e 0x1e7a056c7b10f42)) (q (w 0x14cc18580ad165e 0x1c1c38986b505c6 0x1e5c1af87b10d0e 0x1a4c54a83810176) (w 0xd7c50b86870e22 0x1ecc3b480bb0f2e 0x36843d740ad8f62 0x13cc2f480ad03bf))) (q (q (w 0x1e9c3cd8a6d12fe 0xa9c5a540ad8996 0xd8e1448c628617 0x1c4434983810f2e) (w 0x1ec426587af0d0e 0x1ecc4ce8da116a6 0x15ce3d3879b12fe 0xdec1c5836118fd)) (q (w 0x109c3e245e985fa 0xa2417982228f3f 0x17a42b9835f0f2e 0x2d4c3d8830b0f2a) (w 0x1e4c6d087af133a 0x1ecc53687a1015a 0x1e6c279876912fe 0x3552056c9d30f4e))))) (q (q (q (q (w 0x16a43a842f38642 0x129401c897e86bf 0x13e40fc81fb0652 0x23ea01cc4f509e2) (w 0x15ce42d8825146a 0x17a609c82d90265 0x1ddc54ac5a50f05 0x8ee11d8ce895d3)) (q (w 0x1dc25afc59f10b9 0x25fa5b6c1411a22 0x25fa5b9c84d10ae 0x2e1e27c877f0eea) (w 0x2e8e41f883312fd 0x2db667a8b6d1071 0x1d825e1c2930405 0x2c140cf4bd38b3e))) (q (q (w 0x2f661408d24960b 0x2fae3bb8353109d 0x30b63ba81b71099 0x1d5261ecde51035) (w 0x228c42988c5058a 0x1eb40db87849147 0x310e2bf854c9883 0x11a2258c4b1109d)) (q (w 0x317632c8987080e 0x109c5b289bb1709 0x23540ec87389377 0xeb62dc83ac98bf) (w 0x10c6218849508e5 0x1cf43ab81d10e95 0x318e0e4877c8e7b 0x1f02652c4f30a25)))) (q (q (q (w 0x100265dc1ab02ae 0x215c42687231abe 0x1c943978d5e8803 0x10040de81c10e2a) (w 0x2aaa200c7171286 0x2f02226c427089a 0xb740ca4aab8bae 0x366005806b01b2)) (q (w 0x109c665c1510985 0x338e227813299b3 0xbe417d82351985 0x170c3b042358a5a) (w 0x246a17cc7ad10b2 0x31aa296cb571226 0x1bc54445c3800a 0x338a037c7670f66))) (q (q (w 0x2bf457b4c6b88aa 0x1e9c0db877e95ef 0x6dc3654afd90ae 0x41c5d74ce38f82) (w 0x339e2d2877699cb 0x1a2c23187130c69 0x43c3654463948a 0x40c2e14ceb8212)) (q (w 0x33ce2cf877699e3 0x144a504c2fd1411 0x1b3a578c51515e2 0x2d5a67ac15902ae) (w 0x75400a496992d2 0x33de085811108b6 0x33e637b8cbf17a1 0x23c6a78c81035d)))))) (q (q (q (q (q (w 0xbea67ecbad1903 0x140148b450692 0xbee2bf8c431816 0x2d1a1a4cdbf1199) (w 0x302c0128029131a 0x34ea012c2131256 0x24434e457f8c1e 0x12d41a7469d8126)) (q (w 0xb640c744b586ca 0x34060ae89609887 0x2682683c18b0275 0x9dc5e84d0982b2) (w 0x105c14588fe9a27 0x345655f889d1b4e 0xba260dcc1b0f5d 0x19ac3724d178612))) (q (q (w 0x15b411ec23d0552 0x18ac12b804300ce 0x12044cd40438302 0x95e19382e080cf) (w 0x2afc1448ba710bd 0xaa644e859f11fe 0xaa4483860f1611 0xbde19082f68553)) (q (w 0x15b662e84090345 0x2eba335c2cf1329 0x84c01f46e581fe 0x26d428648ff8422) (w 0x16041828a7308f2 0x20a42da89051612 0x24ac2a38b7904ee 0x65c4718b430a9a)))) (q (q (q (w 0x3454469828910be 0x2cf2286cabf1162 0x3454469847114ae 0x1d8c5b789049337) (w 0x266c23c849b0932 0x65c290857b0c36 0x217c2868d1511a6 0x143655f88b10512)) (q (w 0xc344148ce50ec5 0x1d8e17e8abf060a 0x1d8c48284991bb9 0x1d8e68a88d305fa) (w 0x126443582db1bb9 0x3740898c1a90d7 0x24160cb8abf132a 0x344456a80430881))) (q (q (w 0xcd46af89670f0e 0x238c16c82cf120a 0x234c2d7826f1106 0x1a2c4888abf1a2a) (w 0xe1c34687090c9e 0xd5446181970ec6 0x31a19ac90710be 0x1e1c1bc8ad50292)) (q (w 0x211c4618907032e 0x211c4358335194a 0x1a34307861b0c3a 0x22743b183871612) (w 0x14341e183c70076 0xa2c42f8d1b0e6e 0x238c14482850502 0x234c0cb8abf1106))))) (q (q (q (q (w 0x31e5f288b11a2a 0x302c2bd8a4b1949 0x118444188e30126 0x230c49e87af17ca) (w 0x20a430e88470c36 0x345446980c7032e 0x10c15440c7957e 0x186c4618ad50292)) (q (w 0x193c384860f120e 0x1cdc4ec83850d1a 0x1e1c144828b10be 0x16bc0cb8abf04de) (w 0xcd630e884717ca 0x96402783ef0479 0x1a2c35a89ed0982 0xaa4385823d96b2))) (q (q (w 0x345446985af04de 0x65c55f828910be 0x9e408480c68553 0x1ebc0d681ab0d3a) (w 0x2444154813d02a2 0xa2442f8b590d16 0xcd44238567032e 0x2f9430789070c3a)) (q (w 0x2c2430d88c3157e 0x1645ce40c791e2 0x84c5f18c42832f 0x2ff2154c05119ae) (w 0x1f7c3b982a90886 0x195c34089b90e12 0x218c4298151034a 0x1854063860f0c36)))) (q (q (q (w 0x1e5c044884f0e46 0x18744178c010f82 0x1ec66b822d01ba 0x2ec4ca89d1032e) (w 0xcd61458b5e8553 0x2c084884f012a 0x265405d89d10552 0x2f7430a82fa8553)) (q (w 0xaa4124884d0426 0x6ec0d142a98176 0x11a4145840f0e46 0x167c32e86ab10ba) (w 0x12042fe87010df2 0x153c670884f10c2 0x15343cb874b10a2 0x40c61782430a96))) (q (q (w 0xc014810f0042 0x335c06e82fd0552 0x187410980bb132a 0x6ec203866c8553) (w 0x2ec145872300fe 0x2ec428884f16be 0xb3c188833a881f 0x2d1c2c38b9b179e)) (q (w 0x21342f9840f0f2e 0x2ec30e82a90426 0x2ffc3914311823a 0x247c19dc27f10ba) (w 0x31e418f840f97fa 0xaa41098857055e 0x2ec18888610c3a 0xafc63a899e8883))))))))) (q (q (q (q (q (q (q (q (w 0x84c18888610882 0xc4605d861d0552 0x21846348ad7081d 0x215c18884790902) (w 0x2ec42882a90426 0x215c157840e8623 0x1fc430e8c7d0552 0x63c3b9440f8176)) (q (w 0x65c028886311ee 0x1e5c4e8860f00f6 0xb4c06e80ff0492 0xafc5a281e705a2) (w 0x20bc109884d081e 0x1d2c67882a90542 0x2ec3f8861d0622 0x18040618472832f))) (q (q (w 0xa0463c82bf0576 0x16d42c040c383fa 0xabc0fa875300ba 0x1afc5aa80c30e06) (w 0x84c05d8857109a 0x187430a8c7d0552 0x175c68240c393a2 0x6ec43088630346)) (q (w 0x1d2c63a860f0e46 0x2e6c08387530112 0x2d14011879701ba 0x1c0c15782cf1806) (w 0xa841098857109a 0x187430a80c70552 0xcea011c07b0176 0x30c28c80230502)))) (q (q (q (w 0x185463e80bb13a2 0x1a5c5a240238c3a 0x8c124825f055e 0x84c05d885718fa) (w 0x65c30a82a90c3a 0x334c05d87f10c2a 0xac448f40238176 0x2b840d640c399ae)) (q (w 0xaa65e98750832f 0x1d2c1aa861d0e91 0x1694111875f0512 0x1a1c15487510b5a) (w 0x175c2fb86fb0e12 0x29b43b38081018e 0x153c28984cb12fe 0x298c24b84791692))) (q (q (w 0x12643b2875b0e9e 0x1d446dc875117a6 0xaee30b80c6855f 0x31a15fc351125d) (w 0xd7c3ae42d38c2a 0xcee15785148623 0x2d5a1afc2a119ad 0x36ea034c35500d2)) (q (w 0x36f43a2440f8c1e 0x88c14587608883 0x110e3a885ad0b3e 0x2662286c1570e85) (w 0x82a267c4cd099e 0x3640c844438886 0x1d7c2d3874481b3 0x152e331871e8323))))) (q (q (q (q (w 0x209a2d3cd590e71 0x209a30ac76101d6 0x1204462430f861e 0x11a423584270eaa) (w 0x185449d86ae88d3 0x16843fe446b91a2 0x186630c80c68c2f 0x11ca331c0e50675)) (q (w 0x183406345cd8b9a 0xe8c24c890c8c1b 0xa941a0466d8736 0x198c67d42a586ae) (w 0x12645b2831686af 0x5b44d0466388f2 0x18742cd8ce88d2f 0x9f414183611bf6))) (q (q (w 0x38d420d8cec86c3 0x187c546441b9bf6 0xd841c5841b064a 0xd86141827d050e) (w 0x2dfa20dc61d0895 0x27822cdc8dd15fa 0x267c38b869d8516 0x6dc6798c408d5f)) (q (w 0x1a9c4274703933e 0x1c0e38189ca8d4f 0x1c2e4ac80ad0a25 0x36840db828b1afd) (w 0x1c0a39bc7170e06 0x1c0e39b87170d3a 0x10b64dc87090859 0x22844478dd91069)))) (q (q (q (w 0x110c3a547378b5a 0x1d8e62c8bfa8e8b 0x21723c3c47908cd 0x6f438a42f985f2) (w 0x70439f47158e32 0x32e20e0c71503a6 0x8c4964715884e 0x5441aa83408f5f)) (q (w 0x1ff624c85148fe3 0x20a652687f70df9 0x31a21ac435018d 0x179406342b18562) (w 0x14862dc85208bcb 0x188221fc5b9087d 0x16e416046218b72 0x211e2dc8a788583))) (q (q (w 0x2d42428c5b91679 0x16e43b548578b72 0x217e2dc8b468ed7 0x89a22ec5b908b9) (w 0x16e45a242278b72 0x19162dc86449107 0x11b2298c5b90a61 0x16e4663446d8b72)) (q (w 0x22c62dc8cdc913b 0x31a2f6c5b90bd9 0x16e416345618ac2 0x14d62dc8534858f) (w 0x1fea32ac5b90ca9 0x16e405247fb8b72 0x17162dc85c4814b 0x2932040c081018d)))))) (q (q (q (q (q (w 0x16e460848c38b72 0x238e2dc8c7c91a7 0x31a21dc5b90875 0x264c06341198232) (w 0x17ae2dc85ea91e3 0x114a47bc5b916f9 0x16e459044538b72 0x10f621e80c6920b)) (q (w 0x170a483c5b916a5 0x16e401245c38b72 0x24be2dc8cf0804b 0xbea218c431018d) (w 0x326406342fb8b72 0x264e2dc8b9092cf 0x31a061c0c3018d 0x16e441440c78e06))) (q (q (w 0x1c0e49f88448b73 0x281408384a10b99 0xd2a2e6c3210cb6 0xac5df434b83ae) (w 0xae0888005131a 0xaa32dca57087d 0x18746e0402b8126 0xac0b588298f92)) (q (w 0x16943e4498d82ce 0x1874368499b8056 0x21a2015c02b1336 0x2ee40154869860a) (w 0x1cec20c88d68057 0x26344d0802a9337 0x52426c851c931b 0x26d65bd86fe8a3b)))) (q (q (q (w 0x1b245498a5f10a9 0xc2c23c868510c2 0x1dcc15384730dfe 0x6ac0ab82d30182) (w 0x20bc431861b10a6 0x6ba4e5c9c7131a 0x272e4e389cb1802 0x214a4ecc091035d)) (q (w 0x174c3b949ed8c36 0x3744d08d09027a 0x20bc43182a713b2 0x272c2c38205131a) (w 0x8722e9ccd305a6 0x87600180910492 0xcea4e5c159135d 0xb2c23981c70936))) (q (q (w 0x1c8c61080c10ee6 0x6ac0d7808f1802 0x213c19a872293b3 0x34243a58773038e) (w 0x174c4ec89c70202 0x1cf619d873c866b 0x17c6258aa114ed 0x23c2f78d4900a6)) (q (w 0x20340eb86cb0efa 0x404085873d0392 0x2894351473d8222 0xe5c1d2854508f2) (w 0x75c00a89771902 0x116c0f4830303a6 0x42c088873d1a12 0x357c3a143a581ba))))) (q (q (q (q (w 0xe240bb81d312ee 0x24c0488c21184a 0x30429e8c2482ef 0x203419d849b08e6) (w 0x24404981770596 0x26c40d581af011e 0x12843a44177874a 0x11e440c83030952)) (q (w 0x10845998748874b 0x14f640c896d0606 0x105c02283f10889 0x1c24260818114a6) (w 0x1a2c34686b50c9e 0x21d459b8c6f108a 0x1d2471783030916 0x20e41d2853d12be))) (q (q (w 0x5dc41d884b0ee2 0x27ec4c683350bc2 0xd4c54a8bea808b 0x221a19ac2a71366) (w 0x219c1d8859f0b1a 0x26bc0f143a5873a 0xcc21d8cc291362 0x21ac64843f18bae)) (q (w 0x25ac42288431092 0x1143b8859f0b4a 0x20fc41a884b1072 0x8143458675178a) (w 0x178413d8aa10706 0x4f40b6815900be 0x3c4c681771342 0x26aa022c2e30122)))) (q (q (q (w 0x19d45e288350c1e 0x1144c683870d16 0x183c19a4445840a 0x3424080813d0dda) (w 0x263422281af035a 0x11610280450122 0xcd6345867519bd 0x11413d805f1341)) (q (w 0x17841c240458122 0x3774154444582b2 0xb8c080846f12f6 0x151c18181af05fa) (w 0x11be1bf8091008a 0x154c3b081011865 0x1d0c19d846f0eae 0x42c5aa830312f6))) (q (q (w 0x11be089837f0202 0x183c4ba81771489 0x1efc3e485a50da2 0x3745aa846f008a) (w 0x1164c6837f0216 0xbea02ac05f00a9 0x10ec48641778426 0x11be2be807c8877)) (q (w 0x1522245c2451a49 0x1a8e13b853d8b6a 0x994126846f0a42 0x122c2be83e90afa) (w 0x1a8c127448b8afa 0x184c2ca846f0a42 0x9942be848b04a2 0x213c1f08772849f))))))) (q (q (q (q (q (q (w 0x339c3fc43e190b6 0x6b4063446f89b2 0x18ac38886930706 0x26b41f085e108de) (w 0xb5c1ff82d900aa 0x16c306822d0b76 0x1864132825100be 0x160c11b857d049e)) (q (w 0x93430685950512 0x93c30c857d04ca 0x93c2be860d14b6 0x93c15d857d09fe) (w 0x16ec1588ae280ab 0x165430c824d050a 0x16e132857d0c1a 0x93c15d857d09fd))) (q (q (w 0xd541448cd28563 0x22844a5884e87c3 0xffe4d686710b4a 0x1864126868b0512) (w 0x9942be860d0b2a 0x12ec1a1448b849e 0xa2466983550dea 0xbfc1f083428977)) (q (w 0x81417480dd135e 0x17e4d6805f046e 0x17c29e84bb071d 0x94411b85830b4a) (w 0xaec1328595049a 0x183452d8619135a 0x233a02fc57d049e 0x1bd426887f9194a)))) (q (q (q (w 0x160c297828919a6 0x9440078595049a 0x26b41328a0d0752 0x93c3068a5b0c32) (w 0x2e2402fc05f0afa 0x122c33a867f0db6 0x93c02a805b0afa 0x1562be807d0562)) (q (w 0xc141448c49196d 0x9942ca824d1712 0x16c30c860d0afa 0x112c127805505fa) (w 0x147c21e40558afa 0x1b6c02f405b91e2 0xffc34586750cfe 0x154c6a98cdb05fa))) (q (q (w 0x16c5c485e51a26 0x15412682850b76 0xaec30682650b2a 0x1f42be824f0c32) (w 0x93c15d84ff0afa 0x5ec0ca40558afa 0x183c1f4405f9316 0x93e0eb8442849b)) (q (w 0x2ac2128c78f12ed 0xa644f942658f1e 0xe3e38f82b1850e 0xf86307876f039e) (w 0x2714643827d13e5 0xe3a1ffc60f0fda 0x183c1ff874703aa 0xe3e1f083730716))))) (q (q (q (q (w 0x353c5ed8bcb0c11 0x7445db871f0ede 0xe3c40881d9049e 0xa24479438f8a0e) (w 0x2fcc2f787ba87c3 0x1e4c3a3871f17b6 0x1a1c270862687ff 0xa645c5443d8bae)) (q (w 0x75c0ea88110e3e 0x12ee403881c8917 0x3222245c7470916 0xa344e2838b06da) (w 0x73c647881c89c3 0x205441084e10e3e 0xa8c40e44e18916 0x147e40a882103a2))) (q (q (w 0x122c28f84e11021 0x27141478b9289c3 0x122c0ec8811156a 0x13843b784f9103a) (w 0x69c04581888a3f 0x27c0358bca8313 0x21c337452f8352 0xdc0c48b8d0a5e)) (q (w 0x6264108815166a 0xe2c2bec3231911 0x6245db881106e6 0x1dbc27c851f0e3e) (w 0x20720c4c48b09c2 0x6260c48513071e 0xe3e40881d90e19 0xc3a270c01b0a2d)))) (q (q (q (w 0x73c38f8299050e 0xc3e3b784e1103a 0x72c0e781b907fd 0xc3c0c4881d0a02) (w 0x12ea0e5c8070ede 0x1dbc0e5881103a2 0x129468385168397 0x20443f68c88861f)) (q (w 0x4c45e583ff976e 0x2edc40844a58396 0x3540c18c890a5e 0x1d4035830f094a) (w 0x72c40a8821013e 0x21c04587ba861f 0x12ee00d813a894b 0x2044270cd5f176d))) (q (q (w 0x72c40a88211912 0x33c25281cb01aa 0xc3e0e5830f0976 0xb5e11682d70d41) (w 0x33c0c181a70f75 0x1ac00d8bcb0266 0x271440884e10396 0x72c40a882100e6)) (q (w 0x99c1bb4183861e 0x63c4ff82d6834f 0x1eec5db80b91b12 0x72c40a88211796) (w 0x60c2be8811024e 0xb440b42d7861e 0x27c01082d70112 0x60c04f402d8306)))))) (q (q (q (q (q (w 0x362411683328307 0xdfc0c184a5176e 0x17a418788151042 0x6c0168133019e) (w 0x322440841838396 0x6c01685e90306 0x357a04dc09b005b 0x60e41081cb102a)) (q (w 0x20445db8b8d0359 0xd401781cb1266 0xb5e0c1809b005a 0x6a40928d451795) (w 0xb401781cb171a 0x60c1ff82d70136 0x2f2c098402d8396 0x1c3204dc7e3045e))) (q (q (w 0x24cc04d87930386 0xb438f81cb0716 0xdbc13481988137 0xe3c0e5809b138a) (w 0x180a04dc02d0e3e 0x20540e5809b191a 0x26e016871f1042 0x321c092c5171759)) (q (w 0x354016838b025e 0x6ac04d8187030a 0x61c1c781cb1796 0xb438f8bcb0356) (w 0x2072097c1cb0136 0x76461f41839abe 0x6ac094802d0e3e 0xb5e0e581590136)))) (q (q (q (w 0xe2c4998295171d 0x6ac09382d71022 0x1c7c0e5812f02b2 0x26e40b809b005a) (w 0x26c3c981c30305 0x1c7c41088150396 0x2ba2016c48b005a 0x2f6204dc4ff09a6)) (q (w 0x1694433412f8c1e 0x21820e5cc5b0307 0x73465842d798be 0xed45b98b870012) (w 0x74441d430f89ea 0x1d3a199c82f0ee2 0xdde42687750392 0x2d021c7cbf10445))) (q (q (w 0x17f422543ff8a12 0xd4c6bb448b8e02 0x216c42181490e36 0x22da252c8bf0f06) (w 0x2bac2fc44bb9536 0xb92280c30509c3 0x250a104c2e70412 0x2af443942e593ae)) (q (w 0x1f2284c009001e 0x14241ffcb3507fe 0x1834290862d0402 0xb9414c89ef0c1e) (w 0x147c00983fe8a3f 0xb94290829913de 0x804306860f0c5a 0x15744a289d487ff))))) (q (q (q (q (w 0x14be00985ca8a3f 0xffc14882970021 0x15f6690894312c6 0x16564f782991485) (w 0x16ee19183290019 0x172e4bb81c30029 0x3542e58295000d 0x5ec14c8077031e)) (q (w 0xdcc27e84ef0afa 0x4bc3118595114e 0x5ec2dd838a82f7 0x2c8c097859506e6) (w 0xa5c1ff8bfc82f7 0x15f64a18291038a 0xa4414b83ff1a15 0x5ee0bd89430afa))) (q (q (w 0x5ec4a183ff18a5 0x2c8c3f68c7e87ff 0x5ee2ca817b07fe 0x5ec4658d210151) (w 0x5ee1418bfa8153 0x1e4414382e504fa 0x866112821887ff 0x2a43d685a107fd)) (q (w 0x8b416c800c844b 0x2ec10c43ff8716 0x23445518c3a8433 0x66c27c80a90632) (w 0x1dc422687888afb 0x26ec3aa45958ef6 0x11e42ca81b30e92 0xd5c1d1851516e2)))) (q (q (q (w 0x411880bb0312 0x16560cd88dd0c26 0x2e1c4bf81b30e9d 0x8c427384cb0b2a) (w 0x6cc3bf45958336 0x1dd461145cb8eb6 0x172c2ca833b0366 0x6ce0cd823109ea)) (q (w 0x36dc0d981bf0af9 0xc6455182230152 0x6ce0cd81b309f2 0xaa4144860f0321) (w 0x75439941918e8a 0xa243078d9713f2 0x8c627c81910532 0xa9c5b282fd1551))) (q (q (w 0x2114460842f156a 0x2d94501457d8c26 0x20ea2cac6b11966 0xc9468545cb93d2) (w 0x19ec2ca847d18da 0x8b417e85cb19be 0x88c13e82870716 0x184c1b9857d0b42)) (q (w 0x405d818901d6 0x13e427781910462 0x16b46cf88d08323 0x215410588910b3e) (w 0x1694307885a8463 0x93c118447d909e 0x64423e84f90322 0x353c3c787c08323)))))))) (q (q (q (q (q (q (q (w 0x21541a582319842 0x64427c83190e8a 0xa646e882228697 0x30841438d4f0f1e) (w 0x165667b89768afb 0x16522e5cbb5035e 0x13e42e58a611656 0x13ec610843f09fa)) (q (w 0x13be0c8857d09de 0x232c3ad81d50e5d 0x144621819689f7 0x13ec277815917aa) (w 0x13e46108ab50afa 0x6cc11283730322 0x34246d1405189f2 0x8960858b98832f))) (q (q (w 0x75c0cb8c2104a1 0xd2c10581d71122 0x64402883190e8a 0x75c631405189f2) (w 0x64464d88548323 0x254c68e41918e8a 0x2f3403c420b9b66 0x88a128cca7011e)) (q (w 0x1dfa105c2510416 0x35fa128c75b0392 0x14c0d6434b811e 0x110203cc079013e) (w 0x1e4047834b0392 0x64446e851507b6 0x11f4128897f059a 0x1441bb819109ea)))) (q (q (q (w 0xf6c531820a80f3 0x1444bf851507b2 0x82e27a80790176 0x3ac5ba811f1375) (w 0xa1c295411f8292 0x94603c80bb003e 0x72e12881cb0415 0x1cac3bd81c70ea9)) (q (w 0x184c08f87208417 0x71c05d81890002 0x71c39787251846 0x82c27a80790996) (w 0x308a128c05109ce 0x1443ba877f09ea 0x1564302434b84a2 0xc241c587890c5e))) (q (q (w 0x1754589437385fa 0x2d942e0878908f2 0x19dc35886eb19a2 0x7c1b98cdf0cf6) (w 0x184c0758771054e 0x9445c3834b0002 0x82c03c80bb0312 0x103c02884e70396)) (q (w 0x184c08f87948397 0x1e843b48c230002 0x72c3cd87a70e7e 0x6cc26584e709ea) (w 0x1e405d818900a2 0x391c2d0876c823f 0x14408f8299050e 0x183c49a407980f2))))) (q (q (q (q (w 0x1df203cc11f00f2 0x343c3968757038e 0x146028811f00f2 0x184c41d86110975) (w 0x37fc2ba88b4823f 0x1ae43208339068a 0x22dc2138b850d7a 0x20ec153811f0c22)) (q (w 0x62426580010c26 0x1f5208fc77d0176 0x31120d9c3231482 0xdc41b68d0b13ce) (w 0x4040d581b30716 0x86a08fc051023e 0x38840d9ce35039e 0x47c1c5837106da))) (q (q (w 0x2c620e5c2cb1486 0x6cc128c28f04fa 0x47c0e583290646 0x47e02882cb1486) (w 0xe20d9c29519d9 0x16b40d9829d1102 0x385c128826f0b42 0x33b20e5c051023e)) (q (w 0x2cbc000429d8b3e 0xa2414e8dfa8673 0x9440e582230506 0x86a0e5c0511c2e) (w 0x9465fe8e35039a 0x7ec14ec959061d 0x47c278805104a2 0x80414e41fb8396)))) (q (q (q (w 0x47c278805103f6 0x7fc14e41fb8396 0x13c402881cb03f6 0x113419c411f823e) (w 0x182c45d861317da 0xe4151820103fe 0x2ec0c484e70996 0x25645c381b716e6)) (q (w 0x11345d1403980a2 0x126c44380010c26 0xe44378515095a 0x6dc5b980bb0312) (w 0x139c4ac8b87015a 0x185a01cc0510996 0x6260dc88d1050e 0x1e142d08a990445))) (q (q (w 0xa1c61d41898312 0x2a44f781890f5a 0xe608f80510072 0x14639c81cd0f11) (w 0x25da054c2fd16ad 0x62604880930712 0x37740e5c59f1089 0xbf425482ab106a)) (q (w 0x7ee17582e9054e 0x1f120ffc8651615 0x105c02142018bae 0xb440b881d0e3e) (w 0x17441ae8a490686 0x1ad432986410e0e 0x109c5c281490d7a 0x1e7a14ec0bb1832)))))) (q (q (q (q (q (w 0x16b4447889f1186 0xc3e1418db485d7 0x2cc219cc6431555 0x24e4290434b89a2) (w 0xae615c87c086db 0x544bb81d90f81 0x2114493878486e7 0xc601881308713)) (q (w 0x6c5b282a7158d 0x11ec22543d988f2 0x31cc44843db926a 0x2b7c16d8cf8881f) (w 0xb6e14282811bba 0x23520c6cb610319 0xa1411d44419a76 0x59c4cb423b87d2))) (q (q (w 0x13be0b589a08977 0x12ec5f883611759 0x56c144828709de 0x56e309861d035a) (w 0x302a1b0c61d0a41 0x9e6049836104f2 0x175c50a415b82b6 0x11be2378a5a8977)) (q (w 0x16f4213861f09fd 0x13c6349838089df 0x15a427784f58de2 0x112c52d85d719a6) (w 0x1c42277c5a5196e 0x13bc31384fb89e2 0x175c66985a5196e 0xf6a277c44b14b6)))) (q (q (q (w 0x175c2fd84790a22 0x13c4380452b8896 0x1a1a278c4cb0a56 0x209451084f109f6) (w 0x112c52d8cd309de 0x289a277c61d062e 0x10ac278c9dd0b4a 0x9e4277861d19a6)) (q (w 0xeb20adc61302b6 0xfa4215cadd11da 0x184c0ad861d0a42 0x84c1b6802482b7) (w 0x56e111827902b6 0x5a60b4816d0f7d 0xe2c25f835112e5 0x2fb43f68323160e))) (q (q (w 0x211213cc8390506 0x95c2cf8bed050a 0x95e05a80bf106a 0xccc06e84ad03f5) (w 0x161c22281af040a 0x212412b87bf0122 0x178431486870baa 0x2c1c407882f06f2)) (q (w 0x212c30d8bf112f2 0x257460941fb8c1e 0x175c42482870512 0x1a4c33e81fb04f2) (w 0x12fc35e86bb0e1e 0x212c2138979160e 0x4f4307861b1072 0x292400d41fb97e2))))) (q (q (q (q (w 0xcb41c5860706a2 0x242434a878884af 0x2b2212bc2571056 0x142a13cc9fb1b26) (w 0x1cac45b8479039e 0xc8c1438d930c0e 0x26fc71488c50ef6 0x1a1435d86c904f2)) (q (w 0x25f212bc28304ae 0x32ba13cc38b05be 0x95c13c8323065a 0xc2c71442578506) (w 0xc8c4e287eb0436 0x27ec14e8bde8437 0x287c06e83d90a2a 0x206a13cc2230506))) (q (q (w 0x161c102827916ee 0x287c06e80b902f2 0xa244be835105ba 0x95c10d82870716) (w 0x2fc409e860f0c36 0xada10dc2230506 0x29d40ac8d470406 0x2fc4141821b0fda)) (q (w 0x56c051822303f6 0x178452e886283f7 0x86e24d8b328407 0x95e182847b0b65) (w 0x238213cc1150b85 0xa1644a8d030b3e 0x250a14ecabd12ed 0x54435b42b78a2a)))) (q (q (q (w 0x145418c42df9236 0xde60e2885c86db 0x80e10185e1105d 0xa1414687ed0019) (w 0x164038809e888b 0x3c494849b175a 0x126c5d644ef850a 0xdac1b7800d0526)) (q (w 0x24a403884ef031e 0x46c0078129025a 0xa1405d8003022e 0x4a614285928237) (w 0x4ac117812d8716 0x4ae05d8003022e 0x4ac09d8a130b75 0x46c05d8003022e))) (q (q (w 0xc3c006412b850a 0x4ac06a81271502 0xa1405d8003022e 0x4ec0c38124824f) (w 0x4961948293045e 0x4ae08d85151759 0x4aa09dc2851651 0x46c0938125088a)) (q (w 0x46e05d8003022e 0xa54096828f0b75 0x2ec00181170236 0x368c3e44117850a) (w 0x20b45d5881a8237 0x88c6de82eb103a 0x1bcc633412598da 0x157c14782890446))))))) (q (q (q (q (q (w 0xa142c583a90ac6 0xa5455c8cec824f 0x49418b412b851e 0x160429f812590a2) (w 0x14c02b861b0496 0xc8c16c81930332 0xebc05d860f103e 0xb4c2db829906d6)) (q (w 0x49c09581fd0512 0x14e2c585150c3a 0x160202bc3af0249 0x63c02b853f0926) (w 0x7f405d832305b2 0x100c1fe838b06d6 0x16dc02984fd09da 0x4ac1b5828905a6))) (q (q (w 0x162c09385150c3a 0x154c42382d280a7 0xebc09380530656 0x15e14283b480a7) (w 0x24a2092c28512fd 0xa145314127850a 0x4b614289368257 0x420c3c2850945)) (q (w 0xa140064011850a 0x1e1428006801b 0x10a2175c28510ad 0xa1450c430f850a) (w 0xed614284a68753 0x2cd21fec2850db9 0xa145f44403850a 0x11161428cc28853)))) (q (q (q (w 0x3622249c28514c1 0xa146af44a3850a 0x138e14284e2894f 0x32f2277c28514d9) (w 0xa1427944fb850a 0x14ae142891489e7 0xa8a29fc2851845 0xa1412f42a3850a)) (q (w 0x1566142868284bf 0xab22afc2850ded 0xa144d342ad850a 0x115e14284568ac7) (w 0x241a2bec285123d 0xa1425a4593850a 0x16561428cf8896b 0x362a2ddc28516fd))) (q (q (w 0xa1457845e5850a 0x181614289928c07 0x14ba061c2850185 0xa141ff452f850a) (w 0x181e142864c87ff 0x345a142c28505b5 0x1fb40bd42db81d6 0xe541cf417b84fa)) (q (w 0x1694432439f8726 0xea40b081928c13 0x182430d887a8c17 0xe4c1ca8a3e8c2f) (w 0x18b62d68864872b 0x18be1c983911995 0x21ea316c62d0fe5 0x21c2321c60905a6))))) (q (q (q (w 0x12f426584d10a26 0x183c30d888910da 0xe441ca86ef0d76 0x190c304887b0726) (w 0xe5430e8830872b 0x21921cac60910f6 0x2192326c8770b52 0x1f6c3cc46538b3e)) (q (w 0xe4c1c8862f0986 0xe4e304887a8723 0xe4a304cacb00d1 0x303c1c6466f8c3a) (w 0xe443cc80910126 0x18b41ca88130c5e 0x190c1cf86ef0d76 0xe3430b886c871b))) (w 0xe54409862d0426 0x71b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362001441),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(13,14564114486),(15,2072806),(17,127005874454574),(18,69823804974937088873193587),(21,968376735967207562),(22,12214255649),(24,6789163011584847675527),(25,7969898747490334834823),(28,9335047883686570516513),(31,1035928528602734689),(32,86446239720617418101612566),(33,4237528169261099874800303179665015762296455185),(34,4685796232327512740683547532599351),(40,9150287701274698194977),(41,8892389108201450643613),(42,1941675),(43,116561924391106),(45,75264524655616365983866994),(47,544759510679549846363074297994),(48,8486484144393913065499),(49,70729650663315482233585806),(51,12618117929805699014681),(52,7708108006276379231926934898696224),(55,5801393134317497642352485331558432),(60,9335047880387297435681),(62,1917158),(64,121510666362994),(66,1080950779504091151),(76,846820508149126327687409426454),(77,1053962170041901149),(81,14362820694),(82,76473265944722270825103475),(84,11806749441829015871520),(86,1013431425616298014),(87,2028471242300489109506482273075206),(91,2398328948755641090062),(93,1581239),(94,1008911879311573025),(97,8892371076209278574706),(98,64987511238522682488291475),(99,864778000343646241),(100,711654513233231905),(101,126034796605192810220724249),(104,64383048328715367900954771),(105,136904768463029),(108,544757696220778661555605741707),(111,517286689366230118061172669833153459150879),(113,9297861641219789971484),(119,8080642278820653785222),(124,100617461899411),(134,8855405529915917942896),(139,7121154867514808877195),(140,1121523863517569138),(141,95667310641286),(143,9335047882586253582369),(145,16107618358),(146,1139534415615557826),(147,977399330331181209),(148,869298643206905995),(149,1013429227600052418),(150,9150666051479267770566),(151,16980517037),(155,127008761110697),(157,123709488119965),(162,131954281029696),(169,122407096840672632358789126),(170,58035339135439730027274273),(173,8523359635189078581294),(180,8080511661237051899962),(184,2535600816706162261670368614023197),(185,15436316700),(186,544759510679549846363074363538),(187,8523359632991129526387),(189,7121231429258632699934),(191,9150666047630171045977),(193,1597547),(195,1121520016837673154),(196,67706930236360894014677025),(198,75264524646608067821486232),(200,1008911880117485601),(203,87421711638607),(206,8265006138415116664865),(211,1135012671898730676),(217,1085473625149374542),(224,711652313672458273),(229,131953878229050),(239,10604134430),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(246,1008893188151312417),(247,15436529718),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(253,319903810704974000150495044510097257422894),(255,156547503123621811077211596800599508926496),(256,37783396492984790827851801),(257,1135012671697158205),(259,11437526291494759424041),(260,767611684168065468537604784168),(261,8043483061251782426657),(262,75264155680200296123195561),(268,106114550390918),(269,1013428127752511641),(270,8671005642625087955083),(273,1425454),(274,8265109706363072757856),(275,569508639874179046496250413171),(276,16644882552),(277,8523413684433464967302),(280,7932964730245274017856),(281,900821639964467334),(282,8597025012095827361942),(284,1059731987518848873676346228762),(285,128654941479084),(286,170159794802573447013674270623783740243994),(289,6862977020473640075402),(293,837765199746654346),(294,2072816),(295,1008889885924794401),(296,58035080944080241179099169),(297,1053944579064422538),(299,36574175444400187866800160),(301,1414190210337841178),(303,12080996520),(306,67707778714529591104512096),(309,136905372786861),(310,623988277804297955955510034580),(316,7932937721842857205875),(322,1121528813870317743),(333,131956429242426),(334,67706930159792552986853409),(337,139103321997465),(338,11585073224685896048666),(340,16107372568),(341,15436562490),(342,1085470326815875247),(343,1013429227599626264),(344,15705055377),(347,972883083232673825),(348,58034195383254618657792033),(349,1794162),(350,12765583798203610259485),(351,1139540462861721661),(352,837769598262722675),(353,8634085111984552419361),(354,13872496542762008059929),(355,6863017558368448749683),(357,1008911880117420065),(358,702645114417717281),(361,1925234),(363,9150593972439249518625),(365,11437526309087280939033),(367,27506087995559712257204246),(370,1008905832937685025),(373,76171514199764863985320051),(374,9150422813657874776121),(375,87421241925678),(376,1022435325195247754),(377,1121530462734835865),(379,1121496924475826326),(380,5801363423756776280258862247706711),(381,8523359632990861049971),(383,981886983951990811),(389,37783396492986988307603485),(391,1121515618656944322),(392,15436283928),(395,14362787926),(396,1008911880251703329),(397,86871284777103),(398,8043613682685285965914),(405,139104932995265),(407,1121498023584800846),(408,72846488039983529633185824),(409,8265006138415385100321),(410,11843327641718031310870),(411,9150454358654328406168),(412,2535600816705977789725482202652727),(413,123709487775768),(420,8486511163792654278743),(421,37783175050993312446734415),(427,1013393482733314071),(431,1040432681274695731),(432,15235244147),(433,132504104452126),(438,972883083232739361),(441,67706930105748257946779681),(443,878307490923741217),(444,8855301908088200896543),(445,9150449851754554531870),(452,4868238865723254535751849076211744),(454,1040400241520042043),(455,87421443170350),(457,1916995),(458,548919),(464,14499591248083033849922),(466,69822771871648333361782806),(467,120408805597319),(468,995415927595483293),(469,1135030266232520905),(470,9298280541962477576307),(472,64986219916900675764797586),(473,120408805466259),(474,1121515617918664857),(478,58035339139943329654644769),(480,194620672491619),(484,117661167575174),(485,16175153345),(490,249111617477254935836288426313509052342298),(491,8634040080387332194393),(492,537320987417808517285672173590),(493,1117021365481447511),(496,9187564043226314186934),(498,12175328513094859710474),(500,1966314),(502,19109802617489906538005272892369387551),(504,596758430171141572831266406432),(507,1693488165703065656),(510,75264524660127665011499202),(511,869298093719462027),(512,864777999537676319),(513,1139532215182966941),(519,1008923974476439630),(525,16644530296),(526,116010826260627),(532,106114953109646),(533,76171514199764864320847987),(534,126035128862779262621941786),(535,8855446079355061403737),(536,968391028141899890),(538,120410953375858),(540,878307482668359705),(541,69521278381153046150840435),(542,4237311749011185027091816076414821594164592668),(543,981901281160478835),(544,9298276029017134923869),(545,1008889883777048600),(546,842273747646120104),(547,37783211944481458322112544),(549,16644915320),(550,299616249518986732075724759071),(553,9187460449436949430387),(555,8892375600152152965314),(556,63145348291007673556275872826944610333),(557,968361341193633816),(558,76171514109684623221391475),(559,56826155056903920744022156),(561,3579439765654531617179110517549393493321203744),(562,12618090910408166268998),(564,846825948315481241548315213846),(565,326708295049998853493360253717230616502304),(566,121510196109427),(567,1135035759427559515),(574,16980115520),(581,15939103901042480971832),(585,995413729243398294),(593,136904298741917),(594,38884340917427581238689006064270499872),(595,123708078530713),(596,9150449853955188408377),(597,123157517303862),(599,1121523314298642585),(600,864778000074915873),(601,87421711728779),(602,7121285483449277431961),(603,2398346975798534291481),(604,67705232969259177191153689),(605,13873000950870357991480),(610,9150666030035837517881),(615,117269494288334069109948482),(621,123315045737123898500644930),(624,36574286156377732552261664),(625,8892371098751817441474),(626,96718677800160054364004384),(629,8080633257327412322444),(631,1013431426891710658),(632,1135035759427330109),(633,1013431425616593053),(634,203963769520184),(637,8302030247998388715677),(639,15705260122),(640,36574286156377732552253472),(641,170978420654112),(642,1135028616763613340),(644,8265019652512937033761),(646,48060594305462168882036760),(647,123709823836313),(653,118211795427475),(654,940939013525403961419945697309),(655,1053965470993203233),(656,15705333875),(661,810744151738220686),(662,309512515282083774287235506198),(663,7933018772341022417032),(664,9298280537015010918515),(666,981902925864427635),(670,1085497817828180134),(671,123709488201922),(672,15436873824),(673,905307647472943244),(674,14497276099),(677,819734300642762767),(680,13282160193960348811304),(683,1085494518957400233),(684,9187514500331140088002),(685,7932928700348475007112),(686,1008911880251097121),(687,98967590600871),(688,58639691477374793608675442),(689,869296444452053127),(690,614090803558139176332473483398),(694,3247018813573319352342),(695,614076899472173896322188918918),(696,8265123235304366096417),(697,96723216208178772049739808),(700,34760011924706101771755546),(702,132503232209071),(703,9150643526327190954077),(706,27808651527886044909617183),(707,1058442130840871051),(708,1139547611097522223),(710,136904701403248),(713,623997044324473765766668763251),(714,9187564043223227007144),(715,126456051654710),(716,1966310),(717,68010157901031067291451425),(721,1035948325248360595),(723,1116971880478400527),(728,4612231017211802386520),(729,4464621020978478514208),(732,41875712444584986988392238206501191712),(733,123709756555417),(736,13651113095329869389874),(737,6863013050369096867955),(738,8523413677836462268531),(739,8634085138376321482785),(740,106114952863856),(741,554662123229376869632549404705),(742,1121514517198987417),(743,37783211994006760236449824),(744,138553498665084),(745,623986766646973886522026549280),(748,13872496542212319518776),(751,287236849089221411937397956634),(752,1135009371148263485),(753,107214665932886),(754,136904298946754),(756,972877035583225992),(757,1135043461982658675),(758,9150688560678224183411),(759,120407194738827),(760,16913399932),(767,1121523862846480534),(768,131957033476281),(769,139103322169538),(770,69823768112991732306780275),(771,8302030249098034733250),(772,517287690242628605853346771535619414253600),(773,66196068195332123476000915),(774,2072690),(778,8855256894083166822423),(780,1532018),(784,1135035763589070963),(790,1425475),(793,14351864145614343323654),(794,13651153631026661179442),(795,262474119626695491017844785186),(796,14942159955973048975366),(797,15089733908562725388294),(798,86742604520875811462660118),(799,3514655),(800,3547451),(801,933955),(802,569508639874179046496250486899),(803,3219733),(804,126035128903319903525101618),(805,3449113),(806,1884227),(807,3416349),(808,3514653),(809,925763),(810,7785363769252576936051),(813,1013429777086955635),(814,3547423),(815,2398346977999235465258),(816,3186983),(817,846826250805483333048840445974),(819,262473513392659557448776220682),(821,8523229028602338467990),(822,1121522766153703619),(823,1531971),(825,118209245339783),(826,3383607),(828,96723363809152957745594400),(830,3547447),(831,3383611),(832,3416379),(835,14020088512500852293692),(836,711649014735487006),(841,3547457),(843,120408268595339),(844,14942313105852063088706),(845,1035908187906162790),(846,132504037236800),(847,15052993570294320398402),(850,3187019),(851,864776895596863519),(852,127008761258150),(853,3383639),(855,864778000343236641),(856,3514711),(858,3383643),(861,3514715),(863,1044962122311065775),(864,1080944184179867760),(868,3514721),(869,702641815480746012),(871,1116972981198831736),(872,1053922586415644778),(879,37781108803955435071840278),(880,1135039612953878729),(881,14905473674646081077292),(882,8523224525002308313241),(883,1121528812863414441),(884,87421711728787),(885,3416435),(886,6862891440529069260833),(889,136902151151773),(894,36574286124867380446691360),(895,11585118278274758623261),(897,8855301948774091194429),(898,15101173917),(900,3416445),(901,123705662578718),(905,3383667),(906,309520072913274905323253260317),(907,864778000343892001),(909,11806208973589243494429),(910,11678122000),(916,1966267),(923,76170370253843043344187423),(928,8523269561548874702986),(929,684627416971264024),(930,1008911879848075288),(934,100615985438855),(937,594282250333222840224126910603),(940,277331515939597768003812868140),(945,3914950763908924189811467533164577),(949,8523377665534265466995),(956,19647258430245742634549270),(963,1540350375411466262),(967,118208171483271),(975,36574286205931623916429337),(980,968370137823649937),(981,131956429504602),(983,105565397712942),(986,616566985867709920896671506464),(987,8892199937223676985390),(991,837749804301860922),(992,864771402066083904),(993,27808651527870649867649038),(996,80273610948686),(997,16107659376),(998,8043645194137707954209),(1000,981864992377716826),(1003,36574286084320138514333728),(1007,940939013525403965817992208413),(1010,1044962122311000233),(1011,824242854582894678),(1014,106115020071065),(1015,86446239720557494717898774),(1016,94905288935630121780789279),(1018,9297870661063897899023),(1019,1135026959375114318),(1021,69521278376613707965841523),(1022,16711950551),(1023,131956429299887),(1024,63140865388219903370051416335550316610),(1025,87421443186823),(1026,37782510941183410327478304),(1027,15100985398),(1028,309521584070549423609117614102),(1029,684613669787197518),(1041,67706967156870089911959585),(1044,102814136221830),(1051,8486466127797655748697),(1059,9298280537014675341427),(1068,8855419042361449373723),(1071,8523233532200489115763),(1076,309521584070553915114050027549),(1089,6863013045421294633075),(1094,9664602128),(1102,9298239943588489093232),(1105,931005870987166365753912754266),(1106,12654984380961251581974),(1108,284752808613717738307371589657),(1110,74962256293718160435380270),(1112,579425761747684947183067717747),(1113,1008911879848984609),(1121,1135043453391888462),(1129,6863013045421898522739),(1132,15100256345),(1134,864778000343957537),(1137,837770147750289523),(1139,44131105699797613446176793),(1141,616564265231213465769741877280),(1142,9187564043226314383574),(1144,9187564043223428407410),(1145,9187564043226314096814),(1147,9298280537012527595635),(1148,8855279415932480438384),(1151,824254950284402785),(1154,981904029939548275),(1157,136355549806712),(1159,16108011694),(1160,3383583),(1161,2629919),(1163,7896026206101245640838),(1164,16913318012),(1165,10551947470165694996502),(1166,238048629948448),(1168,3449209),(1169,3088705),(1170,9298167939323516395550),(1173,1040455772025577647),(1174,15436611648),(1175,6863013050369298194547),(1176,13909362977973501091862),(1178,15705309280),(1180,1058448728514674830),(1181,8855419025868775497821),(1182,86441553801713007995387935),(1183,8855301932278463569979),(1184,10551947470165694996494),(1185,1008911880251637793),(1187,11437526296992653131814),(1188,66498742214450520209424524),(1190,2629947),(1191,1445688469694595114),(1192,309514328670813196232205615135),(1193,139104396075240),(1194,1121523864993988761),(1195,2398346963154150539278),(1196,15101141145),(1197,309521584070576447957808676896),(1198,16711950489),(1199,118208171548814),(1200,118208171557017),(1202,16107913306),(1203,824250001945419890),(1204,13023964301730452537376),(1205,37783396492986988710068253),(1207,2842939),(1208,2580767),(1210,1134987379708313724),(1211,1008886590141939808),(1212,6862904954082770862138),(1213,1116998272919207993),(1216,16980386011),(1217,11843201539279130247199),(1218,2810167),(1219,3449175),(1220,1292580927314640918),(1221,990895282651816076),(1222,118210050777247),(1223,26296202859679909463449626),(1224,2535585955985303265378411156332566),(1226,1040432131183337622),(1227,128652659474566),(1228,14315123807345938333762),(1229,1135030261064368207),(1230,16107421726),(1231,16107700288),(1233,87421510426771),(1234,12618009843414642122777),(1236,3579082729848245288992),(1238,15704997946),(1240,14430003350),(1242,37782326473739374294351901),(1243,120410952949907),(1244,3416411),(1246,66498447057536491931697290),(1247,12765664863547799822362),(1248,1135013217291862062),(1249,11806461178467179749408),(1251,7932964730244871307328),(1252,1121528813870080169),(1253,788217356501565579),(1254,16108011715),(1255,1044962120432017583),(1256,1040432130981970062),(1257,15436333086),(1258,15704768542),(1261,864793938631483456),(1263,12885426223),(1264,12886327360),(1265,15503745190),(1266,2398328948755641057294),(1269,16108044367),(1270,129205501902912),(1271,1008911880251736097),(1272,120407194837142),(1274,11585046203638290464813),(1275,70728027219216661935603818),(1276,128657894260832),(1277,1135030266030686301),(1278,63475689917244338323857497),(1280,864792844959056016),(1283,37783211921949166198521888),(1284,3752530530693246216296961308573718),(1285,7969898772231695442056),(1287,37783396497499936803749944),(1288,4685689757393953241241532473016346),(1291,9298275992726473170974),(1293,6789090952341408063631),(1294,6789163014883785252999),(1295,55616786497414924738887814),(1296,9150639008432972570679),(1297,8265127720761850642528),(1299,1134992873239355453),(1300,1116976274834137143),(1301,15827824379233628250182),(1302,138554572243023),(1303,6863008486290155315225),(1304,309521584070553912365539541018),(1305,79172421296206),(1306,1441218405574565920),(1307,76169447853639547732762748),(1308,96216797241383),(1309,7084369466306188484638),(1310,1116999922856960055),(1313,1008893188419747873),(1314,309519768837001462063827255318),(1315,8633913992245169840270),(1316,11585073225236054728730),(1319,1693481561116835896),(1320,1396207697464320022),(1322,118761685377159),(1324,12765664862997775466522),(1325,16913350780),(1327,12987070831177367224352),(1330,2028466290842674116885172300431366),(1331,8634085138375918829601),(1332,8486340029207381065789),(1333,15101263965),(1335,13872496542762007986201),(1336,113643639274792352479641625),(1341,87421510361227),(1342,1117016417008984216),(1343,8080538682834816122944),(1345,36574286124867380379582496),(1346,8043428983966091452445),(1347,1040432130981806131),(1348,10551929440923711389721),(1349,1080950778497605665),(1351,127000640020519),(1352,1292566082363932698),(1353,1121520016703504534),(1355,1292599617871151129),(1358,8486367051903113371681),(1359,12765709902292852490266),(1361,8265010635967833505825),(1362,981886983818403975),(1363,716158662482206859),(1365,916113412467674390415538610231),(1366,16926990841650492131721238),(1367,10551929453568162258958),(1369,16174620718),(1370,139101174431901),(1371,6789090952341408063623),(1372,16174817359),(1373,309517654397557380915957006361),(1376,118761685926023),(1377,9298280541963685781725),(1378,15101296729),(1382,136904298954967),(1383,9297870667660967288857),(1384,10551929453568162258970),(1385,131957166932080),(1388,27808651527885493341773846),(1389,8276094665860160089353458796740640),(1391,1121530463808970968),(1394,12765561280205473407007),(1395,9150296712868308394014),(1398,74961333740315296645193758),(1399,1843413),(1401,136905372827879),(1402,10671538315),(1403,4543789635498434097596882393235481),(1404,8855148809893817745441),(1405,1008911880116879393),(1407,1040450275608019079),(1408,1040450275608092807),(1409,4612208486017445355549),(1410,27808651527870649867649046),(1411,8043618171438351753274),(1414,284744042757759830836367278102),(1415,106114952863791),(1416,226503757856800),(1418,11807033199947460124704),(1419,900812294048522374),(1421,269902967976462551764787347462),(1422,616566683046265496742223143065),(1423,12953518141),(1426,12765709898993713274909),(1427,3039579),(1429,118211594018951),(1430,101167351980179),(1431,15101255833),(1433,972895731106177177),(1436,12953198638),(1437,968376734893449369),(1439,16174817326),(1445,37783396492986988307562525),(1446,1950127362490720312),(1447,8043618171432042995739),(1451,11806479192865622130720),(1452,1441220604597854240),(1453,1139547610493149365),(1454,34760233285634986286137366),(1457,1121523315305160857),(1458,12618090910408166268950),(1459,716158662683549838),(1460,309521584070535900715876286496),(1461,100615985512595),(1462,8043618172539943247899),(1466,2332704912893443004169322554933273),(1468,1121528813870399686),(1472,71032767692543465094471831),(1473,100615985504398),(1474,12765561280206010277917),(1476,15704965174),(1477,131953609941046),(1482,131956429209654),(1483,563003285641371677),(1487,1035946125889290374),(1488,14020088505352482938909),(1490,123615100291544634567647238),(1491,4611978784841578840090),(1492,8855446047466539458593),(1494,16107962512),(1495,1040432681274695830),(1496,7158124910807975280774),(1497,8043748777478558138458),(1498,118208171458695),(1500,118210050646163),(1501,48060409819999336426815512),(1502,3394610780561505247258),(1504,111829918476942290041921591),(1505,878308042290331793),(1506,11437499272096421175334),(1507,1445686270402904102),(1508,15033311249),(1512,1121528813870399654),(1514,87421711663243),(1515,131956429291584),(1517,87421443252359),(1518,532372856547274895651708911754),(1519,16107962464),(1520,824254950485975175),(1523,8486484127351483146333),(1525,864776895597092923),(1527,96217938968711),(1528,96217938993287),(1530,1589834447854518322),(1531,837748702038319162),(1532,102264245854266),(1534,864790096045736000),(1537,7158151948349799022735),(1538,37783396492986989851140125),(1539,123158188392512),(1540,15436824666),(1541,1040455773099180166),(1542,37783212025546253091168285),(1543,100616455315603),(1546,8264857502583775559738),(1547,869298642468610095),(1550,8117274542246028517515),(1551,9150566928848098377817),(1552,118208171581587),(1554,788217355763310608),(1555,128649974784017),(1557,1080992560543703057),(1558,878307490922766367),(1559,968374537145409671),(1560,1053921484756230223),(1562,1116971880478941263),(1563,136354475409528),(1564,871585959134110364018242494496),(1565,1425521),(1566,8043618185727237677083),(1568,8855148809891133005857),(1570,828755250437603476),(1571,138548129792097),(1573,1135030815786868892),(1574,1044962120163614886),(1575,1085466477988134942),(1576,9298167906338033598497),(1578,7969898747490334834833),(1579,9335174027362191507637),(1584,1121523315976298665),(1586,309512515282083774287235506190),(1588,1121515066753458342),(1589,959382729375531144),(1591,37783211921949165929889821),(1592,8080547694432385982598),(1594,9187564043223428407462),(1595,6752183951195412414550),(1597,968375087236817043),(1601,68010047157495888950247560),(1602,13087154273),(1605,15101288605),(1609,93469629595694),(1610,136905372786883),(1611,100615985537171),(1614,7084369463005371957271),(1615,100615985512601),(1616,58639691477383589835980938),(1617,58639654547857848767987850),(1619,96217938968721),(1620,11437499272096353927190),(1621,1044962122311065646),(1622,139103322177693),(1626,27506087995559712257204238),(1627,1116998272918601785),(1628,37783211917454912755327005),(1629,58034306113265254154682432),(1631,124806650757288),(1632,74962256293718160435437736),(1634,1080994214375129232),(1636,9150566931049000927325),(1638,9150404784419448447030),(1639,1008893183251431441),(1640,103367622207080622914215958),(1641,15705047104),(1642,1080962878159519823),(1643,1040432681274720431),(1644,104576326557677776622018591),(1647,11437499272096421175318),(1648,1121521114201645228),(1649,58034195383254618657267743),(1652,1053941280395296874),(1653,6752224489090489335836),(1654,98967590600782),(1655,828762948898177171),(1657,10469908508),(1658,9150301219222755262584),(1662,594278926635854697426119270534),(1663,75264524642109965081100456),(1664,986406526565720217),(1668,96217939026059),(1669,1008905284121591904),(1670,47153494062834282639663137),(1673,9187564043226314039467),(1678,1916975),(1686,777516413555760094553181634604),(1687,15033172015),(1691,16912449583),(1694,6863017558368784269427),(1696,15089914059146635075594),(1699,87421711753363),(1700,96217939001489),(1701,1040455773099180175),(1702,6973711533059362496566),(1703,87421711687819),(1705,1121530463808970936),(1710,5276061572044207415318),(1714,1418650926796947470),(1715,157784281153568),(1716,50478224155869445255217178),(1717,10469367836),(1718,117570471175457090184601610),(1721,16980385949),(1722,12765583798204147130397),(1723,11843327642267988451354),(1724,15385102504420222361626),(1734,10670530583),(1739,1425515),(1740,15705071695),(1741,1917123),(1743,16174424110),(1745,1425487),(1746,1966187),(1748,1884207),(1749,1884334),(1753,1966127),(1754,1966254),(1756,128653061644312),(1757,15704719384),(1763,7158165463545855164550),(1764,80273610948655),(1766,9298239962829606625341),(1767,8855419025868774957083),(1769,12482723887),(1770,981870485908709403),(1772,37782289463144991374442527),(1773,206716307021912),(1774,1121528813870317752),(1775,8043744286519219970071),(1776,15571148995),(1779,8117490716677812420753),(1780,127006680727726),(1782,5866753749205552021582),(1783,12214255663),(1784,702640713217089569),(1786,6973711525362110013470),(1789,1080962878159519856),(1791,111829881506892948957519927),(1792,9298212975316300472413),(1794,1139547611097522381),(1797,1121523864994062489),(1803,139101174407321),(1810,131956428505135),(1814,1116976276981882958),(1816,106394622395774242019573792),(1818,810742502202146832),(1824,12953198639),(1829,1794095),(1836,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe34444860f0725 0x2214326866f1062 0x14845e8824c871b 0x204c10986430c1e) (w 0x2a1a1c8c62d072a 0x338447b439381ba 0x2f44140855318ea 0x190c1c8865310fe)) (q (w 0xe544098213071a 0x6821c6c64d0c5a 0x18620a7c083029e 0x353c3e0436186c2) (w 0x21121c8cc970e9a 0x10cc06843958f96 0xe7e548819e81a3 0x1d2c39181bb0f2d))) (q (q (w 0x10e43a746178382 0x4c28444398f36 0x21340ec87248c5b 0x5441cf462f90e6) (w 0xe1c5178748873f 0x297c3668693100a 0x19361468a368c87 0x2b3c0df813b11ad)) (q (w 0x145a329c88b0f66 0xd2445545318a62 0x5c626f81708693 0x34f2337c28b1b45) (w 0xa1c42e467199de 0x244434586788d07 0xdfe3d6837f0342 0x12412e86390dc5)))) (q (q (q (w 0x18ac055801707de 0x67c59284c10302 0x244435a864f0e12 0xe3426c868b0d1a) (w 0x2ae4ca8222802f 0xfa21f7c2d307d1 0x6f43b046798c36 0x1a8630e89ea8d2b)) (q (w 0x2912351c89d1201 0x1ade18180e5037a 0x1ae62cc8db30155 0x37ea35ec4a31201) (w 0x1c6a36dc3290646 0x2fc35c4335866a 0x234236ec0f71346 0x19e4265893b0a26))) (q (q (w 0x2b4a371c9a302ae 0xa9c4608427136a 0x1bd410d88ae8deb 0x211406083e905a6) (w 0x1e1433c800511f2 0x1b7441389a302ae 0xcb409a46f58dc6 0xfba0bfc47902fe)) (q (w 0x2304230817f0af2 0x24020bfc89b027a 0x128448181cf02e2 0x11cc307873508f2) (w 0x36cc1f48223194e 0x3dc0bf88af07de 0x23e442280c1016a 0x55c3c28679000a))))) (q (q (q (q (w 0x1bd446886e31346 0x1aec20282bc82ff 0xfbc15eca490d0a 0x234444d817f0e06) (w 0x1e1436e88270dea 0x4f447c8157108a 0x19e446080051346 0x15e6109896682ff)) (q (w 0x36cc1118d491759 0x26f236ec1570a0e 0x80453e890309f2 0x1af43b088af0be6) (w 0x2c00981ab0166 0x23440ab8b6b104e 0x19e446084270dba 0x2ce0bf83ef115e))) (q (q (w 0x2cc100cd491b69 0x329c6da40b382ae 0x1ae2100c2010172 0x59c5b542b5856a) (w 0x2344217838908d6 0x19e446088af084e 0x5fc3b08735038e 0x284404b41678f0a)) (q (w 0x211438181490b32 0x42442e81b1056a 0x230400580050176 0x1d8439a81c70cf2) (w 0x2cc100878502fe 0xad618183348363 0x132c35887870a2d 0x109c66f8b750cf6)))) (q (q (q (w 0x198c53584be8713 0x292434286b10d76 0xc241c5890106a2 0xad442e838905fa) (w 0x209c39a81c70292 0x18541ca82b5884e 0x1e1410081670362 0x1d841f788af0166)) (q (w 0x6c633c88c102fe 0xad617180eb0569 0x211415a86b9104d 0x6c405c80bf11f2) (w 0x2cc3c2820102ce 0x19e44608005115e 0x2ce1f7817f0ec2 0x42c35c80bf16d5))) (q (q (w 0xc2c48141678166 0x30454989010c1e 0x230461081ab0f0a 0xfa408583ef0cf2) (w 0x2cc005802b108a 0x36cc1118167104e 0xaf41ae8ad282ff 0x211446087850292)) (q (w 0xac0bf88d119fa 0x226c6d983e90446 0x19e40058013000a 0x59c41380b307de) (w 0x270c4898aae8057 0x59e009813a8167 0xeec480847f08c9 0x18cc05f899905ee)))))) (q (q (q (q (q (w 0x135426b804904da 0x3cc06780f90996 0xbe44a089bf14b2 0x18fc35886bb1236) (w 0x237c3f080a10472 0x88c50888ef0c46 0xac3d688591bb2 0xd5433c83ef1182)) (q (w 0xe3405d885d108a 0x67a050c167115e 0xd5405080dd1ace 0x211401587ad10b2) (w 0x1f2c33c80bb10ba 0x3ce09d88ae8143 0x28407ccd731205 0x5fe00984a68143))) (q (q (w 0x1eb405081bd0ec2 0x28605d885d0056 0xe520d8c6eb1781 0x209c1ab84cb15b2) (w 0x1d8439a81bb0142 0x109c01587ad02fe 0x23041f78167115e 0x21620b3c5130cf2)) (q (w 0x8063d68a890e52 0x86448786011899 0x21641b282870716 0x1eb433c8013000a) (w 0x103444d42198056 0x217410c81a514b2 0x19744dc8201037a 0x11e45b286b30d5a)))) (q (q (q (w 0x59c01587ad06ae 0x5fc3b080a1104e 0x145433c88c107de 0x2c32050c01301e6) (w 0x2d92079c84510b2 0x26e446089bf11b2 0x67c32c89870cae 0x1eb433c80a11b9e)) (q (w 0x13c33341678056 0xc1c1a283590aee 0x3cc15382a51492 0x1a043c288df108a) (w 0x184c6e7819f0cae 0x130c2658acd1202 0x195c4dc88c1160a 0x19e40508dcf033e))) (q (q (w 0x59c457802b0f5a 0x2c7c262404f84de 0x21140798a4905fa 0x1a0417185f30c26) (w 0x2846e7819f0cae 0x3ce01587ad0cf2 0x11c400f83c30249 0x3cc4808499159a)) (q (w 0x22bc009804f0842 0x1f7c1ca404f82ce 0x1e14460804f1206 0x195c38489b90d02) (w 0x19e40508dcf033e 0x13e6da802b0f5a 0x217439a8db31671 0x1e140278c41036a))))) (q (q (q (q (w 0x13e01587ad0142 0x22bc079cb2f06ad 0xac3d6804f01ea 0xbf420e8b9e809f) (w 0x5c1118b571422 0x1f84002837f010a 0xac62087ad1b9e 0x240c05d885d1b9a)) (q (w 0x4343c286791182 0x211444d85a50016 0x13c41380a10f96 0x1d841798900810b) (w 0x32e407385d5113a 0x2144578427160a 0x1e14460890309b2 0x310433c87ad1b9e))) (q (q (w 0x13c41380bb10ba 0xfbc126802b0142 0x2161c68638809f 0x1a62050c38d0c75) (w 0xe344cc410d871a 0x5fe1c6869e82cf 0x18ca0dac38d0741 0xe345d24201871a)) (q (w 0x8e61c687588433 0x35b2152c38d09b5 0xe3440042b5871a 0x54e1c68152857b) (w 0x133a17cc38d15b5 0xe3421e4307871a 0xd960be8b4e86b3 0x45a1bfc19b16d9)))) (q (q (q (w 0x141c127400b8016 0x5561de8154822f 0xcda127c0bb0721 0x19b42ac43378176) (w 0xe3605d89168713 0x15ba1c8c0bb13f9 0x85c44143958176 0x3d44c48ad0842f)) (q (w 0xeee26f8a068743 0x115463582330269 0x9a40324233889e 0x139447d40658482) (w 0x23f4412885b1086 0x80610081668483 0x9a63298b2f0ecd 0x31440e2864d10c5))) (q (q (w 0x70c39d81bf0ece 0x6fe3d9826911ae 0x170a134c21318e9 0x8616980210c3a) (w 0x24e4002888305a5 0xaaa1dec2110042 0x231220ec21105f6 0x186c037442f8c36)) (q (w 0x186c3aa443d94e2 0x37448d842f087a 0x29c43d9442f8146 0x28c217873f0f62) (w 0x11e404c82fe885f 0x1bc17d8c69174e 0x10bc47183a70a56 0x1a3c48886ab1242))))))) (q (q (q (q (q (q (w 0xc12183870d16 0x40c051841d046e 0xef406e810f022a 0x844010893904f6) (w 0xd544a78b588007 0xbd415082fb1232 0x107400182fd046e 0x24e41de811504f6)) (q (w 0x2ec3d782110042 0x2ec3d7400384de 0x26742cf86948043 0xa2c05d84b10042) (w 0x9bc05d80030c2e 0x183c1de8103021e 0x12c1a0400385a6 0x129c3b04021867e))) (q (q (w 0x31040e281bd11a2 0x12e42e87ad1102 0xe12037c07b04f5 0x96c31540999aee) (w 0xb4c68e410386b6 0x227c1848750822b 0x90e04787268423 0x1c9c2cf82890e69)) (q (w 0x75408e85071166 0x167c145868284b7 0x213a17ac25b03ae 0x75c12d82f5050e) (w 0x96c720822284b7 0x1c9c12d81d713c2 0x75412d82230b5a 0x88c144876084b7)))) (q (q (q (w 0xbd63a885ad0b3e 0x6ba17dc7ed0851 0x88c2d68bd51bda 0xbee17a82fb16ce) (w 0xe163e4859f0d81 0x24404983bd9a8e 0x1fb40d9441d8512 0x16b46d981b3851e)) (q (w 0xbd420ec41d0446 0x1d8a17dc25b05f6 0x7b414787ed052a 0x70c3d644298a0e) (w 0xa0c71a442f8e6a 0x7b40e187ed04fa 0x10bc2d082230a0e 0x88c0bd82fb0852))) (q (q (w 0x7b4214842f0b42 0x1c9a0bdc50705f6 0x88c2d68777039e 0x1cd20e1c17b0512) (w 0x1e1217dc1c3111a 0xbec0e7842f99e6 0x520bdc17b0386 0x250c6848bf11a8e)) (q (w 0x96c3a2871d0596 0x32ea00ac50702f6 0x278468481c397e2 0x278217dc2cb1286) (w 0x3f407b87c11a12 0xb2c00a81d905f6 0x141c0bd87451286 0x1a744cf401584b6))))) (q (q (q (q (w 0xbee07b8ca681fb 0x88c2d686e90eed 0x1f2221ec0f705f6 0x353c3bb444f8cde) (w 0x113c14582230b5a 0x7445ed8745087a 0x141c12d874501fa 0x167c57d443d802a)) (q (w 0x34241c2444f9752 0x88c17d844f17e2 0x5407e843d1b66 0x3f6283825b0e8a) (w 0x88c14583790f59 0x1e5217dc5ad0b3e 0x218a1bcc82f038a 0x8aa21ec7b3038a))) (q (q (w 0xb4c4cb444f848e 0x9dc1cb854c88cb 0xd1213bc1e503d2 0x9dc115446b9aca) (w 0x7941cb81e905c6 0x1f9c21c839e84ef 0x178c63b868901ba 0x132c02f439f8176)) (q (w 0x66c6ec8585185a 0x144c439405f86aa 0x26fa238c4cb09a2 0x117a23fc34312de) (w 0x524675445f993e 0x11fc09e81ab08be 0x2ec3e0835508e2 0xe7c213805f0f36)))) (q (q (q (w 0x183c3e8897506aa 0x7f413182610c36 0x1f0411182530496 0x9dc40a80bb1256) (w 0x7941cb81e9046e 0x46a02fc4650f7e 0x7940f483971256 0x113c0c186d08497)) (q (w 0x17c0f2839703d2 0x219c0f2405f8496 0x17e02f869b0b52 0x1a8a0c1c9310bf5) (w 0x17a0f2c8c30b3e 0x2f74617805f8026 0x94e29b85be8497 0xd540a88bbd109d))) (q (q (w 0x72e0e5883484c3 0x2f9a131c0e51559 0x9de3fb89190b52 0x25942688a2d0fed) (w 0x98e1848262873f 0xd12227c66b175d 0x152c15389471472 0x19fc0d0807b0b4e)) (q (w 0x32dc58889110cea 0x1ec05b445f909e 0x34f412f82fd13a2 0x98a232c21311c6) (w 0x25344e14263854e 0xad418344719492 0x23a431f814f0826 0x802261c4d10fd2)))))) (q (q (q (q (q (w 0xfac02484250912 0x6845728d750a16 0x134c31f86bb0d92 0x102415a81a28403) (w 0x68e31f841102ce 0x212a1f5c691070d 0x88a204c4d10c1e 0x54441744c5939e)) (q (w 0xbc2f444cf90a6 0x134434344db820a 0xbd612d82f48a6f 0x9922a5c33b0ead) (w 0x24c6d142659842 0x30840ac89770b96 0x153617a889104ca 0x15340d581970449))) (q (q (w 0x25da0cbc2f51122 0xcf45dc8c1514f6 0xa6471242258f1e 0x71c39682870446) (w 0xbd42a581970efa 0xcf60408512832f 0x153639081c70ee1 0x124624884fb1291)) (q (w 0x15662d688670275 0x15643bb81c70e4d 0x71c3c2456f8b5a 0x15bc2a545778e6a) (w 0x15be720819705ea 0x161639d81c70f15 0x169e3c481c70e71 0x3742d483a510f1)))) (q (q (q (w 0x219c2a284791362 0x152c05d802d072e 0x14540cb43a585ea 0x172e1858cf28a8b) (w 0x181c2bb80810416 0x180c28982890b0a 0x12642d3898d0a9a 0x152c05d802d0276)) (q (w 0x88c1d2854505ea 0x88c14381970ade 0x6ec39241978ade 0x152c09d81bb8f36) (w 0x65c14380c905ea 0x34ba105c1971546 0x1564105822305ea 0x63a1d2c20b0446))) (q (q (w 0xffe1b5806b07fe 0x2be2105c20b1875 0x65c1d2820b0532 0x6ec27b853e8417) (w 0x7b406482f50a96 0x7b428981970416 0x2cbc064c1970416 0x1fb41468bc2832f)) (q (w 0x82e58782228377 0x41455b42f5850e 0x7d40b183fe874b 0xbd419180d5074a) (w 0xbd6064828d0376 0x57c00882b30969 0xa3414980c905ea 0xb842f580808527))))) (q (q (q (q (w 0x262c0c784fd017e 0x27425081270c16 0x3ec2ad8135006e 0x17ac170409d81aa) (w 0x59420180810582 0x63c0cc84a1093e 0x7d4005806b026a 0xc8c06a83a5013a)) (q (w 0x6ec1498b0f0176 0x305c14382230192 0x1e1204ec2870446 0x168446887ad0372) (w 0x88c0cb809d0532 0x18dc2df409d850e 0x27441140bf840e 0x1a0dcc0c9032e))) (q (q (w 0xc608285630062 0xca0ddc3291889 0x342a019c49f020a 0xa54521828f0852) (w 0x65c04e81b9040f 0x2760cb809d175a 0x65e05a81bb0021 0x158c0038ab51439)) (q (w 0x25844af8059012e 0x17b466286308373 0x7dc1b8828f163a 0x124a0dcc1010372) (w 0x6e4236811f09fa 0x27470b810112c2 0x2f2208fc60d0192 0x2ad414486db1ae6)))) (q (q (q (w 0x385c13e82831c6a 0x34344c08a228373 0x2fc40cb81b902f2 0x40408f898d04fa) (w 0x385c4b0895f00b2 0x82a08fc0c9013a 0x40470b811f194e 0x88a08fc0c9013a)) (q (w 0x6e60808ca7022a 0x6e4597828f1759 0x36c0c2838a83ef 0x140fb80310ac6) (w 0xc6080843112c2 0x36e1c58185143d 0x1640cb817b12ed 0x6e4597896112be))) (q (q (w 0x32404e80310202 0x25e13e8096832f 0x1640dc8031032e 0x32404e896112be) (w 0x127c4018b168063 0xe2c16e81350262 0x7e404e810112be 0xc409ac0c90646)) (q (w 0x7c405a81ba8063 0x25844af80590202 0x25841a3837c832f 0x36c0c28a1a8373) (w 0x257c4d881970372 0x2584080838b04ce 0x44146809681b7 0xca44b0895f00b2)))))))) (q (q (q (q (q (q (q (w 0x27408f813501b6 0x20a40bc40978192 0x137c2898976830b 0xa9c1ae8a310996) (w 0x1b2c0c2816f02d2 0x196c10d4169827a 0x18d20b7c10113e2 0x5ea0c2c4bf164e)) (q (w 0x11cc23c85b10b92 0x25dc26881850842 0x1f443df82a702de 0x4f40b489f11676) (w 0x36c19686cf12ea 0xb408f8031026a 0x257c02c80970176 0x32404e810112c2))) (q (q (w 0x36e653811a812f 0x320a08dc4c71655 0x14d44af411f8936 0x257c08d8960826b) (w 0x2740188097026a 0x16b405e40318192 0xc40458bf10446 0x6ac00e811f012f)) (q (w 0x126c04b409d8222 0x74088809d0bd2 0x11d44828476803b 0x44400e81ae812f) (w 0x2763038512803b 0xc40d7808b1166 0x25c580801d0012 0x160028111078e)))) (q (q (q (w 0xc43c7833d1165 0xf1c23b8435003a 0x36aa002c0050222 0x1dca002c0050126) (w 0x761668723038e 0x160888005035d 0x15c00383c51415 0x1e004807500e6)) (q (w 0xadc0178a55013d 0xc41b680050062 0xc41b64073800a 0x62c019408b800a) (w 0xce004851709e6 0x4e409980d7000d 0xcc4a1802f09b6 0xc4039808b020a))) (q (q (w 0x14544f74007800a 0x1e0028031000e 0x20ea019ca9d1199 0x2346d1407386f2) (w 0x1d4017809f0aba 0x250c4f78009024e 0x14003849b0062 0xbe09d88dc800f)) (q (w 0x2401880070632 0x8b412f4005800a 0x584264400784f6 0x3540d3408b886e) (w 0x1ac0b28c1d032a 0xc64002808b053a 0x188c018894313de 0x15541e183dc8117))))) (q (q (q (q (w 0xdc2cf854111a2 0xc42ae89430632 0xc42ae894305f6 0x14241d484ed024e) (w 0xc44f7808b0632 0xea40938c54806f 0x4c046c0fb019e 0xc6404584ed006e)) (q (w 0xde018894313de 0x235a045c611037d 0xc401b8611087a 0x13ac2a18056806f) (w 0xc64035805d07ce 0xe64018894313de 0x236276808c80bb 0x2340c982d104d9))) (q (q (w 0xa740678437018a 0x27bc18c800500ba 0x188c1cc80311286 0x5940b0829c80bb) (w 0x27bc01b808b00ba 0xcea01bc0050062 0x1f0434481bd0a1e 0x17627480050062)) (q (w 0xdc02e800f0275 0x237400785ba80bb 0x338c344408b8062 0x14018805d0116) (w 0xc42cd405d806e 0x174009813b0026 0x27428a4037806e 0x6ac0808c8b06ee)))) (q (q (q (w 0x86c19d405d8062 0x57453f86cb0392 0x14018805d02da 0x11b4289408b936e) (w 0x17602e808b086a 0x1f040eb845b13e1 0x26dc002803112ee 0x22ca045c03700ba)) (q (w 0xc40458d010bde 0x25da045c03700ba 0x4040d480870572 0xc404581910596) (w 0xdc02e89b7000a 0x57415c8a228117 0x26dc02e808b02da 0xde0028031006e))) (q (q (w 0x329c11185ad15f5 0xc40c881010596 0x271a045c26500bb 0x2360188101022e) (w 0x88c59984331b91 0x2340028ca7092a 0x25c08b8230812f 0x353c045805d0062)) (q (w 0x8bc01e408b80ba 0x56406c403d813e 0x1e41d5803c812f 0x21c03580970102) (w 0x1e60028101011a 0x36a040c0051b91 0x1e455380051842 0x99402e80370116)))))) (q (q (q (q (q (w 0x30841b9403780ba 0x4042598031000a 0x17401b80311166 0x86c0e98bba806f) (w 0x3c42687251362 0x1401884610736 0x1e600e833a80bb 0x126c0ac80710921)) (q (w 0x1c447387c080e3 0x308428b849b055e 0x1c6002803109ee 0xc424d801d055d) (w 0x1e601880788117 0x14fa045c08b0a29 0xdc02e808b00e2 0x16b46cf838480bb))) (q (q (w 0x1408580718f92 0x27840e48d6a8117 0xc4009851309f6 0x22c65380710446) (w 0x2cbc19d80050a2a 0xf2045c05d006e 0x145424b812b00da 0x21c0078005165e)) (q (w 0xde01b805d0116 0xf63b881b70f29 0xc64017c439005d 0xce2d4803280bb) (w 0x3046f3406d8aba 0x33c28d847300ae 0xa2c025408781f6 0x368c018855d0b3e)))) (q (q (q (w 0x167c025408b8aba 0xc428a808d8aba 0x167c2ae4097806e 0x15743378096813b) (w 0xc401b85151286 0x126c0458942812f 0x22e01b8031012e 0x25e186802312f5)) (q (w 0x13e2cf804f0709 0xc401b808b00b9 0x3541b3818e806f 0x171c13f8d9680bb) (w 0xc44a180370c3a 0xa5c350855c8117 0xdc4a1808b001a 0x27bc0b1805d0062))) (q (q (w 0x3601880370632 0x4401a822d0ab5 0x3414e815f00ba 0x27bc18c8037000a) (w 0x3604580311286 0x15c00882b301a1 0x3ec0678c55006a 0xa74093852f02be)) (q (w 0x22c006806b00ea 0xc644f789430c5a 0x3601b80050062 0x30b43cd405d965e) (w 0xc402e802e80d7 0x2ee4040400d801a 0xdc006898d0446 0x40409d8078805f))))) (q (q (q (q (w 0x3c0b58a7b0356 0xbe01b800d005e 0x40411281550355 0x1401881910596) (w 0x160178037001a 0x22cc13281d70461 0xbc0028b3b0e8a 0x160188037001a)) (q (w 0x1e3c6108d4f00e1 0x6ac07b89f6801b 0x5640ab86d0805f 0x7443c18bdb005e) (w 0x216c2e38a670586 0xc6158802f8a0e 0x30aa01bc38b005d 0xdac1b78ce9052a))) (q (q (w 0xc4399802f006e 0x33a41478c2a806f 0x1d7c01b83290646 0xbc018873303aa) (w 0x73c0188732805f 0x1cca017c02f0f06 0xd0a018c2b1184e 0x2cfc1f440378086)) (q (w 0x14ec2a840439a3a 0x184c4218bc50442 0xfcc47e810d0db2 0x17f42ec85d7079e) (w 0x1a3c33a89210bf6 0xbc2d988db0d16 0xb8c2b9803110b6 0x176018802f0be6)))) (q (q (q (w 0x214c4638b97116d 0x16a41a440718ef6 0x206140822280f3 0xe82045c23f0445) (w 0x109c0a882df0816 0x112a04fc8c5113e 0xd545b440bd85a6 0x3264528b64818b)) (q (w 0x297a067c4071151 0x1cdc4f040d192d2 0x165466a40d98446 0x157c6a540db99da) (w 0x5045824105997e 0x4462e28cc0821b 0x396208bc0f51951 0x27c424411b81ea))) (q (q (w 0x11c4403409f81ea 0xd542ef411f86aa 0x1e0038bae824f 0x2392095c3210dc9) (w 0x284411141339bb6 0x84c2278006826b 0x24241aa8a48800f 0x129a09cc8611056)) (q (w 0x5561ab81419116 0x17e20abc0dd1421 0x129c3aa4161857e 0x66c3e681bd02cb) (w 0x1020b4c85310de 0x2fda020c37f02ae 0xe420b5c83b0516 0xa2c618416d8caa))))))) (q (q (q (q (q (q (w 0x16b4111860f126a 0x11045de416f8b4a 0x5b6083816c8317 0x14b43f882fd06bd) (w 0x64e48d86570d02 0x8c0c9828b1335 0x16b4111816b02de 0x1ec17e80b682df)) (q (w 0x5bc06e8007175e 0x88c0b581510046 0x38045de416b8b5a 0x120c0d1416f926a) (w 0x1b242858413029e 0x1a2c34884091222 0x210c3de883d146a 0x20bc424880f0b4a))) (q (q (w 0x15fc5de414f9076 0x32d20cac8d50896 0x11cc15a84210106 0x11e42448a65060e) (w 0x37407680f10146 0x1334556898f00ba 0x2e245de82a7060a 0x183c49a87dd11b6)) (q (w 0x65423e81510b4a 0x1760b5814f02a2 0xc1455684c307d5 0x2ef4268882d054e) (w 0xd54238408382a2 0x20c46b881d032b 0x13445de408382a2 0x20c42a8863032f)))) (q (q (q (w 0x53c0a8805d0316 0xa2c200405d82d6 0x88c0cd805d029f 0x1fc4f2405d8b5a) (w 0xc6a03fc28b0e42 0x37400388830516 0x66c176807f0426 0x129c4b5877080ff)) (q (w 0x210c307884b00fe 0x1fe10989e31092 0x2920b0c1610ef1 0x84c66b8d3d19de) (w 0x24743808160814b 0xd442f6863082c3 0x170c508844f1816 0x29417e816101ba))) (q (q (w 0x1aa429e854f024a 0x183c290844b0d7e 0x64a052c21313c6 0x4960a8835502ae) (w 0xa8425382030681 0xbf41868cd70ece 0x195c340821313c6 0xa2c3fa8941016e)) (q (w 0x54405281251212 0x16940cd802300fe 0x1fe02e85ad0446 0x1d243cf813b0145) (w 0x21a2052c833094e 0x175c0528771160e 0x210c407860f1096 0x1742d2882f1092))))) (q (q (q (q (w 0x183c22540a580fe 0x1294253875e82af 0x21f45c48a2104c6 0x55e2d281570c1e) (w 0x2504664840d0981 0x1d9431f86bb094e 0x242409c86b70d0a 0x54444388611056)) (q (w 0xc1408f882c82c3 0x5c632411f82a2 0xe0c3dc882d0ede 0x5ae0a8820308e2) (w 0x11c4556835502a9 0x47c0b58807054e 0x5840a885a50b5e 0x1d2c2538772823f))) (q (q (w 0x204443182630616 0x55c0b0811f109a 0x17403f80a502a2 0x16b4111819b029e) (w 0x26b40928a5a80bb 0x88c011860d05a6 0x1694169884280ff 0x17430640a580ba)) (q (w 0x20740cb882c823f 0x5562d2816e829f 0x2940a8811f05a6 0x129c3c140a580ba) (w 0x14b46328357002e 0x183452d824106aa 0x21f45c48a2102a2 0xb4c66989ad0fba)))) (q (q (q (w 0x16942d7807f014a 0x171a00bc05d0b5a 0x2bbc02b407f85a6 0xb4c38286e110fa) (w 0x5c063860d00fe 0x5e2d2819b00ba 0x1d5460f830d16d1 0x1bc4ab405d918a)) (q (w 0x19c40f380dd0492 0xc744978cd7175e 0x102037c21310de 0x2444384835902fa) (w 0x1a2c346848f090e 0x1741868b570fae 0x175c1aa806f0eaa 0x22e43078281118e))) (q (q (w 0xd62020c8c51072 0x1c241b28219054a 0x3c423883d10892 0x14043eb8a070d1a) (w 0x175c2728a4506aa 0x206c182860f118e 0x20e445c87cf0082 0x5a42b84041918a)) (q (w 0x104169405d8336 0x5c42984ff00ba 0x228200bc5ad0446 0x20d444f881709ca) (w 0x5b47164041909e 0x41c227405d913e 0x250454b875108ca 0x2a5c3a8406f906a)))))) (q (q (q (q (q (w 0x1c06e81071236 0x227c41a806f00f6 0x5dc5f085c280df 0x88c109806f1816) (w 0x213c30785211a3a 0x1be00b819b05fe 0x3474111828b08bd 0x66c41a82ff0c1e)) (q (w 0x11ec08d407f802e 0x1be037807e814b 0xd540928471102d 0xbfc44f88a101b2) (w 0x1fe0cd884f106a 0x376408fc1250445 0x5c037807e82af 0x22820b0c60d00df))) (q (q (w 0x22420b4c84f02ae 0x10b43bb87f7094e 0x1ad438488990a3a 0x1a343a882d30cfe) (w 0x205c02084b70d16 0xbfc450835502d2 0x66c433884f106a 0x1be0b0806f002e)) (q (w 0x153c5ac89230bed 0x2d620b0c5d70b6e 0x189c38881698d26 0x175c1aa81610b06) (w 0x5c037888e82c3 0x157425386a680df 0x5ae0cd84b110ce 0x274200bc01700de)))) (q (q (q (w 0x1482037c0071702 0x5b66d181110c1e 0x22417e82f1175d 0x227c02e806f0b66) (w 0x3962037c5210426 0x109c23d83ed0726 0x14646d2806f0146 0x227c44d826f0222)) (q (w 0x2eb45ef816d1b6a 0x88c0928a2c80df 0x1bc00b807f0e6e 0x1be00b829b0f56) (w 0x5d203fc59f1201 0x1dac043843f08aa 0x5c126408788e6 0x20e00b807f0106))) (q (q (w 0x1dac20180871465 0x28c450847901ba 0x2ab43a8835117d6 0x11c412b81950b66) (w 0x205c65b82a704c6 0x20c44d8867113e 0x1bc14d81510336 0x1eac00b8bdf002e)) (q (w 0x5c0e5406f802e 0xfa42cf8ad28107 0x934450408782ae 0x5c041808702ae) (w 0x65407c893e8107 0x72c0a8882708e2 0x167c00b806f0106 0x143a043c01700fe))))) (q (q (q (q (w 0x1d4445080a309f2 0x98c0ca898f17d6 0x205c65b82a708e2 0x72c0a88087113e) (w 0x259403780170106 0x66c025406f802e 0x272025c06f002e 0x20e025806f0336)) (q (w 0xe02043c59f1069 0x1bc466b869305fa 0xfb42de83550542 0xa8c28c88c31142) (w 0x88c43384b10222 0x21c2d0859f1b4a 0x400b819b084e 0x20c025806f000a))) (q (q (w 0x21bc0b287cc8113 0x1bc0de819b0112 0x49c45040898106 0x219c25882a31186) (w 0x66c04381510b3e 0xb44b280050002 0x5c02580830112 0x17d40d8404b80de)) (q (w 0x46c49e898f0cae 0x5c025899e80df 0x12c00b83ee8097 0xa92025c61b002f) (w 0x3c424485250142 0x281c0a6814b03ba 0x25445228b690a02 0x20e1aa85d7032a)))) (q (q (q (w 0x19c46e3892f0ea1 0x28a043c2fd061a 0x17644f847b00ba 0x34f416381fd0ea5) (w 0x1742d982fd010e 0x21e44f889b0426 0x227a044c1110445 0x24ac111409d80fe)) (q (w 0x18e03189d081f3 0x28a088c1690e01 0x11ec5d7875f020e 0x17e42fb82fd061a) (w 0x1afc2a785a50222 0x1922083c5d70a42 0xbf437d8cd70542 0x226402e80c50bee))) (q (q (w 0x296c1aa85d7020e 0x1afc10986110a9e 0x88c4d6844b0a42 0x20c52d405d9a3a) (w 0x2e2415383050c22 0x112c49a89ad00ba 0x66c28f804b002e 0x120c17c405d8096)) (q (w 0x20e208841302fe 0x176025805d19a5 0x41e10986711b8d 0x17602e82bb002d) (w 0x143c19d809709c1 0x153c27783550bae 0x278c3548a5b1816 0x84c30883a70d7e))))))))) (q (q (q (q (q (q (q (q (w 0x112c4d68d1d0446 0x12c290805d002e 0x5c15d804b19a6 0x13a403584ee812f) (w 0x1ae0cd85130dc2 0x4460db8c8b085d 0x1ac0888c8b0d5d 0x12c00b819b1302)) (q (w 0x25e04b806b80ba 0x139c3708d9b09dd 0x446025805d002e 0x1e0a092c611002d) (w 0x175c346813f0c92 0x296c15389c308e2 0x80c22589ad1712 0x49604b804b024a))) (q (q (w 0x18444d68a4514b5 0x201c253897b06ae 0x12c02e8017024a 0x4f40ca405d812e) (w 0x205444584c9024b 0xe644198611110e 0x5c088805d0736 0xaec02583e9012e)) (q (w 0x1ac0258cd3002e 0x1762e18222802f 0x59a00fc017003d 0x9e401f406b8cc2) (w 0x25c2cb8040812f 0xc1423d86930146 0x1a1c503895b0e22 0x8a42eb8da90446)))) (q (q (q (w 0x25e155891906aa 0x150404b861b04ed 0x1fc200fc01f002e 0x19fc35a870901be) (w 0x37e1aa868b0d1a 0x7e00b801f00f9 0x1d72088c0170451 0x2462093c781094e)) (q (w 0x52e00b813f8c1e 0x1f2093c879024d 0xaaa0a5c14b002e 0x2b140b0414d802e) (w 0x58423c851482cb 0x44400f814b029a 0x4462d48866803f 0x4740be84a7024e))) (q (q (w 0x5c00f85988297 0x7c00b892c803f 0x3c40238b1a803f 0x6841a28a9f0c4a) (w 0x190435d8707033e 0x1bc437787130cba 0xf3415e404789a2 0xf3411c414d8a16)) (q (w 0x14a4293862682c3 0x1ddc253875082d3 0x5be169807c82db 0x150200fc017003e) (w 0x5de00f81c5002e 0x6dc0b585a9024d 0x7c00b8177037a 0x5060a08766803f))))) (q (q (q (q (w 0x5e00b801f1259 0x7e1428a011bb9 0x9ac579858b061e 0x23b400f416b992a) (w 0x2d6c67f401f84d6 0x9ac14b85950516 0xc5463d41778aa6 0x64e24e83ac8317)) (q (w 0x5da0cfc31f058d 0x5de2a989530a42 0x1dda0d0c01b0509 0x227a0d1c8990a3a) (w 0x186c02141a79016 0x20c1e08bf48087 0x186c1e540838daa 0x6c630285128353))) (q (q (w 0x16fc46385d71189 0xd6c33e80be836f 0x256c02383010d9a 0x230c45085b90a16) (w 0x227c3e388930fee 0x1d42023c2a7111e 0x18f43f740bf8366 0x66c2d682ff106a)) (q (w 0x14cc30780468373 0x66c17f8d1d1b2e 0x20d415381b901da 0x88c2d688170086) (w 0xd409440478176 0x31ac22887c902ea 0x15c28d80d70466 0xd6239886700a6)))) (q (q (q (w 0x1a14029c2730689 0x1ddc26982010f86 0x2bfc2398421006a 0x3c402384790ed6) (w 0x1d440dc80dd01da 0xa9c05282630146 0x205c44f888f05fe 0x347444988350f8e)) (q (w 0x2ec11185ad1b66 0x53a01ac0430336 0x205c40d8c3d0c1e 0x11e28380bb1712) (w 0x2ef444d85b11141 0x141c485860f073e 0x10c4b2815107d2 0x29623d809e80af))) (q (q (w 0x3ec3e4800b0b95 0x61421084731582 0x227c44d88a11c5a 0x28c307839f177a) (w 0xa9c02b8479014a 0xfa4023819b02a2 0xa240e5804312ca 0xa241f7400b806a)) (q (w 0x2c01ac1150446 0x11e16c838a8017 0xe741d183970259 0xa9c037809e80af) (w 0x1fc108406f82a2 0xd5c1578aad04c6 0xa9c3028511165e 0x3cc36f85f080ff)))))) (q (q (q (q (q (w 0x183c02b807f085e 0xa9c0a8806f0146 0x48c021896507d2 0x72c0058bdf0176) (w 0x235c185877c80df 0x27e55c889080ff 0x201a005c06f0016 0x2cfa052c00b0176)) (q (w 0x1bc02180f50372 0x6e206bc0a5054e 0x35c0518b3f01e6 0x10c00580a5054e) (w 0x2ae441a400b80de 0x2e037800b0087 0x1c244dc86810345 0x29616983ca80df))) (q (q (w 0x88a005c00b0069 0x2b6201acdb30ffe 0x3d408d80d791b2 0x1ff405140ed884e) (w 0x19e44b2803501da 0x72c00580bb0246 0x2ec29083e081db 0x3ce0d480ec81e3)) (q (w 0x3940518e0b0ea1 0x205c15381b901ea 0x2cfc05d85ad106a 0x2c076855301e6) (w 0x2c05283ef0017 0x29626c89b48017 0xb2412a85750ccd 0xd1466c8049043e)))) (q (q (q (w 0x26e40d28cdf1492 0x148c32e867d0c82 0x2d945ae86b30d5a 0x407a847907b2) (w 0x54401682a7000a 0x2f7c143817a8093 0x3960058db30446 0x1444265844d0139)) (q (w 0x433c89650092 0x36cc05d802d000a 0x1172076c00b01ca 0x12428884cb1412) (w 0x186c307896502a2 0xb407a83e901da 0x2c00280010176 0x3960e58db301ca))) (q (q (w 0x3b66cb802f13f1 0x18fc34080530349 0x392029c67b0cee 0x1fb410340f38532) (w 0x3940cd81ed1486 0x60a079c0f30016 0x227c4618211034e 0x260443385e50b76)) (q (w 0x2ec01680050002 0x9c413a846a81f7 0xa9c07a8053022e 0x14c024851480a7) (w 0x2ae407d888f05fe 0x2ec01680f50336 0x39400580050002 0x2e072804301e6))))) (q (q (q (q (w 0xfba017c02f119d 0x2c16983cb0016 0xc601888ce8017 0x36ac144800b0b31) (w 0xa246d5400b8016 0x17f429c806680a7 0x225c3a88211034e 0x44443c40e58452)) (q (w 0x223c03788a081e7 0x3ee2bd8af280df 0x582088c47b03fd 0x142c5d083fb04ba) (w 0x194436487070302 0x26d4342867f084a 0x1e0453480610dfe 0x45e45e84d11082))) (q (q (w 0x166208dcb330145 0x11ec0b8412980a6 0x53e29a8bb4825b 0x10bc450830b113d) (w 0x5860158c210b3e 0x5c61538dff036d 0x28c20bac00b06c5 0x4f44fd877b06ba)) (q (w 0x2ecc3e881ab1842 0x27020bdc8c5118e 0x1eda0c0c8a10b5a 0x7cc0fa87c90b5a) (w 0x16b46a0418383e2 0x38c3bb83e30106 0x130408181330f12 0x1c2449086ff068a)))) (q (q (q (w 0x1b1436386410d6a 0x60428586cd0d86 0x11cc23c89fb054e 0x42c0d5813d0182) (w 0x16bc0bd81831842 0x8442dc4083854e 0x40455c889f1c5a 0x53c021808315ea)) (q (w 0x183c0ba85330ace 0x10e30d80350252 0x223c44f87f70221 0x10c0518ab90f8e) (w 0x183c30d85330ace 0xe2a021c129006a 0xa3c2ca832501a6 0x27a041c2950aa6))) (q (q (w 0x4a401a80830086 0x365a021c3e9006b 0xd4018c0310512 0xfa401ac2d30086) (w 0x1be03788348087 0xc601a80310085 0x205a01ac0bb172a 0xc401a80bb1572)) (q (w 0x220464288728063 0xa246f440358062 0xd401880bb00a6 0x10e18480ce806b) (w 0x103a04fc11711e9 0x10c450407980f2 0x1652021c7671212 0x154c08c80c184d6))))))) (q (q (q (q (q (q (w 0x94c2fc40cf81e2 0x38e15385d7178a 0x3c647d80670ebd 0x40642484591211) (w 0x42e0d68aa50719 0x144c2f28c4b0159 0x7a42b240ad8946 0x46612482228223)) (q (w 0x88a099c2470445 0x24c111414f842a 0x5d612282228127 0x88a0bdc2130445) (w 0x23c11140918122 0x6062c38222811f 0x88a0c1c26f044d 0x9bc11541859762))) (q (q (w 0x69613786448347 0x88a0d4cc4f0445 0x328411141b7984a 0x6ee65182228373) (w 0x88a0decc030445 0x22c411141bf93a2 0x71e13e8222838b 0x88a0e4c26f11e5)) (q (w 0x92c11141cf98c2 0x756106822283a3 0x88a0eecd490445 0xa0c11141ed8a56) (w 0x7ce3d4822283e3 0x88a0fbc7e50445 0xab411141f999ae 0x7fe2be822283fb)))) (q (q (q (w 0x88a012c0250445 0x30c11142019a12 0x81e47f82228187 0x88a105c3b10445) (w 0x114111420d850a 0x84611d8222808b 0x88a109cd130445 0x87411142158ba6)) (q (w 0x87633982228433 0x88a10fc98d0445 0x62411142259396 0x89e52382228313) (w 0x88a115c5790445 0x194111422d84d2 0x4ae095822280cb 0x3620e1c1c30445))) (q (q (w 0x2fbc11140d984de 0x8c62278222845f 0x88a001c0030445 0x9bc07642338486) (w 0x8ee1378de881db 0x88a0cfc19f0445 0x1c111406380c6 0x41e0838222800f)) (q (w 0x88a043c0870445 0x684111423f84f2 0x88e34b82228343 0x17e004800f00bd) (w 0x2f7a000c0050001 0xd459c8015167e 0x71c08281ec8483 0x902082c1f10de6))))) (q (q (q (q (w 0x96c05f41ed9b66 0x22da05fc0351122 0xa6400a88d500fe 0x7b43078835017e) (w 0x90401a861b0b5a 0x20c6d9407f85a6 0x3b4120812900fe 0xc201ac0350482)) (q (w 0x2ec01a8815005a 0xd654782da8063 0x105411c407f80ce 0x40c260842307be) (w 0x1ccc0a48b851742 0x20e45f88fd0f06 0x267205fc295019d 0x5246b4400b8016))) (q (q (w 0x10bc57a818106ba 0x58410e813b070a 0x25942f88db3054e 0x10740fd81ac819f) (w 0x40e6d981c70176 0xd440c78047066d 0x132c25f8629027a 0x40c53e851300ee)) (q (w 0x1c1c21781c70402 0x1bbc38980a50d76 0x33c18b85c1084e 0x17c40f289651672) (w 0xc405d861b1b66 0xa9c126800b0b32 0x1dda023c3e90396 0x2940498091009e)))) (q (q (q (w 0xc5c08284270216 0x2ec2f889650ffa 0xfbc6d980310c36 0xfa4018859912ba) (w 0x9341f782a7008e 0x14c005c00b0396 0xc5c3cf8750808f 0xc2c3bb81b10366)) (q (w 0x230c450861b111e 0x2cfc2d68835113e 0x2c05d80470c1e 0xb4c00583cb0062) (w 0x1442023c00b0796 0x2cfc1fe811505d6 0x14c05f85530656 0x2e018800b008e))) (q (q (w 0x21e44e685ab167d 0x68c59f8056808f 0xe5c004839d0176 0x14c5bc838480a7) (w 0xe5c0078013008e 0x2e005839d0012 0x2c05d88070061 0x2c00b89d28017)) (q (w 0x281c19c80008063 0x1ecc1aa87a1124a 0x14e0058bd6808f 0x61203bc00b1259) (w 0x37c46a380bf8312 0x75c2218d9f071e 0x1f6400c80ae819f 0x8431a84dd0912)))))) (q (q (q (q (q (w 0x31452280e3178a 0x2c1538097032a 0x1c4c33f8675060a 0x5a434789210d16) (w 0xd54272868d0e12 0x106400687308207 0x4fc08182d2820b 0x150430780770556)) (q (w 0x33c6cf862e8207 0x36a4085c219019f 0xc42cc810300ee 0xb2a081c00b05c6) (w 0x367c4bb81299a8e 0x40c2a0413f871e 0xe406341038452 0x324a01cccad0a22))) (q (q (w 0x3dc3e04161840a 0x199a07bc38f0386 0x327418b418f84b2 0x68e426813b094e) (w 0x154406686470dad 0x8842ed85dd0162 0x119c1dc82e70242 0x3ac16d8a6f0bfa)) (q (w 0x16a43ae883700ce 0x19e171831701ca 0x192c03380f30275 0x1a3c33a86ab1242) (w 0x52c48c84e50d16 0x19e18285af02fa 0xda058c0e305a5 0x1cc445e806109b2)))) (q (q (q (w 0x1e042d78d9f0b76 0x32c110818e806f 0x8419f85cf0a02 0xc1415385d7178a) (w 0x5a4345867f0cea 0xb4c4e1868d0e12 0x2c43c080370eba 0x19fc33a83050ace)) (q (w 0x1c24327868b0e26 0x270c34789210d1a 0x1784033891901e6 0x166403b82ab00ce) (w 0xde6d481030c1e 0x1863bb81cd0e4d 0x1c9a033c14b1b3e 0x19c3a881d31b3e))) (q (q (w 0x73439840678b52 0x2c608e8d9f024e 0x1d740e98d9f0e61 0x166403b80670162) (w 0x8a46d48103006e 0x14a429185be806f 0x61c38288dc80cf 0x10e2058c039095a)) (q (w 0xe60588039095a 0xe3c390897903b9 0x20bc0ce833303b2 0x185a058c00b1076) (w 0x128c01e40cb894e 0xf6005882f1066 0x27d2066c95d0dd9 0x1fc2071c2390cfe))))) (q (q (q (q (w 0x1822072c93d12e2 0x19fc364868b0e0e 0x24643f881038d0a 0x15044e98c0904ee) (w 0xdc15582a700ee 0x2c036861b0c1e 0xc0c0758a4480db 0x10ec21984528243)) (q (w 0xc5c2508b330326 0xe3c6a387c8831f 0x63c21380a50eee 0x84050418f865e) (w 0x3a41fa810302fe 0x2aec1e6848501c2 0x1d4418180d1148a 0xb8c44987c7031e))) (q (q (w 0x1a6a050c355054e 0xc5a070c38f1a8e 0x3843ae8121020a 0x246405085a9022e) (w 0x15044968c0904ee 0x186c30782ab054e 0x16bc01b85670016 0x1b410c85990102)) (q (w 0x42c49640a185c6 0x2c03680a10a82 0x36a4169859905c6 0x183c0c9838880db) (w 0x49c2d4816c8143 0x109c052877501c3 0xc440a5861b1812 0x246405083170242)))) (q (q (q (w 0x1dc15582a70c1e 0x1b42cc803705c6 0x3cc25140a185a6 0xa9c21380a502e6) (w 0x183c15589191812 0x1b4050861b0002 0x3da01bc2d3006e 0x3084088406d8402)) (q (w 0x3ce0a484708143 0xdc005804b1339 0x87410080a081ef 0xc2c2f8405780ae) (w 0x15c2178965013a 0x3dc30d860f0396 0x363419a4057806e 0xc145f5877708e2))) (q (q (w 0x8041c783bc8143 0x31430785f0820b 0x3342085c09d034e 0x1d8430a8117914a) (w 0x2594082810b0b3e 0x1e12085c2e3013a 0x2842cf893f01e6 0x286085809d12ca)) (q (w 0x186c05083050139 0x2c07b81cb133e 0x15e1718057062e 0x2400780130709) (w 0x324c11b865e8027 0x1ec450b80468143 0x3ce07e8bde808f 0x42e02b80f70016)))))))) (q (q (q (q (q (q (w 0x35cc0f2879f0551 0x2740828c8b12ca 0x17c4581842e813b 0x2594213860f03ca) (w 0x42c0e5809d0c36 0x15e02b800101ee 0x28ec307861b008d 0x11e3cb82e30f62)) (q (w 0x112424783f901c5 0x3142e78a070d16 0x1ecc50b84e506aa 0x159c253873f0c1e) (w 0x27615387b10b5e 0x19a410481eb1a59 0x64042c0850cca 0x50c33a867f128e))) (q (q (w 0xcd4238868b028e 0x2743b483530e36 0x1e343d885330ace 0x367c0e0409d854e) (w 0x1e5c023809d0e16 0xb8c3d88a3b0f2a 0x15c00580370096 0x20ec0068bf8808f)) (q (w 0x20d40ee8bf68097 0x2a0c268883902ba 0x212441d804b062e 0x12e00582e30952) (w 0x12c10183bb0ee1 0x12a4307884b0bae 0xb8c41d8849105e 0x13444f6404b8016)))) (q (q (q (w 0x218c18b85d71506 0x276171860f042a 0xb8c04e806d12f5 0x4b418b406d90c2) (w 0x1dcc307821510c6 0xb8c430885500da 0x1b6023804b0016 0x874610812512e9)) (q (w 0x30e204ec20112c2 0x311c27286910d92 0x18d2071c09d0c36 0x1c4c1fc8021015e) (w 0x281c24780e90cfe 0x314522868b0b9e 0x13942eb8355032a 0x1d5c3e988c911ae))) (q (q (w 0xa9c006809d01c6 0x351c4ba409d860a 0x3140218201071e 0x312021c30508f6) (w 0x10c46b84e508c6 0xb8c307809d062e 0x212021c305054e 0x840ed8019014e)) (q (w 0x19d433f8bc519be 0x664e184710d16 0xc14021860f0406 0x2c01b85330ace) (w 0x1b4023804b054e 0x227c6cf8c348043 0x8602b802111aa 0x22ca021c0fd10a9))))) (q (q (q (q (w 0x10c067813f1b3e 0x367c16540438402 0x2c01080430097 0x20e2010c04700ae) (w 0x322c18b85d70f3e 0x129c09d884b0e92 0x212401082e30c1e 0x21a430d8b068087)) (q (w 0x10c3b8860f1096 0x1b60058849105e 0x218c3a5880910a5 0x2164bd88610346) (w 0x50446380eb022d 0x6546c68a44813b 0x4843b240a7813a 0xc5c04280a71212))) (q (q (w 0x129c09d897b1916 0x29c2053c2e30c1e 0x25ec3a58c9d1262 0xc2c18b88530b76) (w 0xb8c3b98863042a 0x2bc1828018815f 0x14cc2b3860f0406 0x1b405382a7006e)) (q (w 0x6600580470042 0x1ad4384861b0201 0xe0c345868d0cfe 0x29c3c4860f06a6) (w 0x84036801910c2 0xc5a057c00b008e 0x29421084270436 0x2bc51485bb118a)))) (q (q (q (w 0x21843c4860f1212 0x1b415380a70032 0x84023800b05c6 0x367c0e687208033) (w 0x2c41780430ee2 0x212021c01900ae 0x1b630784a71916 0x1dcc431830b13d9)) (q (w 0x4171886100da 0x6ac117850c80db 0x21610080dd01d6 0x2742eb8aab1145) (w 0x54a04ec2e312f6 0x227c46286d3077e 0x27409c81e10782 0x1bac37c846902e2))) (q (q (w 0x19dc33a86b10d02 0x322c0428cdf0cf6 0x159c17184a712f6 0x1e2c0e6873a813b) (w 0x2be542877a814f 0x2aaa071cd9f0599 0x29c057830509ea 0x38c2dd8d9f00a2)) (q (w 0x183c036809d0406 0x6400280010086 0xdc29980470042 0x283a00cc0570016) (w 0x37842eb83550a9e 0x183c2c0888b0b06 0x28f44268833110e 0x641ce839900be)))))) (q (q (q (q (q (w 0x267a00cc00b006e 0x277c00c40218016 0x9c44a340438016 0xd5433a867f067e) (w 0x2c02088a10d16 0x6415385ad05c6 0x10c41a860f113e 0x62020c0190b5a)) (q (w 0x3f444840439ba6 0x64023c5ad0aba 0x1c02028c00b0082 0x1d444508a71169a) (w 0x223a02bc3050b76 0x175c5a686f10b82 0x277c18280571142 0x183c2d682a70002))) (q (q (w 0x14402185ad113e 0x8ec00c800b0082 0xb4c01b82e30032 0x1064c282e88033) (w 0x262021c0b100e5 0x26741cf826102a2 0x25945ef85f1133e 0x146307829b0016)) (q (w 0x2841c18205178d 0x7cc04782a90606 0x8542f88355175a 0x4142174057854e) (w 0x17c405281210552 0xc5c5eb8965084e 0xa6c02882a700ae 0x14630782e30016)))) (q (q (q (w 0x3cc0108a8b17bd 0x36cc30d800b00a2 0x3254187820c80a3 0x11e4250864280af) (w 0x154c02b83af108e 0x17e23c820c80af 0x20bc42580571075 0x17c1a540578016)) (q (w 0x20d402b805f862e 0xb8c41d884b1072 0x64028861b0c1e 0x133c0cb4057806e) (w 0x21544318853109e 0x1742036c00b0f2e 0x1ce30780511b3e 0x128418b8ddf0ad9))) (q (q (w 0x1adc3aa820d08f2 0x27617187a1111e 0x2552050c4d10f69 0x1d5c18b868b0152) (w 0x1fc435b80e50cfe 0x1cc04e80a10f46 0x186c30782e300da 0x6401b80510aa6)) (q (w 0x213a036c057054e 0x218c10a885300be 0x5aa02fc2e310aa 0x3ec215400d801a) (w 0x1ed44fd800d013b 0x29e250820c801b 0x1b402f800d00e5 0x183c01b800b00ae))))) (w 0x3600c80510c36 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,704545),(1,129204898291758),(2,1761313),(3,1040432129304018990),(5,1581242),(6,71032656881437242193985568),(8,98967590600851),(9,1966275),(10,9664471073),(11,136352328269855),(12,136355213951031),(13,14564114486),(14,7084252369418885275673),(15,75264524642109967228731536),(16,16107651136),(17,127005874454574),(18,69823804974937087799091246),(21,131952066846832),(22,12214255649),(23,128657893703713),(24,136354878406814),(25,8486511185786644848673),(26,767592644287603506904402681881),(27,129208052826167),(28,9335174021312192692257),(30,9187491960888700125217),(31,1035928528602734689),(32,1544765462204956694),(33,8265006138408808333345),(34,4685796232326922408824597243158574),(35,123158187597857),(36,537320987417808501891636928543),(37,8892339555408120496161),(39,1080987614889164879),(40,8855495624450802343991),(41,131956429242432),(42,1941675),(45,75264524655616365983866994),(46,6863013036624194723886),(48,702640711942021153),(49,579425761341856577560853463086),(50,7453263813186119884846),(51,203417369485362),(52,7708108006276379231926934898696224),(53,1328616871293452360),(55,126039814907800413132783694),(56,76170591758956942238367832),(59,15436562496),(60,1035951073960067161),(62,1917158),(63,846844687145160997130964754457),(64,16174653486),(65,284381367033567792220820043213269430016296361510166587),(66,48060594291915630301265943),(67,185597557046940706457660887859278804358155593975185440),(68,614090803558139171936909811758),(69,102815948431406),(70,1080987068757426209),(71,87420906364974),(72,87420772114478),(73,87420772081710),(75,41875712474317008984058252680722128928),(76,34759015660898587941011482),(77,1053962170041901149),(78,76171514199767063679647859),(79,2810206991017661578817176561220803868230041632),(80,5050916748228279694517825171841056),(81,14362820694),(82,4612095891077415190557),(83,9187564043225575661614),(85,1040432131183132718),(86,9298280533164907806750),(89,299607786041985620508739362830),(91,2398328948755641090062),(93,1581239),(94,16643981426),(95,4543740129987522966229906062950433),(96,1121528813870022824),(97,8892371076209278074926),(98,309521584070535900715809177632),(99,864778000343646241),(100,284753715345052498620337020950),(101,68009235554801490794250273),(102,75263934143599132384116769),(103,4888615369651958450202161644421153),(104,309514329630174497402702463008),(105,136904768463029),(107,557100524024707129245815791638),(108,76170370280931161561890847),(109,1121523312889266344),(111,6510963002542203947807878729392159),(112,1035951622372687896),(113,8892033288637119840289),(118,128657893220385),(119,8080642278820653785222),(120,846825948905777046959218540599),(124,1040455772025577518),(125,1121528814138876131),(129,6389575557072351248608943141249056),(131,4685716995400618433612464750747694),(134,27808651527870649867673622),(136,74962256293700565766062214),(138,933935),(140,129204093018158),(141,7969939298029527048278),(143,4685689742280203780257419433869343),(145,16107618358),(148,67706930164300001508982817),(149,9187518980837264793646),(150,309521584070576445207083221021),(151,16980517037),(153,129205167022126),(154,4685689749835030899639020742246426),(155,127008761110697),(157,123709488119965),(162,131954281029696),(166,517287686287229437162144291390661566562336),(167,127004801294382),(170,5111746643766495593509730210013210),(171,571983611118188938019704406047),(173,8523359635189078581294),(176,93468018196519),(178,4888617853993263303116805355560992),(179,1747451636638908488),(180,208915598712892),(183,1884274),(185,15436316700),(186,102815813951534),(187,9335174030110902853747),(189,127005875298350),(192,1058437182568620078),(193,569508639874070957905364803631),(194,7157994304219489812526),(195,1121520016837673154),(196,67706930164296152949047329),(197,1121514516997644435),(198,75264524646608067821486232),(200,1008911880117485601),(207,9187316318854703898670),(208,9187564043223360258094),(210,569508639874070957905968783407),(211,1116976276444995662),(212,1085466476846366750),(218,1769969634775760968),(219,716152614697680912),(220,58639691477374792870477870),(221,58639654475795856079536174),(222,7158151939552833560622),(223,1040432130646196270),(226,579425761747684947181993615406),(228,9187564043226314096687),(229,16107651130),(231,1121523315976249390),(232,64986515114352048893673518),(234,75264155680200296123146286),(238,87421510361134),(239,10604134430),(241,873790146729820294),(243,873796743799586950),(244,124804368777350),(247,15436529718),(250,873797843311214726),(251,1044962122310950958),(252,1040432681274720302),(254,1085470326815875118),(255,132503232208942),(256,87421711638574),(257,1135012671697158205),(259,824250549150687278),(260,767611684168065468537604784168),(261,64985924732963950345469998),(262,1121528813870317614),(264,128654941454382),(265,9187564043226314006574),(267,69822329095781459772366963),(271,118210050646062),(273,120407194689582),(274,716158662482157614),(275,8633913987296629211182),(276,16644882552),(277,8523220008206661992494),(278,9187564043223428407342),(279,87421241843758),(280,1040432131384459310),(281,716150961068163088),(282,8597025012095827361942),(284,33853944816845430664527916),(286,170159794802573447013674270623783740243994),(287,7932937721840172687406),(295,824246153520488512),(296,58035080944080241179099169),(303,12080996520),(315,1135033564565086301),(337,139103321997465),(341,15436562490),(349,1794162),(354,13872496542762008059929),(357,1008911880117420065),(358,702645114417717281),(361,1925234),(363,9150593972439249518625),(370,1008905832937685025),(373,76171514199764863985320051),(375,87421241925678),(377,1121530462734835865),(379,1121496924475826326),(391,1121515618656944322),(392,15436283928),(395,14362787926),(396,1008911880251703329),(408,72846488039983529633185824),(414,123709689618546),(427,1013393482733314071),(432,1859771),(445,9150449851754554531870),(452,1121522766153703624),(455,87421443170350),(458,74960558977053760920043654),(470,9298280541962477576307),(473,120408805466259),(474,1121515617918664857),(484,117661167575174),(490,249111617477254935836288426313509052342298),(491,8634040080387332194393),(493,1117021365481447511),(498,12175328513094859710474),(500,1966314),(503,1966194),(504,596758430171141572831266406432),(507,1693488165703065656),(510,75264524660127665011499202),(512,864777999537676319),(525,16644530296),(533,76171514199764864320847987),(535,16107405340),(546,842273747646120104),(547,37783211944481458322112544),(549,16644915320),(555,8892375600152152965314),(567,1135035759427559515),(568,299616248522722925113529073690),(575,284754017687187867269845041178),(581,15939103901042480971832),(593,136904298741917),(594,38884340917427581238689006064270499872),(595,123708078530713),(597,123157517303862),(599,1121523314298642585),(604,67705232969259177191153689),(605,13873000950870357991480),(610,1044962120432017454),(625,8892371098751817441474),(626,96718677800160054364004384),(632,1135035759427330109),(639,15705260122),(641,170978420654112),(642,1135028616763613340),(655,1053965470993203233),(656,15705333875),(664,9298280537015279353971),(667,114852565094406982325723196),(670,1085497817828180134),(672,15436873824),(680,13282160193960348811304),(683,1085494518957400233),(686,1008911880251097121),(687,98967590600871),(688,58639691477374793608675442),(708,1139547611097522223),(710,136904701403248),(713,623997044324473765766668763251),(714,9187564043223227007144),(716,1966310),(721,1035948325248360595),(733,123709756555417),(742,1121514517198987417),(743,37783211994006760236449824),(748,13872496542212319518776),(753,107214665932886),(754,136904298946754),(760,16913399932),(767,1121523862846480534),(769,139103322169538),(774,2072690),(779,864778000075456545),(780,1532018),(784,1135035763589070963),(826,3383607),(831,3383611),(835,14020088512500852293692),(841,3547457),(850,3187019),(853,3383639),(858,3383643),(859,37783174906860529969782809),(864,1080944184179867760),(868,3514721),(869,702641815480746012),(871,1116972981198831736),(880,1135039612953878729),(883,1121528812863414441),(894,36574286124867380446691360),(895,11585118278274758623261),(900,3416445),(905,3383667),(906,309520072913274905323253260317),(907,864778000343892001),(928,8523269561548874702986),(929,684627416971264024),(930,1008911879848075288),(934,100615985438855),(986,616566985867709920896671506464),(992,864771402066083904),(996,80273610948686),(1019,1135026959375114318),(1021,69521278376613707965841523),(1027,15100985398),(1071,8523233532200489115763),(1089,6863013045421294633075),(1108,284752808613717738307371589657),(1110,74962256293718160435380270),(1113,1008911879848984609),(1121,1135043453391888462),(1129,6863013045421898522739),(1134,864778000343957537),(1141,616564265231213465769741877280),(1144,9187564043223428407410),(1147,9298280537012527595635),(1164,16913318012),(1168,3449209),(1174,15436611648),(1178,15705309280),(1185,1008911880251637793),(1187,11437526296992653131814),(1196,15101141145),(1198,16711950489),(1199,118208171548814),(1202,16107913306),(1205,37783396492986988710068253),(1211,1008886590141939808),(1213,1116998272919207993),(1217,11843201539279130247199),(1224,2535585955985303265378411156332566),(1230,16107421726),(1234,12618009843414642122777),(1236,3579082729848245288992),(1238,15704997946),(1240,14430003350),(1249,11806461178467179749408),(1252,1121528813870080169),(1257,15436333086),(1258,15704768542),(1261,864793938631483456),(1263,12885426223),(1265,15503745190),(1266,2398328948755641057294),(1271,1008911880251736097),(1272,120407194837142),(1277,1135030266030686301),(1283,37783211921949166198521888),(1291,9298275992726473170974),(1299,1134992873239355453),(1301,15827824379233628250182),(1319,1693481561116835896),(1320,1396207697464320022),(1325,16913350780),(1327,12987070831177367224352),(1369,16174620718),(1377,9298280541963685781725),(1391,1121530463808970968),(1395,9150296712868308394014),(1398,74961333740315296645193758),(1401,136905372827879),(1403,4543789635498434097596882393235481),(1405,1008911880116879393),(1418,11807033199947460124704),(1430,101167351980179),(1433,972895731106177177),(1439,16174817326),(1445,37783396492986988307562525),(1451,11806479192865622130720),(1452,1441220604597854240),(1453,1139547610493149365),(1457,1121523315305160857),(1460,309521584070535900715876286496),(1473,100615985504398),(1476,15704965174),(1477,131953609941046),(1482,131956429209654),(1506,11437499272096421175334),(1512,1121528813870399654),(1514,87421711663243),(1519,16107962464),(1525,864776895597092923),(1534,864790096045736000),(1538,37783396492986989851140125),(1539,123158188392512),(1540,15436824666),(1541,1040455773099180166),(1542,37783212025546253091168285),(1543,100616455315603),(1552,118208171581587),(1563,136354475409528),(1574,1044962120163614886),(1579,9335174027362191507637),(1591,37783211921949165929889821),(1592,8080547694432385982598),(1605,15101288605),(1609,93469629595694),(1610,136905372786883),(1611,100615985537171),(1615,100615985512601),(1621,1044962122311065646),(1622,139103322177693),(1631,124806650757288),(1638,9150404784419448447030),(1639,1008893183251431441),(1641,15705047104),(1658,9150301219222755262584),(1678,1916975),(1687,15033172015),(1691,16912449583),(1701,1040455773099180175),(1702,6973711533059362496566),(1703,87421711687819),(1705,1121530463808970936),(1710,5276061572044207415318),(1724,15385102504420222361626),(1740,15705071695),(1741,1917123),(1743,16174424110),(1748,1884207),(1753,1966127),(1756,128653061644312),(1757,15704719384),(1763,7158165463545855164550),(1769,12482723887),(1770,981870485908709403),(1774,1121528813870317752),(1783,12214255663),(1786,6973711525362110013470),(1794,1139547611097522381),(1814,1116976276981882958),(1816,106394622395774242019573792),(1829,1794095),(1836,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x183c00680050139 0x3600c803700a2 0x37745b183270b29 0x34da02bcc95076a) (w 0x1ed202fc00d0c1e 0x374c2d688910fee 0xdc005805f13be 0x14430d860f0032)) (q (w 0x2c0068047001a 0x10e0058042801b 0x3c023c04f10cd 0x262007c00d0012) (w 0x13e1aa859f1baa 0x1c1c18b849900d1 0x29433f84270d16 0x13c3c284d90dfe))) (q (q (w 0xb8c4b285f10946 0x3c30d81cb054e 0x64006860f0042 0xff43078530801f) (w 0x6401b8553192a 0x122007c00d001e 0x25944ce85151b66 0x34171803d0c36)) (q (w 0x128a010c00f0032 0x2c41780cd1066 0x128c0048046807b 0x109c052842f0402) (w 0x430d89650be2 0x3c010803d054e 0x36cc00c860f001a 0x154c1fe85308013)))) (q (q (q (w 0x183c0068009192a 0x512004c0370032 0x24169400d8016 0x2c00b8a168013) (w 0x6600483e8801f 0x23c0c481291165 0x37452882268043 0x2c01081af035a)) (q (w 0xd42fe40378012 0xc5c1eb875f01e2 0x7343c1403585c6 0x2c669403d8e66) (w 0x244d640478012 0x2c00b89d48093 0x2403e404f8012 0x257c0de821080a3))) (q (q (w 0x3754238405f9842 0x1a625285a517d6 0x1144d8861100be 0x148400c812f0016) (w 0x82202fc3050012 0x8841e783f300d6 0x251c03385d90a16 0x1c4c49086c90916)) (q (w 0x1a3c34886930cea 0xa9c1ed83870d16 0x14449a83050a66 0x1ae00480470092) (w 0x15241ba83f70c61 0x814265809b0a7a 0x248436489471c62 0x1a2c34786910cea))))) (q (q (q (q (w 0x18446cf8211162a 0x24d4035831700be 0x6409782e3060a 0xa9c0048521008e) (w 0x112c028804f0092 0x804025405f8012 0x2e411380270f92 0x840d781ad0b4a)) (q (w 0x2c027805f005e 0x322013c0190012 0x11e427f8317010a 0x129c6568c8b0c06) (w 0x1a202fcd9b05c6 0x184418280090016 0x13c004830500be 0x112c0238049004e))) (q (q (w 0xa8c07140698012 0x366c225830500be 0x124013804f00d2 0x183400c80470012) (w 0x9c0048d1c804f 0x2f1417e8d52804f 0x15242ca82050bce 0x154c0978521039e)) (q (w 0x3ac02089a480bf 0x1d52020c83b0e92 0x17c454867b1456 0x163c18783170082) (w 0xc9c308845718ae 0x354c23c83d305fa 0xedc2ca85e715be 0x7242a381f7040a)))) (q (q (q (w 0x2417185210a92 0x154c2d7858d025e 0x1443068019004e 0x61c02b818c8083) (w 0x1442c685531c0a 0x16bc171800b0082 0x9e0138019025e 0xb5a020c79b0159)) (q (w 0xde01b83051b3e 0xda02bc4a70e2d 0x152201bc0190016 0x2f14102844b0976) (w 0x1a2c34786751242 0x24290805116ae 0x17c182844a80bf 0x240138a5b0012))) (q (q (w 0x5202fc049008e 0x296a00ac8551b3e 0x35e2034c009004e 0x840d68677027a) (w 0x1a41aa89d5006e 0x17c0768043002a 0x2c00b80190012 0x15ac20283e4802b)) (q (w 0x1a9425f84bd009a 0xfd459981670842 0x18ac23c84830912 0xaec27f84d114be) (w 0x38b201bc35502d2 0x10e225848d1b72 0x13606882bb09fd 0x1c2436480370086)))))) (q (q (q (q (q (w 0x1a2c34686910d6a 0x24d4225830509ca 0x10e03f85fc806f 0x112c1ed83050099) (w 0x13c01b8317126a 0xb8c023804900d2 0x12a00ac0150012 0x2e40a787c917aa)) (q (w 0x840d681af044e 0x3b401789d50b4a 0x640288009002a 0xcf200ac00b002e) (w 0x169404140218576 0x129c6cf806f08de 0x366c01380190b5e 0x2427f8049002a))) (q (q (w 0x10c3a840378e12 0xdc01a85a5034e 0x1ad44908021062e 0x1a3c33a867f0d56) (w 0xc14272868b0d1a 0xaec02380690896 0x24171805f0092 0x2468e801500a2)) (q (w 0xf42d280608043 0x1ccc0e9875e806b 0x1c9c0e98750806f 0x129c01b85a5007b) (w 0x646cf8cd3006a 0x2400a8d9b0016 0x560048d1d0042 0x860f481e317a1)))) (q (q (q (w 0x1adc21580a71b75 0x6402880150a42 0x334c4ea802714b6 0xaec00489ad0016) (w 0x24d44d680a109fe 0x240058a5b19a6 0x5402880270032 0x31c402281aa806b)) (q (w 0x14845e8842b029e 0x26b405084ff0576 0xd452d8cd3126a 0x163401380090016) (w 0x6402880150b5e 0x2bec10080ce806b 0x169466989350aba 0x240058035005e))) (q (q (w 0xbe0048d1d0032 0x148421584990419 0xbc5618512806b 0x640138051002a) (w 0xc5408340098012 0x67c0df811904be 0x22200ac17b13c6 0x353c3be40198a42)) (q (w 0x82013c8b312ee 0x240914021992a 0x55c30d8964805f 0x17c40e5899d0b32) (w 0xfa4307802f00a6 0x10e0048b94806f 0x220c0158417010d 0x44c2f1817b0032))))) (q (q (q (q (w 0x11600584610b32 0x219c043859d112d 0x105c00680430016 0x14840128598808f) (w 0x1b0442f85988093 0x240401582070302 0x10c0228049008e 0x2e2a006c00d006e)) (q (w 0x107c11940438012 0x16642cf885f002a 0x36021800d006e 0x44c2d180ef0415) (w 0x3600683e8802b 0x220c0bd80150ff5 0x148200ac23f0226 0x217c01286c10302))) (q (q (w 0xac00a859902f6 0x2f7c01b8043001a 0x79a006c3ef1b66 0x1c05580930122) (w 0xde2d18014800f 0x8ba021c10f00b9 0x8041ca8045821e 0x5c4ce4047992e)) (q (w 0x303c08840498016 0x5ec46980190302 0xfbc024802f0b32 0x223c08f88a08033) (w 0x26742cf860f0c36 0xbc01183e90396 0x47c460404d8b32 0xfa4307861b1206)))) (q (q (q (w 0x8c02688450f5a 0x352a026c599005e 0x80400a818503d2 0x13e0bd88d3192e) (w 0x2fac6ea81090269 0xc0c0804f0f92 0x72c2cf82d30c36 0x5ec026800b07d2)) (q (w 0x13e2cc802f0046 0x18c03281dd053d 0x7540488181044e 0x1c08781130d82) (w 0xbc0bd804f0056 0x340058019009a 0x37ba006cdb30b32 0x4c00640198012))) (q (q (w 0x325c6a78394801b 0x6ec0c082268057 0xbbc0ee817b011e 0x1664024802f9b66) (w 0x136004800d005a 0x303c16680ff000d 0x13e0bd8023008e 0x1242cc804d1b66)) (q (w 0x126004800d005a 0x136251895d11b9 0x134005808d0019 0x13600680490016) (w 0x2e0c59680591b8d 0x9a028c321193e 0x5f464b824f03ae 0x1d3402887450322))))))) (q (q (q (q (q (q (w 0x15843a081a4804f 0xc8407f8b830372 0x22cc64b8c9f02b2 0xb400580270596) (w 0xbc2cc40278012 0x340268009005a 0x1342518026805f 0x1d2a029c00d0092)) (q (w 0x14c00ec2cd003a 0x134013802f12ba 0x4c006800b0092 0x16b4009cd9f001b) (w 0xbe00580170f3a 0x1c643ce84a7199d 0xbe0058017005e 0x12600583870f2d))) (q (q (w 0x8e436b81eb0aa1 0x173c26b848f036a 0x1a1c06284d50bf2 0x1ecc00787a106aa) (w 0x27542d2860f0c36 0x1e943ca87b10b5e 0x5c299879d0f2e 0x24840ef800d0016)) (q (w 0x124346868f0e12 0x1e5c0178ae70e7e 0x3e00580170062 0x186c3d9896b0f41) (w 0x1ec40ef89d50c1e 0x5c00787690f2e 0x15c4a1400f8016 0x3c005800d1b3e)))) (q (q (q (w 0x2c6cf8616805f 0x16b4007802f001a 0x3e00580170f3a 0xf5200bc00903dd) (w 0xd54213815101ba 0x302413b80a31322 0x183c30d85cd1232 0xaac2a0801705a6)) (q (w 0x28a017c07700fa 0x17342ea8c090e2a 0x183c17989190c36 0x1f4070801705a6) (w 0x474007802f00ee 0x9dc06f8b58805f 0x183c48c861b1812 0x1f4155854105a6))) (q (q (w 0xeb41c4403180ee 0x126403e82d30c1e 0x126018800f001a 0x302421380d71cb1) (w 0xc4416980e70c36 0x124051807d0556 0xbe4e98031005e 0x8b40cf8081197d)) (q (w 0x8c40840319956 0x682024c0090016 0x342a980090062 0x13600589de8063) (w 0xbc01885890019 0x186c06c4053801e 0x2c01880531a3a 0x1652029c02f001e))))) (q (q (q (q (w 0x834559801b045a 0x45400680090102 0x14e017800f00a6 0x1b9c57985910b29) (w 0x154c5ad8e05030e 0xbc2d6803080af 0x166029879d001e 0x1642d688f10351)) (q (w 0xbc02987930f3a 0xbe007800d0012 0x2c0178d9f0801 0x14e4e98da9001a) (w 0x66201cc0390081 0xed406980d500ea 0x12bc6ee88f70b26 0x2c18c89ef0642))) (q (q (w 0x154c004802f005a 0x3c006805302ee 0x144c1fe82ea8083 0x5dc21585210082) (w 0x3c2a9802f000a 0xe2002c00d00a6 0xe600589430802 0x23c414882970b29)) (q (w 0x31c251855d0066 0xbc0168039000a 0x34004800b001e 0x24b404b8540800b) (w 0x24255400f93f6 0x24640968172805f 0x28c15582290a82 0xbc07f803713e2)))) (q (q (q (w 0x33d401f89768067 0x89464f838f192e 0x2c019800f01fe 0x175c57b400f805e) (w 0x8a448c831106aa 0xdc005892d0556 0x25a007c00f005e 0x3c496854104ee)) (q (w 0x14009800b0c1e 0x2e22007cda900fa 0x303c00a40338c36 0x2aa012c521004a) (w 0xe54084823103fe 0x217c00680398302 0x5ec012817b000a 0x3c0028013005e))) (q (q (w 0x111a009ce4b001f 0x230c450888f06aa 0x277c2d6860f106a 0x4c007800b1a3a) (w 0xca007c00f1a5e 0x12449640138012 0x2da448c40258016 0x183c1a9830d0902)) (q (w 0xaac0b983110146 0x322c2dd803700fa 0x94002800f0026 0x296c0b289ac8027) (w 0x4c30d861109c6 0x4e012800d001e 0x392c009861b0895 0x2402388068027)))))) (q (q (q (q (q (w 0x25ea017c00f000a 0x31bc21084270236 0x20b466684d9180a 0x206c5c4876f0c1e) (w 0x24005880f0036 0x2bb4051401b804a 0x301463782a1084e 0x24642eb84d91696)) (q (w 0xaac60481730c1e 0x217c01c403380fa 0x66c012803302f6 0x4c01780050036) (w 0x180c0e24037801a 0x6c01980370c42 0x14009800f0336 0x1b3a00dc02f004a))) (q (q (w 0x5ec09a81810212 0x23141a981490006 0x2124415844b0452 0x94017801b0f12) (w 0xe00980050012 0x4ec3a882c50145 0x1a3c3bb8921094e 0x230c4508b5912d6)) (q (w 0x20d444f888f0c1e 0xc68e89df0b5a 0xe005800f0026 0x6dc25381d30e85) (w 0x8040c280bf0f82 0xb4022800b192e 0x6da007c0050012 0xecc3658185039a)))) (q (q (q (w 0x12a009c0450446 0x6e007800d0016 0xec05a83130261 0x204559817904a2) (w 0x327c4ac8b830122 0x6c6cf82cd01fe 0x11400780250026 0xb4002800d0016)) (q (w 0x134007c0090006 0x1d346a784b88027 0xe5200dc8b30e8a 0x24001802d042e) (w 0x327c0ac8da9000a 0x325c005801b01fe 0xc016800f000a 0x3a00dc0130012))) (q (q (w 0x16b401e402f9b52 0x14017885f0056 0xb400d84a70026 0x4e00780090006) (w 0x228430d8c0d111d 0x183c41a87771186 0xc0008d1d0b5a 0x5a000c013001e)) (q (w 0x20400840038062 0xc0cf80150316 0x3e0028001001a 0xd5400780791351) (w 0x10c13b891900a2 0x5c03e860f0c36 0xc42a080250556 0x400284a3004e))))) (q (q (q (q (w 0x302009c0190023 0x220c2a9820f0bfe 0x325c00681130306 0x7c07d8520802b) (w 0x546d480211a9e 0x325c000800d0016 0x5600880050026 0x4c00a885f1b51)) (q (w 0xd02008c0050022 0x22846ea888f0206 0x1f4307861b13f6 0x20d4448884f17d6) (w 0x186c04f40138016 0x1f42d485a50c1e 0xbdc15080130b5e 0x2574095802701fe))) (q (q (w 0x40088003001a 0x25740958541000a 0xe00280010006 0x13640a4823d08fd) (w 0x183c30d89191812 0xaac03e83530ace 0x342d7802502e6 0x3e00780a30022)) (q (w 0x2c0078d9f0039 0xc40018011001a 0x3e6d480038002 0x23aa009ce4b0005) (w 0x28426c889107fa 0x1ddc5f588a1111e 0x277c2d6860f106a 0x154c00580131a3a)))) (q (q (q (w 0x40088003001e 0x141422b4003801a 0x144c02b85e505d6 0x154c001802d004e) (w 0x240008011001e 0x5bc000c005001a 0x41698b888007 0x415d400f8012)) (q (w 0x213c2d680488023 0x11a009c0030016 0x14000800f022a 0x13142408a4e802b) (w 0xf246dd80a31242 0x43c07f81130d1e 0xbf400380bd0706 0xb4c37080c30456))) (q (q (w 0x183400a82030026 0x3c00680030002 0x408a800b000a 0x367c027807c800f) (w 0x1c016800505a6 0x45400680010012 0x20406d40058002 0x16c00180c3063e)) (q (w 0x1400082d30022 0x408a800f001a 0x3e42d488788003 0x2440a8397073a) (w 0x219c2d6800110ce 0xe30f80018002 0x2002c3670001 0x4cc00040078c3a)))))))) (q (q (q (q (q (w 0x2e0b180008013 0x2006c34d0001 0x184c000400f82be 0x4e1a780008023) (w 0x200ac6190001 0x5d400040178116 0x6e1b480008033 0x200ec9db0001)) (q (w 0x1114000401f989a 0x961b080008043 0x2013cdf50001 0x3534000402b9392) (w 0xbe0fe8000805b 0x2018c2350001 0x87c00040338836 0x60ad8000806f))) (q (q (w 0x1f201cc305016d 0x3c0fa403b800e 0x32c38b403d8016 0x142af403f9b3e) (w 0x1c1f440418036 0xe0a022cb3f0087 0x11bc34340479306 0x1a3438484ff14b6)) (q (w 0x296a024ccd31386 0x1c2449a84ff0a6e 0x2e2466989c30d1a 0xfc40048a5a8097) (w 0x4402a8cd3060a 0x13600480450086 0x112a027c0091711 0x136004804f009a)))) (q (q (q (w 0x147a027c4f10091 0x134028cb3f007e 0x2e22026c0430012 0xd44025813b0092) (w 0x2ff2024cb3f0896 0x1407a8c931aba 0xb400d8041004e 0x1364086400586a2)) (q (w 0x218c3b98853003a 0x1ec0b0401b8006 0x6c18280b3008e 0x333438a401b81ea) (w 0x2044416881b0ede 0x281a00dc0030036 0x1ecc50b876909b2 0x763cb837b0f42))) (q (q (w 0x1400e801b0895 0xd4459f8049062e 0x2acc00880130006 0x16003804d0086) (w 0x189424185690299 0x1b2437e80670b7e 0x13442eb87130e12 0x296c345868d0d22)) (q (w 0xc141c3893509fe 0x367c60384ab0b5e 0xb9c2818cd28037 0x129c403897b06ae) (w 0x7400d8c36803b 0xa8400889d51b3e 0x1c00280450006 0x13c22540058086))))) (q (q (q (q (w 0x1400dccd31712 0x1c02280030022 0x54021800700a2 0x612006c00d000b) (w 0xe45c4401d812a 0x324c669807b0066 0x3c005801d029e 0x2cfc6cf89d50036)) (q (w 0x10c00380030022 0x34002813d0076 0x2e01f8942800b 0x140218b3f1b3e) (w 0x4dc4564005802a 0x3601d8005004a 0xc401481d11815 0x155c2a480f90042))) (q (q (w 0x2400b80190a42 0xec002800d02f6 0x285c2da83308013 0xbf401289e50a92) (w 0x2ac0fc800b01ba 0xbc03d80331b3e 0x8c05d8009037e 0x14006801102f6)) (q (w 0x302002c0150076 0x354a004c03b0056 0x289a005c2d5059e 0x24d44d489d502aa) (w 0x334c03882e513f6 0x4c09e803d006a 0x8346cf84790016 0x53c00480d3167e)))) (q (w 0x1484001801f0426 0x10c00a8553000e 0xe01d80050022 0xc01b80010075) (w 0x1c68e4001802a 0x1c6cc40018002 0x110ce 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h88 h95 h103 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1948 98),Z3117⟩,⟨⟨Z310,Z4096,Z310,Z310⟩,(R u88 Z1212 88),Z2233,Z3591⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,Z1398,Z2378,Z3864⟩,⟨Z695,(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z2749 u119 119),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z2064,(R u125 Z3175 125)⟩,⟨⟨Z406,(R Z4113 u103 103),Z406,Z406⟩,Z1235,Z2259,Z3644⟩,⟨Z588,Z1430,Z2539,Z3902⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),Z3971⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4059,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1052,Z2116,Z3339⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1287,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),Z2624,Z3920⟩,⟨Z785,Z1769,(R (R Z2935 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4077,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2170,Z3491⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1337,Z2351,Z3814⟩,⟨Z651,Z1527,Z2696,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2992,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,Z940,(R u55 (R u40 Z1968 40) 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z329,Z4101,Z329,Z329⟩,(R u88 Z1217 88),Z2240,Z3613⟩,⟨⟨Z550,Z4167,Z550,Z550⟩,Z1404,(R u40 Z2453 40),Z3874⟩,⟨Z706,(R u88 Z1643 88),Z2781,Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z2080,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,Z2266,Z3697⟩,⟨Z595,Z1437,(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1735 98),(R u63 (R u55 Z2823 55) 63),Z3975⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R u34 Z2128 34),Z3415⟩,⟨⟨Z460,Z4133,Z460,Z460⟩,(R u18 Z1299 18),(R Z2324 u111 111),Z3762⟩,⟨Z628,(R u125 Z1491 125),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z789,(R Z1794 u103 103),(R u125 Z2945 125),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4081,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u88 (R u82 Z1114 82) 88),(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R (R Z1366 u31 31) u59 59),Z2359,Z3833⟩,⟨Z657,Z1534,(R u55 Z2701 55),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z3007,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u40 Z2013 40),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z340,(R Z4105 u103 103),Z340,Z340⟩,(R u88 Z1224 88),Z2250,Z3618⟩,⟨Z556,Z1421,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3879⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1666 1) 34),Z2794,Z3963⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u88 (R u82 Z1009 82) 88),Z2093,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,Z2270,Z3722⟩,⟨(R Z612 u80 80),Z1441,(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R u55 (R u40 Z2862 40) 55),Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1074,(R u98 Z2148 98),Z3456⟩,⟨⟨Z489,Z4137,Z489,Z489⟩,(R u82 Z1319 82),Z2332,Z3771⟩,⟨Z634,Z1500,Z2670,(R Z3928 u103 103)⟩,⟨Z793,(R u34 Z1813 34),(R u125 Z2957 125),Z3998⟩⟩,⟨⟨⟨Z282,Z4085,Z282,Z282⟩,(R u55 Z1142 55),(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,Z1381,Z2367,Z3841⟩,⟨Z663,Z1541,Z2710,Z3945⟩,⟨(R u82 Z901 82),(R u34 Z1912 34),Z3017,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,(R u40 Z2020 40),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z353,(R Z4109 u103 103),Z353,Z353⟩,(R u88 Z1228 88),Z2255,Z3633⟩,⟨Z562,Z1426,Z2488,Z3897⟩,⟨(R Z723 u80 80),(R u98 (R u65 Z1692 65) 98),Z2805,Z3967⟩⟩,⟨⟨⟨Z187,Z4055,Z187,Z187⟩,Z1025,Z2106,Z3325⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2283,Z3737⟩,⟨(R Z616 u80 80),Z1445,(R u55 Z2600 55),Z3916⟩,⟨Z781,Z1751,Z2912,Z3983⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4073,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R u98 Z2157 98),Z3463⟩,⟨⟨(R Z509 u66 66),Z4142,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),Z2339,Z3799⟩,⟨Z646,Z1508,Z2681,Z3932⟩,⟨Z797,(R u98 Z1839 98),Z2968,Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u88 Z1161 88),Z2223,Z3575⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R (R Z1392 u95 95) u123 123),Z2371,Z3858⟩,⟨Z669,Z1549,(R Z2725 u61 61),Z3950⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z315,Z4098,Z315,Z315⟩,(R u88 Z1213 88),Z2235,Z3593⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1400,Z2379,Z3866⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),Z2753,Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),Z2065,Z3177⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2261,Z3651⟩,⟨Z589,Z1432,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1730 98),(R u63 (R u55 Z2817 55) 63),Z3972⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4060,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u34 Z2122 34),Z3341⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z624,(R (R Z1471 u31 31) u61 61),Z2630,Z3921⟩,⟨Z786,Z1780,(R (R Z2938 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2174,Z3498⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,Z1341,Z2356,Z3816⟩,⟨Z652,Z1528,Z2697,Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2994,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R u55 Z1970 55),(R Z3123 u128 128)⟩,⟨⟨Z331,Z4102,Z331,Z331⟩,(R u88 Z1218 88),Z2241,Z3614⟩,⟨Z551,Z1407,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z715,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2782,Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1259,Z2267,Z3716⟩,⟨Z599,Z1438,(R u98 (R u82 Z2577 82) 98),Z3908⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1736 98),(R u63 (R u55 Z2824 55) 63),Z3976⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1070,(R u34 Z2131 34),Z3434⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,(R u18 Z1308 18),Z2329,Z3763⟩,⟨Z630,(R u125 Z1492 125),(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨Z790,(R Z1795 u103 103),Z2947,Z3995⟩⟩,⟨⟨⟨Z275,Z4082,Z275,Z275⟩,(R u88 (R u82 Z1115 82) 88),(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2362,Z3835⟩,⟨Z658,Z1538,(R u55 Z2703 55),Z3942⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1906 34) 40),Z3012,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u40 Z2016 40),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z343,(R Z4106 u103 103),Z343,Z343⟩,(R u88 Z1225 88),Z2252,Z3619⟩,⟨Z557,Z1423,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3881⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1668 1) 34),Z2799,Z3964⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,(R u82 Z1010 82),Z2094,Z3317⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1267,Z2271,Z3724⟩,⟨(R Z613 u80 80),Z1442,Z2594,Z3913⟩,⟨Z778,(R u98 Z1742 98),(R u55 (R u40 Z2865 40) 55),Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4069,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1075,(R u98 Z2151 98),Z3458⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,(R u82 Z1322 82),Z2333,Z3773⟩,⟨Z637,Z1503,Z2678,Z3929⟩,⟨Z794,(R u98 Z1827 98),(R Z2962 u123 123),Z3999⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,(R u55 Z1145 55),(R (R Z2219 u111 111) u123 123),Z3564⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,(R Z1388 u95 95),Z2368,Z3848⟩,⟨Z664,Z1542,(R u55 Z2712 55),Z3946⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1916 34) 40),Z3071,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,Z966,(R u40 Z2021 40),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u88 Z385 88),(R Z4110 u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u88 Z1229 88),Z2256,Z3635⟩,⟨Z564,Z1427,Z2511,Z3899⟩,⟨Z724,(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2808 55) 63),Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,Z2111,Z3327⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2285,Z3739⟩,⟨(R Z617 u80 80),Z1446,(R u55 Z2601 55),Z3917⟩,⟨Z782,Z1754,Z2922,Z3984⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4074,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R u98 Z2158 98),Z3465⟩,⟨⟨(R Z510 u66 66),Z4143,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),Z2341,Z3801⟩,⟨Z647,Z1509,Z2682,Z3933⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z2977,Z4006⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),Z2229,Z3578⟩,⟨⟨Z542,Z4160,Z542,Z542⟩,(R (R Z1393 u95 95) u123 123),Z2374,Z3859⟩,⟨Z670,Z1550,(R u125 Z2731 125),Z3951⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u55 (R u40 Z1961 40) 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z320,Z4099,Z320,Z320⟩,(R u88 Z1215 88),Z2236,Z3595⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1401,Z2380,Z3868⟩,⟨Z703,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2755,Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z997 82) 88),Z2070,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1242,Z2262,Z3661⟩,⟨Z593,Z1433,(R u34 (R u18 Z2557 18) 34),Z3905⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1731 98),(R u63 (R u55 Z2820 55) 63),Z3973⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4061,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1063,(R u34 Z2125 34),Z3375⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u18 Z1293 18),Z2309,Z3759⟩,⟨Z625,(R (R Z1473 u31 31) u61 61),Z2636,Z3922⟩,⟨Z787,Z1781,(R u125 Z2943 125),Z3992⟩⟩,⟨⟨⟨Z244,(R Z4079 u103 103),Z244,Z244⟩,(R u82 Z1109 82),(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,(R (R Z1363 u31 31) u59 59),Z2357,Z3817⟩,⟨Z653,Z1529,Z2699,Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,Z2995,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u55 Z1974 55),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z332,(R Z4103 u103 103),Z332,Z332⟩,(R u88 Z1222 88),Z2242,Z3615⟩,⟨Z554,Z1413,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3876⟩,⟨Z716,Z1659,Z2783,Z3961⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,(R u88 (R u82 Z1007 82) 88),Z2086,(R u125 Z3211 125)⟩,⟨⟨(R u1 Z423 1),Z4119,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,Z2268,Z3718⟩,⟨Z600,Z1439,(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1737 98),(R u63 (R u55 Z2826 55) 63),Z3977⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4066,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1071,(R u34 Z2137 34),Z3439⟩,⟨⟨(R Z484 u2 2),Z4135,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1311,Z2330,Z3764⟩,⟨Z632,(R u125 Z1493 125),(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨Z791,(R u40 (R u34 Z1810 34) 40),Z2948,Z3996⟩⟩,⟨⟨⟨Z277,Z4083,Z277,Z277⟩,(R u82 Z1119 82),Z2200,Z3553⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,Z1369,Z2364,Z3837⟩,⟨Z659,Z1539,(R u55 Z2704 55),Z3943⟩,⟨(R u18 Z894 18),(R u34 Z1910 34),Z3015,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4037,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z962,(R u40 Z2018 40),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R Z348 u103 103),(R Z4107 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u88 Z1226 88),Z2253,Z3620⟩,⟨Z558,Z1424,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3895⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1669 1) 34),Z2801,Z3965⟩⟩,⟨⟨⟨Z184,(R Z4053 u103 103),Z184,Z184⟩,(R u82 Z1011 82),Z2102,Z3318⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2273,Z3733⟩,⟨(R Z614 u80 80),Z1443,(R u55 Z2595 55),Z3914⟩,⟨Z779,(R u98 (R Z1745 u66 66) 98),(R u88 Z2898 88),Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R u98 Z2152 98),Z3460⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,(R u82 Z1323 82),Z2335,Z3774⟩,⟨Z638,Z1504,Z2679,Z3930⟩,⟨Z795,(R u98 Z1828 98),Z2965,Z4000⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,(R u55 Z1148 55),(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,(R (R Z1389 u95 95) u123 123),Z2369,Z3849⟩,⟨Z667,Z1545,(R u55 Z2713 55),Z3948⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1917 34) 40),Z3087,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,(R u40 Z2029 40),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u88 Z391 88),(R Z4111 u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,(R u88 Z1231 88),Z2257,Z3639⟩,⟨Z565,Z1428,Z2525,Z3900⟩,⟨Z735,(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2811 55) 63),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,Z2112,Z3333⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,(R (R Z2297 u47 47) u61 61),Z3741⟩,⟨Z618,Z1447,(R u55 Z2606 55),Z3918⟩,⟨Z783,Z1763,(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4075,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1095 18),(R u98 Z2160 98),Z3467⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R u82 Z1331 82),Z2343,Z3810⟩,⟨Z648,Z1510,Z2690,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u104 104),Z2978,Z4007⟩⟩,⟨⟨⟨Z308,Z4094,Z308,Z308⟩,(R u88 Z1210 88),Z2230,Z3579⟩,⟨⟨Z543,Z4161,Z543,Z543⟩,Z1394,Z2375,Z3860⟩,⟨Z671,Z1551,(R u125 Z2735 125),Z3952⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u55 (R u40 Z1964 40) 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z328,Z4100,Z328,Z328⟩,(R u88 Z1216 88),Z2239,Z3596⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,Z1403,Z2435,Z3873⟩,⟨Z704,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2776,Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z2076,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2265,Z3670⟩,⟨Z594,Z1436,(R u34 (R u18 Z2560 18) 34),(R Z3906 u103 103)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1732 98),(R u63 (R u55 Z2821 55) 63),Z3974⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R u34 Z2126 34),Z3413⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,(R u18 Z1297 18),(R u125 Z2321 125),Z3760⟩,⟨Z626,(R u125 Z1483 125),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z788,Z1792,(R u125 Z2944 125),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z262,(R Z4080 u103 103),Z262,Z262⟩,(R u88 (R u82 Z1113 82) 88),(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,(R (R Z1364 u31 31) u59 59),Z2358,Z3823⟩,⟨Z656,Z1532,Z2700,Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,Z3004,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4034,(R u65 Z30 65),(R u65 Z30 65)⟩,Z952,(R u55 Z1977 55),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z334,(R Z4104 u103 103),Z334,Z334⟩,(R u88 Z1223 88),Z2243,Z3616⟩,⟨Z555,Z1414,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3878⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1663 1) 34),Z2793,Z3962⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u88 (R u82 Z1008 82) 88),Z2091,Z3222⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1264,Z2269,Z3719⟩,⟨Z607,Z1440,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1739 98),Z2859,Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4067 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,(R u98 Z2145 98),Z3452⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,(R u82 Z1316 82),Z2331,Z3765⟩,⟨Z633,(R Z1494 u95 95),Z2647,Z3927⟩,⟨Z792,(R u40 (R u34 Z1811 34) 40),(R u125 Z2956 125),Z3997⟩⟩,⟨⟨⟨Z281,Z4084,Z281,Z281⟩,Z1129,Z2205,Z3559⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,Z1370,Z2365,Z3840⟩,⟨Z660,Z1540,Z2706,Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3016,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4038 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R u40 Z2019 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z349 u103 103),(R Z4108 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u88 Z1227 88),Z2254,Z3632⟩,⟨Z559,Z1425,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3896⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),Z2804,Z3966⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1023,Z2103,Z3321⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2275,Z3735⟩,⟨Z615,Z1444,Z2598,Z3915⟩,⟨Z780,Z1746,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1082 18),(R u98 Z2154 98),Z3462⟩,⟨⟨Z498,Z4140,Z498,Z498⟩,(R u82 Z1325 82),Z2337,Z3794⟩,⟨Z645,Z1506,Z2680,Z3931⟩,⟨Z796,(R u98 Z1829 98),Z2966,Z4004⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1156 88),(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨⟨Z539,Z4158,Z539,Z539⟩,(R (R Z1390 u95 95) u123 123),Z2370,Z3854⟩,⟨Z668,Z1548,(R u55 Z2716 55),(R Z3949 u103 103)⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3092 u59 59) u64 64),(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u40 Z2031 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4112 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u88 Z1234 88),Z2258,Z3641⟩,⟨Z584,Z1429,Z2537,Z3901⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),(R u63 (R u55 Z2814 55) 63),Z3970⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,Z1051,Z2115,Z3337⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,(R (R Z2299 u47 47) u61 61),Z3745⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),Z2623,Z3919⟩,⟨Z784,Z1764,(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 (R u82 Z1103 82) 88),(R u98 Z2161 98),Z3488⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,(R u82 Z1332 82),Z2345,Z3813⟩,⟨Z650,Z1516,Z2691,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,Z2989,Z4008⟩⟩,⟨⟨⟨Z309,Z4095,Z309,Z309⟩,(R u88 Z1211 88),Z2231,Z3589⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,Z1397,Z2376,Z3861⟩,⟨Z694,Z1606,(R u125 Z2744 125),Z3954⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3111,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
