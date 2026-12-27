import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113260301500446) (lf 155655) (lf 155655)) (lf 87971601793166) (lf 9298023808194401697964) (lf 1657386792527921200)) (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196615) (lf 8634058124478226456770) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 14630518874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 14161600663) (lf 3473729)) (node (lf 32437673615371) (lf 3825655859) (lf 1876069) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 35736342732817) (lf 614467) (lf 133605831098546)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 15637749897) (lf 1062970472097464460) (lf 3277079)) (node (node (lf 17044108140551) (lf 16912449632) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446929) (lf 136903762026649) (lf 3277139)) (node (lf 120407194820747) (lf 66524816023605) (lf 66528037642343) (lf 138548129792016))) (node (node (node (lf 92919001325703) (lf 16107044899) (lf 92919001325703) (lf 92919001325703)) (lf 106113677861009) (lf 1876181) (lf 9298276040562678857908)) (node (node (lf 7600842271574581174406) (lf 136352327729216) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129205167022219) (lf 12396644405983100600336) (lf 3178789)) (node (node (lf 12282224791) (lf 16912449638) (lf 12282224791) (lf 12282224791)) (lf 1466419) (lf 120410617757850) (lf 3359079)) (node (lf 103914654638235) (lf 103366643826842) (lf 1630361895557480490) (lf 10201382936))) (node (node (node (lf 11476770955) (lf 11677769774) (lf 11476770955) (lf 11476770955)) (lf 1384611) (lf 15638012041) (lf 2072701)) (node (node (lf 1543675923) (lf 16241279043) (lf 1543675923) (lf 1543675923)) (lf 11611234445) (lf 7852466261) (lf 3522863)) (node (lf 119307280490633) (lf 8929061900174174208146) (lf 121510733389981) (lf 3539313)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 139104396091597) (lf 10469769244)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 18144022470681) (lf 35738222010417) (lf 132507057856689)) (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 819747502366670982) (lf 8634058124478159274122) (lf 3326211)) (node (node (lf 29139004497941) (lf 128657491050586) (lf 29139004497941) (lf 29139004497941)) (lf 792729753094504590) (lf 14497136790) (lf 3178821)) (node (lf 87421711769747) (lf 3691405335) (lf 958565) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 53328528744465) (lf 1663171) (lf 139104933028083)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 58827831877675) (lf 13893165199) (lf 3244315)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 97318524493969) (lf 51133398212635) (lf 3391835)) (node (lf 6862900449933387776138) (lf 94300641405253634983526424) (lf 136905372803273) (lf 10939990040))) (node (node (node (lf 900803498022609030) (lf 16643981347) (lf 900803498022609030) (lf 900803498022609030)) (lf 319523) (lf 12027628456416746422278) (lf 942183)) (node (node (lf 97316511015053) (lf 14630469699) (lf 97316511015053) (lf 97316511015053)) (lf 8633913990596238000266) (lf 14698586323) (lf 3309861)) (node (node (lf 48932092846103) (lf 138554169589866) (lf 48932092846103) (lf 48932092846103)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3457387)) (node (lf 121506572230805) (lf 35738222026805) (lf 1062978719843958954) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 1482921) (lf 58829979607051) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 14564368595) (lf 3359031)) (node (lf 972861642219094152) (lf 7852171315) (lf 1135028616763703500) (lf 3449251)) (node (lf 17044242358287) (lf 139100906021045) (lf 9298240007368016167084) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 18144022437905) (lf 1441187618644951072) (lf 7718330451)) (node (node (lf 25840603750411) (lf 12482797626) (lf 25840603750411) (lf 25840603750411)) (lf 7046766631) (lf 893005) (lf 3547567)) (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 53332287234073) (lf 3342661)) (node (lf 102814874558611) (lf 12282380454) (lf 2007269) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 88521357631633) (lf 1646787) (lf 139104664576181)) (node (node (lf 113811198697611) (lf 119859653066816) (lf 113811198697611) (lf 113811198697611)) (lf 90068884478223274941366282) (lf 7583948873) (lf 3490077)) (node (node (lf 10671562903) (lf 16643981413) (lf 10671562903) (lf 10671562903)) (lf 132504104607917) (lf 1558295504352788506) (lf 3318163)) (node (lf 8043618171440365453450) (lf 1414163272303001626) (lf 1080992018976014504) (lf 105563317338136))) (node (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (lf 1368227) (lf 927851487757353094) (lf 8121131097)) (node (node (lf 97317584773261) (lf 1597541) (lf 97317584773261) (lf 97317584773261)) (lf 7315234859) (lf 16309248211) (lf 3326247)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816485367955) (lf 68725987057749) (lf 3309933)) (node (lf 103914654638221) (lf 68723570860085) (lf 62129722712109) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876149) (lf 113813212455051) (lf 139104664395965)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 16443449557) (lf 3473723)) (node (lf 17044376608787) (lf 4094074901) (lf 1135028616360984732) (lf 3391869)) (node (lf 1288047087694561294) (lf 106115557138589) (lf 1974507) (lf 10603487262)))) (node (node (node (node (lf 873787397950750854) (lf 12214255651) (lf 873787397950750854) (lf 873787397950750854)) (lf 53328528793617) (lf 106115489988768) (lf 133605898215603)) (node (node (lf 43433863667727) (lf 12483035194) (lf 43433863667727) (lf 43433863667727)) (lf 11342766217) (lf 15906480331) (lf 3244301)) (node (node (lf 954862087519248530) (lf 15704342624) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446959) (lf 14564368537) (lf 3359055)) (node (lf 120409073885339) (lf 100617260679318) (lf 6913024039) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 835619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677910161) (lf 1745097) (lf 139104664330421)) (node (node (lf 6420178585566483398790) (lf 12885737536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102815948431499) (lf 7584096333) (lf 3440927)) (node (node (lf 10671546515) (lf 15704342630) (lf 10671546515) (lf 10671546515)) (lf 132503030800529) (lf 990912328639266970) (lf 3490145)) (node (lf 51131384569877) (lf 103916399648923) (lf 59930564976683) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (lf 368681) (lf 15638012103) (lf 136905574121688)) (node (node (lf 792721505079378060) (lf 15704342595) (lf 792721505079378060) (lf 792721505079378060)) (lf 7315365933) (lf 8929206032956583854226) (lf 3408175)) (node (lf 119307280507029) (lf 133602945163411) (lf 68725987057693) (lf 3408241)) (node (lf 121508719730837) (lf 68723839311917) (lf 110016824881924623227781164) (lf 10469531676))) (node (node (node (lf 112709673787531) (lf 113261912113206) (lf 112709673787531) (lf 112709673787531)) (lf 56628540203047) (lf 129207314800843) (lf 139104060407996)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3350935)) (node (lf 50029725442067) (lf 16443154611) (lf 1859683) (lf 3539325)) (node (lf 88521357582479) (lf 139101174472861) (lf 1925295) (lf 102265185058846))))) (node (node (node (node (node (lf 155659) (lf 119857371365406) (lf 155659) (lf 155659)) (lf 87971601760398) (lf 9298010295745849426076) (lf 16175177961)) (node (node (lf 112711552868493) (lf 12214648886) (lf 112711552868493) (lf 112711552868493)) (lf 100616656707719) (lf 8043708269824413548682) (lf 3227907)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 14497235142) (lf 3506497)) (node (lf 50029859659787) (lf 3825655847) (lf 827491) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (lf 53328528777233) (lf 680003) (lf 2007157)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 1044931881915957384) (lf 1695823) (lf 3375385)) (node (node (lf 30238650343447) (lf 835685) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 136903761928345) (lf 3342675)) (node (lf 120409073901723) (lf 35737953443865) (lf 62129454243913) (lf 85772107743256))) (node (node (node (lf 110511187370119) (lf 16107462768) (lf 110511187370119) (lf 110511187370119)) (lf 725166411895472272) (lf 1026937276964864194) (lf 991347)) (node (node (lf 7600842271574514024582) (lf 138551351017536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 6862972516324592599178) (lf 1728595) (lf 3195173)) (node (node (lf 12282159239) (lf 131957099724906) (lf 12282159239) (lf 12282159239)) (lf 63225878470707) (lf 1810525) (lf 3309929)) (node (lf 121506840682651) (lf 103366643761306) (lf 15906726115) (lf 128653061865496))) (node (node (node (lf 13624254603) (lf 15369355310) (lf 13624254603) (lf 13624254603)) (lf 1417379) (lf 1663051) (lf 68726792364093)) (node (node (lf 1812111379) (lf 16241942642) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 5973385237) (lf 3162419)) (node (lf 720660063086346376) (lf 1482805) (lf 139103053766813) (lf 3309941)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 139104396091565) (lf 15369207836)))) (node (node (node (node (lf 1335431) (lf 10604036126) (lf 1335431) (lf 1335431)) (lf 18144022470673) (lf 1441187618913452080) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 136351656640566) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 1679437) (lf 3350935)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 14094483606) (lf 3227973)) (node (lf 87421711769739) (lf 3691307031) (lf 1876195) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 53330676293657) (lf 1728707) (lf 136905641320661)) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (lf 58827831894059) (lf 113813011087502) (lf 3277083)) (node (node (lf 10268893331) (lf 16108003440) (lf 10268893331) (lf 10268893331)) (lf 106114751783057) (lf 1558296054712647754) (lf 3473755)) (node (lf 8043492070650799079562) (lf 1531963) (lf 136905372803241) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 16644333688) (lf 900812294115631238) (lf 900812294115631238)) (lf 352291) (lf 13893181639) (lf 942135)) (node (node (lf 97316511015049) (lf 14631329882) (lf 97316511015049) (lf 97316511015049)) (lf 1417261) (lf 16309199059) (lf 3326245)) (node (node (lf 48932092846101) (lf 133057014022256) (lf 48932092846101) (lf 48932092846101)) (lf 102816619602099) (lf 53332555816989) (lf 3506539)) (node (lf 121506572230797) (lf 35738222026797) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 1876137) (lf 99739700883462732043010058) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 14832804051) (lf 3211577)) (node (lf 972865490711134344) (lf 4094107701) (lf 995415378645057692) (lf 3187075)) (node (lf 10551681742394114621454) (lf 103916399599773) (lf 8855504637150434525356) (lf 133051376877596)))) (node (node (node (node (lf 1597579) (lf 136350046027806) (lf 1597579) (lf 1597579)) (lf 35736342749209) (lf 106115489988768) (lf 7718199347)) (node (node (lf 43432789794827) (lf 13087752250) (lf 43432789794827) (lf 43432789794827)) (lf 3825606697) (lf 630797) (lf 3383707)) (node (node (lf 99516339658901) (lf 827488) (lf 99516339658901) (lf 99516339658901)) (lf 26941189333009) (lf 66526963769369) (lf 3211591)) (node (lf 120407060603027) (lf 12282380438) (lf 7047274595) (lf 9664462864))) (node (node (node (lf 11208417415) (lf 786467) (lf 11208417415) (lf 11208417415)) (lf 106113677910173) (lf 1679555) (lf 139104933028053)) (node (node (lf 96217938911367) (lf 12885688384) (lf 96217938911367) (lf 96217938911367)) (lf 90068884532266470469812234) (lf 7584096335) (lf 3522845)) (node (node (lf 10268893319) (lf 16644874360) (lf 10268893319) (lf 10268893319)) (lf 132503030833297) (lf 121510733439131) (lf 3375457)) (node (lf 8043618172539877081226) (lf 1414163272302936090) (lf 1117020815994978472) (lf 10201096216))) (node (node (node (lf 2885787659) (lf 102266258800686) (lf 2885787659) (lf 2885787659)) (lf 1400995) (lf 729161) (lf 8121131065)) (node (node (lf 6493974569610265067656) (lf 1876163) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 14698569875) (lf 3162411)) (node (node (lf 84628054252200188107194376) (lf 138554706460786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 133603213615283) (lf 53332555767837) (lf 3342701)) (node (lf 121508719763613) (lf 68723570860077) (lf 68726792478765) (lf 100066027552796))) (node (node (node (lf 9887797121270329483274) (lf 105565330604086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1026919682631073954) (lf 129207314784459) (lf 139104597410012)) (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 26941189349391) (lf 14564368533) (lf 3506491)) (node (lf 17044376608779) (lf 7852236853) (lf 6510321753) (lf 3416479)) (node (lf 1288046537603203086) (lf 139101174472885) (lf 1974479) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 53330676293663) (lf 12953452704) (lf 134156727894226)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 15637749927) (lf 13758980237) (lf 3293453)) (node (node (lf 954862087519273109) (lf 16107044960) (lf 954862087519273109) (lf 954862087519273109)) (lf 62125695688721) (lf 16711885001) (lf 3457359)) (node (lf 102815008776339) (lf 35737953558553) (lf 6912794663) (lf 131951059927056))) (node (node (node (lf 9740205152083120300038) (lf 1335398) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521223381137) (lf 1876169) (lf 9298276040563618513076)) (node (node (lf 7600770206283894702214) (lf 128655746220096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204227498123) (lf 6510190609) (lf 3473695)) (node (node (lf 12282159251) (lf 16107044966) (lf 12282159251) (lf 12282159251)) (lf 132504104607889) (lf 120960977617050) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 1630362445917470794) (lf 10201333784))) (node (node (node (lf 2885902347) (lf 113261375242286) (lf 2885902347) (lf 2885902347)) (lf 434217) (lf 13490512009) (lf 16712106216)) (node (node (lf 792721505079378056) (lf 15705071722) (lf 792721505079378056) (lf 792721505079378056)) (lf 7315234829) (lf 1744981) (lf 3440943)) (node (lf 119307817394327) (lf 133603213598867) (lf 139103053766869) (lf 3457393)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 139104396091627) (lf 13087506460))) (node (node (node (lf 112710479093899) (lf 119858981978166) (lf 112710479093899) (lf 112710479093899)) (lf 56628003266567) (lf 120410416439435) (lf 1139544861982818492)) (node (node (lf 12013756563) (lf 133054732320846) (lf 12013756563) (lf 12013756563)) (lf 1360112928808026126) (lf 14564352199) (lf 3375425)) (node (lf 50031738724379) (lf 12685058197) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 720663361889681550) (lf 139100905971869) (lf 1695919) (lf 105563719991326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603986974) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 87421510402190) (lf 9298023808193998979228) (lf 16175177905)) (node (node (lf 112711552966797) (lf 128655075131446) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360903) (lf 8634004080183119200394) (lf 3260675)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 96218744414351) (lf 118761350283414) (lf 3522881)) (node (lf 50031738740763) (lf 3825655831) (lf 860261) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 1597475) (lf 9597689991) (lf 9597689991)) (lf 53330676293661) (lf 811075) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 133053390143546) (lf 113809185431687) (lf 113809185431687)) (lf 1400875) (lf 1504245711217672206) (lf 3424537)) (node (node (lf 10256632912558071889926) (lf 1876070) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 97318524526737) (lf 1117012018828214424) (lf 3277145)) (node (lf 120409073868947) (lf 66524816023593) (lf 62129454243881) (lf 86871619387416))) (node (node (node (lf 92919001391241) (lf 16241279011) (lf 92919001391241) (lf 92919001391241)) (lf 864779649745649816) (lf 1630279) (lf 991335)) (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 8633913991695816810658) (lf 50033483997203) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 133056611369066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 63225878437907) (lf 53332555817045) (lf 3359083)) (node (lf 86322065875085) (lf 102816283967642) (lf 130307900137643) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 11677777966) (lf 10403045515) (lf 10403045515)) (lf 1482915) (lf 58829979623499) (lf 1711436585663037532)) (node (node (lf 5570207763) (lf 16643981379) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 6241820693) (lf 3309875)) (node (lf 7969714099905612644488) (lf 3825639475) (lf 139103053717661) (lf 3342709)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 132507057627309) (lf 10469818396)))) (node (node (node (node (lf 1597575) (lf 128653464518686) (lf 1597575) (lf 1597575)) (lf 35736342749213) (lf 1441187618913452064) (lf 1990771)) (node (node (lf 43432789811215) (lf 138550679928886) (lf 43432789811215) (lf 43432789811215)) (lf 3288670247) (lf 630859) (lf 3482023)) (node (node (lf 46732801155093) (lf 133055537627226) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 1777753) (lf 3260741)) (node (lf 102815008792731) (lf 11437233557518980268054) (lf 1908965) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 53330676293649) (lf 1859779) (lf 136905641320629)) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (lf 58827026554891) (lf 6510207053) (lf 3375389)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607919) (lf 1558296054712647706) (lf 3490139)) (node (lf 8043618172539944263826) (lf 33539064422427) (lf 132506789159081) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 16912449571) (lf 900812294652502150) (lf 900812294652502150)) (lf 417827) (lf 13490512007) (lf 843831)) (node (node (lf 97317584773263) (lf 786499) (lf 97317584773263) (lf 97317584773263)) (lf 3288703019) (lf 14295916691) (lf 3162407)) (node (node (lf 84628054144109948558278664) (lf 136355548954736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 100617462112403) (lf 68725718605909) (lf 3539307)) (node (lf 121508719730843) (lf 35738222026781) (lf 68727060930667) (lf 86871887822876))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 1482925) (lf 99740291179273090748661770) (lf 139104664527069)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 16443416787) (lf 3359035)) (node (lf 972865490711117960) (lf 3825639445) (lf 1135028616763703452) (lf 3219847)) (node (lf 1288047087694594070) (lf 139100906021037) (lf 9298226494919463764140) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 53328528793625) (lf 12953551024) (lf 134706483716307)) (node (node (lf 25840603750407) (lf 113262180548666) (lf 25840603750407) (lf 25840603750407)) (lf 3288670217) (lf 7315496973) (lf 3211529)) (node (node (lf 117108525703317) (lf 1876064) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 12691900403601361141784) (lf 3162443)) (node (lf 102814874558603) (lf 100617260679318) (lf 7047274535) (lf 15369109520))) (node (node (node (lf 13355901063) (lf 1335392) (lf 13355901063) (lf 13355901063)) (lf 88521357598865) (lf 1745091) (lf 139104933028021)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 102816082665643) (lf 6510206993) (lf 3359007)) (node (node (lf 12282175639) (lf 16912449637) (lf 12282175639) (lf 12282175639)) (lf 106114751733905) (lf 121510733373595) (lf 3408225)) (node (lf 1286173) (lf 1414162721943142426) (lf 1925227) (lf 13087473688))) (node (node (node (lf 1812062219) (lf 105564793733166) (lf 1812062219) (lf 1812062219)) (lf 1466531) (lf 860233) (lf 8120901689)) (node (node (lf 720655664502898824) (lf 835651) (lf 720655664502898824) (lf 720655664502898824)) (lf 3288702989) (lf 16309182611) (lf 3244331)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 102816619585683) (lf 68725987057741) (lf 3285391)) (node (lf 103914386137229) (lf 68723570860061) (lf 68726792233005) (lf 102265050841116))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 1368103) (lf 120410282221707) (lf 139104597409980)) (node (node (lf 10403111059) (lf 13825261646) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417126) (lf 16443482325) (lf 3522875)) (node (lf 32437673631771) (lf 12685058227) (lf 6510288929) (lf 3473789)) (node (lf 88521357615255) (lf 106115557073053) (lf 1974447) (lf 95668115193886)))) (node (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (lf 35736342732825) (lf 1597507) (lf 134156727894194)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 15906611405) (lf 3326221)) (node (node (lf 1237015) (lf 16241279072) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 14564270233) (lf 3342673)) (node (lf 120407194820755) (lf 66524816023607) (lf 13208337187768711561254) (lf 133050571571216))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 106113677893785) (lf 1745101) (lf 9150688575524852891828)) (node (node (lf 7600842263877932630150) (lf 131954281152576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816082649227) (lf 7584096329) (lf 3490079)) (node (node (lf 100615985488007) (lf 16241279078) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320616) (lf 120960977551514) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 1630362445917470762) (lf 10201374744))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 434221) (lf 15638143177) (lf 16712106200)) (node (node (lf 792721505079361672) (lf 16107044931) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879686315) (lf 5973385299) (lf 3457327)) (node (lf 119307280507017) (lf 6863008549520194945170) (lf 121510733455517) (lf 3482023)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 112711552835723) (lf 12214599734) (lf 112711552835723) (lf 112711552835723)) (lf 88859811120682653817520134) (lf 129206509461643) (lf 3162371)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 97318524510375) (lf 14564352151) (lf 3408193)) (node (lf 32437673615379) (lf 16443220149) (lf 1053967672365564066) (lf 83572547584016)) (node (lf 720663361889681550) (lf 139100905906333) (lf 131957100495022) (lf 10603749406))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 1318945) (lf 1581121) (lf 16175145137)) (node (node (lf 918828891648401546) (lf 131953610063926) (lf 918828891648401546) (lf 918828891648401546)) (lf 783718705347707014) (lf 8634058123378647646346) (lf 3293443)) (node (node (lf 46730922074131) (lf 14630568026) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 14497235094) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 3691405351) (lf 893029) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 35736342700049) (lf 1630403) (lf 112434528969722038816768052)) (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 58827026571307) (lf 13893198023) (lf 3522841)) (node (node (lf 87421443301523) (lf 15705350250) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 1794139) (lf 3359067)) (node (lf 120409073868939) (lf 66524816023577) (lf 108807751456828358694338600) (lf 10200834072))) (node (node (node (lf 110511187435657) (lf 16241680498) (lf 110511187435657) (lf 110511187435657)) (lf 864779649611399312) (lf 56630151012359) (lf 991287)) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (lf 8633859947400709554314) (lf 12470512450370236071954) (lf 3260709)) (node (node (lf 1253401) (lf 136355146301546) (lf 1253401) (lf 1253401)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3391851)) (node (lf 103914386186389) (lf 1548349) (lf 15772442795) (lf 133051108442136))) (node (node (node (lf 11476787339) (lf 128654538260526) (lf 11476787339) (lf 11476787339)) (lf 1417385) (lf 58829979639883) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 16644595832) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 7852433429) (lf 3326259)) (node (lf 972865490711134356) (lf 4094074931) (lf 139103053652125) (lf 3252619)) (node (lf 1302559) (lf 103916399665309) (lf 139104127393965) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 53328528793629) (lf 1441187618913386528) (lf 64329148424243)) (node (node (lf 43433863553039) (lf 105565599039546) (lf 43433863553039) (lf 43433863553039)) (lf 3825541159) (lf 761933) (lf 3514795)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365777) (lf 53332287332377) (lf 3293509)) (node (lf 120407194837147) (lf 100617327796375) (lf 1941733) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 88521357631641) (lf 11953940565911115726914) (lf 139104664576213)) (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 58827831861259) (lf 6510207049) (lf 3391773)) (node (node (lf 100615985504407) (lf 16242221170) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 1558296054712582170) (lf 3539291)) (node (lf 8043618172539944263818) (lf 1414163272303001642) (lf 136904835670185) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 811043) (lf 13893165191) (lf 2039929)) (node (node (lf 97316510998665) (lf 1597536) (lf 97316510998665) (lf 97316510998665)) (lf 4094009387) (lf 133605361361107) (lf 3211559)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133602945179827) (lf 68725718605853) (lf 3244397)) (node (lf 103914654638229) (lf 68723839311931) (lf 62129722712141) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 1876141) (lf 120410416455883) (lf 139104664527037)) (node (node (lf 5570453523) (lf 13825212494) (lf 5570453523) (lf 5570453523)) (lf 8707709976289488486540) (lf 14832836821) (lf 3391803)) (node (lf 1269787) (lf 7852204085) (lf 1135028616763637916) (lf 3375485)) (node (lf 1288047087694594062) (lf 139100906021021) (lf 9298240007367613317292) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (lf 35736342749201) (lf 12953551008) (lf 134706483585203)) (node (node (lf 43432789794823) (lf 119859250413626) (lf 43432789794823) (lf 43432789794823)) (lf 11879653543) (lf 14832738507) (lf 3293449)) (node (node (lf 954862087250813074) (lf 835680) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416622097) (lf 16711885013) (lf 3293515)) (node (lf 120407060603019) (lf 12282282134) (lf 6913024071) (lf 9664512016))) (node (node (node (lf 13356032135) (lf 1335397) (lf 13356032135) (lf 13356032135)) (lf 106113677910169) (lf 1679561) (lf 136905641074869)) (node (node (lf 113811198828687) (lf 15369502784) (lf 113811198828687) (lf 113811198828687)) (lf 96218878664843) (lf 7583948817) (lf 3408159)) (node (node (lf 100615985488019) (lf 16913309820) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607913) (lf 120960977617098) (lf 3473761)) (node (lf 51131384569883) (lf 103916399648939) (lf 59930565173291) (lf 113259898847256))) (node (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (lf 1859747) (lf 14564270279) (lf 136905641238745)) (node (node (lf 792713258540826760) (lf 1597542) (lf 792713258540826760) (lf 792713258540826760)) (lf 7315267629) (lf 133605361344659) (lf 3359023)) (node (lf 84122774184073) (lf 133603213631667) (lf 53332555702301) (lf 3375473)) (node (lf 121506572181645) (lf 68723839311925) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 95117487743115) (lf 13087719478) (lf 95117487743115) (lf 95117487743115)) (lf 56628003282983) (lf 129206375243915) (lf 139104597278908)) (node (node (lf 12013723795) (lf 128656685744206) (lf 12013723795) (lf 12013723795)) (lf 1360113478899417102) (lf 14832803989) (lf 3277117)) (node (lf 50029859676187) (lf 12148170901) (lf 1585320401323098144) (lf 3506557)) (node (lf 88521357615247) (lf 139101174472877) (lf 1925327) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 53328528777241) (lf 581699) (lf 134156727763122)) (node (node (lf 113809185431691) (lf 12483084346) (lf 113809185431691) (lf 113809185431691)) (lf 15637815465) (lf 14832738445) (lf 3211543)) (node (node (lf 17044108140563) (lf 16643981408) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 16711884953) (lf 3162451)) (node (lf 102815008776331) (lf 35737953542169) (lf 1908841) (lf 136349106503696))) (node (node (node (lf 92918464454791) (lf 15704809578) (lf 92918464454791) (lf 92918464454791)) (lf 106113677893777) (lf 1876173) (lf 9298262528114529304756)) (node (node (lf 7600842271574581174410) (lf 133053792796736) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167055019) (lf 7584096273) (lf 3522847)) (node (node (lf 10671546503) (lf 16643981414) (lf 10671546503) (lf 10671546503)) (lf 8855234388183685070992) (lf 990912328639266970) (lf 3162467)) (node (lf 85837127663781805736230924) (lf 103366643826858) (lf 1630362445917274154) (lf 15369175064))) (node (node (node (lf 10403029131) (lf 11677728814) (lf 10403029131) (lf 10403029131)) (lf 10773348927599370633250) (lf 14564270217) (lf 16712007896)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 7852433491) (lf 3506479)) (node (lf 119307817394325) (lf 8929043885775664726162) (lf 139103053766861) (lf 3506545)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 139104127639725) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 129207314768011) (lf 3187075)) (node (node (lf 14161436819) (lf 138552290541646) (lf 14161436819) (lf 14161436819)) (lf 11879702699) (lf 14564253847) (lf 3440961)) (node (lf 50029859659795) (lf 1499191) (lf 1089996469384528034) (lf 85771570872336)) (node (lf 87971601793174) (lf 7084401006900703232156) (lf 1974385) (lf 13087522846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217a4abc4d10a05 0x21524acc7930636 0x1e2a4adc31b0642 0x256e4ad87850632) (w 0x247c4aec4b311f9 0x1dec3a0495f929a 0x1ad63bd86b48e83 0x258e0f689618df6)) (q (w 0x1bea4b2c5130f81 0x258420749678ef6 0x246c28987c492d3 0x6140f6496b929a) (w 0x204c453821b12db 0x19c05c496f921e 0x1c16348870492e3 0x259448b49738822))) (q (q (w 0x1a3c3814965927e 0x22624bac6bd0822 0x14742214977830a 0x25ee3bd86d692f3) (w 0x25f64838185113d 0x7c44bfc6b50e65 0x1bb63bd86ec9303 0x260e49d84bf0f2d)) (q (w 0x261640784bf0f01 0x97c38787310d91 0x1b5a4c4c42f130f 0x11e429b46d792ce) (w 0x262e3bd875692cf 0x1e7a35fc6910d7d 0xc64208498d897e 0x242c2a587e8931f)))) (q (q (q (w 0x1b743ae86ba9323 0x26561e687e89327 0xe624cbc11d0725 0x4cc284499984ea) (w 0x26760c281ee9337 0x191c441499f8436 0x193449f49a18c8a 0xbda4d0c9a11116)) (q (w 0x85c3c949a38556 0xd6c00c49a58436 0x191448349a784aa 0x1b043b586e29353) (w 0x812371c25f068e 0xf3c20549ab8282 0x26b6014804c8817 0x7ba4d7c037050d))) (q (q (w 0x48c0f849b19326 0xb8c33a49b3842a 0x1bb437d49b585be 0xf3c20683af136f) (w 0x147c32f49b98436 0x26f6314861e9377 0x26fe207896103e1 0x27063b887730e69)) (q (w 0x7fa4e1c1310405 0x271e3fa89c58262 0x1c0c39cc73b0e71 0x1c6e3ae871a9393) (w 0x1bf24e5c3370835 0x624e6c7710ee6 0x1c9a4e7c193032e 0x274e39989d18ef6))))) (q (q (q (q (w 0x1bba4eac68f0de5 0x276635b89d78ee6 0x624eac9d50e59 0x1dba418c8cb1062) (w 0x23ac00c49db93a2 0x208c00c49dd909e 0x233c00c4823915a 0x207c00c4835906a)) (q (w 0x6240c5881f9126 0x19e4174841893bf 0x11bc29e49e187ee 0x14644bc49e38abe) (w 0x1b7634686dc92f3 0x6b24f2c70105f2 0x6a20d6c1af001e 0x14da0d7c013002e))) (q (q (w 0x1ba24f3c4290856 0xd041d846e98ef6 0x163c2c8867293d3 0x23f4323887893d7) (w 0x21dc40d801893db 0x1b8634886e093df 0xfdc4f8c3230831 0x27d62af844293e7)) (q (w 0x1af23b8c7730ee1 0x147c32e468f8d1e 0x27de14d82728d7b 0x97c375876d0d85) (w 0x27ee057820093f3 0x21e400c89fd833e 0x10ba40dc8771036 0x164433a49ff8e12)))) (q (q (q (w 0x213c1394a018b1e 0x1a2c365484f926e 0xdb44c3468b84be 0x49c0ff436d885e) (w 0x197249bc19b0d97 0xb741df49878c52 0x27da501c3e1082a 0x197432f85910c5a)) (q (w 0x19c1e249f784a2 0x281e0cf8201140b 0x141a504c9c9081d 0x9541cc4a0b89a6) (w 0x66c4184a0d84a2 0x812507c1a3033e 0x284e0cf8a11815a 0x2856213842b0a15))) (q (q (w 0x230250bc0b70409 0x247a50cc8730c8e 0x105250dc87d0c8e 0x18a430e4a1d865a) (w 0x28864f2840e943f 0x1c62511c19d03fd 0x289639987198ef6 0x1aea513c7730e51)) (q (w 0xcc420c4a298e36 0x462516c3f71457 0x7661bd84f703b2 0x1fba517c47b0a6d) (w 0x1f92518c3cf079a 0x7c2519c89f079a 0x27e41d44a3592ea 0x216400c49f99262)))))) (q (q (q (q (q (w 0x283400c4a37902e 0x20b400c4a0d942a 0xddc08c482d918e 0x1f840bb89009473) (w 0x162c2c8861a9477 0xbe44c981f0947b 0x14642668506947f 0x290e12882869483)) (q (w 0x227c40581750fc9 0xf7c1a583be948b 0x16342c8865a948f 0x292e346875a9493) (w 0x1f84490854f1201 0x1dee3bd8744949b 0x293e1ea82ab0765 0x1d12528c9e50821))) (q (q (w 0x1d162de86011316 0x4c44c5c22f03fd 0x2956264850494a7 0x6252bc9cd0819) (w 0x17b252cc13f0272 0x1dac33e4a5b8b1e 0x97c00286c114bb 0x298615382ad14bf)) (q (w 0x58a531c2ab05f5 0x13cc08c4a658196 0x29a622f804a94cf 0x29ae17b86d7081d) (w 0x19f633f867d0009 0x199a33fc7710eb1 0x67441a4a6d8c46 0x29c64db840e94df)))) (q (q (q (w 0x1bbc539c7730db1 0xe6c1ce87c88ddf 0x29de4db840c94eb 0x10524dbc9b70765) (w 0x29ee19b8a798806 0x21b253ec26704d2 0x14ea53fc8a70556 0x1a4437a4a818346)) (q (w 0x95c2c5857e8d23 0x1bd6376876e8aff 0x2d41014a838762 0x2a1e25f878e950b) (w 0x1c02544c4bf11f1 0x1044346c75b0d1a 0x2a2e2ed86728eb7 0x203a546c4bf0f89))) (q (q (w 0x19c1004a8f897e 0x156c4fa4a9180d6 0x23e2549c53713eb 0x18f2543c8ef150e) (w 0x4ac2824a9589e2 0x14ea282c01712f2 0x1d743a44a97834a 0xec254dc6f11533)) (q (w 0x2a6c1d943438686 0x1dcc3a34a9b8b7e 0x2a7e34883ae953b 0x19e23a3ca730e8d) (w 0x10ac2a04a7389ea 0x1dac38f4aa18852 0x1dac38a471f8e12 0x10bc23587090e2b))))) (q (q (q (q (w 0x2d405b8a369547 0x21a418b879a816f 0x2a9e1788319154b 0x19aa552c95b1549) (w 0x112c2844aa98b9a 0x2ab626885409557 0x142a557c3d50fad 0x110a558c033006e)) (q (w 0xdc2554ab389de 0x11bc2214ab5805e 0x2ae617283fe956f 0x223a55dc44f0a15) (w 0x13ac2214abd8556 0x2b062cf865e957f 0xe4a561c29f0cbd 0x4dc0ff8ac581f6))) (q (q (w 0x1ed43d48018958f 0x1a4c3b7866a8f53 0x1452e87088d27 0xdd420b4709885e) (w 0x15f2564c35d14bb 0xdf43204acb8bf2 0x98400c4acd8ce2 0x2b3e04d820084c3)) (q (w 0xe42568c3570789 0xf0a143c269050e 0xb9420b4ad387c2 0xa7c19f4ad58836) (w 0x2b5e20d865b15aa 0x216a56cc6910761 0x2a942f9878f062e 0x15f62c5857c95b7)))) (q (q (q (w 0x15ba504ca090aed 0xe622b6c56d087a 0x1344283456f86ae 0x266e4bc899a95bb) (w 0x14ec56fc4f50c35 0x146c32c4ae1899e 0x115c2834ae38b5e 0x19dc4374ae58a16)) (q (w 0x2ba624f80d695cf 0x7b4575c97f0aed 0x14dc0b7854315db 0x14ea577c4d1155a) (w 0x1882578c541092e 0x1dcc35b4af386ae 0x2bde4ec81ee95eb 0x19ca57cc9d90765))) (q (q (w 0x1b42424afb85da 0x103257ec53b0a6e 0x185c31e4aff87b6 0x12742f64b0186f2) (w 0x14ac34987268bdb 0x1c9e2e685ba8d27 0x2c0e015845b0099 0x1ca2582c23d082d)) (q (w 0x14bc4b6872995ea 0x5dc2974af5830a 0x1d743954b0788ce 0x170429587498e92) (w 0xdf41df475d88ce 0x5d40f64b0986f2 0x364012804c9617 0x1524297402581ba))))))) (q (q (q (q (q (q (w 0x2c3e4e98576961b 0x8d41014b118a5a 0x2c561ab861c9627 0x7ee04d823503f5) (w 0x1f4258bc4b310d1 0x85410f87f50316 0x2c6e32688509633 0x219258ec2c115a1)) (q (w 0x2c864368b1f8c8a 0x106a591c5130aed 0xa5c5214b25866a 0x2ca61fc8416964f) (w 0x21b2595c2150f55 0x1cd42bb4b2d8c8a 0x2cc607a8392965f 0x1f42599c64710a1))) (q (q (w 0x15242a5886f07de 0x2b9e2a1854915ce 0x10ba59ac3e31609 0x2bc10247118e22) (w 0x2ce64e6866a966f 0x19aa59dc9c10cc9 0x214c1ea83b10dea 0xd0407d8019034e)) (q (w 0x21644e787d102de 0x25fc0f649cf902e 0x1cf43828afe967b 0x2d06120841a967f) (w 0x2d0e28180350a0d 0x10525a2c3d50761 0x11442814b47866e 0xcc5214b499686)))) (q (q (q (w 0x2d361c883931697 0xe441c982691695 0x2d3e07c83929697 0x2d46316834f0c39) (w 0x10ba385c70b085d 0x2d4e3aa870d0972 0x14b25aac37d0781 0x18a43394b5781de)) (q (w 0x2cae59587f496b3 0x205c00c8a590256 0x6141da4b5b90b2 0x2d7e2e3862096bb) (w 0x187a5b0c29b0b61 0xe5a5b1c62d069e 0x6142974b6596c2 0x142c09a852496cf))) (q (q (w 0x1c3c2174b698a06 0x18841bc86408e1f 0x2ac41cb4b6b8c36 0x624050801896db) (w 0x1e140c58a590406 0x8b44e387f50fa2 0x205c103821b044a 0x1c7c217481790b2)) (q (w 0x1cb639d872c8e3f 0x2c5a52cc1a70a81 0x45427c4b6f8be2 0x2cfe59f857689f3) (w 0x150c2a4867310dd 0x2dce0b7852c96e3 0x80a5bac6f50cd1 0x7ba5bbc1ff00ca))))) (q (q (q (q (w 0xe6c2084b79811a 0x15fe216857e96f7 0x28e24d6c2991359 0x95c2be40f381e6) (w 0xd8612a83608afb 0x18fa31ec5910c79 0x9541af463f8b22 0x136621584d886bf)) (q (w 0xb12161c2530585 0x94c16442c584a6 0xb1e12982c68593 0xa22241c4290905) (w 0x109c228428984a2 0x18ee2c8863a88a3 0x19021aec25506b9 0x10a424346418b22))) (q (q (w 0x17ae2c785ea890f 0x1202242c4290909 0x10a424444818852 0x16c62c685b08913) (w 0x17a22f7c58f0bdd 0x16342d945e98b1e 0x28e62038aa48b67 0x2a5205bc0af016d)) (q (w 0x95c5654a958b22 0x2b2e2c88b00954b 0xac2566c4f51599 0x9444d742b18496) (w 0x11b6210846c935f 0xaca235c42108d5 0x16142d342b38496 0x189e2c486268b4f)))) (q (q (q (w 0xd1a1a4c24d0691 0x161c2ec4347849a 0x175e2c385d68bb3 0x9f2263c423098d) (w 0x107c224427d8492 0x15ee127857a8893 0x2b6a520c12b1481 0x9545644adb880e)) (q (w 0x1b8e12686e29593 0xa1a4fcc84913f1 0x92c530428784ca 0x1a1e343800494c3) (w 0x12344c6890009 0x1a0c00246818d02 0x1634280048d07 0x97a342c6c104bd))) (q (q (w 0x1b1412f46c18d86 0x1b16363825e8d87 0x10ba12fc6c904bd 0x1dcc357442f8e1a) (w 0x1a963b486a48d5f 0x1a9a358c73b0d61 0x1c1c35946a78e0e 0x1b1e3b5873e8d67)) (q (w 0x1b4a364c76b0d99 0x1db434046cd8ed6 0x1b063b686c08d03 0x1b0a341c7670d05) (w 0x1d9c38546c38ece 0x163aa80048da7 0x10ba362c7550d89 0x1cc434b442f8eaa)))))) (q (q (q (q (q (w 0x1a6e398869a8d2f 0x1a1a383c7310e2d 0x1cc438746878e62 0x1a7637c869c8e17) (w 0x1b9a368c6f90da1 0x1be434446e78df2 0x94612880188d13 0x62132c2650031)) (q (w 0x94c00c425784ae 0x95612a801884a7 0x62131c2630031 0x20dc00c46f9904e) (w 0x1c3e3f980188e1b 0x6238bc83b0031 0x210c00c4731908e 0x1cfe3e780188e77))) (q (q (w 0x623aac84b0031 0x1e0c00c4767907e 0x2e00582728033 0x9ca008c01104e5) (w 0x20a41394015802a 0x160c212857a84e7 0x1da6216857c8af7 0x2b2a3b5c58b1549)) (q (w 0x1644566476d89da 0x95e21682568ee7 0x1c3237cc41d0df1 0x234c139470d91a2) (w 0x1c3e3ff870e84e7 0x1cc238bc8d70e2d 0x237c39d473191c6 0x1cfe3ed873e8e77)))) (q (q (q (w 0x1d9a3aac8e70ea9 0x1e3400c476791b6 0x1e0e0bd8b448033 0x199a3c6c57d0c35) (w 0xa452147cf8dea 0x4400582548fb7 0x209e03582c68fe7 0xf141e082df058d)) (q (w 0x20de00780fd1053 0x7ba41dc3ad0b7d 0x9d41cb483f8e52 0x211e2758ade9087) (w 0x212e30e84ed0c41 0x23462528a2903dd 0x14c2469c16f0401 0xbb42f548db8e52))) (q (q (w 0xf643454aa58cee 0x19ac4ed852e9597 0x2b361ea854f02f6 0x188256fc54f160d) (w 0x19c1634b018af2 0x19fe33f8666968b 0x28da57bcaf70765 0x2df600880150016)) (q (w 0xd045bfc4c30c3d 0x2e0e00481b09703 0x2c061a084c31601 0x2e161ac81370725) (w 0x19e25c3c3410725 0x50c51b4b8987ca 0xa5c1c84b8b8276 0x2b5c19f8617171b))))) (q (q (q (q (w 0x1a4a56bc41b15aa 0x21925c7c5cd08ce 0x14b25c8c86b0c92 0x1c6c2524b9393a2) (w 0x1e0c307852c972b 0x25842064b978cd2 0x19da5cdc1ed1733 0xd044cb4b9d87de)) (q (w 0x175c3858750932f 0x2e7e05082028ea3 0x14ec07a806d146d 0x2e862838b430a6e) (w 0x106c20b82e5067d 0xcc41f084189747 0x2e9e0b781ec974b 0x18cc552caa50ce5))) (q (q (w 0x2eae26185069753 0x2e5a5d6c6230cb9 0x14b25cbc54f02f6 0x2d3a5d7c1770a9e) (w 0xdf433c4bb181fe 0x2ed6018850a9767 0x2ede2dd82d10bb1 0x28225bec86316f9)) (q (w 0x1c7c2634bb9844a 0x2eee233852a8e3f 0x110a5dec1310a0d 0x13e25dfc5650ace) (w 0x5aa27cc62f0996 0x1a2c3a94bc18542 0x2f0e115840c8ea7 0x1eaa5e2c5cd0cc9)))) (q (q (q (w 0xfe420c4817902e 0x140c07c84d8978f 0x1d3c2eb4bc98a12 0x2f2e261852c8baf) (w 0x1fd44e38bbd02de 0x2f3e19d8418979b 0x21543c287d107f2 0x81c1158229043e)) (q (w 0x205e115881697a3 0x186a5e9c1310a11 0x18725eac62f0996 0x12642424bd78c62) (w 0x2f6e1f8801097b3 0x8fc5eec33b0835 0x2f8624d80d497bf 0x2d6c09f81331655))) (q (q (w 0x2d6e2688ba09657 0x19a44e0c9c10aed 0x2f8e4e485769743 0x65c5564be5881a) (w 0x3ce079816897cf 0x5a61e283ed058d 0x2fa608e86bf03d9 0x19025f5c3e50785)) (q (w 0xf345dc4b4b9696 0x2fb61be86409773 0xf141e1837506bd 0x2fbe4d383c486bf) (w 0xb045f8c1950785 0x2fd6087810097e7 0x14ec30f816f13d1 0x20de07f883697ef)))))))) (q (q (q (q (q (q (q (w 0x1d925fcc3570721 0x15742214bfb8d16 0x1b541584bfd8ac2 0x8a43c242b18d86) (w 0x80459587ab0136 0x81c3fa81ff138e 0x271e22685088dab 0x19725ffc5e10ce5)) (q (w 0x145c2214c018a1a 0x14842214c038a36 0x16a432f45218a46 0x301631f865c8a47) (w 0x103a603c3cf0819 0x18d432d4c09879e 0x2c5e2f08b169817 0x18fa606c3550731))) (q (q (w 0x1140b54c0f86fa 0x304e4ea852c9823 0x30562d882690c7d 0x197260bc3cf1411) (w 0x295c3344c198c5a 0x306e26b862094af 0x2d625b7cb6f10bd 0x13f41c94c1d93ea)) (q (w 0x2140128784983f 0x15dc3e884b5040e 0x289c34887350f06 0x14ac4298b7d0e5e) (w 0x130c1a08357069e 0x2144303861b0c3a 0x147c432864d0afa 0x2e4443188591806)))) (q (q (q (w 0x16ac32b845d08ce 0x14342a484b310d2 0x2c823c1cb2110ce 0xccc3054c218cb6) (w 0x1b52612c5e51847 0x14bc2bb816f030a 0x1dbc3bb89d10e72 0xce430585cb0cca)) (q (w 0x12d43c28c2516fa 0x119c2a484b310d2 0x2bcc1ab8c1e984f 0x18b461388531853) (w 0x300c5c88c210c46 0x1934428885910c6 0x15f42868b2110ca 0x21bc3c1886710b2))) (q (q (w 0x2cba3c1c85f16de 0x14ac2fe8a2717a2 0x2dc25e8c4c30a1a 0x15f430d8bd1162e) (w 0x219c23384a310b2 0x2164601851f0f56 0x2e44590862910c6 0x1e0e42f8b6f0f06)) (q (w 0x2d3258bc65d1641 0x214458b8b490c2e 0x16ac2d488650c9a 0x128c42c84b310d2) (w 0x2c8258bcb211722 0x217c3c18b170cbe 0x216432b878c8f07 0x2dc609181ec962f))))) (q (q (q (q (w 0x2f4624e84990a6d 0x1e1419c8c2516f9 0x1e3431684b50c16 0x2f4458b84b310d2) (w 0x21644318b211806 0x2d623c6cb9109a2 0x1e3442f4b178abe 0x1e363c1885d16de)) (q (w 0x2dbe2688bd11805 0x21645bec4591691 0x134432f85030946 0x309e1ab83c09843) (w 0x1e345908c211721 0x2c5a3c1c78310ba 0x19d23c6cc0316de 0xf8420a4b178bc6))) (q (q (w 0x30861ab8b4c96df 0x2e5a615c0070289 0x8c41004b9787aa 0x1fd43e88c2d8152) (w 0x30be0b7818502f6 0x80a618c29f0b61 0x1e1458c80a91656 0x85411487f50daa)) (q (w 0x2a410046d5840e 0x1e0c2fb885a9633 0x30ce319865c9657 0x28da61ac4ed0885) (w 0x11b261bc0a5013e 0x290a236c9ff0e2a 0x177c33a47158b56 0x2ea65d484429873)))) (q (q (q (w 0x2f2261dcbfd0a79 0x40261ec4390896 0x10e42b541118222 0xc7418f868a987f) (w 0x310e1b286e29883 0x167c622c30b0c01 0x812623c65b082a 0x6143fa8141016e)) (q (w 0x214c588816f016f 0x134426a835710ba 0x186c30e88510986 0x2164432857d0c9a) (w 0x1cd43b886650c46 0x105a624c8670b9a 0x312442d4c4b847e 0x2f32624c86f0f06))) (q (q (w 0x1eac296851f030a 0xd5c36a885d10a6 0x187442884c309a2 0x21942be864d0c36) (w 0x19943118c49040e 0x1ccc39a89d10ee2 0x21b43c1885b10b2 0x2f3643788670b9a)) (q (w 0x1d8e38587630c4d 0x5ac22780451485 0x81c09a8509072e 0x312636a87ab0a3e) (w 0x1e0c42d88651636 0x2f342bb84bf0f0a 0x21a45c8885f1656 0x2dc4294b1b90da)))))) (q (q (q (q (q (w 0x19340b7885106ae 0x134426a885d0a5a 0x15f430d861d0986 0x216439989d110ca) (w 0x2cac314878310b6 0x2de5c8886d1636 0x15dc36a86bd0f55 0x18a43c1885b016e)) (q (w 0x217c5c8886d1636 0x2c6e24b8ab2816f 0x11ec3fa86d515dd 0x4d45c581410f56) (w 0x2bbe08e878310b6 0x2da595c3e5082d 0x1afc4b640b7963e 0x2fec3134b8b8ef2))) (q (q (w 0xdcc2708762979b 0x135409d850686e7 0x18ae315861a97f7 0x2b5c2834c4d8996) (w 0x31243d58855026a 0x1b5610386d5102e 0x214c3fa8b8b0cc9 0x2bcc08e81410c46)) (q (w 0x19923d5c5070c36 0xe4a1b9c66b06e6 0x214c28087f586ae 0x14b42318c2f0956) (w 0x30dc3d584c30a56 0x273c55647ab97f6 0x134422784a70c42 0x27443d5885d12ae)))) (q (q (q (w 0x12e43c283730ede 0x173436a8453097e 0x21442fb88670afa 0x215c43088590c9a) (w 0x21b428688690c1a 0x1e0c42d886f10ca 0x261c05b8b9110be 0x21b405b850d1722)) (q (w 0x17cc42d40b7963e 0x141a05bc0b70f06 0x25cc39e46d589aa 0x1eae1ba835c8f0b) (w 0x2afa40bc2330831 0xd0430e4851892e 0x2aec0a18b3290a7 0x64c6018a3710da))) (q (q (w 0x14dc517853b08de 0x218c42c8b5b09a2 0x216c2ac87d10a86 0x152442e8b910f06) (w 0x215642f80b710de 0x2c82430c4e909b1 0x2d9432d48678c52 0x10dc596865d09fa)) (q (w 0xff426a835d0bd6 0x2b9c30d861d07f6 0x150c43186730cee 0x152c3e888551722) (w 0x21642be885f016e 0x219c42a47d190ca 0x10f42f548659722 0x17cc43287d090cf))))) (q (q (q (q (w 0x21743c1885b0bee 0x142c5778b328fa3 0x15f45ea85250896 0x259c436846f12f2) (w 0x1344286878d0a6e 0x217c431885916b6 0x21545c880b70a86 0x2de3c1885b0fa2)) (q (w 0xf022bec97917a5 0x4dc0ff4783934e 0x21564ea83b28fa3 0x2166268844b0a05) (w 0x19da42dc6350cb9 0x13c431f485d8c62 0x80a431c65b10bf 0x2a41014865825e))) (q (q (w 0x21e24d808690d3 0x942437c17b0a59 0x8124b9c03301f2 0x12d443c49cf827e) (w 0x2afe2278508946f 0x305a56bc4bf10f9 0xaf41e14ae78a92 0x2c7e259887895df)) (q (w 0xb5424984e306d9 0xb560de81bb0526 0x21f21b6c18913dd 0x12cc43e44e3896a) (w 0x156459f4b21910e 0xf6c2ac8a08965b 0x2cfe1ed87d29667 0x94a5adc4b50f0d)))) (q (q (q (w 0xf543354b6580d6 0x2c7e58f88869717 0x30221b6c18b06d9 0xe9c5f24b399672) (w 0x1b5c17b4b918a26 0x5f40c0868897a7 0x30be1eb840c982f 0xf5c206836f0cd1)) (q (w 0xc3418886849893 0xf3c4db8c08989f 0x5fc0c1868698a3 0x2ee62a58bb898a7) (w 0x3156186831104bd 0x220400a801113dd 0x31660cc83c298af 0x315a62dc54b1621))) (q (q (w 0x13a430d4c578016 0xfbc33c4c5d89e2 0x31861f783c298bf 0x1e1a631c0ef0dc5) (w 0x274c29544e389c6 0x66c4f749d38aee 0x220462b4c65833e 0x319e1f8841698af)) (q (w 0x2c0a634c35b0781 0x2c0e06a80d9053a 0x31ae1fa83f118ad 0x37415084610049) (w 0x31be22e844298db 0x21dc4f789a71835 0xd4c316861c98e3 0x80c018850898e7))))))) (q (q (q (q (q (q (w 0x31de11c841a98eb 0x2b5e11c8ad70f0d 0x31e61e180fb077d 0x293a63dc7330aed) (w 0x5dc0f74c7d82f6 0x320611187cc98ff 0xf5452786f51551 0x113c05284aa8deb)) (q (w 0x320e4fa853a814b 0x1972642c27505f1 0x201260ac65f182a 0x3212547c781151e) (w 0x25cc2844c858dc2 0xb412a4c878a06 0x26dc2074c8981ee 0x322e1ba8404936f))) (q (q (w 0xe3c1e24c8d85ca 0x32464308508991f 0xd72649c0f704a9 0x3256310861b06f2) (w 0x1142511c1391445 0x142c2838c9788ae 0x1e4a64dc4d31933 0x13443104c9d896e)) (q (w 0x186c1bc8620993f 0xb3c52f4ca189a2 0x32841ae86209947 0xaf41af4ca589a2) (w 0x4fc09c883086bf 0x32a611587b8994f 0x2fd2655c5f71231 0x13a42844bf589aa)))) (q (q (q (w 0x29ba656c44f1576 0x1bbc1d74a6f8342 0x1d1e3a385be995f 0x1ea2658c13903fd) (w 0x6841004cb38272 0x32de54c85c0996b 0x290c13483610725 0x9dc52f4cb9872e)) (q (w 0x12742b54cbb84f6 0xee465ec6770cea 0x156437a4cbf8c3a 0x188c33f86009983) (w 0x19fe32f865d0b3e 0xbd2661ca491265 0xde433a4cc58dc2 0x2dee18c8b7a998f))) (q (q (w 0x2dba36bc6d705e9 0x11642844cc98662 0x17c43b44ccb88ba 0x1a0c34c8072999b) (w 0x19c63388c0e8d33 0x325a5d6cbad0cd1 0x325e28585070062 0x11cc29e849d0b91)) (q (w 0x17be17685ee999f 0x334665c802f072d 0x1cea669ccaf05f5 0x335641a8019097e) (w 0x324a0b4c1690781 0x335e1cb8391027a 0x29e213cc279122d 0x9a466cc267052e))))) (q (q (q (q (w 0xe4c1c8813d1486 0x33760c5820099b7 0x4160bc81050375 0x196a0bcc6291629) (w 0xedc1ae4c6f98de 0x19d424b83750b92 0x31ba66fc5dd0ce6 0x186c07f8cdf0856)) (q (w 0x330c62e86290c3a 0x31be314865d0c9e 0x22cc66fc4b3115d 0x23c04c878099c3) (w 0x2004045878e99c7 0x12cc4594ce399c6 0x21e432688f499cb 0x21f4326891699cf))) (q (q (w 0x12fc259878e99d3 0x33b664e88ee99d7 0x33be443864d1275 0x33bc678c4b319d1) (w 0x12cc45e4cf399ce 0x33de326887299eb 0x9e443e4cf99172 0x33bc6758c9c84f3)) (q (w 0x138c43c4ceb99ce 0x33ee1ed87e089c7 0x1e2a67ecce11179 0x33fe45987fb0432) (w 0x2004680c4b31009 0x2c8659088789a07 0x245c682c4b31275 0x20040ba87dc9a0f)))) (q (q (q (w 0x5d43f44d09912a 0x15da685c8a3101e 0x48c51a4d0d8ab2 0x3446681880e9a1f) (w 0x344e3fb864d1015 0x1fea68ac4b31001 0x1cc268bc8af0132 0x346649780110016)) (q (w 0x346e19383230015 0x347619383230fe5 0x207a164c2df0591 0x347e44e80110016) (w 0x348609680b30405 0x203a144c2890611 0x12d43c44d239a02 0x347a693c8951a4b))) (q (q (w 0x12dc4164d1f802a 0x34ae0cf83c29a53 0x1362696c4b31129 0x1c3a697c53309d6) (w 0x54404800b0022 0x12fc4594d319012 0x1e2c25a88b29a67 0x66c0cf88229a6b)) (q (w 0x34e625a878a9a6f 0x22ba699cd330f15 0x8d45cf4d399a72 0x29ce539863c9a77) (w 0x17aa69ec04302c9 0x19d4163849d0bea 0xb1a4dac9b50cee 0x19e417185eb0bea)))))) (q (q (q (q (q (w 0x26d64da843d09ea 0x1e2444c84b51129 0x350625a88349a7f 0x2a2231dca730c75) (w 0x152c3f74a73896a 0x66c41a4a898a92 0x1e226a1c899033e 0x351e4518d45897e)) (q (w 0x242a6a4c76b0c39 0x35364768d4b8966 0x353e3f685130f45 0x354648785130f71) (w 0x1f522d9cccb0b65 0x32c26a9c8990a96 0x135464c4d558312 0x32c60cd8cb09aaf))) (q (q (w 0x2cc05380ad0031 0x2ac401b8c909ab3 0x357666f88bc9ab7 0x12126afc4b30f35) (w 0x812242c54115e2 0x1caa6b0c13f0166 0x2e562958445172a 0xe626b1c1411419)) (q (w 0x2845064d65850a 0x325a6b3c1410136 0x283405a80311922 0xf0a648c19f0346) (w 0x2f41024d698346 0x1e626b6cc931ad7 0x12d43c84d6f896a 0x35ce25a879e9ae3)))) (q (q (q (w 0x15644884d7591fa 0x23b26bbca890fbe 0x12fc3ce4d79896a 0x25326bec94b1af7) (w 0x19c1e14d7f931a 0xf026c0c19f0402 0x19d2644c2011912 0x36046444d838c52)) (q (w 0x5ac53381629913 0x1df2533c12d0082 0xf7c20b4d81897e 0x361e24e85ea9b0b) (w 0x58a6c4c4b50f6d 0xc9c1394d8b853a 0x2dfe3118b7e9b1b 0x23bc6c7cc9d1235))) (q (q (w 0x357e6af878e9b23 0x364e6c88a7394e6 0x19da526cd771499 0x5126c3c6751b0e) (w 0xc226cac5071686 0x28e19482810146 0x196c32e845d16c1 0x10e45b0865e9b2f)) (q (w 0x36666cb863f09e2 0x168618c85a10c01 0x31626cdc04702c9 0xf9420a4c5987de) (w 0x176c5d98a8a9b3b 0x2ece03681a89517 0x1e026cfc6491021 0x19244054da1896a))))) (q (q (q (q (w 0x369619b8d9c9b47 0x197a6d3cda31021 0x119c4014da98b56 0x36b6233852e9b57) (w 0x11426d7c1990a75 0x36c626c8bc90012 0x1bb417b80550765 0x16f26d9c2ab12f6)) (q (w 0x15244014db58556 0x36e603681b29b6f 0x106a6ddc5f30b61 0x3fc1b04dbd864e) (w 0x37061bc86171b7f 0xe426e1c4671291 0x2df42814dc586f2 0xc8c1fb841496fb))) (q (q (w 0x3726259880e9b8f 0xe5c1c880f706c1 0xfd41f88d309b97 0xcdc1988d309b9b) (w 0x3746322880a9b9f 0x26ac0cf819b1419 0x8245b84dd38282 0x140c22c865e96e3)) (q (w 0x375e546877c9bab 0x37662a1853b1499 0x12a6edc3e3082d 0x8b44024ddd88b6) (w 0x315a4d2c9a50f02 0x110a6efc3370662 0xcd462b4de18c6e 0x26443c4de3865e)))) (q (q (q (w 0x18e631c84429bcb 0x49e093812d13dd 0x25ca3b5c42d0ed5 0x13d433849738856) (w 0x34be07e8d2e8ce3 0x17b2043c063010d 0x16345b045ed8b1e 0x2ae0558c3696c3)) (q (w 0x319a4d2c9a519fd 0x9045924c37847a 0x2c6e2148b1a99ff 0x49a428c42b10a1) (w 0x543f94127825e 0x34ee0968d3a8fe7 0x13e26b2c1431ac9 0x10ac60144f98a32))) (q (q (w 0x375628d8dd49bcf 0x2bf24cdc00d1335 0x28f45b54afd93ce 0x1c7e211871e96d7) (w 0x11b23b1c5890ec5 0x29246cb446d8842 0x2cce1128b329b2f 0x32ea533c26914cd)) (q (w 0x1c0604cbb8492 0x9cc3f940bf817e 0x13e62b284f88183 0x32622b2c51b1879) (w 0x3c1af47f38bf6 0x299e0048a6686bf 0x121a5c8c22b1721 0x1fba6f4c06d0a6a))))))))) (q (q (q (q (q (q (q (q (w 0x347a6f5c921041e 0x190430e4d1f913a 0xb45da4ded9096 0x1c00481a8976b) (w 0x37c61ed8a569bdf 0x2e0a164c2c90611 0x37ce1028b83800e 0x15646fac7390aed)) (q (w 0x37e61f984149bef 0x37ee47f84b50f41 0x245c6fec4b50f2d 0x380607d83609bff) (w 0x380e1b080091485 0xe5a702c4510a11 0x1dc45544e07805a 0x6243e84e098e6a))) (q (q (w 0xe4c1bc8e009c17 0x9cc1284e01840a 0x365c1cb4e0d8022 0x384610f87d69c1f) (w 0x245a709c4b3122d 0x7fa70ac797097e 0x8cc5944e17825e 0x386e14b8dca9c33)) (q (w 0x94270ec23318cd 0x196a66bccd7050a 0xde41c94e1f86fa 0x543aa4e218cb6) (w 0x388e499800b0022 0x2852562c1371589 0x119c2984e258282 0x38a623385c09c4f)))) (q (q (q (w 0x132715c4ed0a0d 0x3d41e04e2d88c2 0x209e41383c09c5f 0x291e1ef826d148e) (w 0x1702718c1350725 0x178c33c47498e92 0x38d63b48dec9c67 0x18ec58b4e3786ae)) (q (w 0xa5c5fc4b178bc6 0x5412b4e399842 0x162e2c5800b0022 0x94271dc34b0181) (w 0x9cc0088e3d802a 0x39061918b6e9c7f 0x1bda721c4ed0c7d 0xc9c20a4e458d8a))) (q (q (w 0xf0c03681aa9c8f 0x13d460a4c7998f2 0x392e268861a9c93 0x1a22726c4d11685) (w 0x1a220b8c17302e2 0x66429e4e4f8242 0x394e23f8a589ca3 0xf141e183eb1c75)) (q (w 0x395e2bf85c89cab 0x396619783351c75 0xe5a72dc357077d 0xcc1c94e5d806a) (w 0xe4a72fc35717f2 0xcc1418e619c76 0x12c462087109cc7 0x18ee31d86748963))))) (q (q (q (q (w 0x142c50a84571565 0x219c31e4c418a0e 0x17aa433cd870c76 0x14d463c45eb97a2) (w 0x381e0178e0697a3 0x39961ab834b0c7d 0x18ea733c1350f49 0xe4a433c86705d2)) (q (w 0xedc20a4e698276 0x25cc5af82c69cd7 0x39b627e8af296bf 0x217c5af82c10ed2) (w 0x9fc1f2865f0cb6 0xf7c69883930536 0x19144094b5f87c2 0x2d7e4058b5f1cdf))) (q (q (w 0x2dfe2968b7f0cd1 0x14343118ba11009 0x106c32f865b040e 0x200c2a78dd11026) (w 0xf1407a870f034e 0x1f341e3839316be 0xa0c1f2881507c6 0xf7c698829b052e)) (q (w 0x197a5afc39107c2 0x39c62d5886390c6 0x369a739c143072d 0x344c5af8e7586ae) (w 0x1896312825e96bf 0x2d0a73bc5f71019 0x39e642f863f09da 0x2c5273dc3e90781)))) (q (q (q (w 0x1bc5564b5596aa 0x4fc6594e7d80d6 0x4dc09e87a89967 0x4400a87a89cff) (w 0x3a063df800b0f7e 0x19da741c8370c3d 0x2c3b34afb95f6 0x3a1649380150022)) (q (w 0x3a1e00a800b04a5 0x54008800b1059 0x182432d4e8991e6 0x192444146098cea) (w 0xd361a683909d17 0x1f7a746c649120d 0x7bc4ce8e8f82ea 0x3a4e324889e9d23))) (q (q (w 0x1d1e15587471345 0x377a304c6090829 0x9cc128864b0722 0x440058d190662) (w 0x18a431a80c1002a 0xcc45a386090b22 0x350400c4609882a 0x3506008800b1d12)) (q (w 0x30450f864b1a31 0x193c66180150b16 0x377e30483f307ee 0x9446ef839118ad) (w 0x4406080150016 0xfdc139864f1986 0x1f9a6efc60907e6 0xebc1d882ab02ea)))))) (q (q (q (q (q (w 0x3a5674886b713ae 0x16ac32d866f0c15 0x18266ef83370c12 0x2a6a6efc6290cb5) (w 0x119c4804a9b8556 0x6147474e9791de 0x3a662338af49d1f 0x1c5a74dc3e5077d)) (q (w 0x193462b4e9d8c9a 0x3a861f286749d3f 0x2212751c64d1279 0x20d2752c8710556) (w 0x3a9e00880150016 0x3aa639f82230031 0x3aae111821f0ef9 0x3ab60bd81850f99))) (q (q (w 0x3abe10882150f25 0x3ac617b89931339 0x3a9a759c0110031 0x2c38b4ea7922a) (w 0x3ad64928011002a 0x346275bc3f3082d 0x18244d04d19802a 0x3aee0458eb09d73)) (q (w 0x3aea75ec643123d 0x14ea75fc2ab0432 0x3b062688af11882 0x3b0e22c845d12ad) (w 0x3dc12a847b16f9 0x2c6c27a8e4d0c3e 0x3b045568ec30886 0x134429d8af11542)))) (q (q (q (w 0x3b0e04c84a49637 0xbe417a80571945 0x3b1611c841880af 0x168618c875b0b41) (w 0x103a3adc35317ad 0x84c2064ec78632 0x50c43e4ec98736 0xa442d34ecb8c9a)) (q (w 0x26447742918b2a 0x3b3e04c8a3e9d9b 0x28d2768c729175d 0x1d92769c3170116) (w 0xda41a386270dce 0x16442c68658868f 0x2a9c4ad88bc8c4f 0x35414e833c8dcf))) (q (q (w 0x10d45b5476581b2 0x187a76ac42d0856 0x171c1634ed786ae 0xcbc20c4ed98ed6) (w 0x3b7642a852e9db7 0x3b7e0c2808b03dd 0x2f0a770c2ab1d75 0xf5c5654ee3874e)) (q (w 0x322664481fe9597 0x15443884ee5831a 0x188c4294ee78aaa 0x32be65782f490a7) (w 0xbd417b802104f9 0x30b60c68c2c8043 0x15542a884b31545 0x1dc455484bd0a92))))) (q (q (q (q (w 0x76a2aac40f0dfa 0x6243654aa380ea 0x1a1436480209dd3 0x2a5e26b8a968043) (w 0x1882775c0a70401 0x2b3a5a7c359169e 0x19546fa4eed8316 0x1dde3348a570eee)) (q (w 0x1ddc329865117c9 0x6341198c888ca7 0x60433e477787c6 0x175e36185d697cb) (w 0x14ba361c16f142d 0x2dfa2dcc66b0b72 0x7ca50bc771144e 0x2dfe1d981f393b2))) (q (q (w 0x38400f84530e11 0x19a4249805109ce 0x6ec0f781ed0aee 0x1a3c39c876f037a) (w 0xec437986ed0d62 0x1461ea81750ab2 0x16c2070c729160d 0x15da273c65d08ba)) (q (w 0x1ad40f74c019802 0x3bc62a5886e9ddf 0x19da779c1750761 0xe041d84ef58c52) (w 0x196277cc40d1def 0x8dc20d466d8cda 0x1bcc2a58df49df7 0xbd41c383ae9beb)))) (q (q (q (w 0x32ba1c3c97b0dda 0x1bec20583810706 0x2f921c3c3cf070e 0x1524334417d82fa) (w 0x2f9618582f68817 0x32be04a80910d0d 0xb6430084550b4d 0x2645bf4efd85a6)) (q (w 0x3c064c982f69dff 0x3c0e2a48185142d 0x3c0a782c4671db9 0x2d9a781c18513d2) (w 0x15542df4f0788ce 0x1dec15585cd1b66 0xf3c18c840f0df6 0x36ce15583ae8aab))) (q (q (w 0x1d8c12e83690ea2 0x19ac334849109c2 0x1bf422986ed0ee2 0xf3c2078ae70df6) (w 0xd3c5a6425d8a92 0xebc0768c429e13 0x4744b64f0b8766 0x3c3e03f80d89e1b)) (q (w 0x3c466cb83791b31 0x25b4789c9970761 0x103c37d86b50dda 0x11746184f15830a) (w 0x2efa618c9871bbe 0x261c6ef8ef508ba 0x302c31a84e69e2f 0x2f5e1a78bd689cf))))))) (q (q (q (q (q (q (w 0x261a2ecc7530bb1 0xdd41c847538a1a 0x3c6604c899c9817 0x318a78dc54f142d) (w 0x9fc6e54f1d86ca 0x3c862c986009e3f 0x7c413a811d072d 0xeca792c2fb1e47)) (q (w 0x1bbe15589a30dde 0x125402982db0d31 0xecc335811f0242 0x1a443b88b0b037a) (w 0x1cf439a86bf0d66 0x2fc2029c17507aa 0x65472a42db857a 0xf1416f8404892b))) (q (q (w 0x1aa40c346998782 0x4745d346838d06 0x7c44c982fa8d53 0x2fc6324893e9327) (w 0x31ea793c08b147d 0x12ec3884f298a1a 0x3cae2868a088977 0x26fa722ce4507b9)) (q (w 0x12cc4a54f2d8116 0x3cc625989429e5f 0xbea799c48b0885 0x3cb279ac27500b6) (w 0x289c5d74f2d862e 0x1186230804a975f 0x2b4a79bcdfd11e9 0x1e72569cb6f05ba)))) (q (q (q (w 0x2bb279cc8fb096a 0x2546294aed82ee 0x3cf65b083969e77 0x35e62bb85491af1) (w 0x97a6f2cde50fed 0x2640f84f3f8746 0x9cc0088e869e83 0x5400881aa9d0f)) (q (w 0x110c2f086789e87 0x1a343004f45977e 0xccc19c80c08d1b 0x2bb62a58aec9e8f) (w 0xefa7a4c4b90e11 0x24bc68c4827904e 0xc5c0478a6a9a33 0x3d361f68e329e97))) (q (q (w 0x2f627a7c4b31299 0x1cc22e2c06f0b8a 0x9441c84bd98c92 0x3d4e00580111ea3) (w 0x24747aac649122d 0x253c2a4890a9eaf 0x1e842a487909eb3 0x36de6db88149eb7)) (q (w 0xbe27aec54303c5 0x3d7e37d897b0716 0x3d863f483db129d 0x3d8e3c3864d0f2d) (w 0x3d9e6738f65896a 0xf12070c0e118fd 0x1c427b4ce871e86 0x1fb22abc5570aa6))))) (q (q (q (q (w 0x32141cb4f6b8c8e 0x3db63228916990b 0xd5c7184f6f923e 0x3dce35f8c7e9ee3) (w 0x3bbe37d816f1ddd 0x1f72719c3fd1c65 0x216a7bac8ed02f6 0x2de43c94f778a42)) (q (w 0x3dee15588ba9ef3 0x3df64eb83cf1e05 0x227a7bfc135072d 0xbcc1d94f818c9a) (w 0x3e0e38186f3081e 0x3e163e9864d0fc9 0x204a7b5cf6b0fa5 0x191445c4f879ba2))) (q (q (w 0x151425e87109f13 0x3c3e1998f0e9f17 0x1d927c6c4b913fd 0xae41e14f8f8572) (w 0x3e4e71d8b4c9f23 0x3527cac07f03c1 0x6aa7cbc075013e 0x3520d5c0070012)) (q (w 0x263c7b04f99808a 0x38ec73d4f9b881a 0x3047b44e7b8022 0x69c0d2882c9ed3) (w 0x3e7e2518a729f3b 0x3aca7d0c6430f3d 0x302759c00b002a 0x15c429f4fa386f2)))) (q (q (q (w 0x10ac21a84290866 0x3e9e14f88629f4b 0x3ea600380090365 0x21c26f0cde10cb9) (w 0x2040ee4fab830a 0x3ebe1fe8f949f5b 0x3ec62ae811503b9 0x3d4a7d9c3171dc1)) (q (w 0xfec0ef4f538182 0x9547a84fb58226 0x3ee653f89469f6f 0x3cd61cb8f350d0d) (w 0x3eee1c183851d9d 0x10447afcf5f1469 0x19344834fbd9f76 0x1c2284fbf90f6))) (q (q (w 0x2fc65f889509f83 0x23d27e1c64311f5 0x191c43d4fc58c8a 0x1a7e34f81249f8f) (w 0x24f27e4c5490ca5 0xbea7e5c6430c8a 0x3be27e6c24b0492 0x1adc35a89d70df6)) (q (w 0x177c1fe8d829df3 0x177e2578ee687fb 0x19727e7c36f0ccd 0x119c3f34e659cca) (w 0x894116877e9fa3 0x3f5625988a29fa7 0x25027ebc1290e1d 0x5c38b4fd98a92)))))) (q (q (q (q (q (w 0x173447c4fdb8026 0x12cc3f44fdd91ee 0x2c00a873e9fbf 0x3f5444a4fe18022) (w 0x7ee0c581fa9fab 0x1cea7f1c5630cf1 0x3f96008800b002a 0x1f6a7f3c2250fb9)) (q (w 0x152448447db8532 0xbac0ee4fe99292 0x12cc47d4feb8802 0x3fbe3148d969fdb) (w 0x196a7f8c4b31059 0x192445f4ff38c5a 0x3e244604ff59172 0x3fe610787d69fef))) (q (q (w 0x22f25aec2ab16b9 0x152c5834ce599ca 0xaac3a48b66960f 0x3fee4ed86648e93) (w 0x29ca7fec1951045 0xb747434fff8482 0x3a2e3258e8aa003 0x3a8e7458ea31111)) (q (w 0x7ba801c3f7162d 0x3dcc397500582ea 0x2c1e583820f1ee7 0x275429850078132) (w 0x203476f8798a013 0x3b7c3c7500b9142 0x83c748500d9002 0x23b440187df0132)))) (q (q (q (w 0xfcc2c5500f912e 0x3f1c487501187ee 0x1e2415587989f8f 0x83c10c877ea027) (w 0xfdc1f98e22a02b 0x9b41f98d86a02f 0x406e1be861ca033 0x25543f68c7d121d)) (q (w 0x293a80ec8a7128e 0x25543f6881302ea 0x31fc807501f914e 0x33e06784a098ff) (w 0x408644a89a311ed 0x250a6f5cdeb1029 0x2052811c8a30556 0x2b7a812c8a9133a))) (q (q (w 0x547a94f739ee6 0x3cc7184f5384e6 0xaac54f40f3826a 0x9b419f4a9f8e7a) (w 0x9045ee502784d2 0x40546408780a053 0x225404c87f89903 0x334e1558cd2a02b)) (q (w 0x2c2a815c6491271 0x31fc3ea502d841e 0x1e82817ce9118ff 0x82c3f05031896e) (w 0x40ce1ba8b4c8417 0x40d6214847f04c1 0xe5a805d00b1211 0x275c781503782b6))))) (q (q (q (q (w 0x40ee1988414a073 0x40f63e2822b1179 0x40fe10d82150f61 0x21e443d8f1910e1) (w 0x86c11587a4a083 0x221c323894ca087 0x1eb432687c0a08b 0x41261fc8c4aa08f)) (q (w 0x54008800b1061 0x243c57687eca097 0x85410787a2a09b 0x1e9410f87cca09f) (w 0xcec1215051a09e 0x3f92829c417082a 0x144c47e4fe59256 0x25ac25990558f6e))) (q (q (w 0x41667e288fca0af 0x416e47a864911f5 0x29ca82ec4b31fc9 0x3c643c8505f847e) (w 0x241482550618f12 0x412e28988a6920b 0x1b8435f8f2305f1 0x1e7c289877c9e47)) (q (w 0x418e2bb9055096a 0x3aca832c32f1d89 0x8a43bf47958f2a 0x3f82755ceab0f46) (w 0x4192759ce81043e 0x144c4aa506787ee 0x3c647c350698f96 0x1fe480a8c7ea0d7)))) (q (q (q (w 0x412e82587ae98ff 0x41b63ee855911fd 0x37ea837c08b03e1 0x1fa2838c5770a92) (w 0x41b4259894f0ab2 0x3d6c25f8f58a0e7 0x418c2a490689eb3 0x41de19d8fe4a0eb)) (q (w 0x41da83cce890966 0x41d48385077865e 0x3f0e7e188fca0e3 0x34627d2c1af1f49) (w 0x8fc20d50758c86 0x409283ec33520f7 0x1cd435f87710816 0x314c312507f8e7a))) (q (q (w 0x48440e8891114e 0x16240f881ef133a 0xa7c5fc88628c4b 0x532840c269052e) (w 0x415c2bb50838076 0x86411487a4a10b 0x1e0410a877ca10f 0xfd47a95089a10e)) (q (w 0x3f942598e88a117 0x423e1ba8cdaa11b 0x4246476808f0f21 0x1f72847d08f0805) (w 0x1fa2849c7b7043e 0x12cc84ac7c5043e 0x3a0410f87e2a12f 0x302c6e54eb39d66)))))))) (q (q (q (q (q (q (q (w 0x426e7318a42a133 0x427647f8fdd0cd5 0x427e0f787291b59 0x76c0f084f7022d) (w 0x1524575896c89ef 0xe4c1ab8ff4a143 0x2d345a880c09feb 0x330c06050a3999a)) (q (w 0x429e11f8ad4a14b 0x42a61fa83f11209 0x428644a90a111d9 0x29e25e7c23f179d) (w 0x30450f4a79a0fa 0x2bec1f990112157 0x23d2808c6291dea 0x3f8c12150ad9a0a))) (q (q (w 0x105c20a832f05d2 0x400e13690029fc7 0x2d32857c02d0add 0x70c82950b19cb2) (w 0x3a1c5238a8b082e 0x400c71d83bf0782 0x2a2e1f28a010c12 0x90c2b185eb0cf1)) (q (w 0x10546c383351b82 0x30922f5c267082e 0x31345a484430cae 0x2bf2801c5911baa) (w 0x400c3208773087a 0x10541fa8fa50486 0x1644060833115aa 0x2d341a78e4b09a2)))) (q (q (q (w 0x42127d2c5f10ed2 0x35c399804d1baa 0x326408e81ed0d6a 0x37bc197807700ca) (w 0x150c0e182430352 0x42ce2a0853702de 0x98c5b6c14316d9 0x2b54859842908fe)) (q (w 0xd642688a3d0182 0x8547d28b4d069e 0x3262859c2f1028e 0x42d61cb850b006e) (w 0x150c0f6897f2109 0x25fe2a0853702de 0x342285bc2f10bf9 0x42e60f881ed0132))) (q (q (w 0x51c7d290b3216d 0x134429d4fa585e2 0x100c0e081d32167 0x9a419b841b082a) (w 0x3ca44ab50bb84ce 0x37540f684510d6a 0x14dc4bf816f0a86 0x50c09d9035155a)) (q (w 0x3ca626890b5023a 0x51c7d290bb216e 0xcbc06b4fa5842a 0x90c02f8065009a) (w 0x14dc0e181a91bde 0x2ada0d4c4d1155a 0x31340d48ab78852 0x30456a83591baa))))) (q (q (q (q (w 0x32842688a3d193e 0x255c25385368353 0x42f62688c5d108e 0x1da485e81a916d5) (w 0x90a0d4c5f709a2 0x100c20b8415066a 0x105a85fc26704d2 0x2ab429b81c3039a)) (q (w 0x375485f8ab709a2 0x17dc3b490bd16d6 0x324a55bc4d1147a 0x2adc0d450bd945e) (w 0x16c20d4c1471f4a 0x197455bc65b0a36 0x31fc4b6900e9f4b 0x15dc63fc73d0d7e))) (q (q (w 0x1434539823f149a 0x42d42d8811d0cbe 0x2b547d28dc11baa 0x29245a6834f0182) (w 0x1052860c5f105e2 0xaec2e482ed05d2 0xbc45a68255211a 0x105417381e28577)) (q (w 0xbac20a50c387ea 0x90a862c32f01ae 0x2b5486285692186 0x149421b843b0182) (w 0xe5c01b80290a12 0x43167d481431c0e 0x213c68f854915e9 0x31fc84250c7920a)))) (q (q (q (w 0x431c8618c7f949a 0x118c6dc811d0ad2 0x95415d839708ee 0x186408b90c51486) (w 0x17c41788b4d069e 0x132c26a90c11daa 0xaee10a81a9028e 0x47456a905f18fd)) (q (w 0x2d3485a834f0182 0x430415d8a3d05e2 0x8540d481470be2 0x290c00384888577) (w 0x379c2b683970942 0xfd417582ed09fa 0xcc46e084150cba 0x17f452490a3169a))) (q (q (w 0x23ac029873e88ef 0x4c20e88251126 0x14342bb80c52006 0xfd42818a4d0486) (w 0xd640a1841508a2 0x42d430d833115aa 0x51c66690a3169a 0x17f46ea8a49042a)) (q (w 0x119c863405388ee 0x11de4828e891d0a 0x22a43ea8baf112d 0x12268178e950d6e) (w 0x1c4476846315e9 0x12240448099202a 0xbac16f8a4d035a 0xcc420a83c707ea)))))) (q (q (q (q (q (w 0x9541cb811d08ee 0xd3c08b90c51486 0x130c1788b4d0682 0x2492175c4cb09aa) (w 0x30471184778c8a 0x24446a88d788913 0x209683190711eb6 0x275c3998b232039)) (q (w 0x2ebe52686b70d6a 0x244263fc49700e1 0xbac2fe4e95a04a 0xaec0298ed5028e) (w 0xbae17881a9042a 0x2dac21c8c5d1691 0x14c76a82eb0ed2 0x14e0d482f10576))) (q (q (w 0xaee67189811049 0xbae47f90552141 0x260685f907d0575 0x29cc801cccd0c41) (w 0x99c1c889f709fa 0x370427e865ca03b 0xcdc2d582a2a04b 0x40946ea804914e6)) (q (w 0x1260a1901d071e 0xa6c80ecdc10cb5 0x41c61c98397216a 0x12685f907d0092) (w 0x41ee19a907b217d 0x2606024811d1301 0x17c424084990c15 0xbec152807114e6)))) (q (q (q (w 0x2fc412873d0dc2 0x41ec0e881c119c6 0xbc485f841b082a 0xa6c1418297141a) (w 0xe4c1cb835904ea 0x51c02980491302 0x1c7a024c1a9042a 0x15dc077850f0a22)) (q (w 0x289c3998b5d0a5a 0x1adc35a848d13ae 0x152410a896d15ea 0x3d642bb4053830a) (w 0x1e245ae8798817f 0x1a440f8808b0f22 0x2fe05f873d0d7e 0x120645481851221))) (q (q (w 0x1afc3b881ed0cd2 0xf1c2bb873d0e6a 0xcbc8538415149a 0x36ec32f850d017e) (w 0x30481286231baa 0x2d347d28341069e 0x17dc08e82f10be6 0x26344b549819492)) (q (w 0x51c05f8af58a26 0x16040294f59842a 0x2414742884f1a3e 0x40b46a740538182) (w 0x19148264581a096 0x2ebc0f68a450b02 0x3d6402990a70b03 0x17cc5a68341069e))))) (q (q (q (q (w 0x183410a814705e2 0x14e02485f70352 0x14a5d7c2f11699 0x8540d480491302) (w 0x19144a64053823a 0x2bd24c0c4bf1306 0x26047ad4af5828e 0x431257acaf50aee)) (q (w 0x370408b85f31f4a 0xe5c5218abb195a 0x14c1c98359069e 0x1240d4814705e2) (w 0x8540a3858080a7 0x242c18d87908b03 0xed40f4818505ee 0x3a1615586e10d22))) (q (q (w 0x428644f8645114d 0x1cf435f900b1d0a 0xe4c1a08f5915ea 0x1882742c1a9042a) (w 0x27dc7acc76909fa 0x428e2fb82670722 0x12a40e881c100e1 0x105420d8261094e)) (q (w 0x197c281829f084e 0x40942f980bf0a1a 0x17dc16290a30682 0x50c08e82f104ce) (w 0x6143c440bf8276 0x7c40f6808b0f22 0x17cc57a873d0d7e 0x6a410a811d017e)))) (q (q (q (w 0x14c83d90bf0092 0x12a403840bf828e 0x300c6e084710a16 0x99c2f989f71b2e) (w 0x3a120d4c01304d6 0x7440e081a90be6 0xa5c506841b082a 0xe4c1cb83590506)) (q (w 0x42fc83d82c5017e 0x1240a382f10bee 0x1492024c05304ce 0x9a471a4053887a) (w 0x1afc5d38ad0817f 0x15dc579873d0b8e 0x6a608e850d09fa 0x1cf458e86bf174d))) (q (q (w 0x197c76a908504a2 0x4ec1f18a4d0352 0x38e479484150536 0x2fe42f885f71842) (w 0xd5c1c9811d1cbe 0x4ec0a182568353 0x1da4736865e95eb 0xe4414d8e370726)) (q (w 0xd5c0d48a471842 0x8540a382f10092 0x90c1f884148093 0x2e9e1368ba3067e) (w 0x1cfc2ac81750de9 0x207c4ee873b0ece 0x38de2f88fa49c6b 0x404a575c54315d5))))))) (q (q (q (q (q (q (w 0x1b7481082f7096a 0x3a1667181f10d76 0x105432d86071f49 0x3dc1b0837506f2) (w 0x2542809c049175e 0x144c6a88d4f172e 0x1ccc2bb904b20d2 0x1ad44eb8a270ee2)) (q (w 0x26452681f10d6e 0x51c15d82eb17be 0xf1c20542bb842a 0x2e5e83a8e2285d7) (w 0x251a5edc3f517b5 0x3cbc836501fa03e 0x1ccc80f90850c86 0x42e435b86b513ae))) (q (q (w 0x260c322879e9e5f 0x41cc84250219302 0x51c85c86b50e66 0x2e9c11f85f7042a) (w 0x4740a382f10be2 0xe3c60584172026 0x2ebc02480f706c2 0x47410a8e84a04b)) (q (w 0x1054185833b0be6 0x3dc1b0838f1816 0x51c7974e858092 0x2c8c80f4f2f842a) (w 0x1adc35a89d70e66 0x5bc29b81ed0a86 0x11ec25580710a02 0x50c71a8f2f0b02)))) (q (q (q (w 0x2e9c06880cd047e 0x105c81282c51d0a 0xd84605826d082a 0x404c5d780f7071e) (w 0x8540a382f1023a 0x388443140cd8092 0xdd4303841481a3 0xbc438a800906c2)) (q (w 0xe5c0688f11058b 0x23b2068ca490726 0x102a2c0c895201a 0x10541e390a90c4a) (w 0xbe41858313061e 0x40bc74a858120c2 0x1cd437086bf0ee2 0x51c67188250e7a))) (q (q (w 0x21c29e430f842a 0x418c0b7854303c6 0x1b7c347873903de 0x1054829830b05f2) (w 0xe4c136837506ee 0x380c671839704ea 0x85406882f1061e 0xe5c13a8393028e)) (q (w 0x380a043c049019a 0x21c19d841506ea 0xbc41c983970be6 0x1fb2043c049019a) (w 0x2124498895500a2 0x3f2c187c8a711ca 0x15dc259906c8627 0x16067e58d7e86ef))))) (q (q (q (q (w 0x21c02480cd01a2 0x22a41558948810f 0x105c11f83128c4b 0x290c004836106ea) (w 0x8541c983970682 0x334068808705e2 0x25744a640878092 0xe5c01b8cb8819b)) (q (w 0x141c28480d19762 0x296c24c853c8627 0xaee15d860b0be2 0x32e4412cbb12169) (w 0x99c17882bb023a 0x105420d81d30382 0xa0c0a390bf066e 0x9a46e5829b10c6))) (q (q (w 0xaee2f98049010e 0x366452dcfcb17e1 0x9a46e582bb04d6 0x3e4a043c0870092) (w 0x2c8e52482bb9992 0x124178808714b6 0x291e1a58a46974f 0x2ebe71d8e5916dd)) (q (w 0x2ebc1c88a031c19 0x10e422e8c04975f 0x2d341a588630b62 0x3016322898297e3) (w 0x2e9c1788bf114b5 0x39c25d3c0870092 0x383652d8d7f84d2 0x252c71ac6491275)))) (q (q (q (w 0x1afc7a0905a9d0b 0x47474283770e7a 0x1564704857686ef 0x254c4a287eb1c13) (w 0x24e470487e49d2b 0x3a1474a86491282 0xf1c1f183770bee 0x42046cc8415072e)) (q (w 0x296c706826b04d2 0x8540248087174e 0x2e9c0248e0c86ef 0x38362868b7c9c13) (w 0x1f7a74ad02b1289 0x1c440b8868902fe 0x16f412784250b06 0x2542e6860105e6))) (q (q (w 0x292c0f681f10972 0x1dbc3ba86bf0ef6 0x25020b8c6690ef2 0x5c44a9824f8c92) (w 0x9840278e851d2a 0x14ec70685f71cf2 0x13b408e83551bb2 0xf8c33883b9086a)) (q (w 0x18fc1cb8391078e 0x366420a859f0c46 0x1434840865f0cba 0x382452d826b04d2) (w 0xddc2878511174e 0x12610a8049010e 0x178c0f88aeb0cf1 0x405c47e8e230132)))))) (q (q (q (q (q (w 0xfdc81d40878c12 0xbce23b80c082e3 0x21c1788b4d02e2 0x17cc6668bd7023a) (w 0x178c198860a810f 0x18fe060839286ef 0x16cc6668bd706ee 0xfe42b543778c12)) (q (w 0x163c4f58e4b0cea 0x2f541bb8591087e 0xeca043cccd010e 0x229c7dc87ed02ea) (w 0x29141558efe8b67 0x191444f893911ea 0x42e435b89d70b66 0x334a575c2f1023a))) (q (q (w 0x251c47e8ba78132 0x2e9c47a4e09914e 0x3824322889f1272 0xe5c13a83930682) (w 0x383626890b49c13 0xf1c1fc8aeb1c11 0x18240438337082a 0x6aa043c5f30be2)) (q (w 0x2e24575c1c30a66 0x94c1638ba50bc6 0xf042158bb100d6 0xd5c1f28af31d36) (w 0x17c41788ccd010e 0x9cc0058e3c810f 0x182452d4e3d8022 0x21e10a8049010e)))) (q (q (q (w 0x2dfa545cda51515 0x353c7048175023a 0xcdc20a83c707f2 0x3ee482581711c46) (w 0x33345eb85f105e2 0x18242f990550132 0x236a0b8c60914b6 0x354426181ef08ce)) (q (w 0x327c310809902de 0xd5c66690550782 0x5c41f28a8b0be6 0x21c28985f1128e) (w 0x8540a382f10c12 0x1b464940878092 0x1f720b8c97f0a76 0x264425988ed15da))) (q (q (w 0x40540c288ec92ff 0x2dfe0f881ed0132 0x13444f381711699 0x17f408e8f292022) (w 0x150c4bf89eb0286 0x42e435a87330aee 0x4741788a732092 0x36961fb8fe282e3)) (q (w 0x17ac3b989e72179 0x28f43148da50182 0x17dc2688c9f1c96 0x261c27e861a8bd7) (w 0x2bb44834da58c52 0x41343228e098fca 0x17ac6d290212092 0x17dc3b48bd70286))))) (q (q (q (q (w 0x1c5a0b8c11d02e2 0x51c0b84e238c8a 0x39e60248087042a 0x242a61cc3f71871) (w 0x3bfe68589911622 0x33477f84b31f89 0x423414b841507f2 0x130c6e08d971872)) (q (w 0xbc42fe8e0d216a 0xe5c0248087042a 0x383673c8393069e 0x141c28584570a49) (w 0x13445ea862908af 0x2ad277fc7691c96 0x149421b8ab5890e 0x3ca6003844f190e))) (q (q (w 0x18c221844b0955 0x285404f80d700f2 0x10541fc82429e5f 0xa6414b841b1e5e) (w 0x3ca45068a4304d6 0x3bfc50a8bd51fde 0xd6470685f70ed2 0x51c1788393072e)) (q (w 0x9ae73c8049010e 0x3836286898720ad 0xe445a682970829 0xecc1a083c71cf3) (w 0x25b435b89d716ba 0x50c2f58d51030a 0x261c8258fb9128e 0x2f5c08e850d05e2)))) (q (q (q (w 0x17ae70685f70ed2 0xa5c76f8f2f0f3d 0x26b43aa8a430d1e 0x2d74225844f0de6) (w 0xd646a8850917aa 0x3bfc82589470682 0x261c6618393072e 0x17dc3b4850d05e2)) (q (w 0x9ac28985eb1c1a 0x21c0248215028e 0x1ccc4bf857684d7 0x29cc5bf90490d6a) (w 0x38dc1bc83608bd7 0x13f432f497f969a 0x40d46e585370536 0x15dc2a1897f04d2))) (q (q (w 0x412485c86b50e66 0x50c09d8a730bd6 0x25fa2f5c2f1023a 0x17ac83890b51762) (w 0x296c17885fd05e2 0x2d3400483608bd7 0x18d46e5829b1486 0x415c4bfc65f0cba)) (q (w 0x51c17885eb0a1a 0x9ac0438049042a 0x3e9431a83608bd7 0x279c1284e0d969a) (w 0x2bb43f54e37945e 0x38dc7048649121a 0xa5c20a83f90ce2 0x38341348dcb1b2e)))))))))) (q (q (q (q (q (q (w 0x4740a1813b09fa 0x37d46d9467192fe 0x229448687eb15db 0x1f9457689069beb) (w 0x3a546fa8649113e 0xa5c20a83c707f2 0x2aec07d8a4313c6 0x300c31a8dc106c2)) (q (w 0xe5c50a83411b2e 0x25fc2fb86710726 0x19c617882151492 0x296a576cd53112d) (w 0x25fc52d46718ce2 0x19c617886710a1a 0x18f654a8e2b0c79 0x12413586710bd5))) (q (q (w 0x397c129426b810e 0x171c579842b1762 0xd5c1e0806b0bfa 0x17ae17883e51cb6) (w 0x2e2420c8aeb04a5 0xb8c16e842b1762 0x17dc3b482c715e6 0x396c1e0806b0bd6)) (q (w 0xf9404382f106ae 0x2e222f5c04904d6 0xb741748e550386 0x42c2338ce3b0486) (w 0xbc46ce8a73066a 0x38ea54ac3e51402 0x36741c98397052e 0x2a52575c3e51402)))) (q (q (q (w 0x2a56024826b010e 0x28045a68baf0ce1 0x19c61f28417082a 0x35f425f86490f2d) (w 0x19c419a8baf9d0a 0x17dc52381430276 0x2e22338c3e5082a 0xba41218565177e)) (q (w 0x28545758e591fc6 0x105420b86710726 0xbc452d83e51402 0x9ac0a380870bd6) (w 0x1bca024c049152a 0x37346d987cd1bee 0xd3c6e78415078e 0x20341788b4d0682))) (q (q (w 0x41fc6bc40878be2 0x338c40183c70c46 0x42ec20a865b0f02 0x21c19b85ab20f6) (w 0x12440a87f9028e 0x1247c380491b4e 0x21e02488011b92 0x9ae20b907d1b99)) (q (w 0x421c3c08bdf1b91 0x20040a3808720a2 0x37045a440878092 0x17ae2d585a9169a) (w 0x3722338c23f04d5 0x204c32f865d0bd6 0x1ffc043850d0a26 0x21e024880105e2))))) (q (q (q (q (w 0x414484386710f01 0x2a562f980868bd7 0x15641ea8a9f0aed 0x19c45a687cd0682) (w 0x51c178898520f6 0x12454a87f9102a 0x19c604380491cee 0x12404385f31309)) (q (w 0x16c46e08dd4952b 0x17cc54a907b169a 0x19c4286865f0cba 0x1240a382f10bd6) (w 0x21e0248f87010e 0x20042fb87691b49 0x203c7f783970966 0x1244058d9f0c12))) (q (q (w 0x21e0248f87010e 0xefc1c980f516c9 0xd5c72f8b5f0782 0x35fc59146718ffe) (w 0x19c63388da6952b 0x3d42024c049010e 0x30dc8454087802a 0x3a041f89050953f)) (q (w 0x106c172877d20f6 0xcfa5b2c207082e 0x100c2094d5385d2 0x2c141fa8b969af3) (w 0x319c7404b97986e 0x292454f8b049afb 0x8640458f249b4f 0x1adc4eb8a4e9beb)))) (q (q (q (w 0x383632487c69bef 0x8f46d3829f0835 0x38de2fb8a729c57 0x38ac4314e778be2) (w 0x36646e54e2b986e 0x8fc6be4eff9492 0xd0402887a3214e 0x1f2c5b2907b169a)) (q (w 0x1ef43d387b30f5e 0x40cc2014b65818a 0x105c19a832f153e 0x39dc5b282410836) (w 0x2a7e02482f11492 0x1f245b2c6450f81 0x290a797c0491e4b 0x42d42858397089e))) (q (q (w 0x26bc1cb4f93826a 0xa640794fa58a12 0x4d428383970996 0xa6670d841a81e7) (w 0x1e8c02889972059 0x1ecc3d387bd209e 0x429c83d8d7c8f4f 0x2a7c79747b3847e)) (q (w 0x106c19a90788f7b 0x90485385f7186e 0xcd47848402932f 0x2a7e20b841b15aa) (w 0x9a413383351af1 0xbc44cb8a9e9af3 0x265e73b87bd0482 0x2a7e5a68e031b95)))))) (q (q (q (w 0x35f61208c37164a 0x35e45a68a5d153d 0x9044cb8d7d14bb 0x1ef673b82f10f7a) (w 0x375c3be85f31b11 0x1ece02487b30092 0x1e8c3d381751bed 0x1ebc3e587c30f66)) (q (w 0x12223d3c7bd0092 0x2d341a78b0507ea 0x3dfa244c2f11b4e 0x8f420d87af852e) (w 0xbcc85244898912 0xbc45a6834f05e7 0x122624487a68f67 0x235449180510fc9))) (q (q (w 0x1ef644f89411072 0x147c7c98dc10cb9 0xbc43d38997969a 0x35f4322830e9afb) (w 0xbc45a683410f7a 0x1052187c4891902 0x9a413384030f5e 0x12243d3830f0f5f)) (w 0x106c17287b2861f 0x9046bc8241082e 0xc3e3d38489061e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,411078048925814595148352666896638757109794),(18,60452784991338113027678348),(36,7121267458051624263705),(40,20771215915279992755492794126762762269),(41,1117012018358452376),(43,3367548648892260790728930442054176270729756678),(67,4624869765682821461177757282156678),(81,788223404620783751),(82,113813010653319),(85,932325396946477102),(91,1425454),(95,9298276039463569604777),(96,1026919683100868776),(102,1117024662808625249),(103,71334740848004539675189385),(104,73147797509002763210965142),(112,264946977058585738679398146062),(121,8966090497959010730137),(130,703177750965524787600633831443),(136,64383048328715367900954771),(147,716156463526002742),(180,76473192009122789901680778),(184,189339275325764956219703452623972701077479689210298399),(188,9335174031210079281335),(190,117570471193471488694116358),(212,343045005923522096228062122869189656182815),(213,981871590655615111),(214,981886983952629915),(215,878304192523108507),(236,121508719665298),(249,1418650926796947470),(253,5866771764703841624203),(261,702614320642777105),(295,16912449651),(296,873790146729820294),(297,873792345753075846),(298,873796743799586950),(299,124804368777350),(302,11419319741546961422224856298497859665496098856992),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(309,7121163875264222076958),(313,107214464712872),(316,100062000963623),(318,10847144912192706764806),(323,824258249557917830),(324,55012618834602977764950150),(328,1621361843598065703),(332,73147133367667665042481312),(344,2150183021712667094620374800023562),(345,10994736881380184383498),(349,72846193216376564033634472),(353,837765199746654346),(354,5050919227134657743432667851186223),(355,1053937981860438154),(356,579413066993516285054074077322),(362,25942769225122153478127861994331950864809295323162),(365,846779546028187787),(373,14020376745076094410843),(377,98968060395688),(391,5111768917316847451095185668562975),(393,8929197011461798740118),(417,11585073225236054728730),(419,36272091640008663909163026),(420,11289920815357093109778),(422,100617462005907),(430,837769598330101906),(431,8929066404873044705419),(432,1089973376486105234),(438,6715331001493094449206),(441,517249969341432039186687935647780430217282),(443,626471111014301578179518988438),(451,37781330205429361757511722),(510,9335174031210683146397),(517,14020088509750865256508),(535,14794739153262386675778),(548,1468216364308684806),(552,113263121064070),(555,1117009269914534038),(560,1049431081818857606),(565,12175256455500821782538),(566,262473514573395310948597170186),(571,1876089),(576,9298140900131283918875),(577,981897982156300426),(578,8634062630277010899082),(579,1053962173263995018),(586,68915671624569631903293579),(600,18777373889420107560892317077718048802),(605,123314123386402265906036753),(611,1522279351851835410),(620,1089990970819895442),(625,113261912653878),(627,1139547611030003880),(635,465519862336850895076083253388),(636,1139544310682984601),(642,8412661165696778182803),(656,9187505488733100589209),(657,136905372664009),(682,20771479611373918284407259527203119136),(683,123314123386407213708361757),(690,1121529362753642697),(694,138553297944732),(695,1094477526070509718),(701,194621209362531),(702,8412634140800210690201),(703,1982691),(704,1117025764602151009),(709,124806650757288),(720,299615645646426766220542205984),(723,13282196222757367775272),(728,131957033337000),(729,6369290704535133481699118665924639),(732,7708172341677700124820318760296474),(738,130305953980587),(747,2271899778577775211286597128749090),(748,2515296122368525333366585419956258),(751,123315045737123898500702274),(756,1135039063399415980),(757,7121154864762405003294),(758,1135037413930541228),(759,1135039063399170237),(772,139104932995265),(786,9298212957725321977899),(787,16711983320),(789,1121529913046376658),(796,76473598022154291630325941),(797,9335169527061367193780),(798,1117027414004105366),(799,8412539555310954938518),(800,1135043461982617780),(809,37783396411922745173442592),(822,9335174027911947329752),(824,869297544701919262),(830,14351864145614343323654),(831,75263601827462591728287792),(832,14499438098204019736582),(833,1825580289944514897476308764278790),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1445717610041507888),(839,3514655),(840,3547451),(841,37782916774058281973399612),(843,3318025),(844,76169411027718040785748122),(845,3318029),(846,3350797),(847,14462490561363849658374),(850,3449113),(851,3547417),(852,1288114715712815135),(855,3416349),(856,3514653),(857,3547421),(858,3383583),(862,16712106137),(863,3547423),(864,14499591230488700059682),(865,932341340804661275),(866,14794739135668052885538),(867,3187043),(868,3186983),(869,720663361889706131),(870,3186987),(872,3350823),(873,14647165200672710262850),(874,133605159518355),(875,1445681871819456550),(878,3481903),(880,3547439),(881,282280554095039643588122443794),(883,8855301942176215605295),(884,3383607),(886,3383611),(887,32340979549718945017839630),(890,309519165923766777377276010522),(892,80273610948675),(898,3547457),(899,3318091),(900,2028448957264014187361744988487686),(901,14942313105852063088706),(902,80273610948709),(903,711649014735487006),(904,15052993570294320398402),(906,9187564044322335940742),(907,80273610948710),(908,3383631),(909,3481935),(911,34458075586179676921987090),(915,13356005721448725102666),(916,2842911),(918,3514715),(920,1089951383434608754),(924,3514721),(925,1080944184179867760),(927,702641815480746012),(928,3383655),(930,34156139382775536758947882),(931,32644945066125572801159182),(932,264948790484262715057731133471),(936,2271899778577775247328590166507564),(937,139104933011545),(938,1116972981198831736),(941,1139544311555645621),(942,32342381650910976496230442),(945,297140974714950986839901093940),(946,594269253716565678909459382412),(947,1053922586415644778),(948,1917155),(949,1859759),(950,136355885244595),(952,3416445),(953,136355885326525),(955,873804443132616861),(957,3383659),(961,73449401725068866288173190),(962,1589806406348177440),(966,76473745663674071132086466),(970,810742502202146832),(979,5111645121197187935684363223949343),(980,684627416971264024),(981,851282596369686674),(983,76169447916704237240942745),(999,1418702609883955260),(1000,824246703410593939),(1005,11678310537),(1017,115460466196614),(1018,133603213631638),(1035,869298093987979421),(1037,463044586721198944640872071222),(1039,837749804301860922),(1041,864771402066083904),(1042,113261979811987),(1043,8633923006042299809964),(1044,8633918497494601515146),(1046,927821796849270862),(1048,981864992377716826),(1050,80273610948704),(1051,1053958323832209555),(1053,109411771653769707727052827),(1055,1562766664964194318),(1057,12282150951),(1059,133605831188693),(1061,133605831123122),(1063,1135006073687965820),(1064,1026942225236975816),(1065,133605830336563),(1066,1562782060006162458),(1068,1094495120471482569),(1069,139104932790453),(1070,1139544311153000629),(1071,1135041812513890484),(1072,1089990971155439762),(1073,1135044011537268916),(1074,824246703410585742),(1075,626472622208523650349258932401),(1076,932333094467453073),(1079,12765561280206010277917),(1128,23879015370781403396653070),(1129,87971601694747),(1133,1292583126337929242),(1154,981883686357368922),(1179,842261101920067731),(1195,133605361385670),(1196,783705507583754289),(1197,864786795631353905),(1198,1117005965339533409),(1199,136355549659256),(1200,2629919),(1201,1445673074652561430),(1202,136349643227225),(1203,1058466873409683663),(1204,1292568831210160160),(1205,1117024659184681049),(1206,10551947470165694996502),(1207,5801383230797183359292692140400662),(1208,6420237140058287759494),(1209,116009685147786),(1210,1292568830941724704),(1211,837722313356206107),(1212,1026940025743884441),(1213,3383599),(1214,981886980193509403),(1215,76473745659163872220078254),(1216,1117024658647687185),(1217,131951059845217),(1218,1080950781651984414),(1219,139104933011672),(1220,2028448957264014187371642338213922),(1221,716158662750707862),(1222,1116971880479072353),(1223,11806425149669892284448),(1224,8855419025868775497821),(1225,14206428078128464511811598),(1226,8855139778499468304443),(1227,9187316318855039877273),(1228,100617260548135),(1229,1026932878515314823),(1230,10551947470165694996494),(1231,86441775180659589822799886),(1232,2031798),(1233,11142315338119512449038),(1234,105563720646689),(1235,8965991420966902775942),(1236,14630723674),(1237,100615985512590),(1238,109962371203209),(1239,109413085282471),(1240,1364608281359892494),(1241,10551974489564368805902),(1242,9335106460720444039306),(1243,19647258443765338347929626),(1244,309514328670813196232205615135),(1245,16712007833),(1246,1139547611231568050),(1247,19647258394216945615552526),(1248,1715924790516842528),(1249,87971601784974),(1250,87971601793177),(1251,118760745910407),(1252,2892097),(1253,132504104542368),(1254,3121473),(1255,87421510336647),(1256,3383643),(1257,29319845736440270149992480),(1258,2842939),(1259,3416379),(1260,2580767),(1261,3121499),(1262,1134987379708313724),(1263,6862904954082770862138),(1264,1139531664957218976),(1265,1139531116141191322),(1266,1445681871819423758),(1267,14765744323),(1268,1414228693312036890),(1269,16980418780),(1270,136353267761230),(1271,819735405792378934),(1272,869298093920985248),(1273,1139516820342284448),(1274,9335079443522806939842),(1275,1121529912374952103),(1276,614054529363309102598229131288),(1277,932333094467485835),(1278,932347937941610635),(1279,14315123807345938333762),(1280,16980418748),(1281,106115422896301),(1282,842270997189091467),(1283,842270997591875723),(1284,29319845722916825407553568),(1285,120411019985043),(1286,824241204979908742),(1287,842260551895662682),(1288,788217356300238987),(1289,842269348257251467),(1290,1597590),(1291,1032515441575152628765896966170),(1292,136352328237120),(1293,16644489312),(1294,132504104698031),(1295,1139547611231699122),(1296,19647258394225192422604814),(1297,120407261962387),(1298,2892111),(1299,3416411),(1300,2744607),(1301,1085473625686253728),(1302,1139543209829310624),(1303,990912328639307915),(1304,1134992872366907451),(1305,837755299443515453),(1306,19647110820264355939139598),(1307,927841585306451985),(1308,1080959577744744497),(1309,981870487116439579),(1310,16309330130),(1311,14508844000472858901004302),(1312,14295441555),(1313,95668787273862),(1314,837756402579324955),(1315,8633945524040772264110),(1316,2040037),(1317,3481969),(1318,138553096110173),(1319,94905289007684416478355482),(1320,19647110820272602746191886),(1321,87421711761561),(1322,986407079945748630),(1323,37783211921949166198521888),(1324,986403780672577675),(1325,2031858),(1326,5111766441436768880343436192088209),(1327,2028404384168011861222355525255174),(1328,2170465435547780508135207559380998),(1329,11142315338119445266446),(1330,53500871165184144330334351),(1331,6235720160275852370055),(1332,977373487780929670),(1333,19647258394225192691040270),(1334,1711502556964683836),(1335,986375739971518560),(1336,1418669620776534048),(1337,131955220938849),(1338,1116976274834137143),(1339,1418669620776599584),(1340,623980117333627604528285425809),(1341,623994624701744420907103101084),(1342,9298244486775166017692),(1343,9150422825756194070571),(1344,990912328639144095),(1345,1715904447336824858),(1346,932333094467453063),(1347,131955220938830),(1348,1134992874514653275),(1349,5132048865547788658579312724918424),(1350,1080947479962386449),(1351,131951999713310),(1352,94018982895755),(1353,76472970792326687528386754),(1354,623997044361412274516326277294),(1355,1094495670428459155),(1356,3481963),(1357,32644945066126123295170586),(1358,3416427),(1359,8929061901823508857000),(1360,14698438810),(1361,56825417187140972093513867),(1362,9335151511563212128460),(1363,1080943079768596527),(1364,14020088508102268911676),(1365,118761148981398),(1366,133605361270938),(1367,7084252354570109820987),(1368,14094229639),(1369,8412710712439907877058),(1370,70730204160229228344852615),(1371,1121530463741747368),(1372,7084401006900703273116),(1373,115462613680263),(1374,7084387452663326171179),(1375,118761148563591),(1376,16711876713),(1377,136903694622889),(1378,100615985520787),(1379,100616052662419),(1380,7121280982050149761170),(1381,123617277192009961460531234),(1382,4612172457219889520669),(1383,720663361889640587),(1384,1094477526070542490),(1385,106115422855322),(1386,12953428128),(1387,7121262956105425625142),(1388,1950091627960090650),(1389,783705505234690097),(1390,133605361385622),(1391,104576695564619044209549341),(1392,1094498968963555482),(1393,136905573867689),(1394,14094508182),(1395,309514329630174497402702397472),(1396,8154384215269987958920),(1397,9334921798841735151766),(1398,981886983817895994),(1399,846779546028163211),(1400,120410617782426),(1401,1094498968359362743),(1402,124806851911818),(1403,18136064199188913963876366),(1404,1292566082363932698),(1405,139104597278893),(1406,8634067138824709456076),(1407,11806479192865420607517),(1408,133597307232307),(1409,7342524800849396482188),(1410,106115489833113),(1411,32342344752912628957028366),(1412,134702725243050),(1413,10551803340134145040406),(1414,12765709902292852490266),(1415,1562802403186245664),(1416,29319845736440270149648410),(1417,716156463458951310),(1418,1099011914909311159),(1419,76473708765689468830515373),(1420,932333094467485841),(1421,1094502817858281626),(1422,8966176068551893532811),(1423,1080977172481187894),(1424,131955221250102),(1425,75264524470951738831388840),(1426,106114214789265),(1427,97318457368710),(1428,139101174235293),(1429,139101174456480),(1430,37782510927659966457446429),(1431,1873550777474809888),(1432,100617260589203),(1433,4612122915974116933661),(1434,106115422724249),(1435,932332544376094859),(1436,309517654212968340240143351840),(1437,1589839395724034140),(1438,1589788262728417302),(1439,6715317473095985897526),(1440,106114684493969),(1441,14497235079),(1442,1053937981860438159),(1443,132504104698025),(1444,972892982059008194),(1445,76171477324280667164786862),(1446,100617260744872),(1447,133605830877331),(1448,1121529913046130869),(1449,121198982830940527811690562),(1450,73450582312183786861117594),(1451,12765561280203929632787),(1452,1139547611231781084),(1453,819734303528837174),(1454,94904624852840169098043423),(1455,869298644481982494),(1456,131957033336999),(1457,1121529911972389045),(1458,10201538584),(1459,12765561280205473407007),(1460,9150539939143084458167),(1461,9298276039463033012434),(1462,14094360711),(1463,106115422879917),(1464,10551785325185745502233),(1465,1558330689396105298),(1466,1418702609883824188),(1467,87971601760395),(1468,10551893412126692425745),(1469,96718234826095207838384153),(1470,1049457474527674562),(1471,5801308950768048777592174132060182),(1472,134156726722611),(1473,981886983818403975),(1474,133602944999571),(1475,12282150963),(1476,1139540462862344379),(1477,14020088505352482938909),(1478,100617260769449),(1479,309519165923766794971811274812),(1480,4464548965583463874585),(1481,1860037229746470938),(1482,60147454136610015368790030),(1483,9150675037783908917401),(1484,1292568831210225696),(1485,19647258430245742634549270),(1486,1139544860908806301),(1487,720663361621205127),(1488,37783211944482009621430304),(1489,8855306445777454497936),(1490,1085473625619144864),(1491,264943046905883796468719206431),(1492,5132066196407620016681475903127746),(1493,14496743507),(1494,14020647011082119643196),(1495,133057014268001),(1496,14161469587),(1497,7490215850328657715346),(1498,14094033031),(1499,7383693401798483610300883088785451),(1500,29319808829428677921341469),(1501,12765628834750780817487),(1502,118761349963929),(1503,9335079443521531822237),(1504,8597155608787634299030),(1505,11806353092076122865689),(1506,14020088509751939129436),(1507,1139516820409286813),(1508,1089990971088339142),(1509,1558361475721682970),(1510,2434178864865468816020628893401122),(1511,1085473625686122641),(1512,547230857286301562250231775387),(1513,1445681871819456526),(1514,139104530219221),(1515,1139544311555612853),(1516,1089951383434608743),(1517,8412584596254762442891),(1518,132504104468625),(1519,132504104444049),(1520,7564079388915934544008),(1521,1445708812874612768),(1522,1360184397399408654),(1523,1094495119531548811),(1524,1950141653927059482),(1525,1139516821147566234),(1526,1135043461982617789),(1527,73449401720555920811966598),(1528,623997044361407767617895514280),(1529,1058449279075721355),(1530,73448811289628777125167251),(1531,777500098112323837167787278395),(1532,133603213631654),(1533,133605159788691),(1534,8412710713539151020189),(1535,1139544862318362829),(1536,12987629358345668493344),(1537,1121521666105114818),(1538,131951060000865),(1539,11806479192865622130720),(1540,11806479192865622065184),(1541,103916131229862),(1542,842273746773524627),(1543,1135041812513849533),(1544,7969754636150751019153),(1545,1418684466264162330),(1546,76171514204273411079438536),(1547,123615100291544634567647238),(1548,136905506881717),(1549,1094498968963268755),(1550,626472924476854024459007885506),(1551,119311173083314),(1552,1094477526070575272),(1553,1085497268139040913),(1554,1085495067303846033),(1555,1094478076094898330),(1556,1094498968829124791),(1557,6715326495144419672203),(1558,932347937874485393),(1559,11806479192865420779552),(1560,1139547611231813809),(1561,139104932790485),(1562,9039931532844889342146),(1563,106115020071065),(1564,1139544861915488429),(1565,68916852301775236653883546),(1566,1089990971088298185),(1567,995415378108162204),(1568,1026942225169875094),(1569,282280554205729115229634494482),(1570,1657421977235587176),(1571,111230362982079015997546604),(1572,114859759342597481028821024),(1573,106115489833105),(1574,136905506963669),(1575,117269494144196338226946082),(1576,37781330205425513064038426),(1577,122407096840658888262115334),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,1139531114798727325),(1581,29319808829438021958082586),(1582,133605831155925),(1583,1139540462862295197),(1584,1139513521471725722),(1585,282280555164959807612756787240),(1586,6899902026121131114550),(1587,106115020095645),(1588,1094478076094660755),(1589,7121294492848293650486),(1590,8596975459854200217740),(1591,9335174031210683580598),(1592,601707171482019217629267410998),(1593,1121529913046163637),(1594,972865491113787527),(1595,106114684543121),(1596,65893947393870761792094364),(1597,1855536378965327904),(1598,94905289007702009469853725),(1599,66800715464475091397607563),(1600,711654512695975969),(1601,76472970792326687394119834),(1602,15975704609030874193934),(1603,972886384183664778),(1604,7158183480144327598234),(1605,9298023808193931870364),(1606,9298023808193931911324),(1607,6899906535768877908119),(1608,599219503048415525505760116879),(1609,873796744135131270),(1610,8966135548799832473746),(1611,115462546571407),(1612,115462546571398),(1613,986401578159333510),(1614,79172421288015),(1615,133605831172274),(1616,133605831172277),(1617,16616688737389691836617105506075492358),(1618,8966135553747634798738),(1619,981872140075745370),(1620,8043465016613079097377),(1621,13892403296),(1622,117111881121927),(1623,122406174417886809864421391),(1624,102815075917971),(1625,716155913770188824),(1626,986376289995833483),(1627,1914088672081821738),(1628,73146875099734884410867846),(1629,2089335797133173826439968242941962),(1630,9335151499467107565724),(1631,5132053817913626334644123978662043),(1632,309519165923789295375412863002),(1633,1876088),(1634,1950085030084952102),(1635,1139540460714762419),(1636,132504104689837),(1637,15638012054),(1638,1974499),(1639,8670987648569556943002),(1640,73146875099734884410867855),(1641,32340979549720044529565710),(1642,1080944184582553734),(1643,7158160955549053763722),(1644,76169447916702587973591196),(1645,623980117333641116426813300892),(1646,720663362090942603),(1647,927847083938684992),(1648,113262583488576),(1649,927828394320977935),(1650,131954280882240),(1651,13825917006),(1652,1491040),(1653,131955221250192),(1654,113259362263136),(1655,16107618416),(1656,12214739023),(1657,16107815094),(1658,1080969470195392576),(1659,105565330923584),(1660,12886392896),(1661,702630267789516861),(1662,131955221332032),(1663,106114214731921),(1664,86869002543134),(1665,113260301787166),(1666,131948241231951),(1667,16106963023),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,12987070831177165439005),(1671,160949132097932079029763121166),(1672,131955221053470),(1673,12215107614),(1674,927828392241012766),(1675,7600923336362504347663),(1676,1089970077414260850),(1677,8412584591307564245127),(1678,564559297937638673671957897362),(1679,837768498281513018),(1680,788217906391621767),(1681,131951999180830),(1682,837748702038319162),(1683,927843787484176442),(1684,7600716159789227188241),(1685,846779545692659851),(1686,927843785403801658),(1687,133055739748507),(1688,810742502202261534),(1689,105562780868672),(1690,105562780590144),(1691,7084391984856363483200),(1692,927847086019059776),(1693,87421443252359),(1694,65289410570967669760229511),(1695,113262181089338),(1696,68916372587334733495681168),(1697,716157561896435770),(1698,837748703112208442),(1699,1080966174814773306),(1700,1099011912761753775),(1701,1080983763846643791),(1702,1080983771161567322),(1703,9150287705671201398812),(1704,9150566928848098377817),(1705,8855504605810728960144),(1706,87971601817747),(1707,1094487969216225414),(1708,788217355763310608),(1709,8929206008213478195335),(1710,1080977173152276544),(1711,1080977169931051024),(1712,96217939001479),(1713,824246152782233734),(1714,100617260753031),(1715,824246152782291087),(1716,986391685037899935),(1717,510083890325488161882828259462),(1718,4178656753193337445729113929236614),(1719,1053921484756230223),(1720,981863890114265167),(1721,1116971880478941263),(1722,1117005966950203489),(1723,1135026963334570077),(1725,1089950282312196193),(1727,1135044011537342633),(1728,684626315781611544),(1729,1139547611231781052),(1730,106115422920864),(1731,9335151511563211866284),(1733,6530908598401405993108),(1734,7195099482442733838508),(1735,131951059796047),(1736,131955220938848),(1737,16107815056),(1738,7969939295830436675730),(1739,136905574187175),(1740,76171514204273411884482727),(1741,65289410570967669760229521),(1742,139101174456496),(1743,133051511005214),(1744,711647912471945246),(1745,10604142622),(1746,1139547611231699095),(1748,136905372663977),(1749,8043492043707663343646),(1750,12765628834750780792858),(1751,990912328639144093),(1752,73148055839995284340457672),(1753,11585037196439035723823),(1754,13355929156955920621615),(1755,9298140884736309698590),(1756,8043694749126906568850),(1757,128106997809320),(1758,106114617516192),(1759,1089987120784113843),(1760,134704335896755),(1761,9298212923638247186507),(1762,134702456807590),(1763,139101174358189),(1764,1080950778497720350),(1765,1089973376687440038),(1766,7121294485151041167390),(1767,8892199937224012447774),(1768,10604191774),(1769,842273746303697030),(1770,16711827657),(1772,1135022565288525917),(1773,106115422748829),(1774,896308694488260742),(1775,139104933011688),(1776,75264044959197960802418869),(1777,7121262966551994310710),(1778,7600878300365559554063),(1779,1121521666105172172),(1780,1053963822531436699),(1781,1134993977985957921),(1782,9298276039463032750258),(1783,837756402579759239),(1784,37783211921949165929889821),(1785,65893320073950822701056135),(1786,747802228676417338007955431441),(1788,139101174407344),(1789,1135020365459718241),(1790,79171683098703),(1791,9664512079),(1792,74055635513297859050127502),(1794,972890782632689798),(1795,12282093703),(1796,539789008998963458975094530070),(1797,824246703410618515),(1798,133051108352024),(1799,1121530463741468822),(1800,7084252339176946802713),(1801,7584137295),(1802,9664602214),(1803,824246703410593945),(1804,139101174227101),(1806,106115020087453),(1807,136904768463029),(1808,1121523862846480534),(1809,80273610948729),(1810,13087727775),(1811,12765628834200420999194),(1812,13355924648408021327914),(1813,76171514204247570341142681),(1814,1049431082355728518),(1815,846779546229465235),(1816,12282380441),(1817,1139543211641249949),(1818,16107069552),(1819,131957167095905),(1820,1094477526070599854),(1821,8412557571359201657000),(1822,1026919682631073959),(1823,8412526040113757872262),(1824,106115422871725),(1825,1135041812513841332),(1826,2515266397298923014271456770277404),(1827,106115489980585),(1828,623997044472097268399016181960),(1829,134156727894235),(1830,133605361385607),(1831,1012654900665982928595003260938),(1832,990912328102273181),(1833,1058466323049701515),(1834,68915671624569631903293594),(1835,1090000867967975594),(1836,68915893003520062491336849),(1837,1094478076094898346),(1838,109413689245831),(1839,133603213631623),(1840,8412557571358731862166),(1841,8412557571358731853959),(1842,76171514087164425658622131),(1843,824245603361079320),(1844,12282380435),(1845,869297544433631403),(1846,8966135552648190288023),(1847,136350045888542),(1848,9298280542513910939817),(1849,12282282119),(1850,842273747646005278),(1852,869298094457897134),(1853,626466575550026989830371754123),(1854,133605361016971),(1855,6752224486891466080280),(1856,810742502202212376),(1857,73753441168057331587858579),(1858,16242311280),(1859,1026919682631098536),(1860,927840490828922958),(1861,1491059),(1862,14630674522),(1863,981870484633411611),(1864,86446239585456102966550542),(1865,12483190842),(1866,16242262122),(1867,981897975645864011),(1868,264946977058585753522872246294),(1869,1139516821147631786),(1870,80273610948663),(1871,819754099772031079),(1872,1139544861982597307),(1873,1982646),(1874,8633913996085943459883),(1875,98967590600800),(1876,47153494062834282639663137),(1877,702645114417979425),(1878,711654509138894875),(1879,79167052046361),(1880,225322920576877649162462814222),(1881,54408008319310178454085665),(1882,98967590600806),(1883,139101174407328),(1884,139104395731126),(1885,225322920576877649162462814225),(1886,16643940448),(1887,264948488215770193770485899281),(1888,1094500068474699926),(1889,12322780866295170981919),(1890,869298093987979409),(1891,11806425149670160719904),(1892,11806208974138932191257),(1893,83022188437600),(1894,927794302950825999),(1895,23878056036510077672480790),(1896,10588994098295986184221),(1897,19647110815760756311769105),(1898,138555110088899),(1899,1099011913835569335),(1900,124806113878154),(1901,869298093786661009),(1902,27808651491857247890653210),(1903,86441553675605619815735313),(1904,264946673646399610962649014289),(1905,11806461196059701379097),(1906,7158183480144327598237),(1907,123315045737123898500644930),(1908,720663362091032723),(1909,788217906391629969),(1910,720663362090967179),(1911,1445740694684819470),(1912,12765583798204147130397),(1913,11584825526706189361181),(1914,1139547611231649980),(1915,11584825526706659319834),(1916,86742825904327642453377050),(1917,106114684543129),(1918,911232676665532739478851264552),(1919,76171514204273409065935028),(1920,1292559484488859662),(1921,8458542304514273450104985848602655),(1922,264946977058585754074440089626),(1923,104576031414278396255363103),(1925,52174511276858908223245567086349860904),(1926,10552217703737335218207),(1927,8892109854235006476430),(1928,76171514204273411884474535),(1929,11585379470010715684887),(1930,453113559839192391425502478367),(1931,76473745663674069454127261),(1932,86441553765684210439553055),(1933,1032515441575152628214060523546),(1934,282280555164973319511150526504),(1935,8929061901823508865193),(1936,13577312604388663779376),(1937,130872971697813208642609166),(1938,16644243480),(1939,14508844000472858901004305),(1940,5030617003538279343943900682453127),(1941,65587804796810836253736992),(1942,19647258389713345988182033),(1944,1080992560543703119),(1945,1026937276696379469),(1946,551307616480813550813920455142348834324486),(1947,113259362173025),(1948,1089984369185931361),(1949,1002758937318736161087940681743),(1950,1080992017096827030),(1951,1000285777286411091199117246489),(1952,10551893420373096783894),(1953,564566551012904980684949651611),(1954,626470506071704371203474423965),(1955,8892357563211104788625),(1956,18777373921608059592012752877174996998),(1957,23878683284360327426474001),(1958,1139543211641364653),(1959,1117024657037074511),(1960,7158160957197448724614),(1961,1026921332435419304),(1962,942176),(1963,1982560),(1964,1094503366875562135),(1965,9298140877039728304144),(1966,6936682921528617173085),(1967,6510814431904284138174343830298638),(1968,9298239962829606625341),(1969,12214992912),(1970,100065222598735),(1971,113261912653921),(1972,564566551271195428713596698780),(1973,136351656935452),(1974,991328),(1975,2031712),(1976,133603213631641),(1977,309517351944682983435171766286),(1978,8043708243427744768027),(1979,76473745596106880903979161),(1980,86443509197128211426959386),(1981,8633940952812857188395),(1982,1032515439619671655611617468447),(1983,12282282137),(1984,12482723895),(1985,1059696320886729280101571313679),(1986,12215091228),(1987,16644292638),(1988,12885893184),(1989,1010193227901060132631034298434),(1990,117269973917192982993895490),(1991,39880734559233546583228197735198982283),(1992,846779545893945483),(1993,945856538740064409),(1994,66497856833787026402918545),(1995,7637672708777528352904),(1996,6235720156976579199116),(1997,792357796324418850233786949664),(1998,8080601748622762098766),(1999,131951059804239),(2000,136349106462736),(2001,1103507265045233832),(2002,972878136504287382),(2003,9298280542509817274537),(2004,981886983952621703),(2005,6863008500583537827867),(2006,66498483964537087903039633),(2007,76472675437228434505547921),(2008,66196547657538609962229900),(2009,264946673867810079443064709137),(2010,76472675473257231524511897),(2011,873798942822842502),(2012,9150639005139001606187),(2013,23878388113937700028153887),(2014,195614173281016867888986054670),(2015,14631223386),(2016,113263121064075),(2017,136355683876942),(2019,136354073067610),(2020,37783396411922195417628704),(2021,1982585),(2022,166029410197518),(2023,14020088505350335438901),(2024,8633778838071021232156),(2025,702640713217089569),(2026,1080977172749623354),(2027,55314186107630342338822174),(2028,1134963187700703323),(2029,13087326310),(2030,8855491110951476633678),(2031,1080949678986092572),(2032,8412526040113757782044),(2034,1080962878159519856),(2035,7600761173241754034209),(2036,9298212975316300472413),(2037,41875144472763757057525538908229812372),(2038,1089984367172657249),(2039,1139547611231813799),(2040,7600716159789227188321),(2041,136905507012789),(2042,864793945074483264),(2043,16644571200),(2044,7084252339176946802719),(2045,1562817797959811164),(2046,58035339130936131205513280),(2047,8855365003017500958817),(2048,1026919682966642856),(2049,133606837731506),(2050,10551803340134145040398),(2051,32342344752912630030786589),(2052,1418683915904303130),(2053,5801348568476083368658189708288032),(2055,5801308950768048777652101878333487),(2058,7600896314764337471503),(2060,9335151511563211907253),(2061,1094498966950027442),(2062,1121523864725569715),(2064,136355549151329),(2065,8855491099955487432747),(2067,1080963428250927248),(2068,132504104411281),(2069,15704416362),(2070,10551974491763392094230),(2072,1134986279256989775),(2075,977381735594729625),(2076,1032515439619671655611281924127),(2078,8855301930079440609313),(2079,864774697848676383),(2080,5801308950768048885682414486290463),(2081,711652310518341665),(2082,136355549462640),(2083,12215058456),(2084,139101174210705),(2085,9150422813660022513722),(2087,702645111263338527),(2088,711654513232846881),(2092,16644685902),(2093,16242032718),(2094,8855247897882786537551),(2095,8855365003017500991585),(2098,869298093786652817),(2099,1139516820207952017),(2101,708176661701634622544108970016),(2103,10551749296938616537105),(2107,7121253957702868148336),(2110,106114214764689),(2112,9298280512273448837289),(2113,381160117260342301880228378392609048100870),(2114,871584749913088801011032358944),(2116,711652313672720417),(2119,5111645122103993093461867708539036),(2120,8043708236831480209423),(2121,7600761203479598972961),(2122,8855139800492855271457),(2123,8855139800491848491041),(2124,1089975026156232870),(2125,68915671624571831195074727),(2126,940910601039015841510602686524),(2127,264946977058585738679398121486),(2128,16644522042),(2130,810746350761476216),(2131,106114483200145),(2133,626472924476817994559859818664),(2134,131955220594785),(2135,8965959893569615552647),(2137,133605428519066),(2138,115462546841750),(2139,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa62244ce2b172d 0x1e9c11e848904d2 0xb141cb4299861e 0x105420b815b067e) (w 0x9b41ba865d0cb6 0x1ebc5a68a9f06f2 0xa6418787a705e2 0x2972162c30f14b6)) (q (w 0xc3c14c82c50482 0x261214cc2f10f4e 0x106c6e68dcf066a 0x1e9411e8c37160a) (w 0x265a162c2990092 0x1e94178851f01e6 0xb144058e6f0092 0xa644058d9f0532))) (q (q (w 0x1243048f2481e7 0x41246c0429981e6 0x2c1402482990f8a 0xe5a162c0f307f2) (w 0x18a42868d9702e2 0x1e9482780f3130e 0x3c9414c82c50092 0x19243e041718092)) (q (w 0x5c602481710f8e 0x30c47f790370835 0x17dc0668299930e 0x17cc6ba430f8be2) (w 0x1e9e30490290913 0xbd43cf830b1681 0x1bcc36e868f1bea 0xd0413a83b50de2)))) (q (q (q (w 0x3ee409a8e31072e 0x1fb40ba82f1061e 0xc3e3d38299114e 0xc3a3d3c5f70199) (w 0xc3e0798171058a 0x17cc81486451e6d 0x23d23d7c30f02e2 0x17dc85647b38966)) (q (w 0x2d043cb47bd8c8a 0x1a3c17a8df50616 0x9d437886f30dba 0xaac1cb8341076a) (w 0x291449c81351c62 0x5c416287bd113e 0xb1618786450f5e 0xc3e585896d0fbd))) (q (q (w 0x1ebe52d851f12fd 0xb140b880f305e2 0x39bc3048298858b 0xb14405817101e6) (w 0xbc407981710f5e 0x1da473689f681e7 0x2fe40d48a030726 0x1f243e08e0d06ae)) (q (w 0x5c6079804905e2 0x2fc2fb85f10199 0xa6c20d815b0cbe 0x2fe46108e390726) (w 0x3cc0b882f106ae 0x9a46cc8f7e8353 0xbc45248a9517e2 0x5c40d48a5b01e6))))) (q (q (q (q (w 0x81c6ed904e82e3 0xf848408fe08353 0x292420b841b07be 0x2cd43f64299966a) (w 0x81c10781a90532 0x2d920b8c0f302e2 0x3ffa0d4c1710092 0x2fc20d85f70be2)) (q (w 0xbc41ab8c211c72 0x3cc0d481710c9e 0x2fe0b8864f14b6 0x3f820b8c9b105ed) (w 0x26bc28441a98fc6 0xb1671c8d9c8533 0xb745c481c317d5 0xb14545833f1aa6))) (q (q (w 0xf9420b82431b3a 0x1ebc19b8a8c8f5f 0x367402482f10efa 0xaea3d7c0f3017e) (w 0x3e4a15dc3e51402 0xb745c48beb1a5e 0xb1415d833f1aa6 0x2fc3d78d9d05e2)) (q (w 0x38dc43342bb81e6 0x105c575815b0cbe 0xa7c133826907ca 0xcdc3d7829717f2) (w 0x2fc0798d9d0576 0x2642fb87b68577 0x291c152816f02e2 0x39647408e9b0782)))) (q (q (q (w 0xaec120832f066a 0x367420b830b040e 0xf94500804905e2 0x3ca024c0bf01e6) (w 0x2d32024c0490ce2 0x106c1fa833705e6 0xbc41198e1d082e 0x23e0478cd2817f)) (q (w 0x26aa079c2ab1e09 0x290c0038e070362 0x50485a839709a2 0xbc42f982bb970a) (w 0x29ea162c049017e 0x336c1a782c504ce 0x2fe02482f1017e 0xb16214847b1f6d))) (q (q (w 0x387420d8337153d 0x181c32d433f8466 0x2a7c1ba841506f2 0xbc419f8cdb14fa) (w 0x2fe05f8a5b0092 0xe5a19fc18b13f5 0x106c5d182970282 0xbc405f80490466)) (q (w 0x2aec66c8a428ce3 0x5041cb8d971b82 0x336c1a780bf14e6 0x1ebe02482f10ce2) (w 0x25543dec6451281 0x2fc3d790208fc7 0xb0e54882c28f5f 0x336c81383750829)))))) (q (q (q (q (q (w 0x1ebc3388a5b1dfe 0x2fe02482f1017e 0x80c0c58e071f6d 0x2bc539467183fe) (w 0x50450a86708f5f 0x4f47db48679c16 0x32d2338cb850ce2 0x4f45cf497f8136)) (q (w 0x2fc11c8866932f 0xcbc84748678092 0x219c11c84170836 0x2fe1788049017e) (w 0x219e6b381410405 0x243a4d8ce071419 0x2ed2501c9070c8a 0xfd45154a5d89a2))) (q (q (w 0x29ee0c581fe9457 0x37a253ec1410fe9 0xa847164a8b892e 0x1b9e17886e6951b) (w 0x39fa548c1311965 0x163458d4b41825e 0x2c6e19a90768b1b 0x38ba5b2c2311dd9)) (q (w 0xd2c5aa4b9781ee 0x2ed63048d7e96ab 0x1d4258bc26d162d 0xd6c74147518b0e) (w 0x175e2c385d69967 0x3b4a65ac2171e59 0x161c2ec4cd9842e 0x30ee5508c3a8bb3)))) (q (q (q (w 0x3bf2028c20f00a1 0x2f441e1425984b2 0x336e5248d9897a3 0x270a6baca491e21) (w 0x8945964d79846e 0x29f454a8a5a965b 0x2a561788049017e 0x32c40ff8c910405)) (q (w 0x35f625585fc9923 0x25346bfc6451275 0x36262e687989b03 0x9426ccc3e120c9) (w 0xe4c1aa8e070f5e 0x26ac7128141072e 0x356c6e94d9f8472 0x356e0a081f70346))) (q (q (w 0xe5c1c983551b3e 0x2d42fe4d9f8282 0xf040338355141a 0x369e4d581410786) (w 0x2a5405f8d9f0091 0x1240a080bf1922 0x12405f81410fea 0x1e442a5877e817f)) (q (w 0x2a561718e868eff 0x105262dc17b18b5 0x14f2648c3f3204e 0xb7416342c5858a) (w 0x369c6978c409b3f 0x18f431d8677093a 0xf945008c910282 0x283479485fc8c77))))) (q (q (q (q (w 0x1ac4da81a30336 0xd5c2b78e5b0782 0x38940a083e50c76 0x160231dc2370472) (w 0x15da2c0c0490472 0x1bcc39c89810efe 0x2bc102816f0762 0xf1c1cb8f29141a)) (q (w 0xe4c1a08617197a 0x2f5422b84d109aa 0x5043b48d470bfa 0x8e411982071c4a) (w 0xbc4024863b046e 0x1e5a2c0c0bf0b02 0x12fc31dc79f0c8a 0x8dc11c858112d6))) (q (q (w 0x37cc64c45818092 0x38dc2c0477f992e 0x2c5a2c0c0490472 0x2804575826706ee) (w 0x36fc85a437787ca 0x1814663496b8726 0x25ac1f984150726 0x1f92302c3770be6)) (q (w 0x25ae62d87ed0c8a 0x25ac484909119a5 0x2b64397496b9a4e 0x412c6a88ef102f6) (w 0x32f41e3896b1a9e 0xe5c1a0861704ea 0x130c3b48bd50726 0x2f542f9845709a2)))) (q (q (q (w 0x8cc10387690c0a 0xddc2f882370472 0x2fc02481410b02 0xd546ad8ad286ef) (w 0x5041cb839315d6 0x35b4254850a8b03 0x3c07d80ff1356 0x38942c083610012)) (q (w 0x182464881410726 0x18241cb8fef0472 0x50405f82f106ee 0x2b1c4d843778092) (w 0x5040ff820300ca 0xdde02483770b03 0x2eca302c5cd1231 0x188429d853706b2))) (q (q (w 0x2606215861a92d7 0x21a4d8cb651069 0x9cc852800b0022 0x292432783df2102) (w 0x9a47d3408785ca 0x1f940bd8906936b 0x1e4c105880495a7 0xcb420d420b9902)) (q (w 0x15da575c0b715b3 0xfc47f24b178a92 0x106c20b83270646 0x27c61fa89f09903) (w 0xd5c3b48a471bd9 0x2dc1bb8f6e9923 0x109c21a8b68998f 0x262613b898899a7))))))) (q (q (q (q (q (q (w 0x351e3cc84bf1231 0x21ba6a7c3f51d4d 0x1bb44e883b11702 0x35b61348f1e9aa3) (w 0x369e1fa83230829 0x36fe0ff8b770361 0x118c6e7c4d10a6d 0x1bd454d8543149a)) (q (w 0x24641ea81750b9a 0x2a6e3f08899100a 0x246a6ebc3d51de5 0x2eaa54dc9211536) (w 0x1afc7864de98a1a 0x25ac4238b6a9be7 0x413e4df589a2 0x93436086e30d9e))) (q (q (w 0x160c2c38db48003 0xb4c1b3828d0002 0x268c5ae83b305f6 0x2a7436e80018556) (w 0x61435b86bb13ae 0xa362fa8cc6849b 0x2d322c1cff11069 0xd045ae46cf971a)) (q (w 0x36d62fd87b2971b 0x19144ae4df7998e 0x3dbc66385fb1bee 0x8e46764cc79b02) (w 0x37de0bd8dac99db 0x380e4058b0b0fc9 0x649c8001120d 0x3c62146c28d198d)))) (q (q (q (w 0x39a2126c099049a 0xbf41df4cc786aa 0x10ac66942fd8722 0x38ec17e4cd38862) (w 0x38361ac8e6885fb 0x4ec30f84f108ad 0x386e26a8bfb06b2 0x38ae81f90430ff5)) (q (w 0x36c06b80750489 0x38be114878a9c5b 0x38de06d81d101ad 0x2c743b48b551bd9) (w 0x39be0cf8b5586ae 0x208a73bc2310fa1 0x4dc7378b410456 0x1eba5a0ce2b0fea))) (q (q (w 0x7b47c347af8136 0x39be2bb873d0d7e 0x5bc0d381951aee 0x25926bbce2316aa) (w 0x5046bb8e7f8c8a 0x2d0470d8393023a 0x2d061468a5b06ae 0x155449c85f70f65)) (q (w 0x248c4a088b91276 0xa34850864511aa 0x28326bbcb41016e 0x38ac563814116ee) (w 0x35de1468d77040e 0x241c3b88a6d1c95 0x2e4477185490dfa 0x1f0449c85cd079e))))) (q (q (q (q (w 0x19144a088b91276 0x35dc2fc87692142 0x29b65a08a5b051a 0x296a5a0ced51f6d) (w 0x2c4a6bbca6d1ee2 0x27042054e81814e 0x259c64c4e838a92 0x194c483854309a2)) (q (w 0x15541e78ae71272 0x4d446a89231282 0x3e2418c90a10c8a 0x2d9438b4ed3851a) (w 0x1f943cb880b158e 0x894116821b0c8a 0xa347c48ed3040e 0x29b46bb8a5b016e))) (q (q (w 0x241c26887f29da7 0x191432981350a92 0x3a02771d0a1079e 0x19143cb880b025e) (w 0x1ef2740c22d0436 0x3b4c7c48e811dc6 0xa345368d7714b6 0x152452b4e819afe)) (q (w 0x195432883cf120e 0x15d43de90a10c8a 0x4d428384d11f12 0x35dc52d8e810a1a) (w 0x39ea2bac28d14da 0x91a328c3c307da 0x9fc5fc47bd814e 0xfa41f681a71e86)))) (q (q (q (w 0xd5c15e8e5b078a 0x35de28084aa94db 0x3a0604f847b0a82 0x39ea551c23b1545) (w 0x3ff2328c6510572 0x1fec10787d70322 0xa347c44d379a6e 0x81404d8c049cf7)) (q (w 0xe9c66c4c058282 0x19143e087971016 0x1d40818f5c99b3 0x38240a7857707de) (w 0x1c0c74086a50e72 0x12cc4c788f50dfe 0x19143e0880b074e 0x296a081c11d19b2))) (q (q (w 0x30140818ed38fea 0x40e73d8575016e 0x40c602ccc71c45 0x1914704880a8207) (w 0x4743fa8fca9c47 0x67c0ca81a71c46 0x91a081c103180a 0x7fc04d806718c2)) (q (w 0x278c2214c05840a 0x39fc0814c618896 0x1ed41f78ee48207 0x8941158e2b0f46) (w 0x15d41468103040e 0xf1c53541039cf6 0x1ed61e283c1054a 0x40e76981350205)))))) (q (q (q (q (q (w 0xf0c1e0835504a5 0x3b4e0978fd69c47 0x3b8e0cd818d0e7d 0x35fa36bc6d7081d) (w 0x25844c741038206 0x1f0448383a712da 0x3b9685086451f0e 0x33643228e810f65)) (q (w 0xa340a08f891dca 0x4d408e8103016e 0x1ebe3d7820499b3 0x47c2bb86891f15) (w 0x1c0c39c84b90a26 0x241c1d38121131e 0x235449187c11016 0x2dc77286451072))) (q (q (w 0x2efc7d74513809e 0x3b9606a8765008e 0x260c04f823b00ea 0x23d4776c9250026) (w 0xc645dc87e50966 0x3e0c3774efd816e 0x14b451989390e5a 0x227c2b98eed0bee)) (q (w 0x141c26184b311ea 0x241c0c28efd0a1a 0x144c322889f1016 0x2dc1468f890632) (w 0x15d40818cd90f5e 0x158c5198a088ddf 0x11ec3d947af8a86 0x3bb618c87af0a7a)))) (q (q (q (w 0x14242648c610f65 0x2494776850d0a0e 0x33643778f890c8a 0x40c05b8575051a) (w 0x27c77246ef8026 0x337c66cc0750026 0x38ac3fd820f0fae 0x22dc25f878b159e)) (q (w 0x2b3c3be4cdf840e 0x336468a4ee59c2e 0x38ac4d287cd1012 0x8b410d822b1dca) (w 0x337e1038cdf044a 0x2b3c68ace2f0f61 0x1bba717c2071c2e 0x1bbe2ba828d19be))) (q (q (w 0x58a505c1351415 0x2fd266fc10f0476 0x3f2c09d8e1b06b2 0x3f2c2868bfa97eb) (w 0x241c5fa87e51772 0x296a5fac89f0632 0xc643d7853b09ae 0x143450589649dcb)) (q (w 0x191438b8bf51dca 0x39ec37781030aea 0x3b4c0ff4a0b816e 0x37425fac7a90e1e) (w 0x86c1158bf50fa2 0x1bbc73d8a0b040e 0x4bc10f87b08ddf 0x81c0c582030fae))))) (q (q (q (q (w 0x3fe43fd4a0b80ca 0x110c17480ce9cf7 0x36406a8765177e 0x23d411d84ab0896) (w 0x3f2c27c84b31306 0x2ee43f2818b0a26 0x1b40098319120e 0x227c492806500be)) (q (w 0xa343778f890c8a 0x13e60818575016e 0x1ebc29b84d11f95 0x1914036831909f2) (w 0xa3408186ef1f12 0x241a27cc575016e 0x1db472583b51826 0xe4c65c82ab0682))) (q (q (w 0x130c2fb87691272 0x12cc2b9850711ea 0x13e42868965026a 0x5bc05b8645113e) (w 0x40e00781030dde 0x1c5c27cc0fb1661 0x40e08186ef0c8a 0x1e8a0cec19d1ac5)) (q (w 0x3744289c18b025e 0x15cc1018f868ae7 0x8ac10d8225040e 0x1941468f890206) (w 0x6243f245738dde 0x15d611286450e2e 0x14bc29684df08d9 0x15cc2ba8f8688db)))) (q (q (q (w 0x1bbc7c481030436 0x8ec66c4103851a 0x40e0818d7e8ae7 0x115a2bac0ad1355) (w 0x131c09284db028e 0x1a2400287230d42 0x25b44ce801f01d6 0x2c4439e84c30d7e)) (q (w 0x2e4200fc1850aee 0x150c2b187c11466 0x1344760853b026a 0x19146da4125924a) (w 0x132c30f41038206 0x1a8611d81da89b7 0x1f32377ccd31f6d 0x1db673d82250436))) (q (q (w 0x1ebe457821b1001 0x202a598c5630a75 0x19145dcc8b90436 0x2fd61158bf49827) (w 0x22ec4588e27115d 0x59c534816299b3 0x36d610d870e94d3 0x37463b68d370322)) (q (w 0x35fa6dacdb51045 0x11c06a41038206 0x39ee1e68b909aff 0x1bc28084ab0199) (w 0x1ed41e28af30112 0x1fd458e83570ed2 0x2534436831914b6 0x3346638754819b)))))))) (q (q (q (q (q (q (q (w 0x1ed62fb88fc819b 0x15544a38ed38966 0x3b9649888e512aa 0xeca776c47b12b9) (w 0x23f437685f71f72 0x5ec20784b30df6 0x229c4368319079a 0x26365b2898c9dfb)) (q (w 0x14bc2cc8cc50e5d 0x112c25584630e92 0x45c0f18543177e 0x1e7c04480750ae6) (w 0x2f545eb8ee11d62 0x24cc3b489471f72 0x21b418c893f11ce 0x296c00788c1129a))) (q (q (w 0x204c2fb88a7030a 0x3b9477e87ed131a 0x21b414688c1114e 0x3c4c4b74573929a) (w 0x103c37d86b50dda 0x12cc47e8573078e 0xc644c68813030a 0x3bf43f6886d114e)) (q (w 0xa3446080cd121e 0x2ab2066c103129a 0x253452d80cd1dda 0x383452d40cd8206) (w 0x40c06687550ae7 0x26367e7840c819b 0x47439e86bf12dd 0x2394424801f0aee)))) (q (q (q (w 0x3316409890f114e 0x25344ae85fb0199 0xd6460d40cd8206 0x21b43828ec692bb) (w 0x37b42968a6d0e5e 0x2c545798b090986 0x396c1e383571266 0x306c76987689837)) (q (w 0x1fb4487854b14b6 0x23040cf8195034e 0x5bc081894d051a 0x23f260dc0cd00d6) (w 0x3bf4776c4b30bf6 0xa34460818b0fda 0x289c5ab8b5c9dfb 0x47c4b786b713ae))) (q (q (w 0x1f2428787110d12 0x12842f387650476 0x12ac2258bbf0886 0x239442484b9097a) (w 0x253447389331262 0x204c48788a71182 0x2543cf88fd10da 0x3ac475d84b317aa)) (q (w 0x21b47dc83191dca 0x296c032805f00da 0x33140d688130ed2 0x243c32489471dfa) (w 0x33449f816f114e 0x230460d804f129a 0x3bb41bf8103051a 0x25347698103129a))))) (q (q (q (q (w 0xf244c441ad8206 0x3e0c25e82f50796 0xc6435d868f0dba 0x262642182f48f93) (w 0xd045ae86f10dba 0x25bc08e83190726 0x3ee418c8eb10f92 0x24c4472884910da)) (q (w 0x1514453816f127e 0x1fb40c588130a8e 0x243c0d689470a96 0xa3446080cd1836) (w 0x25347768103129a 0x40c4a68ed30206 0x16cc18c8a70835b 0x229c3f683cd10da))) (q (q (w 0x4d439c90848b67 0xec462086f30bf6 0x25ac1a085430abe 0x296c2688c9f1bea) (w 0x253449987690b66 0x229c3f683cd1026 0x65c3d3828d1182 0x40c60d81ad0342)) (q (w 0x1d520d6c0cd02de 0x33408181ad09f2 0x382c5b28754819b 0x86c3f6879f1026) (w 0x3341038225045a 0x33614681031182 0x3812081c22f1c2d 0x6b626c843909d2)))) (q (q (q (w 0x50405787f5192e 0x13a67c3800f1356 0x38222d9c23b01b1 0x47409a864512ca) (w 0x2d541e083ef0fea 0x13a62748a5b06ae 0xb7c2fa85f1058d 0x296c1ab83c1078a)) (q (w 0x3262274c4e9019a 0x17cc47a41ad835a 0xdfc0a08f87049a 0xf3c32947a78c1a) (w 0x37f24b5c5490f93 0x316c40587e516ca 0x326447a84c3049a 0x3341bf87a70be6))) (q (q (w 0x152c76e496f8c1a 0x40c3f28a3315a6 0x23d4233824d1016 0xaac4b785f312ca) (w 0x428432288b91272 0x334146837f016e 0x17d452d860d09d2 0x37cc39e44e9819a)) (q (w 0x13a200fc577003e 0x1bba274c0cd0be2 0x26a42748a5b1c1a 0x25965778e2289d3) (w 0x11424b7c25502d1 0x2d545a04a7188b6 0x13a48598a5a95df 0x135c3b98ed69683)))))) (q (q (q (q (q (w 0x135e1ab8aef0782 0x191445c87c91281 0x296c26b87c9a142 0xa345a0854309d2) (w 0x17c473e81689683 0x22e20b4c35715a2 0x3340b48645024a 0xa342748a5b1682)) (q (w 0x2a5a092c0cd0bea 0x67226bcaef09ae 0x38e4305419d8342 0x3d0c25084430b5a) (w 0x37b453683ed0cde 0x65472d8b090ee6 0x1b402f806b033e 0x10ac07e85910dde))) (q (q (w 0xd5c5798b151096 0x1da452d8125019a 0x119c261900889d3 0xd0447a8c99076a) (w 0x1e9c15583930be6 0x33485086451272 0x26a405b812502de 0x241a274c4e914b6)) (q (w 0x16b632287c91fb2 0x13a606685f509d1 0x1e9e07d80fd0c41 0x47409a8e7f1cdd) (w 0x37d42a1855f1882 0x95403681970a6e 0x327c0ce8af3147a 0x1e9c0b78cd309a2)))) (q (q (q (w 0x49452d876909d2 0x1df2092c0cd0be2 0x2b3c274c22d0456 0x28f61038e2f025e) (w 0x2a5e4068dad1001 0x7fc51e8bf51045 0x1f4610381e70fa2 0x34dc0cf82251dc5)) (q (w 0x8941158512947b 0x81c0328a0b0406 0x1db40ca8dd08a27 0xa343e88c129417) (w 0x2b1c37747d1824a 0x144e103828d0a26 0x144c1468c130249 0x1cfa092c1250fa2))) (q (q (w 0x1da45b54513844a 0x14ec2a0856308fe 0x1f5c111878a8fa3 0x86c45b4b099fa6) (w 0x12240664b419012 0x26c4d54489824a 0x122609287550912 0x12262448b8514b5)) (q (w 0x2d566b480671355 0x3d020b4c16909ad 0x401c3f644d7823a 0xf042f983ef11fa) (w 0x2bbc58e8357128e 0xd9c6314aef8eaa 0x2d7429882d30622 0x3ee423389a30766))))) (q (q (q (q (w 0x229c0c28931128e 0x23421b3c86d0132 0x17c41b34b5788c6 0x1aec4eb8a270dba) (w 0x17cc47e8f190d6e 0xdfc4878aef114e 0x1224409821b019a 0x494436828d1182)) (q (w 0x23421b3ca5b0c1a 0x264c3f6859b02ea 0x23f457080990fa2 0x11ec08e87691f72) (w 0x2ab4760846308fe 0x24fc436893309a2 0x296c1b38169114e 0x1224409821b019a))) (q (q (w 0x4943aa828d1182 0xd9e2fa80cc82d3 0x3b020b4c57302d2 0x2e1c1d844898276) (w 0x36ca3e8c6f30ae7 0x136455d486d8682 0x12aa577c009195a 0x68459b4bf5815e)) (q (w 0x316e15e83c49837 0x136a631c5af0cbd 0xe9c2d044db8c5e 0x18be23a85368b43) (w 0x331621584270a05 0xeca64dc13b1935 0xc644f24cd38d22 0x18bc57e49e5931e)))) (q (q (q (w 0x34de18c86008c5f 0x374c1ab819f1409 0x16de2db82f4940b 0x2e7a6e8ce490cb9) (w 0x4e436a4b9f827e 0x1e6c11387c48dab 0x37ce0968a849ba7 0x37d60cd819f0e75)) (q (w 0x382649588df0885 0x10b421580171929 0x38be16082529c47 0x22143e986f5110d) (w 0x36b448846f5911a 0x21c2724c94911fe 0x29dc1d94e6f9f02 0x1c8414986c494ef))) (q (q (w 0x302462482cd0b12 0x103433484df098e 0xc401685088e43 0x3aee32389469cff) (w 0x1ca4769c1850a59 0x33e2776c96d1dcb 0x14ac39787051812 0x35bc48c4efd88ce)) (q (w 0x3c2673f84509e0b 0x3c360a089ab0a12 0xe1a77ecefd1e09 0x23dc45788790556) (w 0x23b475f878e9e0b 0x3afe477880111ee 0x2012788c2ab1d61 0x3abe84487bb1d5e))))))) (q (q (q (q (q (q (w 0x3c4e442864d1271 0x23ba75dcebb1109 0x86c45d47af8f5e 0x86c4584f1f9232) (w 0x1cec25988349e4b 0x22bc116878e9e53 0x8b44584f2d91de 0x8b43cc4f2f8f22)) (q (w 0x3d0e07486e29e6f 0xf3c5b389db1551 0x240448c8e97100a 0x1f427aec8b31236) (w 0x3e2608e8f718e5a 0x372667a821b1b91 0x1eba792cf251005 0x12cc4a74f8b9b92))) (q (q (w 0x1ec410487fa9f27 0x84c3d14fa78fae 0x5ec1ea8edc9f8b 0x33e27e9c4671f9f) (w 0x22c27ebd0470456 0x147c3e54ca99952 0x17641d283a312aa 0x104472483ad0b7e)) (q (w 0xf2438289d10ef6 0x282439e87330796 0x21344a4850d0aee 0x39265738cf48bb3) (w 0x24a426f85d31799 0x102c33582931082 0xf3c6248c071552 0x2aa42e6883a8ba7)))) (q (q (q (w 0x14ac72485d3117a 0x1cf43828dad08ce 0x1dc4399877b13a2 0x40f22e9c5770e6a) (w 0x3c1c3fd483b8966 0x274460488b11176 0x15dc39e87330e0a 0x2d9c4b587fa979b)) (q (w 0x1ccc4e884670ba6 0x3ac3904e498aee 0x25b476983cf0766 0x203441e88bb030a) (w 0x1a444e887711c92 0x1ccc39a87050d7e 0x352c6e485770e7a 0x20f61e384168e43))) (q (q (w 0x15dc39a8771213a 0x14342a1905f1b93 0xcd406e4e498ada 0x429c61b8e89008a) (w 0x86410a878f0f6e 0x15b44008e49040e 0x39262778569093e 0x3c1e4858f07101d)) (q (w 0x27ba7ecc4b31131 0x191449c4fe18c8e 0x17d405b4fe3928e 0x3fe61558fd29fe3) (w 0x3ff615583cf1e95 0x258e764812312c5 0x9724f4c9e9142d 0x1edc3c78b91062e))))) (q (q (q (q (w 0x2314478822f0462 0x25ac12e4a17879e 0x36473f882c84bb 0x15a424f8adb16ca) (w 0x1b542b68ccd108e 0x10e42b44adb8616 0x2b6c12e4b91886e 0x17fc3068543142e)) (q (w 0x231447888ef0ada 0x285e2fa80b711da 0x3cb44338adb1e09 0x17d405b8a17040e) (w 0x3d8a50bc8af0daa 0x3d2a56dcefd062e 0x24243c88ec98556 0x2d2478684c315b6))) (q (q (w 0x15b42a181c30462 0x17d405b8a171722 0x2c042954efd879e 0x119c1558db30b82) (w 0x2c063bd89d10dda 0x2c0448c88d904b9 0x1bf43b886690b12 0xf3c3068c090df6)) (q (w 0x2ddc73f80bc9e0b 0x2dc56d81410406 0x39fc0988e0495b7 0x182c56d80d918da) (w 0x2dc2ff8f050616 0x31d44184adb8bea 0x3d2c3c88b65194e 0x127c56d89090556)))) (q (q (q (w 0x2d242b484c3093a 0x150c77e8ccd108e 0x285c36a8b910ada 0x20c61e785f5016e) (w 0x268256dcf371231 0x3c343118ca78cba 0x3b743b7816f0cd2 0x381623382ab1602)) (q (w 0x2d943e18d3b0ecd 0x381448c8adb0456 0x1b545c8856d0a86 0xf3c2fa80b7142e) (w 0xc2c1c34adb9062 0xe1c78480d8870f 0x13ac43d8569093e 0x4c45de88670a12))) (q (q (w 0x24246548f2f0556 0x20c41038adb1202 0x17d405b86d51722 0x8c44338cf8870f) (w 0x1b542b684b50f16 0xe1e50b83871166 0x13a43dd82270f25 0xe1e2f8838689d3)) (q (w 0x1b5470e89cb1a81 0x31b2418c2331456 0x3b1430581cd138a 0x10fc24f88310676) (w 0x17b43b488470ad2 0xe1c1198a2b0be2 0x19344a043878ada 0x8c443385ed911a)))))) (q (q (q (q (q (w 0x248436a856d1bf6 0x3e0c4ce4387870e 0x3b4c397872d0d7e 0x1a447854831830a) (w 0x1bec3978a17980e 0x1934188830d0a56 0x97423382ab1602 0x1ff4400880d1016)) (q (w 0x130c4188805100e 0x150c2fa8b49016e 0xe1c5c885ff0c1a 0xda44dc425d879e) (w 0x12bc270876306de 0x1cf43bc85770cd2 0x1c1450b4369879e 0xc44186864d06d2))) (q (q (w 0x2dc155809914d6 0x211c2b4848b0bea 0x23b43298769120e 0x232448188031212) (w 0x150c1e7825d1202 0x3fc212ec3870c1a 0x1cbc35f83699e32 0x13860c2836f9b5a)) (q (w 0x22c445787fb1176 0x9761c3854304ba 0x14240b5802b08a1 0x20146898e2b026a) (w 0x6140794653840e 0x17d405b86531e3e 0x1ebc5c88543079e 0x1292079c38704ba)))) (q (q (q (w 0x2dc68b87490b2e 0x1cac38d85f51172 0x22ec0c284671b5a 0x1ebc2a180f30ff6) (w 0x2402079c38704ba 0xe1c12e80f31e4a 0x1bf437689e881e7 0x13d432e425d8df6)) (q (w 0x3ce2f880f28ca7 0x286c74c8f891b59 0x3b4a4f4c1851232 0x344a42ac18510aa) (w 0x20142fa80b706ee 0x3c6250bc0f3070e 0x1e1a394cdad0e52 0x2baa56dcc6b179e))) (q (q (w 0xa344d04bcf817e 0x23bc1b789189953 0x2da1b7c1850a86 0xc2c19d832d1d7e) (w 0x19341bb8878865b 0x350647a85f5016e 0x130c702cee51e31 0x3afe2fa8b49016e)) (q (w 0x2e442a1836f1a82 0x272c60c8d4e86df 0x193475a4d41882e 0x2b6c564861d0c5a) (w 0x28ac05b84d506ee 0x8642fa8b491396 0x1da41b782071a82 0x15b41d58a171952))))) (q (q (q (q (w 0x28721b7c0f31722 0x2fc05b8aeb03a6 0x3cc7b789a10ada 0xdbe2f8836e942f) (w 0x2b6c3268bdd0f2d 0x3a9a56dc9cb179e 0x2bae4e58a2b18ce 0x24125eec64d10f5)) (q (w 0x197c05b8da70b56 0x35c26a0c0bf1832 0x35045ee4d4f97be 0xdbc4808907142e) (w 0x3afa079c56d01e6 0x2e442a188c30436 0xe1c40a88ff1242 0x37ea1b7c0f31222))) (q (q (w 0x3cc490836f17be 0xf3c84e40f38ada 0x214c334436f915e 0xf3c7fb43878762) (w 0x2744348876f070e 0x3e1c0c28ed30e5e 0x286c259904490a7 0x11440e18c74942f)) (q (w 0x2f760a085091e1a 0x341a63acd4d1201 0x247a683d0590c8a 0x41646838d419e9e) (w 0x1e5c36a88669ae3 0x16b411682071772 0x268432289171172 0x16b6079895f0756)))) (q (q (q (w 0x16b275fc4d506b9 0x85484245ad9952 0x3b9647788010f6e 0x13da77ecd331179) (w 0x348a27bc62d138a 0x27162a184c31da6 0x1dba672c3cf19c9 0x1c7a784caa91602)) (q (w 0x3c7e26e84ad095e 0x36b2797c3cf19f1 0x302279bc5cd1ff6 0x28e610382311472) (w 0x17e427b82df0585 0x8c451c8efc8587 0x3c4c2e485f90586 0x14b4295816f08ce))) (q (q (w 0x1de43b7870513a2 0x150c31186150cd2 0x3cc32e84c30756 0x127c24e86d50b5a) (w 0x2d242758569092e 0x15b45c88bdd19ce 0x2e442b68bdd1e5e 0x59c0eb80d889ef)) (q (w 0x5243c787b70476 0x12fc1858089023a 0x30244cf896d0aee 0x97435b8735180e) (w 0x1ebc1e781851efa 0x23bc47c88af1002 0x27145a441d78a86 0x188c334876f13a2))))))))) (q (q (q (q (q (q (q (q (w 0x13dc2b681d71722 0x16b432e854301e6 0x2aa44ed8dac938b 0x75c67289c493b7) (w 0x75e079856d09ee 0x119c78982c30b91 0x14b42958ce702de 0x130c1d5854313a2)) (q (w 0x20f433442c38c2a 0x127424f82c30ede 0x2d24311856910a2 0x8cc32e865317ba) (w 0x150c36a856d1722 0xb0e2d681d70c4e 0x1ada27bccd30ef1 0x2e3430e49c5a072))) (q (q (w 0x1d2439785790d22 0x15e60c284671b5a 0x2de43328d890f35 0x1cbc4e886bf0ede) (w 0x2a1c69181851da6 0x3b4a3a4c207047e 0x28e64008fdd1ff6 0x1a443b7883d070d)) (q (w 0x614769872f13a2 0x1d263a48a391a46 0x28e6477837719cd 0x201432683770fed) (w 0x81c7028b8d9016 0x2f9420c4bdd9472 0x26439783c70dc2 0x2f745c68ed310aa)))) (q (q (q (w 0xa942fc80b71472 0x130c30a87490b92 0x1d2632e86231692 0x197a51ccac30835) (w 0x125c3a44ac38b62 0x2e443298443093a 0x3cc2a182c30ada 0x31d42d681d70c4e)) (q (w 0x17e405b41d781e6 0x16b625988ec8587 0x2da313c4b31241 0x189c4a747499aca) (w 0x3ce0eb88ff01e6 0x75e67f8c37109d 0xb0a313c20d1f89 0x11dc4994b8d8632))) (q (q (w 0x1c863908f5c88ef 0x204c7be821b165d 0x2702499c8c1123e 0x22bc3db836f0456) (w 0x181448d436f91de 0x246c78489188c0b 0x2f766a589009383 0x276c11880a711a5)) (q (w 0x234e48d8d911232 0x2dc1da83cf1ef5 0x1dbc0598341070e 0x27447db83930d22) (w 0x62c29689a10e5e 0x8bc0ff820302de 0x1da44294be58ed2 0x13f426a8a0317ca))))) (q (q (q (q (w 0x14943b48b6b0986 0x1ebc7be8b2e90a7 0x8b43cb4b2f9002 0x19141018e0b1ace) (w 0x33d41d589a10f92 0x4c42f88d411eda 0x13bc2928543045e 0x304c1d587c897cb)) (q (w 0x41645f289331eda 0x214c501850d0a86 0x13bc5c8856d0a86 0x1a4443647c981e6) (w 0x188c39e80b70c3a 0x214e5d085770bea 0xdbc436c3cf0456 0x23bc45787b711ee))) (q (q (w 0x14ac4ea8db286df 0x186c30e84c30682 0x2c043b786690c46 0x22cc48c83cf08ce) (w 0x2d3c6b389aa9267 0x5bc2bb84e91fae 0x2c041558edd0e66 0x8c46364be588ce)) (q (w 0xc2c18b860b0f32 0x2f943e1822b1e0a 0x1da449985ff079e 0x8a4433878a97cb) (w 0x42d426189d3040e 0x19344398141169e 0x1ec445d88b908ce 0x17d405b893317ca)))) (q (q (q (w 0x2da5f2c76906de 0x22cc49983cf11a6 0x3c4c0a08e0e91a7 0x193c5d085d30c46) (w 0x2d3c43345d3879e 0x81c2748fd71827 0x18342a185d319a7 0x33d43b4851f0a1a)) (q (w 0x12742b68be511a6 0xdbc2778569093e 0x14343e4851f0ed2 0x2f722e9c54301e6) (w 0x22c4480890910da 0x150c1b785d30f72 0x3cc3e4851f0a1a 0x2cbc457436f8ed2))) (q (q (w 0x3fc22e9c8ef11da 0x2eec406486d9266 0x2dc30d8f190986 0x274430585f50cae) (w 0x1cf4399830b0d7e 0x21b47158577179a 0x21b62a1850d0ba6 0x242479283cf10a5)) (q (w 0x1c8443688b11202 0x150c3b4836f0ba6 0x15a424e850d0c1a 0x3cc3e4851f09de) (w 0xa9430c85c886df 0x3c2c0a090b50726 0xe6c1d182d710f2 0x1a443b88bc30cd6)))))) (q (q (q (q (q (w 0x282439e87350e0a 0x1edc1e7822b0aee 0x183447788f1115e 0x288430c89988e43) (w 0x5bc1028089192e 0x302443e825d0282 0xf3c48b83190c9a 0x8146b387928c33)) (q (w 0x5045a7816f1e96 0x172443e825d054a 0xc6430c864d1812 0xf3c48b85f9016e) (w 0x214e70588668c33 0x81c274864d10fa 0x245c2f8891b0c32 0x143428f87211166))) (q (q (w 0xe0478546198a86 0x2e342eb4381875e 0xa4c16b83810496 0x1dc46038c490cd6) (w 0x1cd42c487050d22 0x15dc5048ba10e7a 0x20ea16bc3cf0b6a 0x14342a182d70be2)) (q (w 0x70c10143818a3e 0x33d22ebc1411356 0x183430c83810be2 0x147c390848b0ada) (w 0x1f241b785430a1a 0x13bc2b4849d092e 0xc64485438181e6 0x28242fc85f1016e)))) (q (q (q (w 0x22c4480822b079e 0x14342a183810f72 0xdbc07987c90a3e 0x17c45c6891a8703) (w 0x614109825d1812 0x22cc40287bb079e 0x97628f85431202 0x150c286848b05ad)) (q (w 0x186678c82c285af 0x1afc16b88b10ff6 0x97471585770e7a 0x147c1b783810ba6) (w 0x143430685430f92 0x97607984ef0ad2 0x2bac477883d1381 0x27c46de8ea685af))) (q (q (w 0x8cc70e82d7016e 0x81c11f8f7885af 0x1da41c383c7082e 0x274435f86910ede) (w 0x20140c28b670e5e 0x2464233854305ae 0xb5e2b6890111de 0x3a221b7cca904b9)) (q (w 0x387411989cb1456 0x41f48538e888703 0xe046e482290f1e 0xe0670e82330f6e) (w 0x28ac5e78e9f1d69 0x41f401243879396 0x962598a731636 0x8cc70e8381070e))))) (q (q (q (q (w 0x39221c0c49f0a86 0x3c0c1e38415065a 0x15dc39e87350d22 0x150c3db8801042a) (w 0x26746d0432d8a1a 0x15dc671873d0d7e 0x2f7c2fa8eaf016e 0x12cc67745d38a86)) (q (w 0x3f940e98e468e43 0x2d442598da71902 0x1c8402480b70ed6 0x14341c0832d0ba6) (w 0x13bc2b48b910ada 0x352a196c51f05ae 0xe061198e1d070e 0x2dc32683772081))) (q (q (w 0x1afc6a585f5120e 0x200c10a85770e7a 0xcb447687b90702 0x150c16b836f0a3e) (w 0x3cc2b6850d0756 0x8fc64e42d784ba 0x3a9c83e8c9c865b 0x246c1968c6715aa)) (q (w 0x15b416b88ef0be2 0x429c75a436f84ba 0xe063cb8e1d20fa 0x8cc28f802519cd) (w 0x17c405b83771c3a 0x12416145d38bf2 0x339c2f887208f93 0x127c2e987c9107b)))) (q (q (q (w 0x2e442b48ca906de 0xb5c07984ef0ada 0x3c1c4a1425d84ba 0x240478c880485af) (w 0x174e3908ce686df 0x1c8610d8b0f16cd 0x182a433c25d0fc5 0x1da4185861b0cae)) (q (w 0x14ac26185ff0bb2 0x244447f894908ce 0x8ac2bb873313a2 0x150c286851f0f96) (w 0x3e4a2ecc8ff1f26 0x219c2ec88ff0be2 0x15a4245849d1186 0x974079892109de))) (q (q (w 0x38741c38f928bb3 0x2c3a1c3c8ff0466 0xe1c40a8b67042a 0x24444a484670a86) (w 0x147c3e5850d11fe 0x21b6326888c870f 0x8cc70e85f10049 0x21b2012c8ff1242)) (q (w 0x127c49080250f92 0x219c28f83871282 0x2e4449085690bb2 0x3cc277825d0ada) (w 0xe9c1558a76804b 0x1edc47b83cd043a 0x22bc47e8f750fba 0x141c0a08c9481e7))))))) (q (q (q (q (q (q (w 0x2ae433a425d8daa 0x19143f643878c16 0x1f442ecca33079a 0x3fc233ac9a10756) (w 0x3c6440640f381e6 0x251a3e4cead1b5a 0x4322890f1b5a 0x275c5138a9d0dba)) (q (w 0x26474886b70d76 0xdfc2fa8e8f016e 0x19d2000c9a11f0e 0x14b4776872d023a) (w 0x219e226899a8ceb 0x3f1c7b58df71d75 0x8947b5486d93a2 0x1422469ca1b1432))) (q (q (w 0x3c340a081b11f82 0x15ac21b89339342 0xeac36a876917aa 0x14240448b949333) (w 0x3f8c0a085d708ce 0x416450185431342 0x26643b4825d0986 0x1f4212ec3ab004a)) (q (w 0xf3476e4999879a 0x3a5c15589c182f6 0x1f724f8c9190fc2 0x23bc50cc8ed1de2) (w 0x141c26188309437 0x27b42fa8135016e 0x20043d783cd01e6 0x3fc2079c8af0fba)))) (q (q (q (w 0x43b688b313e2 0x18342a18a0301e6 0xf344f4400184ba 0x3ce45987e1100a) (w 0x1f9c4a38e7b0f85 0x421439989d11b5a 0xf3432a840c8f5f 0x1c1425987e9129a)) (q (w 0x130c2968b110e5e 0x33d43d781350a0e 0x3ce7568a1701e6 0x22cc3f0820d1009) (w 0x3cc82c46558eda 0x150c0008c750caa 0x3dc310400184ba 0x1ca2079c507192a))) (q (q (w 0x2dc7c38fe3030a 0x97482c85430bea 0x5940e481688e53 0x2efc2848047089a) (w 0x38ac4d08b41026a 0x1ca410389a51ede 0x280c000825d004a 0x3fdc10d8f6e8003)) (q (w 0x46b841c99f0e 0x43c09581648003 0x17661d585d884bb 0x24ca394c437187d) (w 0x1ca41d587af8daa 0x3fdc33a8f868f87 0x17c46a546759d5a 0x130c3e1867511da))))) (q (q (q (q (w 0x42a187291692 0x39fc06646759ede 0x1f0e4d085d70be2 0x332418c143138d) (w 0x11dc5df88310be2 0x401286751342 0x1ca43d746759ede 0x3dbc1d586750eda)) (q (w 0x3e2c0008f6f0f86 0x433a8f6f0be2 0x13a468a88b28003 0x1db62598ce68ceb) (w 0x601289870001 0x1a4480582ab0769 0x3ab4296872f0d7e 0xaac3ae47af8756))) (q (q (w 0x352475f861a8ebb 0x32a400047c38ed2 0x24ce75683b08003 0x601289870001) (w 0x22ba4e3c9f11165 0x21b439949e99fce 0x21b646989ed0aee 0x130c6df820713a5)) (q (w 0x1dfc82c8b4f08ce 0x7a3bfcccd1fc6 0x14bc4158e9100b2 0x1afc4e887c9152e) (w 0x2c4439e87330846 0x1dfc32a8ead0aee 0x271c436837f026a 0x1494286860d0a86)))) (q (q (q (w 0x17d405b84ef0e52 0x17c450183ab0002 0x130c66989d28eff 0x416464b897908ce) (w 0x33347f184771fee 0x14342a181410bae 0x16439045d78ace 0x22bc400801f133a)) (q (w 0x1afc30688c51056 0x1afc83585770e7a 0x25e471585770e7a 0x2dc2b3850d0a86) (w 0x17d44d085d706fe 0x249c2bc8808803f 0x175c00f859111e6 0x3dbc2fa80b71342))) (q (q (w 0x1dfc00080250a86 0x22f200fc5f11406 0x12cc82c4059932a 0x32a400f8d708af3) (w 0xd043b48a1e803f 0x36b439786910762 0x23bc48c87e102f6 0x91406e87ae8baf)) (q (w 0xe5c15d89ad0caa 0x16ac17285f5016e 0x13541c383ff06ba 0xd041ba84c309fa) (w 0x150c3b48a1f0c36 0x32f428d851f0756 0x127c24e80250c52 0x400f84ef0ad6)))))) (q (q (q (q (q (w 0x2c047ba83b2870f 0xaac39e87330d22 0x15dc41d89e88eff 0x14ac7e88a1a8f5f) (w 0x1da430d84c310de 0xe1c3d7873313a2 0xf1c2eb851f0a1a 0x7c31484ef197a)) (q (w 0xe1e2a180250002 0x23dc849877f0aed 0x20260bd8d508f93 0x1dfe399877f0fce) (w 0x1dfc3e490970aed 0x1da46d28e0e8eff 0x182480c87c30f93 0x18243bf80b70c52))) (q (q (w 0xeac2a185d7070e 0x32f41e3851f0a1a 0x7c012862909de 0xaec80743878002) (w 0xeac2d585f5016e 0xe6c43d8ddf0d7e 0x15dc39e87051786 0x150c28687df043e)) (q (w 0x13bc65e83c71202 0x147c3dc80250c52 0xaee4588001003e 0x2f0c1cd887b0f92) (w 0x22c42bb873d0e0a 0x32f41e3850d0a86 0x87c012862909de 0x240428f87b90fbe)))) (q (q (q (w 0x175e000801f070e 0x175c3bfc6091a95 0x7c1c388ed1202 0x29245df4387804a) (w 0x7c28d8025070e 0x12c420743878002 0x42408585f11236 0x354437d86ad0376)) (q (w 0x1f84459817b043a 0x233441988ef0f76 0xf1c28f86291226 0x3dd46a887dc8213) (w 0xc641158a088963 0x1e8c3eb87e90baf 0x1ccc2fc80b71012 0x143408485f10f5e))) (q (q (w 0x4261e3851f0c52 0x1ab648d8ced0835 0x289c4998b811da5 0x8241b786b713ae) (w 0x23bc05b86ad100a 0x1eec61885f90fc2 0x3f7a104c6290c12 0x3aca258c4b11012)) (q (w 0x15dc1038eab164a 0xfcc10484b10e66 0x143408486091872 0x4261e3851f0c52) (w 0xaec5048b8d1215 0x87c1e3850d1162 0x240428f87b90fbe 0x32f42b5848b0212))))) (q (q (q (q (w 0x941c3862909de 0x1dfc000801f0a86 0x122c08488ed1202 0x13bc2a1856b197a) (w 0x400f80250c52 0x175c45b4109870e 0x17e41e383f9016e 0x24543df8a011c12)) (q (w 0x4242b38bbf0be2 0x7c28f851b070e 0x94000850d09de 0x10d42b440018a86) (w 0x18a45b4401f8866 0x10d4711861b003e 0x10b4218842b084e 0x2d2a000c3ab0002))) (q (q (w 0x2684012cb1506ae 0x1e9410e87cc8213 0x4282104cfa70c4e 0x32444d042bb8002) (w 0x10c60bb8b70870f 0x2c8a219ca8d0c15 0x2832258c65f0b56 0x3b1a2ebc141140a)) (q (w 0xb6c3c14627939a 0x1dfe6248c4e8d5b 0x1e0e19983391a3d 0x15da3d7c9a71051) (w 0x289c399852b1e3e 0x2e523dfc6b70d6a 0x1f0e28385090986 0x309c035819104a5)))) (q (q (q (w 0x42485047c99cb6 0x1da442380010bea 0x193460988708213 0x227c3b48d3f0462) (w 0x1f7e26189d28f9b 0x21c43e190b50a1a 0x1efc7a0811d1f02 0x405410d909f02fe)) (q (w 0x119c44c87cd0ff2 0x228444d888f016e 0x43068543112a 0xf023dfc5f50ada) (w 0x197430b862305d6 0x14343b785ed1692 0x119c29589d313a2 0x1e1a175cce91e26))) (q (q (w 0x1c1420884b50736 0x33a42bb873d208e 0x195c305830b1e8e 0x2d24310861b0a1a) (w 0x1da463982eb0986 0x32c4050882285d7 0x34e41188b650402 0x150c67382eb1166)) (q (w 0x15a424e843f1722 0x6345298769108e 0xbae08487bf0ada 0xf146498b650ce9) (w 0x7fc1f5813f168a 0xbac10382011912 0x17d40c68a5314fa 0x135a175c56d0f7e)))))))) (q (q (q (q (q (q (w 0x1cbc28687c30d7e 0x344c29589d30132 0x36844d9878689af 0x1cf47a386bf19c6) (w 0x195c2bb90470c16 0x188430d850d0a3e 0x12d426b84c31692 0x33a43b48f1308ce)) (q (w 0x150c05b84d799ce 0x127421f8b9118e6 0x211c08487bf0ad2 0x1f362fa82eb0ed2) (w 0x2ee4689821b19ed 0xbac3e687e799d2 0x307c6d48c2085d7 0xbac3e6c35715e6))) (q (q (w 0x1da408485f50f7e 0xbae0c68a528213 0x17d432687cd10f5 0x42444b89071406) (w 0xaea084c0010ed2 0xe1e08485f5070e 0x1efe44c8bdf1a4d 0x1ddc05b8eaf09ad)) (q (w 0x2e446398b350a86 0x15a45ef849d087e 0x17d43b488470f7e 0x4242b683870002) (w 0x10fc5a38b22887f 0x17d41c387bf07c6 0xe1e084856d0002 0xe1c4768d4f1201)))) (q (q (q (w 0x95a084c56d0212 0x3f6445143878322 0x119c798443f912a 0x64412983be89af) (w 0xb6e16d86ad134e 0x1edc1158be316f5 0x23bc45788f910f2 0xe1e0ca83868d5b)) (q (w 0x248226bc4d70949 0x3b1c4a746058c0a 0x189c55447779186 0x1efe0c68d608c4f) (w 0x33ca3e6c2bd04a5 0x1f341e248098212 0xd5c6b287c9039a 0x20243b48b4f0bfa))) (q (q (w 0x42b68109087e 0x2d2221fc5f90213 0x37b2404c4eb09de 0xf041e283e70b8e) (w 0x171c0e68e5a8783 0x15b440480250782 0x961ab81091722 0xf0627584f51dad)) (q (w 0xaec21f80251341 0x10fe0008e6e804b 0x13d65a486150cb9 0x185608485f119e5) (w 0x22647ea85f10211 0x38bc2e448298002 0x1fd427a8bfb0286 0x396c0e68ad089eb))))) (q (q (q (q (w 0x15b427a8c290b8e 0x15a424b849d1722 0x42401286150782 0x1a9437f40259052) (w 0x7360988b128213 0xf063f482251235 0x13d648f821b1025 0x15a643e821b0fed)) (q (w 0x8e453982391b1d 0x203230ac239150e 0x1ef410248299b56 0x31b46ef47bd83fe) (w 0x1ef41228c3119d6 0x197424f851f09fa 0x2f5430d8cbf0ad6 0x18a421f85f50ed2))) (q (q (w 0x194a3dec0251342 0x16ac6ef44ef89de 0x17f43b48a1f0182 0x13bc65e83e907da) (w 0x2684314843f1492 0x42aa277c7bd004a 0x282467a46538b16 0x1ab43738d911d56)) (q (w 0x2845f746ad8a1a 0x374574809b03ee 0x127c2a182a10d5a 0x17c461885c71bbe) (w 0x15ac1e385f9016e 0xfb42c5865d0a3e 0x1ca44048cbd07d2 0x18a42778c6f087e)))) (q (q (q (w 0x1ab20fbc9a1004a 0x17c46188ddf18da 0x197428f81f7048a 0x32f42b583c7093e) (w 0x17e405b87291012 0x268427786290a86 0x300c4c341f7804a 0x3a84500849d09df)) (q (w 0x18a421f81f707ca 0x3c5a0fbc0251342 0x26840fb83ef1402 0x1bba0fbc025087e) (w 0x309c72d806b1cbe 0x33345a78b150ee6 0xc641d38784887f 0x23f447c87b71dca))) (q (q (w 0x1ac72d456b915e 0x1dcc37785c7984e 0x1da42fe8b151aca 0x7dc15d843f06ae) (w 0x13540948c98887f 0x7dc21f80091c36 0xfbc72f87c8887f 0x1e164b08ec68d5b)) (q (w 0x200447c87bd83da 0xf1c4df482b915e 0x171c18c80991077 0x1bbc459891b100a) (w 0x1fd408e8143019a 0x29f405b8e1b0ad6 0x17e453e86551c62 0x10fc2f883570a86)))))) (q (q (q (w 0xaec35681f70576 0x7dc146802503ee 0x10fe3b48b4e8577 0x186c261875313a5) (w 0x150c3ea82250ed2 0x2284233888f0c52 0xaec44c8895112e 0x13ba2b5c001004a)) (q (w 0x9415d856b0ace 0x3caa277c001113a 0x17c4451865d0632 0x8944048cbd078e) (w 0x150c3ea88990e52 0x2dc000888f0c52 0x9415d84ef0bf2 0x2b8c60c8d1e8ad7))) (q (q (w 0x159c1fe8bbf1806 0x13bc2b5889d0c52 0xff601282bb0002 0xd5c76b8c1f130d) (w 0x1dac6d244ef8c52 0x22641bb80b71c1e 0x18a427783fd0c12 0x401281f70576)) (q (w 0x5c5798fe0804b 0x10b4215800d0026 0x7c30d862911ce 0x94216842b1126) (w 0x20246d840018002 0x260200fc0011692 0x17842218025885a 0x7de4f58b590c52)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,8154442784059470446786),(16,411078048925814595148352666896638757109794),(18,16376553667),(36,869295344000442415),(40,2535548817783202240660741470543901),(41,1117012018358452376),(43,3367548648892260790728930442054176270729756678),(44,8855301932278463569979),(67,76171513983568989845381297),(71,264943046905883796468719206417),(81,788223404620783751),(82,113813010653319),(85,932325396946477102),(91,1425454),(95,1135013221251162159),(96,1026919683100868776),(102,1117024661265236065),(103,71334740848004539675189385),(104,73147797509002763210965142),(112,264946977058585738679398146062),(121,8966135552099978002614),(129,824246153520562329),(130,703177750965524787600633831443),(132,2629913),(136,64383048328715367900954771),(146,1116993321895403617),(147,716156463526002742),(180,1116993323237687393),(184,14508844018487257410519054),(188,9335174031210079281335),(190,117570471193471488694116358),(206,986388934379659398),(212,810742502202245148),(213,981871590655615111),(214,8929206029653954936966),(215,878304192523108507),(228,136352328040481),(230,87421443252366),(235,76169447853639547732762748),(236,121508719665298),(249,1418650926796947470),(251,76473745663681218024734920),(253,5866771764703841624203),(260,864778000343957537),(261,86871888756769),(294,18943669410329915909079727572120764447),(295,16912449651),(296,873790146729820294),(297,873792345753075846),(298,873796743799586950),(299,124804368777350),(300,111234457600773039487164461),(302,7969714102104837218440),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(309,7121163875264222076958),(313,107214464712872),(316,100062000963623),(318,10847144912192706764806),(323,824258249557917830),(324,55012618834602977764950150),(326,16644579511),(328,1621361843598065703),(332,972873188299301014),(344,2150183021712667094620374800023562),(345,10994736881380184383498),(353,1925166),(354,66499000685054627908042886),(355,1053937981860438154),(356,579413066993516285054074077322),(362,25942769225122153478127861994331950864809295323162),(363,7018308004812538888719964559761467),(365,73449401725068867697614982),(373,102815008792729),(377,98968060395688),(382,564557484327561832542917460136),(391,86446239585456102966550550),(393,8929197011461798740118),(406,7121168378311140442191),(415,932333094467510411),(417,11585073225236054728730),(419,36272091640008663909163026),(420,11289920815357093109778),(422,100617462005907),(430,837769598330101906),(431,8929066404873044705419),(432,1089973376486105234),(435,1116993324646973537),(436,86447087842960514755067935),(438,6715331001493094449206),(439,708167594758010030823435526176),(441,517249969341432039186687935647780430217282),(443,106115153797167),(448,869282149793841168),(451,1022419930287661190),(480,1080949679992610849),(517,14020088509750865256508),(535,14794739153262386675778),(536,10551947467966604615705),(537,8892393589807288230022),(543,133606367748243),(548,1468216364308684806),(552,113263121064070),(555,1117009269914534038),(560,1049431081818857606),(565,12175256455500821782538),(566,470970237928200221631537325737655631298570),(571,2031845),(576,9298140900131283918875),(577,981897982156300426),(578,8634062630277010899082),(579,1053962173263995018),(580,8966144560946687983763),(586,68915671624569631903293579),(600,75264524574537829064302766),(605,123314123386402265906036753),(611,1522279351851835410),(619,827016490425324027076103684110),(620,1089990970819895442),(621,139104530112690),(624,596719441095838764395118460959),(625,113261912653878),(627,1139547611030003880),(628,83572547919905),(634,1116979577060073505),(635,1715904447336759322),(636,12282192019),(642,8412661165696778182803),(649,47153494035810483368894497),(656,9187505488733100589209),(657,136905372664009),(682,20771479611373918284407259527203119136),(683,123314123386407213708361757),(690,1121529362753642697),(692,819741997962543137),(694,138553297944732),(695,1094477526070509718),(697,11585379519488806314010),(698,824254949747802251),(700,136353267196001),(701,194621209362531),(702,8412634140800210690201),(703,1982691),(704,12282232991),(705,927821796849270897),(709,124806650757288),(710,133606300934298),(720,299615645646426766219938103321),(723,13282196222757367775272),(726,981897976048525402),(728,131957033337000),(729,6493961063209630810252),(731,91277921253052160548397094),(732,7708172341677700124820318760296474),(738,130305953980587),(739,1094478076094898315),(745,131955221250145),(747,8965959893569145815174),(748,1116978473857425467),(751,123315045737123898500702274),(756,1135039063399415980),(757,7121154864762405003294),(758,16912924796),(759,1135039063399170237),(770,1135039063197065312),(772,139104932995265),(778,1080977173219909791),(780,86446866482031630240448543),(786,9298212957725321977899),(787,309519165923766780676683456544),(789,1121529913046376658),(791,8634067138824709456011),(796,76473598022154291630325941),(797,16644177936),(798,1117027414004105366),(799,8412539555310954938518),(800,1135043461982617780),(808,76472970648196653763477643),(809,76473745663674068514472104),(810,105563720744993),(822,9335174027911947329752),(824,73449401702536025080045706),(826,105563317993505),(830,14351864145614343323654),(831,75263601827462591728287792),(832,14499438098204019736582),(833,1825580289944514897476308764278790),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1445717610041507888),(839,3514655),(840,3547451),(841,37782916774058281973399612),(843,3318025),(844,76169411027718040785748122),(845,3318029),(846,3350797),(847,14462490561363849658374),(848,56825306493165181198278796),(850,3449113),(851,3547417),(852,1288114715712815135),(855,3416349),(856,3514653),(857,3547421),(858,3383583),(862,16712106137),(863,3547423),(864,14499591230488700059682),(865,932341340804661275),(866,14794739135668052885538),(867,3187043),(868,3186983),(869,720663361889706131),(870,3186987),(871,100617260769454),(872,3350823),(873,14647165200672710262850),(874,133605159592083),(875,19647258394225192691089440),(878,3481903),(880,3547439),(881,282280554095039643588122443794),(883,1080969473349263407),(884,3383607),(886,3383611),(887,1116993322700849286),(890,41875550224940676663520618621694238746),(892,80273610948675),(898,3547457),(899,3318091),(900,2028448957264014187361744988487686),(901,14942313105852063088706),(902,80273610948709),(903,711649014735487006),(904,15052993570294320398402),(906,9187564044322335940742),(907,80273610948710),(908,3383631),(909,3481935),(911,34458075586179676921987090),(912,240188176272918688670088126495),(915,13356005721448725102666),(918,3514715),(920,1089951383434608754),(924,3514721),(925,1080944184179867760),(927,702641815480746012),(928,3383655),(930,34156139382775536758947882),(931,32644945066125572801159182),(932,100617260425262),(936,277331515939597768003812868140),(938,1116972981198831736),(941,1139544311555645621),(942,264948790484262719457119920175),(945,297140974714950986839901093940),(946,594269253716565678909459382412),(947,1053922586415644778),(948,1917155),(949,1859759),(950,113261912399969),(952,3416445),(953,136355885326525),(955,792357796324581012256233742368),(957,3383659),(959,528181378281776867204016186337521666637856),(961,8892168412026620747834),(962,10588940040805330313248),(966,76473745663674071132086466),(970,810742502202146832),(979,133605830647955),(980,684627416971264024),(981,851282596369686674),(983,601709588411321238805166506118),(985,113257281798241),(986,136355213410382),(990,279794096136885655473190289430),(991,842269348257308807),(993,65287528696793287098974222),(996,73449401725068868234485894),(998,7158178969948368552070),(999,1418702609883955260),(1000,15791237168294584082458),(1005,11678310537),(1007,63774416067403188022100000),(1009,16913465468),(1011,105565331374113),(1017,115460466196614),(1018,133603213631638),(1035,869298093987979421),(1037,463044586721198944640872071222),(1039,837749804301860922),(1041,864771402066083904),(1042,113261979811987),(1043,8633923006042299809964),(1044,8634058098081557733406),(1045,39881018525342558964644665672843083798),(1046,927821796849270862),(1048,118760746180743),(1050,80273610948704),(1051,1053958323832209555),(1053,57124143269711187126960142),(1054,129206442180705),(1055,1562766664964194318),(1057,12282150951),(1059,133605831188693),(1061,133605831123122),(1063,1135006073687965820),(1064,1026942225236975816),(1065,824246703410618513),(1066,27808651527886044909617183),(1068,1094495120471482569),(1069,139104932790453),(1070,1139544311153000629),(1071,1135041812513890484),(1072,1089990971155439762),(1073,1135044011537268916),(1074,824246703410585742),(1075,1026932878716641415),(1076,932333094467453073),(1128,23879015370781403396653070),(1133,1292583126337929242),(1154,981883686357368922),(1179,842261101920067731),(1195,133605361385670),(1196,783705507583754289),(1197,864786795631353905),(1198,1094498968963309715),(1199,136355549659256),(1200,2629919),(1201,19647258425742143007178777),(1202,58639839069354977142194310),(1203,1058466873409683663),(1204,1292568831210160160),(1205,37783396411922195417620512),(1206,10551947470165694996502),(1207,5132029044302060292531397067882630),(1208,6420237140058287759494),(1209,116009685147786),(1210,1292568830941724704),(1211,837722313356206107),(1212,1026940025743884441),(1213,3383599),(1214,981886980193509403),(1215,986376289995858059),(1217,131951059845217),(1218,1080950781651984414),(1219,139104933011672),(1220,11142657661718971670570),(1221,716158662750707862),(1222,940931148534630622182609690656),(1223,11806425149669892284448),(1224,8855419025868775497821),(1225,14206428078128464511811598),(1227,824246703410520199),(1228,129361814882671981582589978),(1229,1026932878515314823),(1230,10551947470165694996494),(1231,86441775180659589822799886),(1232,2031798),(1233,11142315338119512449038),(1234,105563720646689),(1235,8965991420966902775942),(1236,14630723674),(1237,100615985512590),(1239,109413085282471),(1240,5866771760855215292512),(1241,10551974489564368805902),(1242,1135044011536818345),(1243,19647258443765338347929626),(1244,309514328670813196232205615135),(1245,16712007833),(1246,1139547611231568050),(1247,19647258394216945615552526),(1248,27808651491859996669722653),(1249,87971601784974),(1250,710651029405472784137509625887),(1252,2892097),(1253,132504104542368),(1254,3121473),(1255,87421510336647),(1256,3383643),(1257,29319845736440270149992480),(1258,2842939),(1259,3416379),(1260,2580767),(1261,309519165923766794971609792538),(1262,1134987379708313724),(1263,6862904954082770862138),(1264,1139531664957218976),(1265,1139531116141191322),(1266,34154552733070276633559054),(1267,14765744323),(1271,819735405792378934),(1273,1139516820342284448),(1274,9335079443522806939842),(1275,1121529912374952103),(1276,614054529363309102598229131288),(1277,932333094467485835),(1278,932347937941610635),(1279,14315123807345938333762),(1281,16644784218),(1283,842270997591875723),(1284,29319845722916825407553568),(1285,58035339135439730027274273),(1286,824241204979908742),(1287,842260551895662682),(1288,788217356300238987),(1289,842269348257251467),(1290,1597590),(1292,856720401243413320762238025787),(1294,132504104698031),(1295,1139547611231699122),(1296,19647258394225192422604814),(1297,120407261962387),(1298,2892111),(1299,3416411),(1300,2744607),(1301,1085473624679514269),(1302,1139543209829310624),(1303,990912328639307915),(1304,1134992872366907451),(1305,837755299443515453),(1306,19647110820264355939139598),(1307,927841585306451985),(1308,1121515067424448672),(1309,981870487116439579),(1310,58035339139943329654644769),(1311,14508844000472858901004302),(1312,14295441555),(1313,95668787273862),(1314,837756402579324955),(1315,8633945524040772264110),(1316,2040037),(1317,3481969),(1318,138553096110173),(1319,94905289007684416478355482),(1320,19647110820272602746191886),(1321,87421711761561),(1322,986407079945748630),(1323,37783211921949166198521888),(1324,986403780672577675),(1325,2031858),(1326,133605360787591),(1327,2028404384168011861222355525255174),(1328,2170465435547780508135207559380998),(1329,11142315338119445266446),(1330,53500871165184144330334351),(1331,6235720160275852370055),(1332,50780788071051228687237254),(1333,19647258394225192691040270),(1334,5132051337498636936644635561001099),(1335,986375739971518560),(1336,113263053447302),(1337,131955220938849),(1338,1116976274834137143),(1340,623980117333627604528285425809),(1341,720663362091008139),(1342,133603213631647),(1343,9150422825756194070571),(1344,990912328639144095),(1345,1715904447336824858),(1346,932333094467453063),(1347,131955220938830),(1348,1134992874514653275),(1349,128657693171867),(1350,128103306305670),(1351,131951999713310),(1352,87421308977176),(1353,76472970792326687528386754),(1354,1067478468093370536),(1356,3481963),(1357,5111768931523496732508957430251567),(1358,3416427),(1359,8929061901823508857000),(1360,14698438810),(1361,56825306493165181198278795),(1362,9335151511563212128460),(1363,1080943079768596527),(1364,14020088508102268911676),(1365,118761148981398),(1366,133605361270938),(1367,7084252354570109820987),(1368,14094229639),(1369,8412710712439907877058),(1370,70730204160229228344852615),(1371,1121530463741747368),(1373,115462613680263),(1374,7084387452663326171179),(1375,118761148563591),(1376,16711876713),(1377,1121528263107739816),(1378,100615985520787),(1379,100616052662419),(1380,7121280982050149761170),(1381,123617277192009961460531234),(1382,4612172457219889520669),(1383,720663361889640587),(1384,1094477526070542490),(1385,981870487519322139),(1386,12953428128),(1387,7121262956105425625142),(1388,132504104591520),(1389,76171218835647865559982096),(1390,133605361385622),(1391,104576695564619044209549341),(1392,1094498968963555482),(1394,14094508182),(1395,309514329630174497402702397472),(1396,8154384215269987958920),(1398,981886983817895994),(1399,1089990970483851399),(1400,120410617782426),(1401,1094498968359362743),(1402,124806851911818),(1403,18136064199188913963876366),(1404,1292566082363932698),(1405,139104597278893),(1406,8634067138824709456076),(1407,11806479192865420607517),(1409,7342524800849396482188),(1410,106115489833113),(1411,32342344752912628957028366),(1412,864776900026572833),(1413,10551803340134145040406),(1414,12765709902292852490266),(1416,29319845736440270149648410),(1418,1099011914909311159),(1419,12987070831177367224352),(1420,932333094467485841),(1422,8966176068551893532811),(1423,1080977172481187894),(1424,131955221250102),(1425,75264524470951738831388840),(1426,106114214789265),(1427,97318457368710),(1428,139101174235293),(1429,139101174456480),(1430,4612122915974116999197),(1432,1139531116342124698),(1433,4612122915974116933661),(1434,106115422724249),(1435,932332544376094859),(1436,309517654212968340240143351840),(1437,1589839395724034140),(1438,1589788262728417302),(1439,6715317473095985897526),(1441,14497235079),(1444,972892982059008194),(1446,100617260744872),(1447,133605830877331),(1448,1121529913046130869),(1449,121198982830940527811690562),(1450,66195625441946408410366091),(1451,61355900246275644908060686),(1452,1139547611231781084),(1453,819734303528837174),(1454,94904624852840169098043423),(1455,869298644481982494),(1456,131957033336999),(1457,1121529911972389045),(1458,87421711687819),(1461,9298276039463033012434),(1462,14094360711),(1463,106115422879917),(1464,10551785325185745502233),(1465,1558330689396105298),(1466,1418702609883824188),(1467,87971601760395),(1468,10551893412126692425745),(1469,96718234826095207838384153),(1470,1049457474527674562),(1471,5801308950768048777592174132060182),(1473,981886983818403975),(1474,133602944999571),(1475,12282150963),(1476,1139540462862344379),(1477,14020088505352482938909),(1479,309519165923766794971811274812),(1481,1860037229746470938),(1483,103366643605651),(1484,1292568831210225696),(1485,19647258430245742634549270),(1486,1139544860908806301),(1487,87971601719431),(1488,37783211944482009621430304),(1489,8855306445777454497936),(1490,1085473625619144864),(1491,264943046905883796468719206431),(1492,5132066196407620016681475903127746),(1493,14496743507),(1494,14020647011082119643196),(1495,133057014268001),(1496,14161469587),(1497,7490215850328657715346),(1498,1121529364297031849),(1499,7383693401798483610300883088785451),(1500,864777996719628321),(1502,118761349963929),(1503,9335079443521531822237),(1504,8597155608787634299030),(1506,14020088509751939129436),(1507,1139516820409286813),(1508,1089990971088339142),(1509,1558361475721682970),(1512,66800641758581733673123996),(1513,1445681871819456526),(1514,139104530219221),(1515,1139544311555612853),(1516,1089951383434608743),(1517,8412584596254762442891),(1519,132504104444049),(1520,7564079388915934544008),(1523,1094495119531548811),(1524,1950141653927059482),(1525,1139516821147566234),(1526,1135043461982617789),(1528,623997044361407767617895514280),(1529,1058449279075721355),(1530,932356186828955787),(1531,777500098112323837167787278395),(1532,133603213631654),(1533,133605159788691),(1534,8412710713539151020189),(1535,1139544862318362829),(1536,12987629358345668493344),(1537,1121521666105114818),(1538,626455695217542361880064082059),(1539,11806479192865622130720),(1540,11806479192865622065184),(1541,103916131229862),(1542,842273746773524627),(1543,1135041812513849533),(1544,7969754636150751019153),(1546,76171514204273411079438536),(1547,123615100291544634567647238),(1548,136905506881717),(1549,986402128519151755),(1550,626472924476854024459007885506),(1551,119311173083314),(1552,1094477526070575272),(1553,1085497268139040913),(1554,1085495067303846033),(1555,1094478076094898330),(1557,6715326495144419672203),(1558,932347937874485393),(1559,11806479192865420779552),(1560,1139547611231813809),(1561,139104932790485),(1562,9039931532844889342146),(1563,106115020071065),(1565,8412701696994047139994),(1566,1089990971088298185),(1568,1026942225169875094),(1569,282280554205729115229634494482),(1570,1657421977235587176),(1571,111230362982079015997546604),(1573,106115489833105),(1574,136905506963669),(1575,117269494144196338226946082),(1576,37781330205425513064038426),(1577,122407096840658888262115334),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,1139531114798727325),(1581,842270998598467723),(1582,133605831155925),(1583,1139540462862295197),(1584,626466576730749234180510990490),(1585,136903694819497),(1586,6899902026121131114550),(1588,1094478076094660755),(1589,7121294492848293650486),(1590,8596975459854200217740),(1592,601707171482019217629267410998),(1593,1121529913046163637),(1595,106114684543121),(1596,65893947393870761792094364),(1597,1855536378965327904),(1598,94905289007702009469853725),(1599,66800715464475091397607563),(1601,76472970792326687394119834),(1602,15975704609030874193934),(1603,972886384183664778),(1605,9298023808193931870364),(1606,9298023808193931911324),(1607,6899906535768877908119),(1609,873796744135131270),(1610,8966135548799832473746),(1611,115462546571407),(1612,115462546571398),(1613,986401580373926022),(1615,133605831172274),(1616,133605831172277),(1617,16616688737389691836617105506075492358),(1618,8966135553747634798738),(1619,16376332470),(1620,2031809),(1621,13892403296),(1622,117111881121927),(1623,122406174417886809864421391),(1624,102815075917971),(1625,9003105611335123452051),(1626,2398346971400487747601),(1627,1914088672081821738),(1628,73146875099734884410867846),(1629,2089335797133173826439968242941962),(1630,9335151499467107565724),(1631,5132053817913626334644123978662043),(1632,309519165923789295375412863002),(1633,1876088),(1634,1769667),(1635,12550856851),(1636,132504104689837),(1637,15638012054),(1638,1974499),(1639,8670987648569556943002),(1640,73146875099734884410867855),(1642,1080944184582553734),(1643,7158160955549053763722),(1644,856725237389638869256136818714),(1645,9298280542513843830951),(1646,720663362090942603),(1647,5792966772361025167496),(1648,113262583488576),(1651,13825917006),(1652,1491040),(1655,16107618416),(1656,12214739023),(1657,16107815094),(1659,105565330923584),(1660,12886392896),(1661,702630267789516861),(1662,131955221332032),(1663,106114214731921),(1664,86869002543134),(1665,113260301787166),(1666,131948241231951),(1667,136355549659257),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,12987070831177165439005),(1671,160949132097932079029763121166),(1672,131955221053470),(1673,12215107614),(1675,7600923336362504347663),(1676,1089970077414260850),(1677,8412584591307564245127),(1678,564559297937638673671957897362),(1679,837768498281513018),(1680,788217906391621767),(1682,837748702038319162),(1684,7600716159789227188241),(1685,846779545692659851),(1686,927843785403801658),(1687,133055739748507),(1688,810742502202261534),(1689,105562780868672),(1690,105562780590144),(1691,13577312604388730609711),(1693,87421443252359),(1694,65289410570967669760229511),(1697,716157561896435770),(1698,837748703112208442),(1699,128652525052010),(1700,1099011912761753775),(1702,1080983771161567322),(1705,8855504605810728960144),(1706,87971601817747),(1707,1094487969216225414),(1708,788217355763310608),(1709,599219503048451557601918017682),(1710,1080977173152276544),(1711,1080977169931051024),(1712,96217939001479),(1713,824246152782233734),(1715,824246152782291087),(1716,986391685037899935),(1717,510083890325488161882828259462),(1718,1089973376687399081),(1719,1053921484756230223),(1720,16644964558),(1721,1116971880478941263),(1722,9298280542513843822759),(1723,950373334385877134),(1724,106113543643278),(1725,1089950282312196193),(1726,8855491108757352857742),(1727,7416311777693990502540),(1728,16644964464),(1729,1139547611231781052),(1730,106115422920864),(1731,9335151511563211866284),(1733,6530908598401405993108),(1734,7195099482442733838508),(1735,131951059796047),(1736,131955220938848),(1737,16107815056),(1738,7969939295830436675730),(1739,136905574187175),(1740,869297544030838929),(1741,65289410570967669760229521),(1742,139101174456496),(1743,1053939631262097546),(1745,10604142622),(1746,1139547611231699095),(1747,106114617548957),(1748,136905372663977),(1750,12765628834750780792858),(1751,990912328639144093),(1752,73148055839995284340457672),(1753,11585037196439035723823),(1754,58034269170230913495998497),(1755,9298140884736309698590),(1756,8043694749126906568850),(1757,128106997809320),(1758,106114617516192),(1760,134704335896755),(1761,9298212923638247186507),(1762,134702456807590),(1763,139101174358189),(1765,1089973376687440038),(1766,7121294485151041167390),(1767,133605428519114),(1768,76171514204273411415015624),(1769,8855121781696299016225),(1770,16711827657),(1771,11585118260681968443421),(1772,1135022565288525917),(1773,106115422748829),(1774,896308694488260742),(1775,139104933011688),(1776,75264044959197960802418869),(1777,7121262966551994310710),(1778,7600878300365559554063),(1779,1121521666105172172),(1780,10067058771),(1781,1134993977985957921),(1782,9298276039463032750258),(1783,837756402579759239),(1784,37783211921949165929889821),(1785,932333094467477639),(1786,8855279415932480438384),(1788,139101174407344),(1789,1135020365459718241),(1790,79171683098703),(1791,9664512079),(1792,74055635513297859050127502),(1793,86444025976190899132301334),(1795,12282093703),(1797,824246703410618515),(1798,16308953235),(1799,1121530463741468822),(1800,7084252339176946802713),(1801,7584137295),(1802,9664602214),(1803,824246703410593945),(1804,139101174227101),(1806,106115020087453),(1807,136904768463029),(1808,1121523862846480534),(1810,13087727775),(1811,12765628834200420999194),(1812,13355924648408021327914),(1813,864778000075071521),(1814,475422173651504823404653011080),(1816,12282380441),(1817,1139543211641249949),(1818,16107069552),(1819,6973661979718022447240),(1820,1094477526070599854),(1821,8412557571359201657000),(1822,1026919682631073959),(1823,8412526040113757872262),(1824,106115422871725),(1825,1135041812513841332),(1826,2515266397298923014271456770277404),(1827,106115489980585),(1829,134156727894235),(1830,133605361385607),(1831,1012654900665982928595003260938),(1832,990912328102273181),(1833,1058466323049701515),(1834,68915671624569631903293594),(1835,1090000867967975594),(1836,68915893003520062491336849),(1837,1094478076094898346),(1838,109413689245831),(1839,133603213631623),(1840,8412557571358731862166),(1841,8412557571358731853959),(1842,76171514087164425658622131),(1843,824245603361079320),(1844,12282380435),(1845,869297544433631403),(1846,8966135552648190288023),(1847,12483739706),(1848,9298280542513910939817),(1849,12282282119),(1850,842273747646005278),(1851,6752224489640446550161),(1852,869298094457897134),(1854,133605361016971),(1855,14496686215),(1856,8080606234080179265675),(1857,37783211944481459865616416),(1858,16242311280),(1859,1026919682631098536),(1860,927840490828922958),(1861,1491059),(1862,14630674522),(1865,12483190842),(1866,16242262122),(1867,981897975645864011),(1868,264946977058585753522872246294),(1869,1139516821147631786),(1870,80273610948663),(1873,1982646),(1874,8633913996085943459883),(1875,98967590600800),(1876,47153494062834282639663137),(1877,702645114417979425),(1879,86871620321313),(1880,225322920576877649162462814222),(1881,54408008319310178454085665),(1882,98967590600806),(1883,139101174407328),(1884,139104395731126),(1886,16643940448),(1888,1094500068474699926),(1889,12322780866295170981919),(1890,869298093987979409),(1891,11806425149670160719904),(1892,264943047090355745753244368913),(1893,83022188437600),(1894,927794302950825999),(1895,23878056036510077672480790),(1896,10588994098295986184221),(1897,12765561280206010277919),(1898,138555110088899),(1900,124806113878154),(1901,869298093786661009),(1902,27808651491857247890653210),(1903,86441553675605619815735313),(1904,264946673646399610962649014289),(1905,6899798441129537486876),(1907,123315045737123898500644930),(1908,720663362091032723),(1909,788217906391629969),(1910,27808651527885493341773846),(1911,1445740694684819470),(1912,12765583798204147130397),(1913,11584825526706189361181),(1914,1139547611231649980),(1915,11584825526706659319834),(1916,86742825904327642453377050),(1917,106114684543129),(1918,131954281414720),(1919,76171514204273409065935028),(1920,1292559484488859662),(1925,52174511276858908223245567086349860904),(1926,7969921291329209622682),(1927,8892109854235006476430),(1928,264946673646399610962649014286),(1929,15704965226),(1930,453113559839192391425502478367),(1932,86441553765684210439553055),(1933,1032515441575152628214060523546),(1934,282280555164973319511150526504),(1936,13577312604388663779376),(1937,130872971697813208642609166),(1939,14508844000472858901004305),(1940,1080944184179867727),(1942,927847086018904097),(1945,1026937276696379469),(1946,551307616480813550813920455142348834324486),(1947,309520072839559989372977274906),(1948,1089984369185931361),(1949,1002758937318736161087940681743),(1950,1080992017096827030),(1951,1000285777286411091199117246489),(1952,10551893420373096783894),(1953,282280554095039643588122443799),(1954,626470506071704371203474423965),(1955,8892357563211104788625),(1956,18777373921608059592012752877174996998),(1957,23878683284360327426474001),(1958,1139543211641364653),(1960,7158160957197448724614),(1961,1026921332435419304),(1962,942176),(1963,1982560),(1964,1094503366875562135),(1965,9298140877039728304144),(1967,6510814431904284138174343830298638),(1968,9298239962829606625341),(1969,12214992912),(1970,100065222598735),(1971,113261912653921),(1972,564566551271195428713596698780),(1974,991328),(1975,2031712),(1976,12802864628353636720666),(1977,309517351944682983435171766286),(1979,76473745596106880903979161),(1983,12282282137),(1985,1059696320886729280101571313679),(1986,12215091228),(1987,16644292638),(1988,12802864578875546091543),(1990,117269973917192982993895490),(1991,39880734559233546583228197735198982283),(1992,846779545893945483),(1993,1135039055814991951),(1994,66497856833787026402918545),(1995,7637672708777528352904),(1996,6235720156976579199116),(1997,792357796324418850233786949664),(1998,8080601748622762098766),(1999,131951059804239),(2000,136349106462736),(2001,1103507265045233832),(2002,972878136504287382),(2004,981886983952621703),(2005,6863008500583537827867),(2006,66498483964537087903039633),(2007,76472675437228434505547921),(2008,66196547657538609962229900),(2009,264946673867810079443064709137),(2010,76472675473257231524511897),(2011,873798942822842502),(2012,9150639005139001606187),(2013,23878388113937700028153887),(2014,195614173281016867888986054670),(2015,14631223386),(2017,136355683876942),(2020,37783396411922195417628704),(2021,1982585),(2022,166029410197518),(2023,37782326473734976247775261),(2025,309517351981630540618521722909),(2026,1080977172749623354),(2027,864791194214604833),(2029,13087326310),(2030,8855491110951476633678),(2031,1080949678986092572),(2033,16644915306),(2034,1080962878159519856),(2036,9298212975316300472413),(2037,41875144472763757057525538908229812372),(2038,1089984367172657249),(2039,1139547611231813799),(2040,1974318),(2041,136905507012789),(2042,864793945074483264),(2043,16644571200),(2044,309517351981630540618521763869),(2046,309517351501898090115840081937),(2048,1026919682966642856),(2049,133606837731506),(2050,10551803340134145040398),(2051,32342344752912630030786589),(2058,7600896314764337471503),(2060,9335151511563211907253),(2061,1094498966950027442),(2062,1121523864725569715),(2065,8855491099955487432747),(2068,132504104411281),(2069,15704416362),(2070,10551974491763392094230),(2072,1134986279256989775),(2076,1032515439619671655611281924127),(2078,8855301930079440609313),(2079,864774697848676383),(2081,711652310518341665),(2083,12215058456),(2084,139101174210705),(2088,711654513232846881),(2092,16644685902),(2093,16242032718),(2094,8855247897882786537551),(2099,1139516820207952017),(2103,10551749296938616537105),(2110,106114214764689),(2113,381160117260342301880228378392609048100870),(2121,7600761203479598972961),(2122,8855139800492855271457),(2123,8855139800491848491041),(2124,1089975026156232870),(2125,68915671624571831195074727),(2126,940910601039015841510602686524),(2127,264946977058585738679398121486),(2128,16644522042),(2130,810746350761476216),(2131,106114483200145),(2135,8965959893569615552647),(2137,133605428519066),(2138,115462546841750),(2139,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f3a15dc34f2149 0xdc72e43fd8a9e 0x15ae5138ade89df 0x1ab63f283d5113d) (w 0x225445080e10fa9 0x6bc55040e1912e 0x1ca61bf8ea2835f 0x3eec18c8f5f131d)) (q (w 0x106a3a9c0990632 0x35e40b58ba30196 0x202628f8131046e 0x26fa436c07503b9) (w 0x1c42437c08d0642 0x197244ec50f0a22 0x1a3c3e848b79b8a 0x239e6018de091a7))) (q (q (w 0x22241bb8319117d 0x1c7a479c91d0e52 0x35ec48e44dd89ba 0x14545a987248e3f) (w 0x2474470892d028e 0x50c55f49158c9e 0xe5c5b0865e924f 0x34e12280d29267)) (q (w 0x112c39489331111 0x204404c88fb0a12 0x24b40be8f8c9303 0x7b404a884511c2) (w 0xddc45f821b023a 0x265648e87291112 0x29624d6c4b91239 0x5fc486847b1aee)))) (q (q (q (w 0x22944d689ff0cfa 0x4ec0f68731132a 0x24b435a8981023a 0x22fc10d884511c2) (w 0x2242ff891d06ee 0x23ec4938091012a 0x1ca444488110132 0xb6456086009303)) (q (w 0x1c2c1cf83a304be 0x1d5c25c898f1d8e 0x2114470892d0df6 0x1ca44448377117e) (w 0x16c7a44995923a 0x7bc17b811f0242 0x1ad44bd898103e2 0x24b448a87c7132a))) (q (q (w 0x86c286884511c2 0x1ca44448377117e 0x245652d891d1022 0x1c942768f33085d) (w 0x145432e85070b52 0x14340a381351376 0x16a461a41478c9e 0x3462217c65f0cba)) (q (w 0x1a2c4a986350596 0xe7c1d18acb0cba 0x21144968411081e 0x14346d48fa48a2b) (w 0xbc448a894b14b6 0x23ea392c7291112 0x204404c89818be6 0x34641998e2c932b))))) (q (q (q (q (w 0x110c5be8637013e 0x1454388848b085e 0x26540f886b50df6 0x238449688e3125e) (w 0x20441bb88bf0436 0x1ca44448da9123a 0x197c2d4865d0f8e 0x1bec28a84ba8c6f)) (q (w 0x1e7404581f10d6a 0x1cc432f8a8d0c6e 0x1c9408e81430276 0x20441bb88bf0436) (w 0x1f1c2868da9123a 0x24544a58a5b028e 0x24b447087291112 0x2b2a0a3c92f11c6))) (q (q (w 0x17ec47d44bb8746 0xddc05b85158966 0x1ca444488bf123a 0x18dc2fa894a8c6f) (w 0x222445f8377016e 0x1cc231bc91d0e52 0x323c18447258276 0x252c28a891c917f)) (q (w 0x69c45f45158bea 0xde46cb48bf857a 0x1c960a18724922b 0x16c24cac0e32105) (w 0x47c34449ad9996 0x27a60cc8e54938f 0x4d44088e2b1469 0x1ca4444811d0282)))) (q (q (q (w 0x27ae31b8407123a 0x22c4f6cf0103e1 0x204409787c693e3 0x1ca4444821b0456) (w 0x2222500c637123a 0x35a502c729026a 0x16642de85cb0866 0x252c2f8893d128a)) (q (w 0xc2c18b88f30f3a 0x1aec54e86dd05ee 0x2647a089930d6e 0x47428a886b0c6e) (w 0x1840338143054a 0x22245008a050e4a 0x314c23544338e52 0x170416c825f0e0e))) (q (q (w 0x3a04486446b8b7a 0xb6412f870798a6 0xe8c23585930c02 0x7b4208840f06d6) (w 0x1a3c37d87570972 0x1b6436f897b153a 0x247442288e1125a 0x1c94035804f0c6e)) (q (w 0x1ca44448a050f8e 0x1e742fb8945127a 0x23cc4f6809513e2 0x10cc47d85f31296) (w 0x21ac08e8a01054a 0x2efc62f446b8a2a 0x5dc0c287eb114a 0x254c740890d0aca)))))) (q (q (q (q (q (w 0x238c49785cb0b9a 0x17cc4a585f7128a 0x2c0c5df8244942f 0x103c1e384ab0cf2) (w 0x3a0435a85650df6 0x173450b895303da 0x16642ca87450b96 0x27c43ce846b05ea)) (q (w 0x296c4a2894b11e6 0x23ec2fb85f3127a 0x184035806f0866 0x24bc0f3872500ce) (w 0x101c394888911c6 0x47428a886b0c6e 0x10ce5028a01054a 0x10cc235c1411021))) (q (q (w 0x2222219c7291112 0xbd2235c72908d6 0x143c0a34a05851e 0x1454435891d0a22) (w 0x1a5c4ca8cae828f 0xf0c4524995812a 0x265412f83cb142f 0xdac1d183c702de)) (q (w 0x1a9c208840f03da 0x238449687050d7e 0x14544358637108a 0x3142198a01023a) (w 0x222409a87c7028e 0x286e23581e70e52 0xa9c2e88f210b79 0x211447087068ba3)))) (q (q (q (w 0x38c384470782de 0x4240a744e589ca 0xe7c79f4109931e 0x24b438384e50212) (w 0x47431b884511c2 0x23ec04a8725009e 0x286c39e85770132 0x145443588f3028e)) (q (w 0x1ca444481350f8e 0x280448e846b03ce 0xec083814c8213 0x97c34b8caf0e16) (w 0x1bec208839f0746 0x7b435c86b50d4a 0x1d343b085d10212 0x51c25e84b91436))) (q (q (w 0x2114470892d11e6 0x280408e8637123a 0x4d43e380c503ce 0x22242fb8945012a) (w 0x21ac04c88fb0e52 0x252a062c46b0a2a 0x24f406281098be6 0x1454435809911f6)) (q (w 0xdc462a40c588d6 0x10bc4a544e5829e 0x13f447d84750966 0x65c5988e810a7a) (w 0x154448687eb12a6 0x238c49785450aa6 0x296c39488890e4a 0x1ad439985770a86))))) (q (q (q (q (w 0x11ac08e80c503e2 0x27b22a9ca01123a 0x315412f89bf059e 0x1032383c39f0746) (w 0x24b438389eb09ca 0x14544358637108a 0x1ca444481350f8e 0x1ad437d86b90d4a)) (q (w 0x280408e80c503e2 0x42447d44e588d6 0x139438584af097a 0x24b42bb848f0aa6) (w 0x1ad4399891d11c2 0x280408e80c503e2 0x3b9c334410988d6 0x122c221863312a6))) (q (q (w 0x1a2c38585a90c46 0x1c1c204865f0cba 0x24b4471892f073e 0x1adc3b8884511c2) (w 0x280408e80c503e2 0x247428785110a1a 0x252c31b830d0622 0x1f1c084814711e6)) (q (w 0x79c3948889026a 0x296c28a886b08d6 0x247425689808813 0x4240a388f31296) (w 0x1ca444481350f8e 0x1454435846b03ce 0x178c03b82ee891f 0x2b2c1b189531a32)))) (q (q (q (w 0xf1c247889d0d16 0x252c6d48409081a 0xc2c4798311061a 0x296c084850d028e) (w 0x3140f886b50df6 0x24b439281350f8e 0x1ca4444884511c2 0x14544358637123a)) (q (w 0x79c2198a01023a 0x17cc79c40c588d6 0x1c7a084c0c5123a 0x4244a540c5818a) (w 0xa3c65140c5818a 0xbdc073805b0046 0x1b840f881ef05f2 0xea2084c36b0d7e))) (q (q (w 0x19f4375811f1f96 0x238449686850d82 0x26220a3c729108a 0x21ac3948889059e) (w 0x2512204c0c50a2a 0x210c17d44338be2 0xf2445283c3054a 0x26406287291112)) (q (w 0x21ac370816f0c6e 0x1292235c3c70a2a 0x3b9c2cd8577144a 0x17417d8e4504fa) (w 0x5f4343805b02e6 0x3d0407386e10132 0x176364868b0d7e 0xbec15283ad142d))))))) (q (q (q (q (q (q (w 0x3154627805d0046 0x24b420683c708d6 0x264394884511c2 0xc34188891d095e) (w 0x3d04370816f0c6e 0x23ec28a886b0d7e 0xea40908f3480bb 0x315436086eb1f96)) (q (w 0x222442288e1125a 0xc3418880c50e52 0x18dc073851510d6 0x147c2d58fa482e7) (w 0x25443e383a99376 0x1740b983a1073e 0x222437086bf1e82 0x26406286370e52))) (q (q (w 0x17647d851510d6 0x34643e380831335 0x18dc4978363073e 0x1ca41cb88888107) (w 0x1fc7314173818a 0x5f42ab88a50fd6 0x35c0418c4f0d16 0x290c014801b005e)) (q (w 0x24b44978173135e 0x1ca4444884511c2 0x21ac1868311123a 0x16ac18586370a2a) (w 0x2044738d188037 0xa401780d700fe 0x1454471892f1486 0x6dc3f5802982e6)))) (q (q (q (w 0x16a42d5801b081a 0xc4a00dc30b0c6e 0x30941768c030786 0x238c4978a950c7e) (w 0x1ca44448e210a2a 0x178442f4083818a 0x20c6d4865b1806 0x24bc00d860b1c42)) (q (w 0x314394888911c6 0x15dc52d816f0616 0x12bc79c805d0e7a 0xa200dc91d11f6) (w 0xc2c30585a90b56 0x188c301865a8053 0x1fac01485cb0cce 0x24b47738d0d1596))) (q (q (w 0x21ac188884511c2 0x24742bb86370a2a 0x1766018da88053 0x24bc30585e10106) (w 0xa640b9408391c6 0x145430186730cae 0x20c0b9c5ab018a 0x150c52d802912a6)) (q (w 0x1c0c3b887390aee 0x3ce40b7801b0dfa 0xc2c48e88fb095e 0x1a2c565898c8037) (w 0xa44a940839dce 0x24742bb854302e6 0x178402e8d188053 0x388404189530bc6))))) (q (q (q (q (w 0x296c014860b0b96 0x1dc437d87330aee 0x6c0f786b70d6a 0x24bc1858311061a) (w 0x2114470892d11c6 0x31431b87291112 0x145443580991e72 0x6e48e88fb095e)) (q (w 0x5c4231816f0a79 0x391448682ab0e8e 0x1a2c38885570a8a 0xdac3308543123a) (w 0x21ac31b8411081e 0x24b447088450a2a 0x1f1c7bb89508053 0xa2c1d183a51a32))) (q (q (w 0x17631b88e3125e 0x118c233853d1219 0xb3c0b885bf02de 0x4243a6805d0052) (w 0x23844968411081e 0x21ac04c8637108a 0x61a014c5430a2a 0x1aac38885570a8a)) (q (w 0x16c002c0050d12 0xbdc4d180e70046 0x25ec7a081ef05f2 0x251401486fb0d6a) (w 0x24b42ed85e30bc2 0x26448e884511c2 0xa62e5851510d6 0x39c011805b0d11)))) (q (q (q (w 0x3d040f782f905ee 0x17604c86b512f6 0x27a41cb82e32135 0x302456588a50516) (w 0x243402e86fb081e 0x2ccc77385490fd6 0x24b4497802912a6 0x1ca4444884511c2)) (q (w 0x31428a886b0c6e 0x247447d84ad095e 0xbc78740298036 0xe4c11d8a431c76) (w 0xa2c1d187c7072e 0x302456587eb114a 0x2114496892f1666 0x145448e87291112))) (q (q (w 0x18dc208840f018a 0xf1c33c89531dce 0x2474470892d081e 0x10ca041c5430c6e) (w 0x16c2a286831346 0x1c442ab80e70046 0x3d040f782f905ee 0x1bec35a897b00ba)) (q (w 0x238449680290106 0x21ac04c8f39108a 0x23ec25684af0a2a 0x1042011c01b123a) (w 0x282439e87050212 0x26400d80230aee 0x2114470892d11f6 0x14544358637123a)))))) (q (q (q (q (q (w 0x3e9200dc8110be6 0x222452d8da9018a 0x1434011c5150e52 0x10bc283401b8036) (w 0x314471892f14b6 0x3c32014c43d0a1a 0x2ec426c81a30be6 0x148c284850701a2)) (q (w 0x31428a802914b6 0x143439488890036 0x1ce468687ea8053 0x5bc26c87d1031e) (w 0x33441cb82051562 0x247445283cf1972 0x8c28b80290c6e 0x6c2f9882514b6))) (q (q (w 0x1ca44448515018a 0x24746b38f388053 0x16e39488890036 0x80c041cd5b072d) (w 0x31402dc05b040a 0xa400d87291112 0x222406285f3104a 0x67c60240298e52)) (q (w 0x18dc2038cb90e62 0x1ca444480c50a2a 0x3142f9805a81a3 0x16e00d87291112) (w 0x2ac46978e0117fd 0x16c6688397040a 0x2224062851501a2 0x300c28f801b0e52)))) (q (q (q (w 0x238c011892f14b6 0x209200dc02912a6 0x2224062801b0be6 0x8c40ff401b8e52) (w 0x19e44a94023831a 0x150c1e385cb0cc6 0x16e50280208053 0x346284844b1265)) (q (w 0x31439488890a1a 0x296a0b8ca5b0036 0x1ca444480c501a2 0x42420741738036) (w 0x7b2084c7050822 0x51c36f817d0d1e 0xaac1e582f50d0a 0x18dc42288e1125a))) (q (q (w 0x21ac00d894b11e6 0x26540f6417d8a2a 0x97c0a384bd030f 0x1a9434787570ba2) (w 0x1b6c36f897b153a 0x2114470892d0db2 0x23cc49e8171097e 0x25448e801b1296)) (q (w 0xe7c28a886b0122 0x3912171c6370746 0x7b42bb81b71dce 0x1a8c35386b50e7a) (w 0x1c4401d8107029a 0x97c0a38697097a 0xb8c20480570d16 0xe8c1cb827502fa))))) (q (q (q (q (w 0x24b4208840f073e 0x1ca4444884511c2 0x25424580c50c6e 0x12fc2fb89450122) (w 0x252c47981710f8e 0x247428a886b0036 0x238c49781731806 0x51c0c3405794b6)) (q (w 0x24b41cf83a304be 0x12fc31b884511c2 0x247400d894b02e2 0x14544358091012a) (w 0xec0868152820f 0x1a2412f86950e22 0x24404a8caf0d02 0x53c07181ec8077))) (q (q (w 0x16dc30040e3823e 0x169413b84490b3a 0x38c340803b0e26 0x292c2e884bd020e) (w 0x25ec3a0877b0d4a 0x1bec37f87010d6a 0x2442fb894500ae 0x238449684bf012a)) (q (w 0x252c479891d108a 0x24f428a886b0036 0x122c3e381710946 0x238c49781731806) (w 0x11bc052403b94b6 0x1fac2a5890d033a 0x15dc25f879d0462 0x252c48e87291112)))) (q (q (q (w 0xd8202bc1710036 0x2b145b08d5b1c42 0x26ac10183970726 0x2224044803b1022) (w 0x146c00d80c50e52 0x80a01dca5b02e6 0x300c05489ab00ae 0x296c471892f02e6)) (q (w 0x321439e84bf0f3a 0x21ac06288f30076 0x252c39488890a2a 0x180202bc91d0036) (w 0xbe420780290b2a 0x1aec35a86dd0df6 0x252c479863703de 0x24f428a886b0036))) (q (q (w 0x4840c081468053 0x1bdc7738a3f07ba 0xe5c362868b04ea 0x103c1cf83a3036e) (w 0x2114470892d0822 0x1d342e884bd0f8e 0x17dc4a28029127a 0x1cf42bb80571022)) (q (w 0x32143b0891d02e2 0x31400d894b11e6 0x222431b851510d6 0x12083c03b0e52) (w 0x268c090811f055a 0x1ad44bd81f105ee 0x251401481070df6 0x2114470892d0bee)))))))) (q (q (q (q (q (q (q (w 0x5cc601848b0f8e 0x1d8452d88e3125e 0x321439e84bd0aee 0x21ac06288f30076) (w 0x5c439488890a2a 0x204448e801b1296 0x147c068400580ae 0x3143948889000a)) (q (w 0x3cf2002ca5b0036 0x147c284865f08b2 0x252c0028fec8053 0x1cc2002c91d0036) (w 0x7ec08181891a76 0x20443e387eb0f3a 0x86c1158225045a 0x247431b80c5000a))) (q (q (w 0x352002c7291112 0x197c146401b8396 0x7740b080dc8077 0x31622f804c80af) (w 0x732068c39b0819 0x26446841078152 0x51e1ed8ec6821b 0x395a0a6c23703fd)) (q (w 0x68c29e415397a2 0x5c62a4852a82c3 0x5ce1aa80f50789 0x5f60d280f90909) (w 0xe4c142835504a1 0x17dc5454187872e 0x397c04141cb8956 0xa22041c13f0336)))) (q (q (q (w 0x7ee6458c8d04ce 0x2012128c4970905 0xa263c989191dc2 0xed2171c3ed0785) (w 0x1da217bc2ab0682 0xb441d943138bee 0x2df432c42d185b2 0xd8e3198db085b3)) (q (w 0x23421d0c66d0c15 0x14dc641846302de 0x236c4ce43a593ce 0x27d433b43ad830a) (w 0x1026631844287bb 0x1052219c21312c5 0xf7c7208e4705fa 0xf8c1e142fd84e2))) (q (q (w 0x11ae0e38b048893 0x382241cd7f0885 0x2647de40e195da 0x152459d8b16891f) (w 0x263c04c8bd2894b 0x152c29744e58632 0x9b431a8d868a2b 0x333480d88268a5f)) (q (w 0xd4e1a9826d0be2 0x7fa28ac17b0a29 0x49c0ff455386da 0xb4c1b88a5e8aaf) (w 0x38c0a78295003a 0x760f881510822 0x38e29b8bb30a75 0x3f920a8ce5b1d09))))) (q (q (q (q (w 0x398214ac3e907da 0xe4a1b8c27f1256 0x2b44742459d8772 0xdc416f859d0b6f) (w 0xdc46138e8486e3 0x61c03581508b3b 0x1ae2ce837111be 0x1ae035856f1d09)) (q (w 0x2e6200ec01d0819 0x1da45794187878e 0xaf415f8bf912e6 0x4ec0a1873a857f) (w 0x365a2cec06b06e3 0x50403545bf86fa 0x176e5fc8e848ba3 0x167415e80650b6d))) (q (q (w 0x253c2b586b68b6f 0x3f9410683ed03da 0x654485837d0fd2 0x22fc6cb894302de) (w 0x17ec2fc88f9078a 0x167415e8d81023a 0x9fc035838f101e 0x16dc2e888bd0bb6)) (q (w 0xb942df8fe480d7 0x176c13f8d8100d6 0x1ae2ce82bd02a2 0x365c7f2862d1d09) (w 0x176c13f806b1c82 0x98419e406b9b02 0x614451415184c6 0x40fc459433d9216)))) (q (q (q (w 0x16762688ea28ad7 0x106a2dbc31905e9 0x10c2043c417010e 0x27646eb44319da2) (w 0x375c0ba81f28ba3 0x10942dd88d883e7 0x192400245db8842 0x18d626185308c07)) (q (w 0x3c0d288370909 0x18fe11d8d9a8c6f 0x2aca32cc39b1a1d 0x198e0b1816708be) (w 0x34aa336c19103b5 0x70c00d46838582 0x70e10b906e8037 0x37234ac3ed077d))) (q (q (w 0x2a3406b46978482 0x128460184088d47 0x2ec2f48c4d00d2 0x17e43b585fb005a) (w 0x74411981d30612 0x372c83e8dbd1a3a 0x3dc2fa84030802 0x2924060827f072e)) (q (w 0x27481840bb91d6 0x253c475802d1926 0xa7c18485fb11fe 0x17d405d835710c6) (w 0x2924060827f072e 0x22e443787968177 0x340c0e8c60320b6 0x2742c14409934a)))))) (q (q (q (q (q (w 0xb408e84090943 0x35640568d288813 0x90a204c02d0812 0xf8c0fc815b0942) (w 0x1ac1e384091b7a 0xa6c1cb802d0b56 0x29cc51d424390c6 0x19a43bc86bf03d6)) (q (w 0x2742fd8b5f1bb2 0x14fc1f183c70112 0x2fc7ab41eb80d2 0x7ac05d40bf816e) (w 0xee421a8c93017e 0x374460a8e43076e 0x16bc1038d9d082a 0x99c5da8a39053e))) (q (q (w 0xb408e834b06ae 0x2ee32e86230cbe 0x2e40328beb17e1 0x390466482dd1cb2) (w 0x2ec0f5c0c116de 0x2924016834b06ae 0xd2c1ab81ea8177 0x2faa0f5ca49005a)) (q (w 0x39644b880b900ca 0xb452480bf1b3a 0x17ec12140bf86ae 0x2fc1938e471b3a) (w 0xd541ab80bb03d6 0x74468840bb8696 0xb408e8965078e 0x2744d280650026)))) (q (q (q (w 0x17d403580ad0176 0x399205fc3570162 0x218c2d8843908ba 0x3f6a0e8c34b06ae) (w 0xd5412a835717b2 0x90e5da8b2283d7 0x1f020f5c14303d5 0xede4058917042a)) (q (w 0x15aa204ce590835 0x38ac3dd88050426 0x81c75784090943 0x103c4e6840a8813) (w 0x347473583088a7f 0x160e4da81d08ad7 0xb1a2d8c29f03a1 0x416a170c0d705c2))) (q (q (w 0x834045909f0be6 0x1f9445c8797120e 0xbbc19986031d2a 0x17c0ca8543016e) (w 0x19e42fa816f034e 0x178c1f682b90ca2 0x17a63048a4904ce 0x12d430583390f2d)) (q (w 0x245c2f085f320b6 0x36a42d586031806 0xd2c1ab85e90182 0x39d452481eb0026) (w 0x37fc82d43398be2 0x4d41228c6d0c06 0x30403e824307d6 0x300c30385f30b56))))) (q (q (q (q (w 0x7ac52485f50026 0xd2c1ab833910c6 0x17a42f282ee8bd3 0x4c601807d0c0e) (w 0x218c2d580c10572 0xd2c52483570672 0x1a6c039407d83d6 0x1acc0df825f0926)) (q (w 0x1de40a583a3073e 0x19a45d08df1196a 0x245c3f2855907b6 0x250441c89230f82) (w 0x195409a86031172 0x90c05b82cb023a 0x1f424a865d0c46 0x30415c8e75009e))) (q (q (w 0xd2c19c88630b56 0x7ac52485f506ae 0x52e7a380d680fb 0x189a03ec14100f9) (w 0x13b426c41bf87b6 0x2fc2d883088487 0xe3c1a5835710c6 0x2fe0f582bd00fa)) (q (w 0x29240a081350811 0x54e16081528597 0x416c7ab84b31d09 0x230a19cc35700fa) (w 0xf0a204c94f0632 0x90c32e406180c2 0x36dc402449390c2 0x3d045148ec2892b)))) (q (q (q (w 0x16c667d88b289db 0x17960d381951499 0x15ac05b80491ead 0x4c52481410176) (w 0xd5c1aa838f03d6 0x72c32840498696 0x2ee52485af08b2 0xa845748baf1ead)) (q (w 0x2ec6dd8443053e 0x18cc32f8a490026 0x69c16240bb8cba 0x38b470a42c5800e) (w 0x36ec3018e85053e 0x11660038a8d187a 0x1162030c06103c1 0x197c05d82c5026a))) (q (q (w 0xce41ab807d0092 0x2ee1aa81eb0282 0x300c23884ff0955 0xce452480130176) (w 0x32d43cb40bb83d6 0xf1c30188b91016 0x2c41e180b7058b 0x2ec0328067013e)) (q (w 0xce40f5811d06ae 0xb1205dc1410092 0x19c1e1809f06ae 0x2dc0f5811d00ca) (w 0x2fc19c81410092 0x11ec48342c58176 0x1d41528c5300e2 0x5bc3cb802104be))))))) (q (q (q (q (q (q (w 0x2543f283d707b2 0x51c20781ed0386 0x1c1437086bf0212 0xc642e686010ec2) (w 0x202c46a88391246 0x3a1474a88b91282 0xdfc0e8828b0c06 0x167c16581eb023a)) (q (w 0x12405b834b10c6 0xce42fb83570282 0xb1403e80bb017e 0xe5a024c3970043) (w 0xd5c0608e711aea 0x330c03ec0210696 0x9fc7a940bb8c9e 0x29247a940bf85fa))) (q (q (w 0xa5c6188dca828f 0x3fbc1bb8f568387 0x7ae197841a83a3 0x1e4c4ac8eaf1e4d) (w 0x99c5a642c583ce 0x1e4c04789188597 0xa24480408f9132 0x23bc7fc87e08513)) (q (w 0x226448089191242 0x43405b42fd949a 0x105c1f28086821b 0x390413f8e3a810f) (w 0x1fca19cc3970726 0xe4c70782851b82 0x200222cc28d072e 0xc2404481f903e6)))) (q (q (q (w 0x7ce08e8341071e 0x50464f830f1001 0x188c33387790d7e 0x1da40f983911b2e) (w 0xf1c16f85f91fba 0x3bfc47f87dd040e 0x371c6d3841b082a 0x474146826d0646)) (q (w 0x180a0f9c89508b2 0x365c47a8e890c5a 0x7e60f9828d04fe 0xc3e45b8379156d) (w 0x231c52483271a3a 0xc9e146839101ee 0x3694201823f150d 0x302c84c85f90ed2))) (q (q (w 0x7e4193841b082a 0x17ec22c828d03e6 0x100c7f78f5683e7 0x20120fcc26720fa) (w 0x246c16283278282 0x56c0fc811d016e 0x2d3420d829b0076 0xa341438e79164e)) (q (w 0xcc13a80b706ee 0xaec84c415b871e 0x8e419a832f082e 0x7e61c8864f18ee) (w 0x106c84c82e50575 0xe443278b25082e 0xf1c6d98caa850f 0xaec7ab43799132))))) (q (q (q (q (w 0x105419a832f08b3 0x2c2c35b89d706f2 0x8fc40288990fc2 0x193c0fc8287040e) (w 0xe441a0811d06ee 0x174458544ff851a 0x1e844f888148ad7 0x27c419345d18c4a)) (q (w 0x246c4ac89190556 0x81c2fb88990f26 0x56c27f811d06ee 0x18143e745e9816e) (w 0xd041bb83791242 0x188c2fb83c70722 0x426414f865b1bbe 0x17a420b841b1746))) (q (q (w 0x2dc146815b09fe 0xa7e17290a482b7 0xde620d82971745 0x3fbc1d783d51241) (w 0xbd436c860313ae 0x32ac48b82750556 0xde44ac82330fc2 0x56c1c98341072e)) (q (w 0xddc48d8899051a 0x8e443444ff816e 0xa7a27fc15b09fe 0x105c20d8b2506ea) (w 0xcbc852429f8c9e 0x17dc54d45e9852e 0x2dc85283f7153e 0x377c30146078726)))) (q (q (q (w 0x99c14d8403122e 0x193c2f484150c0e 0xa7c11f84ff072e 0xddc146815b0726) (w 0xe4c1cb8915016e 0x3d5a14fc28d02b6 0x3b7c0b789011d82 0xbe436f868f03de)) (q (w 0x1e4c4ac82070116 0x13fc402829f06f2 0xe5c13a88991236 0xddc1468a4902b6) (w 0x2dc1bb88ef016e 0x139c744415b83e6 0x11745b041f39b8e 0xd3c60c8ff30722))) (q (q (w 0xd3e6058416853f 0x23ba1bcc5f302b5 0xde605b837906ee 0xec4769860f0815) (w 0x1adc4eb8a270ee2 0x13fe2a4899d030a 0x56e0ad85f506f1 0xd2e6fc834b0d9d)) (q (w 0x17ec1468e4703e5 0x3d5a0f9c15b07ca 0xf941bb84151c72 0x7ce0f980b702b6) (w 0x105473c8e390b05 0x336c736803a86f3 0x1f41c983910536 0x1da41bc83e11d4e)))))) (q (q (q (q (q (w 0x17dc1468a49148e 0xddc47780b706ee 0xee0ad81f3016e 0x1f405fc0bf0721) (w 0xa34524803b1c82 0x2fa01dc15b03e6 0x292472083390042 0x1241c840bf851a)) (q (w 0xe4c6668e6c8093 0x27dc524860900fa 0x56c01d8cc90092 0x105450e86ce83e7) (w 0x7cc5da8e3f07be 0x124664807d1cc6 0xec0ad8a490c12 0x17d4165403b851a))) (q (q (w 0x307c6d4415b86ae 0xd4c0ad8e8920b2 0x17cc6668af30bea 0xd42b7415b86ae) (w 0xbc8574035806e 0x5cc16f8b96805f 0x95c2158af283e7 0x396c5cb825384a6)) (q (w 0x7cc76c8af28597 0x1fd4007817301f2 0xb7e2e48d7c83e7 0x3c6c4768e5f1f39) (w 0x200410681ed0d6e 0xf1c45787dd11fe 0xd5c1f5869902de 0x83601d826d07da)))) (q (q (q (w 0x47410685fb1699 0x8360a0835704ce 0x302c0128d491485 0x20aa19cc26906fa) (w 0x1dac3b480b70bee 0x19bc53682de8adf 0x2bcc30e85010b22 0x19420282090ade)) (q (w 0x47401d819500da 0x29f40ad820d078e 0xeec0b783570672 0x2da104c7f5026a) (w 0x1ea42fd82130f7a 0x208c39d870f105a 0xec0b781350412 0x1fd408e81f302b6))) (q (q (w 0x2bca104ca7d078e 0xaf43b485fd1aee 0x94c033806f163a 0x1fd40f9820915a2) (w 0xb2a104ce5f02b6 0x1fd410485c71cbe 0x8362d78b4c8413 0xf72129c46f0955)) (q (w 0x81216fc4390c66 0x13246414339816a 0x300c41843dd8872 0xa0c024456f8886) (w 0x35c01e82448b07 0x1da464f45af81b2 0x180e18c90228bd3 0x104a303cb310ca9))))) (q (q (q (q (w 0x67c771460f866a 0x18ce314861a8c5b 0x183a1a9c5f506a5 0x62473b460f8482) (w 0x1a6e0048c9a8ca3 0xb2a355c22f1dd1 0x110416f42cb8b8e 0x1b066628c8685bf)) (q (w 0x3f4a317ca2f0c5d 0x10dc43346c58a9e 0x5f6007817c8db7 0xa1a32cc2130cb1) (w 0x11041ee4287810e 0x11066628b4887bb 0x2dfa370ccc516f9 0x109c63046eb83ce))) (q (q (w 0xac612582b0884f 0x2d52217c42b085d 0x331400f46f7833e 0x54e5f98152803f) (w 0xd8a236c58908d9 0x10d416f43638cae 0x496327812485bf 0x160221ac43b0db5)) (q (w 0x4ec41240838106 0xa609a80288877 0x2b6a0a9c68302a5 0x18a41b145818c12) (w 0xc5c4b481ee86c7 0x147c72646838116 0x1bfe04c80b68db7 0x262a24cc499090d)))) (q (q (q (w 0x69c62d4707831e 0x24bc00086728e13 0x21722c7c5910b1e 0x844770467387e6) (w 0x9a40e1828c8423 0x51e0a3828c8387 0x9fc3b48da5072d 0x371c2fc81471ada)) (q (w 0x30740004713851a 0x17f46d285c316b2 0x372c4c38ddf08ba 0x330c01d84a3072e) (w 0x18a4012828d0c9e 0x117614680491b96 0x2dbc20a83df028d 0x51c6e38a9e87bf))) (q (q (w 0xa3461881c309ce 0x2dc0e8845c8387 0x3674389828d1bf2 0x70e0e181d19bf2) (w 0x395c0a9853504a1 0x396c1748b890bfa 0xd2c800814717d6 0x1241f282970602)) (q (w 0xec25181d10386 0x54e146864f1986 0x26bc30b838f0a15 0x9b41338cdb169a) (w 0x70e1468d9702a6 0x193c5a682bb1ae9 0x100a0e8c153051a 0x106c41a81f3065a))))))))) (q (q (q (q (q (q (q (q (w 0xa5c1418cdb082a 0xec0e181d104d2 0x2dc1bb891b051a 0x3b2c64941c382a6) (w 0x245c0e18391072e 0x70e05b8377119e 0x35b418741d18bf2 0xe440e181531dfe)) (q (w 0x1052128c28d0092 0x381c0e88d1b0592 0xa7c024864f1986 0x74614681c304a2) (w 0x3ca2128c3231b19 0xe441cb80f703a2 0x2d3c79441d18076 0x1da40e882850076))) (q (q (w 0x39a466a42978386 0x35d41be84150656 0x365c0a9829719b6 0x70c0e88285051a) (w 0xea0e1c1c30bf2 0xec2518d911f3e 0x1adc78d890083a3 0x2c747a0816f034e)) (q (w 0x1f43fa85fd023a 0x248440287e119b6 0xddc1348267078e 0x128c05b8a4306f2) (w 0x54c3278cc30076 0x8fc02481c3000e 0x74414680870472 0x9fc19583de852f)))) (q (q (q (w 0x7441468049052e 0x197c06280d6852f 0xdf40a380770d46 0x2740038d9704fe) (w 0x106c12084150386 0x1de0e8828d0656 0x302c18482b70805 0x105420d823f00ee)) (q (w 0x70c0a9832b013a 0x1f8203bc29703a2 0x47411f88050ad6 0xe5c14381f90682) (w 0x31644c828d0722 0x2c9c134826714f1 0xddc49080c51486 0x74414b8077016e))) (q (q (w 0x1de0e1800702a6 0x3160038301164d 0x347405b83771b1d 0x3141c88287069e) (w 0xec03b82070836 0x4c146864f1986 0x303a03bc1c3001e 0x3b3c18584152006)) (q (w 0x13c40a084fd100a 0xbc425887150cb6 0x12413a8e630076 0xe4c08e8087040e) (w 0x1dc3048cc900fa 0xddc146864f1986 0x1da03ec0bf016e 0x3d6443140878be2))))) (q (q (q (q (w 0xcc38a865f1c3e 0x105403b86090726 0x2e9c44c4033851a 0x23c48c8239100a) (w 0xbc401d80330682 0xddc20a83c70836 0xce043807d04ea 0xbc432784590d9d)) (q (w 0xcc03b8331066e 0xaea019c377051a 0xa343278331066e 0x3d04193408780ee) (w 0x81c6d986f30d1e 0x21c20a841b078e 0xe5c08e83910682 0xddc019807d1132))) (q (q (w 0xce1bb8f570076 0xcc01dc5f11231 0x1dc7f8807706ee 0x50c09d82628067) (w 0x1cc34e871080ef 0x6f415482af0216 0x14b2039c3b30376 0x27144cf407d907e)) (q (w 0x3fac0ef4087879e 0x2fe0c28e26811f 0x31626a835b0c41 0x33a2085c0650365) (w 0x370c48841478eda 0x1c5c32689ee82a7 0x2d6417680c08367 0x2302060ca1f1dea)))) (q (q (q (w 0xe744a641bd89ea 0x33a20e1c887117a 0x33bc0e8cf63097e 0xa1e278864083f3) (w 0xa3635b8a9d1c51 0x2d6214bc45309b9 0x3e5214fcef505da 0x1eea157c16f0476)) (q (w 0x4ac66f42b78cb2 0x9764bc825c8577 0x201215bc2b710f9 0x152447f42c99d9a) (w 0x203c04c88f885db 0xc3e09581008603 0x28c43ea83db1151 0xbb617688ec8647))) (q (q (w 0x265a193c5490bd9 0x30dc105432b8462 0xd2e1e78b38865b 0x1f8445982210f25) (w 0x11fc5f342219612 0x3d412b8620869f 0x11fc283853b1926 0xdde6e784d11686)) (q (w 0x26821bcc5df0aed 0x300c278845715ea 0x1da41bb847312f2 0x5bc1d88341193e) (w 0x373c29d8bf700da 0xdf626888d7124a 0x9544d08c031c99 0x2bc423f80f715ea)))))) (q (q (q (q (q (w 0xec40b78aad1d82 0x186c30f87690682 0xdf42a186690c46 0x275c46b892509a2) (w 0xc158437d8ee2 0xe9c40940038dc6 0x50473342b18f4a 0xb5622982d48723)) (q (w 0xb1e2e382c71cb5 0x19aa1cec10f0cd9 0x17ec05b43df89ee 0x114e32488d68807) (w 0x23da139ccff04e5 0x3eac43d44598556 0x12c62868b1688bb 0x103c20682d50aed))) (q (q (w 0x1ad435786fb0e66 0x2278c3cd0d6e 0x8b43cf44f5955a 0x246ab44f7923e) (w 0x15ae261852a8a6b 0x123624684910b75 0x124626585190a0d 0x1e8c3dd82250f61)) (q (w 0x87610e87e08a33 0x3fd22e1cb750765 0x190c46045df8282 0xa8615084608bfb) (w 0x4b6050812d03f9 0xb82230c1850a61 0xf6c3f242e19b3e 0x15544a046419282)))) (q (q (q (w 0x23544918917113e 0x301c4b0896c8cb3 0xe4c5b0901c8cdb 0x50c55d851b072e) (w 0x19e234ec5f3124e 0x300c2f383ed0abe 0x50c5778e631aea 0x397c0248b4d124e)) (q (w 0x1a742f9800d0b06 0x7821f6c5fb1492 0xbbe04282ef093a 0xffa2f3c1431575) (w 0x187a1ffc67715f6 0x268234ec7ab0ee6 0x26c0fe46a386fe 0x272460346af8316))) (q (q (w 0x1c4e098814c8d9f 0x4fc54882290031 0xf3c77c47158272 0x411c28f8bbc8e3f) (w 0x1934107821f1016 0x2ff2392c37f1342 0x134446b89251baa 0x193439289168e53)) (q (w 0x134466680f28e63 0xdf61be87348e83 0x245c4a085770d5a 0x1cc43a0850d0f1a) (w 0x24941d587290fca 0x150c4d0864d11ae 0x192c002837f09a2 0x1ca42f980008e53))))) (q (q (q (q (w 0x3ad2394c64b000a 0x192c0028da91832 0x1cc6326837f1342 0x81c11485811fad) (w 0x119c36289d30fca 0x130c2688fbf0a92 0x411c28685f311ea 0x145c0fb89410a3e)) (q (w 0x146c394864b000a 0x2dc155864d1342 0xdfc2f88f130bea 0x188407b853483ef) (w 0x33340fb8741992a 0xdfc1d5864b000a 0xe043f241f78be6 0xede11483b71fae))) (q (q (w 0x7de32681f7122d 0x16043f247318e62 0x411c1148fd7043e 0x81c1bf89a10c9a) (w 0x1d1e198841a8b03 0x3c3c3578e7f0e2d 0x8b411287970fca 0x160409887471172)) (q (w 0x192c002864d0daa 0x429c3cb4581840e 0x2ee410782190fca 0x245c0fb85811016) (w 0x37f22c0c7310c9a 0x1abe32688f52052 0x14438f83891c05 0x23541d587e5148a)))) (q (q (q (w 0x193440588391246 0xccc03f85b280a3 0x2de40f787970112 0x14440588f50e3e) (w 0x16042f986af1172 0x14398829f1282 0x268439489170c96 0x3efa028c64d06fe)) (q (w 0x1440b781852166 0x141bf864d1016 0x2b4a028c7290c96 0x301a199c16f14a6) (w 0x1cbc38286911dee 0x3efc2a483330a5a 0x4c45de8add0986 0x1abc45c83cf00a2))) (q (q (w 0x250448b85f30a3e 0x26843948731053e 0x1934325800506fe 0x1ce460040518b02) (w 0x103452b87030c46 0x250448b83cf0736 0x26843948731053e 0x1604326864b000a)) (q (w 0xcce1bf8051208e 0xe043f286ad00e5 0x15dc2568511096a 0x274435986910e66) (w 0x17c47898dad0e5e 0xeac2a483331172 0x17cc47a892311aa 0x1cc414f8941122e))))))) (q (q (q (q (q (q (w 0x192c00289a10e52 0x14482385810c9a 0xddc3b4407386fe 0x1426881f70e82) (w 0x235c1bf83ab0c96 0x7de2f987290c9a 0x1cc56983f5102d 0x152419988b90662)) (q (w 0xa7c4a081f71f7e 0x1ca448b864b000a 0x1cc4326837f1342 0x3a642f88f1280e7) (w 0x1524039880b0246 0x14482381f71f7e 0x1cc414f89410b02 0x26843258005122e))) (q (q (w 0x17cc47a872906fe 0x132c22040518c9a 0x342039c4390a2e 0x1ecc67740d1879e) (w 0x193448b837f00a2 0xa7e18980f283ef 0xdf4686433189a2 0x2ff43f286ad0e4a)) (q (w 0x1e3423789411b9e 0xcc4286851b1806 0x24944d083ab03ee 0x141bf84d111ae) (w 0xcc632689170c96 0x193448b821f076d 0xdfc4d0851f208e 0x187426a87aa8667)))) (q (q (q (w 0xc4c1bbc6290c66 0x192c00281f70756 0x32f21bec37f1342 0x145c1be8ef5177e) (w 0x193446b89250a36 0x192c00286290662 0x18a432e837f1342 0xdfc4d0864b000a)) (q (w 0xe061bf8ca686fb 0x173455483c7188d 0x34445c85f71e26 0x1cd43828a4b0ee2) (w 0x15dc823873d0e6e 0xe04286851f0666 0x14467789170a92 0xdfc1988fbf1342))) (q (q (w 0x19341be894103ee 0xdfc32f89a081a3 0xe262fb8f128703 0x14467783b78b9a) (w 0x19341be894103ee 0x130c14f458186fe 0x19943b789d11da6 0x7dc1d5880b0b02)) (q (w 0x34432580050c46 0xdfc1988fbf0a92 0xa7e326837d1282 0x260c5258c4518ed) (w 0x33bc2c086650eea 0xe042cf862300a2 0xcc47df854901a2 0x19341be894106fe))))) (q (q (q (q (w 0xc64201429f853e 0xdfc4d08cef0cfe 0xa7c45c83cf076e 0x25040fb805119de) (w 0x245c1bf864d06fa 0x2f141c4429f8c9a 0x15242bb87350ee2 0xa7c2868333122e)) (q (w 0xdf44a080d10c46 0x33bc1988fbf03ee 0x346028837f0c9a 0x208a0fbc3771de9) (w 0x1c3437c87670aaa 0x337214fc9dd0e76 0xfd400a43318466 0x8cc5c1433387e2))) (q (q (w 0xdde09f8203040a 0x247a1bec2331aa9 0xa147394381896a 0xe241b3891e8713) (w 0xede14e841a86cf 0x59c22f804b8096 0x2d41bb416782c6 0x16060c78a5286ef)) (q (w 0x15a2d9c5631ca1 0x171433c40578476 0x19fe4e3889c8b8b 0x208a2efc0330bbd) (w 0x1abe01981430276 0x411a359c3cf1759 0x151c4ff470d8066 0x35543d4471f8a8a)))) (q (q (q (w 0x410c1038b65173e 0x13a43dd84070a32 0x13a664f8004880f 0x1466203870d0f61) (w 0x21e2386d0390009 0x247a046c787011a 0x1c96409879f0432 0x40122c8c5911f45)) (q (w 0x1884002472995f2 0x18c631890188c43 0x2d62398c9bd0009 0x14d400247378002) (w 0x101e20387b08a6b 0x1d063c082130ef9 0x1d0411382170f49 0x6141e783b0842f))) (q (q (w 0x13462688004844f 0x121b0c60d06c1 0x186c002461d8c3a 0x187e30f80048c37) (w 0x13623a0c9a70009 0x18a400244d98c1a 0x132e26580048c53 0x12267c4cf0009)) (q (w 0x185c00244d589aa 0xd5e1ab80048c2f 0x121adc35b0009 0x2ab4002435986b2) (w 0x15fe306857e8e9b 0x123b6caf30009 0x2dac002477395c2 0x1df658e80048eeb)))))) (q (q (q (q (q (w 0x123c0cb590009 0x18345e4479d96c6 0x1ece5ea80048f47 0x123decb850009) (w 0x212c00247c7908e 0x1fce62680048fd7 0x12408c9570009 0x2fec002478d8f1a)) (q (w 0x205e60c80049027 0x12412cc210009 0x2164002482798ba 0x159630685649057) (w 0x32e2418cca50009 0x328400248378c1a 0x5e60bc8004907f 0xd7a421cc730009))) (q (q (w 0x32fc002435f8c1a 0x211e3068c0e908b 0x12425c60d19a1 0x1834697485998e2) (w 0x217e3068cda90bb 0x12431cc690009 0x35240024867943e 0x21ae6f6800490d3)) (q (w 0x12437ce4d0009 0x397c00248899c96 0x22de58a8004914b 0x1245fce5b0009) (w 0x360c00248e197f2 0x239e3068e0091c7 0x12475ced50009 0x325400248f39bbe)))) (q (q (q (w 0x243673e800491f7 0x122c6c58d0009 0x1d6c00249159d82 0x247665980048eb7) (w 0x12492cef50009 0x2f5c002492b930e 0x24be5a88004925b 0x18f2499c60d14b5)) (q (w 0x183482d463d8c1a 0x25163068fc2927b 0x12338c6710009 0x1fd4002494b9fde) (w 0x25465a780048feb 0x124a9c95d0009 0x383400244db89b6 0x6b630681ac92af))) (q (q (w 0x124acca6d0009 0x1e9c00244898912 0x600080048f4f 0x1216dc2db0009) (w 0x373c00240f381e6 0x171e2e3800492bb 0x123e4c7c90009 0x1b5400245d78bae)) (q (w 0x25863068dd08dab 0x123d7c7af0009 0x18cc002496395a2 0x9601280048c67) (w 0x124b4cda50009 0x309c00242bf857e 0xd4e1a9800492e3 0x12104c2090009))))) (q (q (q (q (w 0x1834249415b82b6 0xb2e16580048927 0x12430c60d10c1 0x1b6c00245e98bd2) (w 0x7ce0f980048db7 0x90a017c02f0009 0xd400242438c1a 0x18363158004806b)) (q (w 0x12315c6530009 0x19cc00244f589ea 0x30606080048ca7 0x12163c2c70009) (w 0x10fc002434f869e 0x3160628004887f 0x12043c0870009 0x1a7400241f783ee))) (q (q (w 0x1a7656e80048ce7 0x12248c4910009 0x2974002407380e6 0x18c6318800492e7) (w 0x228a002c7370009 0x2d7445d405980b2 0x1cde45887fb111e 0x38f24c0cb111f7d)) (q (w 0x21142c786170d2a 0xc1c2fd876b0eb6 0x29344c043078996 0x5bc3df8ce9060e) (w 0x2cc09f8203040e 0x130c2868281050a 0x68c0048ab110c2 0x1c01b86c11ac2)))) (q (q (q (w 0x13ec22f80388503 0x364a01cc4570a4a 0x2682183c5fb0bea 0x149609f8281072e) (w 0xa8c32b83630a0d 0x188c79b42a39b0e 0x3c4c67385ed10d2 0x29347458fbf19de)) (q (w 0xd8e2fd85f90bea 0x142c01f844d0545 0x219c29782430016 0xad41dd83631b0e) (w 0x5bc006800905fe 0x17ec2fc85f50ed6 0x26b470f800a807f 0xc241df80a3064a))) (q (q (w 0x35840d187bf007e 0x2cc52482810bea 0xfe09f83070a4a 0xc944d685910cb5) (w 0xfc1de83090146 0xc1c14085f51ac2 0xe5c29280b3027e 0x364a01fc13f0502)) (q (w 0x17d430a85f51dd6 0x192c63240a38bf6 0x2ce051803f0066 0x18c442188eb04c9) (w 0xee4209428184ae 0x94450a862103ea 0x17d414082570856 0x28c0cd819f0166)))))))) (q (q (q (q (q (q (w 0x3cda0fac03f0bf2 0x18744ee86230a9e 0x7d43e682551d36 0x20b405985f51bea) (w 0x283c12b87670bf6 0x5bc0cd819f0c5a 0x28e01f85f90146 0x67c6b18e9d18c9)) (q (w 0x1212059c03f0336 0xdec08d41f589a2 0x4040af84f3039e 0xd6c43184d50a0e) (w 0x1c5c080c1391962 0x2cc01f864d0c96 0x57e6b189ee8237 0x73e0598e8b0201))) (q (q (w 0xd5460683050789 0x57c09c8205039e 0x46e059803f0236 0x28c0fd8b65060d) (w 0xaf41e183c5015a 0xfc059811b0aea 0x1dac4b489a0807f 0xfc2ba8a1306be)) (q (w 0x284201fc0b30236 0x178431c40a38316 0x2b613886790cee 0x22ec45786c50fad) (w 0x46e3b4892e8167 0x139a09cc0290199 0xcc74541cf84d2 0x9465cf89b083f7)))) (q (q (q (w 0x14a138c1270aa5 0x31ac7624053886e 0x8ac3fb887320fa 0x20434b4281842a) (w 0x11443b88810a42 0x1a5a151c41318d6 0x114151816d03aa 0x1fdc10787d318d6)) (q (w 0xa8e103841318ee 0x2e7c1be8b6513dd 0x222c322888285ff 0x106470e8de2860b) (w 0x21cc3c387d307f2 0x8ac114821f0fee 0x1eb443e8207042a 0x105c1f98de2860f))) (q (q (w 0x88c43e435598ee 0xd7e10383550f0e 0x21f21b1c22510f9 0xd7c3fb437b841e) (w 0xd7e1b1887306f6 0x8b43fb8e1910e5 0xd7c3e9887d0432 0x4b4050801a86fb)) (q (w 0x35403a81268037 0x26c2ab43bb83fa 0x11c00d836d0776 0x6e4408877177e) (w 0xef62b48b2910e5 0x1f4c1be87870036 0x6e103830706be 0x58a183c2070779))))) (q (q (q (q (w 0xeec03a81c5024e 0x284138435f81aa 0x315a138c35f0136 0x1141b68faf1f6a) (w 0x81c1838271007a 0xd543fb401b8036 0x1f4c1b1837b10e6 0x21f200dc2070036)) (q (w 0x6c3d687d3043e 0x21cc115887c84e3 0x9c400d87ad1c32 0x1fdc10a887c84e3) (w 0x6e00d87ad04e2 0x6e00d837d0f0d 0x80c0788a6518ed 0x34ec09389ef029a))) (q (q (w 0x1e1c10f87ad040e 0x21f410787f70446 0x26c6bc414d8fa6 0x1e1c10787f7029a) (w 0x21f410f87ad0446 0xd8c439414d8fa6 0x378a0a6c7d3029a 0x49c2b48873186e)) (q (w 0x9c60a6820702c6 0xeec183c56910e5 0x9c408981c51bc6 0x81c06a80db00ea) (w 0x4b42b44271829a 0x43c20989ef10e6 0x1d410381d5038a 0xfc46f1412d829a)))) (q (q (q (w 0x26c05089ee838b 0x3740e286a086ab 0xcca0e2c14d040e 0x714064841319fe) (w 0x27bc07a856910e6 0xb40a68881024e 0x326138820702c6 0x1940ee8e8b09e9)) (q (w 0x32403a809f00d2 0x326138814d040e 0x37207acde3060d 0x4b60648207025a) (w 0x4b40a6811301e9 0x9c4064810f06aa 0x3ec30f40c9829a 0x4b6172840081eb))) (q (q (w 0x2454087800103b9 0x21cc2b4813106aa 0x81c4408c6b0c86 0x19c17741c5829a) (w 0x454087844313de 0x81c43b888103b6 0x2a40e24271829a 0x31ac0e2c8730ad2)) (q (w 0x9c6445814d04e2 0x44c35083f10389 0x222c0a6827118ae 0x21cc6358412838b) (w 0x81c0e2836d0ad2 0x11401e8047029a 0x31e06480c70196 0x15a41aa836d0d95)))))) (q (q (q (q (w 0x21f406382a310e6 0x32c01e814d040e 0xdb410040c78192 0x81c63588730ad2) (w 0x324022803d029a 0x2a8c09340cb818e 0x81c1b681fd02ae 0x31c064803d029a)) (q (w 0x105c43940c78196 0x32c10380c70ad2 0xdb44fd89ee818f 0x1fdc35582071be6) (w 0x31c3c3887d0432 0x1e1c43e8a37029a 0x378c14040c7818e 0x8ac43982290f0e))) (q (q (w 0x53406387ad10fa 0x32e261861a8193 0x32410a8e1d0fed 0x1eb41158873029a) (w 0x376a063c87d018e 0x13dc46040c9847e 0x5362d48c22824f 0x9bc0a68bbf1c65)) (q (w 0x5ec48741c58bc6 0x36d4467423f8fda 0x6a137c00d0026 0x5c12e401b8c96) (w 0x20d4107873e84bb 0x20d410c801884e3 0x6e019801a8503 0x35545b28b9f1045)))) (q (q (q (w 0x2c0c22f85028547 0x8ac10e42ef81aa 0x87470888b2843b 0x88c0d4421d880e) (w 0x6c11043078f2a 0x3b1c18c868c8037 0x1e9c07b891486ab 0x268207bc83109d2)) (q (w 0x2bc444088771806 0x52c3c3435f89a2 0x220425984b5110e 0x1a4031887d0297) (w 0x20ac4f7845b10f2 0x110c1af886f1022 0x21dc3b9874d15e2 0x13a41ad883f09a2))) (q (q (w 0xd7e440876901ee 0xd8e26886330609 0xd8c4468b3d1a19 0x2a043e9816f0fee) (w 0x4740638daf0a76 0x21f428684d10a16 0xd8e44080f71022 0x21bc4f78e5306bd)) (w 0x134443b8af11806 0x220407b84e906b6 0x6b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,18943649122957368540276134029824450600),(2,9335174027361251868786),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1139496477296320545),(14,239478555724302879372056982676053456799775627191435274),(15,995415378913509576),(16,1121499123834839191),(17,842260552030011537),(18,16376160370),(20,136905305284761),(23,842273745229897842),(25,1581239),(26,896319142465953906),(28,614083851533429878346638016647),(29,16174104672),(31,12550791327),(36,136901748514982),(37,7379566912182498173062),(40,16173719607),(41,136354006147224),(43,544759208005242478348265988236),(44,8855301948774091194429),(45,411078048925822023393198867443441444667426),(46,8377647825138995449960361045000223),(48,66497856896837421186105483),(53,1080966727188471920),(57,136903493533810),(59,873798944634888330),(62,27808651527870649867649038),(65,842273746303803527),(67,309519467786282299260091490318),(70,7600878292668978028559),(71,5111711971772808855189187672096916),(81,788217356501565579),(82,113813010653319),(85,932325396946477102),(86,76473450412170705508991157),(89,4746593936584871744530098501935146),(91,1425454),(93,9298280512273448853676),(95,104576031409769848825667615),(96,626472923923406661850783613042),(98,124257364500594),(99,12214255649),(100,106115422724241),(101,134155586125907),(102,1117024661265236065),(103,71334740848004539675189385),(104,483383),(105,3894658446553275118810354003574920),(112,4746623651378161906545765124399118),(113,66499000698567076326113426),(121,8338901214297434013810),(122,1098993768202395762),(123,8412733231536348250226),(128,842260551828660338),(129,824246153520562329),(130,703177750965524787600633831443),(131,113810125037713),(132,71946493676246668789299004826024402958),(133,8043618172539877081231),(134,52591188072104872689000474),(136,64383048328715367900954771),(141,1121524962358108274),(146,100614307520609),(147,1116998270368808993),(150,9298023808194401697969),(156,1080964526151614561),(163,13825917041),(165,3691844260383416687707673632301110),(166,9187564045973415370897),(168,594269858843580798572375916678),(169,9298212975317508284491),(173,1085470326815342670),(175,716152614362857526),(176,990912328102273183),(179,58336574443642661029150854),(180,1116993323237687393),(184,12765709902292852555850),(185,842273747041968275),(188,9335174021861613166706),(190,8634062628076712550547),(195,1292637001266692128),(206,986388934379659398),(212,810742502202245148),(213,981871590655615111),(214,8043708240133773901939),(215,986395533261389980),(217,100065357152390),(222,1116998271308333089),(223,309519165923766780675810918429),(225,9150666030035837517881),(226,76473745654648177092173969),(228,136352328040481),(229,995409330391179406),(230,87421443252366),(231,139104932987061),(232,12214993009),(235,76169447853639547732762748),(236,121508719665298),(245,106114483224721),(249,102816619323506),(250,8634062628074497851506),(251,76473745587108477205397618),(252,16107618448),(253,1581171),(260,102816619053134),(261,86871888756769),(262,9187527997933735002286),(264,264946673646399610962581856273),(267,711652313672458273),(270,105563586494497),(272,105563586428961),(275,94905288935630121780789279),(287,9150566931048664883227),(289,1103501769634365555),(294,18943669410329915909079727572120764447),(295,16912449651),(296,5903674262249270288480),(297,986402131606552718),(298,873796743799586950),(299,124804368777350),(300,111234457600773039487164461),(302,68916298710278198766231688),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(309,7121163875264222076958),(311,878307491057909793),(312,5756041752418271371295),(313,7195099482442398113937),(316,100062000963623),(318,10847144912192706764806),(320,5387097863744825597983),(323,1135043461982658740),(324,4746623636869502274452596613046304),(326,10588913037351588585514),(328,1621361843598065703),(330,9335133469124001595504),(331,4206308057702352912402),(332,972873188299301014),(335,343044507442738779007729504566237886537760),(336,128102769434758),(337,7084270387666558787648),(343,66497856833785376866967579),(344,9150296712868308394014),(345,10994736881380184383498),(347,55011733035045336729772046),(349,707149264002883720),(351,6899906538517925388402),(353,1925166),(354,3529515648332832312029105006829590),(355,70729097265501268822294642),(356,927828391099752463),(357,6936818045460558168178),(360,1414190210337841178),(362,3166841946426044110890936057734487742502641690),(363,7018308004812538888719964559761467),(364,9187577545777785454786),(365,58639839069350577887559794),(367,1139547609620979900),(368,70728580684588718048231560),(369,1139513521673158810),(373,102815008792729),(374,9298140911124588765262),(375,63476021841545175906762892),(377,98968060395688),(379,11585361481450729627674),(382,623992510003987374281532899375),(383,58337386131912050047328310),(384,8855364983772758269967),(386,16644489270),(387,54408008319310177917214753),(391,7748434236364347834515),(393,1859791),(401,1135009371148263485),(403,1135007168165814363),(405,824246153520488583),(406,7121258450856128413729),(408,869282149794168971),(409,8412584596254762442899),(412,932332544376094855),(414,8855419042361449373723),(415,932333094467510411),(417,11585073225236054728730),(419,36272091640008663909163026),(420,11289920815357093109778),(421,37782916774043986778521632),(422,100617462005907),(423,1058466319492538482),(425,132503701987442),(426,34156139369243294849949728),(427,102816619585650),(428,100617327632498),(429,75263971185720367130755126),(430,837769598330101906),(432,837768498751094899),(433,68312426362016162833645622),(435,136351724200056),(436,86447087842960514755067935),(439,708167594758010030823435526176),(440,1080964526017429616),(441,517249969341432039186687935647780430217282),(443,8043712767375585828999),(444,8276094665860160089353458796740640),(448,136347495555089),(451,1022419930287661190),(452,12282355847),(456,100615447625752),(462,56826413324833400894414988),(464,76473745654669071034810544),(466,344403642784541989143871934271339628847118),(468,9187564016834545131670),(470,27506087995559712257204238),(475,106114214789257),(480,1080949679992610849),(494,1139531116543754394),(495,37782916774041237999403034),(502,136903090692231),(510,4612095886679368613917),(511,76473561092630749182853276),(513,1695790),(515,105563317084184),(516,9298239982621621100591),(517,14020088509750865256508),(531,76472970792327787375550618),(535,9187564041576375804108),(536,37782289539703984942719001),(537,2398346975798534291481),(538,13490135175),(541,13825925267),(543,128655142576242),(544,118761350349000),(548,869297543829495962),(552,113263121064070),(553,1597555),(555,1117009269914534038),(556,8634004010904221769771),(558,8043618185727237677083),(560,12765556771658043711519),(565,869281050148413589),(566,57491484122092335728539755907505143818),(571,2031845),(576,9298140900131283918875),(577,4624914337871612715603280488677516),(579,1053962173263995018),(580,8412701686545599586418),(582,199018786078797),(583,23878683261842879380979743),(584,117108257243250),(585,1121516168143847539),(586,1135026963468754974),(588,1067481769178652810),(592,105563720712225),(594,37783211994024354503131168),(600,12987485177736650776608),(605,1012672734756945604285812719641),(611,1522279351851835410),(613,14295916658),(615,120410819158130),(616,14698569842),(618,14161174642),(619,827016490425324027076103684110),(620,981901281160478835),(621,139102516559986),(622,34458075608697675058839570),(624,596719441095838764395118460959),(625,113261912653878),(626,279798327561762288056119066655),(628,124259512238194),(630,23879015370789649801011222),(631,13356163207),(632,390660774542806199975480254115423709274138),(634,995408780903792754),(636,12282192019),(639,2535585955985303143781221217329166),(642,8412661165696778182803),(649,47153494035810483368894497),(650,12765583798203610259485),(652,10200817688),(657,136905372664009),(663,9335174029561348718773),(666,113259765194866),(671,309520072249192106574746091552),(682,20771479611373918284407259527203119136),(690,1121516167875862643),(693,1558361475721683018),(694,138553297944732),(695,75264044941183561890193543),(697,11585379519488806314010),(698,824254949747802251),(700,136353267196001),(701,194621209362531),(702,8412634140800210690201),(703,1859699),(704,120407194837145),(705,1121499123834757255),(709,124806650757288),(710,128107802738802),(718,14698569910),(720,299615645646426766219938103321),(723,13282196222757367775272),(726,981897976048525402),(727,475422173651522837803162501255),(728,864776898751496253),(729,1139531115805499549),(731,11142342363015744405542),(732,7708172341677700124820318760296474),(735,1121528261295644839),(737,37783211921946417352228890),(738,9335043406478376927403),(739,846779546564911218),(744,41875428411633556984606132144085139478),(745,131955221250145),(747,6899906529720154505330),(748,1116978473857425467),(749,199027308986435),(751,102816619421760),(754,1135009920837574749),(755,115462613950599),(756,128657558749298),(757,7121154864762405003294),(758,16912924796),(759,1135039063399170237),(766,136352327688256),(769,72544183090809514660061227),(770,1135039063197065312),(771,76472638710391065552306209),(772,139104932995265),(774,1121520566325100658),(775,869298093518168209),(779,134704335839346),(780,86446866482031630240448543),(781,134155586912370),(782,134155586650226),(783,134154512908402),(784,124258908258418),(786,9298212957725321977899),(787,309519165923766780676683456544),(788,139104933027954),(789,76473745596093685287944306),(790,842260551895662620),(791,1053963273782313099),(792,9335133493863415980146),(793,1139547610090717298),(794,1558361475654434842),(795,8634062628076712738963),(797,16644177936),(798,1117027409843110003),(799,65289410557456870878118033),(800,1134992874849968189),(808,824246153520504977),(809,1139531664957284466),(810,105563720744993),(812,623977999019889840703725232160),(817,564567458592812481988309205140),(822,309512515282083774287235506198),(824,58639654480303854760050802),(825,614085060385566118166249226354),(826,105563317993505),(830,14351864145614343323654),(831,136129065463146919049809389030130734678022),(832,14499438098204019736582),(833,19647258389713345988214801),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(839,3514655),(840,3547451),(841,37782916774058281973399612),(843,7121235930108675588232),(844,76169411027718040785748122),(845,120410349166739),(846,120411019985010),(847,14462490561363849658374),(849,2031671),(850,3449113),(851,3547417),(852,1288114715712815135),(854,837755300987322429),(855,100615448510528),(856,3514653),(857,114857140314784724117102651),(858,3383583),(862,16712106137),(863,3547423),(865,932341340804661275),(866,37782879876059936313393181),(867,3187043),(868,3186983),(870,3186987),(871,13023964301730452537376),(872,3350823),(873,14647165200672710262850),(874,118757927313522),(875,19647258394225192691089440),(877,1121516714007257202),(878,3481903),(880,128107601871054),(881,282280554095039643588122443794),(883,1080969473349263407),(884,3383607),(885,708167596529302768272017711126),(886,3383611),(887,1116993322700849286),(890,41875550224940676663520618621694238746),(891,8080520683831348682891),(892,80273610948675),(895,95662813470735),(898,3547457),(899,986375740105891990),(900,986391134678147211),(901,14942313105852063088706),(902,1032479775902164654429017956383),(903,711649014735487006),(904,15052993570294320398402),(905,106113543651481),(906,5866744738157469376545),(907,80273610948710),(908,3383631),(909,3481935),(911,117269494288334069109948482),(912,240188176272918688670088126495),(914,1116979578671136801),(915,13356005721448725102666),(916,148570637919755583192276615182),(918,3514715),(920,1139547609016713330),(923,6369256037378551627566080588136495),(924,3514721),(925,1080944184179867760),(927,702641815480746012),(928,7158178972145177116786),(930,34156139382775536758947882),(931,132504104575136),(932,100617260425262),(934,120410080493682),(936,277331515939597768003812868140),(937,34155069282441135797829663),(938,1116972981198831736),(942,264948790484262719457119920175),(945,297140974714950986839901093940),(946,594269253716565678909459382412),(947,1053922586415644778),(948,1917155),(949,1859759),(950,1017928977057505394),(952,3416445),(954,9298276030116244635762),(955,792357796324581012256233742368),(957,3383659),(958,8670811988389457387634),(959,528181378281776867204016186337521666637856),(960,1139547610761887858),(961,8892168412026620747834),(962,10588940040805330313248),(966,76473745596115128784797810),(970,810742502202146832),(974,1121511768218574962),(977,981903480251269235),(979,124255217016946),(980,684627416971264024),(981,851282596369686674),(983,579414578187675272741955616882),(985,139103389261938),(986,136355213410382),(990,100615985455218),(993,65287528696793287098974222),(995,124259646742642),(996,58639839069354975934070898),(998,7158178969948368552070),(999,1418702609883955260),(1000,15791237168294584082458),(1005,11678310537),(1007,63774416067403188022100000),(1009,16913465468),(1011,105565331374113),(1013,124259109585010),(1017,136904366006386),(1018,102816619348082),(1028,75264487577456443579949209),(1032,120411020378226),(1033,118759537926258),(1035,136903694655602),(1037,463044586721198944640872071222),(1039,837749804301860922),(1041,864771402066083904),(1042,842273747310542962),(1043,124259378307186),(1044,8634058098081557733406),(1046,927821796849270862),(1050,80273610948704),(1051,56221802904120042653270131),(1053,57124143269711187126960142),(1054,129206442180705),(1055,124259512262770),(1057,1121520564580032626),(1059,1135041810500395123),(1061,56221802904120042653343859),(1063,1135006073687965820),(1064,1026942225236975816),(1065,824246703410618513),(1066,27808651527886044909617183),(1068,559615093345517799776568885302),(1069,139104932790453),(1070,121510196109427),(1071,9298280541410305564787),(1072,981904029939548275),(1074,824246703410585742),(1075,1139547610090455154),(1077,9298276030114096889970),(1078,66496823744058005491163275),(1079,120411019862130),(1092,134155586986098),(1102,123314123386405014953541657),(1106,102816619225202),(1115,1099002566443196530),(1119,846779546565165170),(1128,23879015370781403396653070),(1129,10589255339508490526746),(1133,1292583126337929242),(1136,102816619479154),(1137,1139547610761625714),(1139,74053569464437609954656371),(1141,138555109695602),(1145,139104932921458),(1149,8338874179505261527154),(1154,981883686357368922),(1158,120407999996018),(1162,1026941121899708530),(1166,9003065053099081228402),(1170,1139547609687883890),(1171,118761148833927),(1173,139104932790386),(1174,1139534962821079154),(1175,1121520564311597170),(1177,2031731),(1179,842261101920067731),(1182,13825368142),(1186,136353267212366),(1189,1139547611029889138),(1192,124257096065138),(1193,1017933924591100018),(1195,12282126450),(1196,5132014186905821114195706867966066),(1197,864786795631353905),(1198,120960977551474),(1199,136355549659256),(1200,76171514195255766464135283),(1201,842273747041992818),(1202,58639839069354977142194310),(1203,1058466873409683663),(1205,37783396411922195417620512),(1206,10551947470165694996502),(1207,5132029044302060292531397067882630),(1208,846779546565034098),(1209,120406120915058),(1210,1292568830941724704),(1211,837722313356206107),(1212,1026940025743884441),(1213,3383599),(1214,981886980193509403),(1215,986376289995858059),(1217,131951059845217),(1218,1080950781651984414),(1223,11806425149669892284448),(1224,8855419025868775497821),(1225,14206428078128464511811598),(1227,824246703410520199),(1228,129361814882671981582589978),(1230,10551947470165694996494),(1232,2031798),(1233,11142315338119512449038),(1234,105563720646689),(1236,14630723674),(1237,100615985512590),(1241,10551974489564368805902),(1243,19647258443765338347929626),(1244,309514328670813196232205615135),(1245,16712007833),(1247,19647258394216945615552526),(1248,27808651491859996669722653),(1249,87971601784974),(1253,132504104542368),(1255,87421510336647),(1256,3383643),(1257,29319845736440270149992480),(1258,2842939),(1259,3416379),(1260,2580767),(1261,309519165923766794971609792538),(1262,1134987379708313724),(1263,6862904954082770862138),(1264,1139531664957218976),(1265,1139531116141191322),(1266,34154552733070276633559054),(1267,14765744323),(1268,68916852234211894783967389),(1270,14508844018487257410486286),(1271,819735405792378934),(1273,1139516820342284448),(1274,9335079443522806939842),(1276,614054529363309102598229131288),(1278,932347937941610635),(1279,14315123807345938333762),(1281,16644784218),(1283,842270997591875723),(1284,29319845722916825407553568),(1285,58035339135439730027274273),(1286,824241204979908742),(1290,1597590),(1292,856720401243413320762238025787),(1296,19647258394225192422604814),(1297,120407261962387),(1299,3416411),(1301,1085473624679514269),(1302,1139543209829310624),(1305,837755299443515453),(1306,19647110820264355939139598),(1307,927841585306451985),(1310,58035339139943329654644769),(1311,14508844000472858901004302),(1312,14295441555),(1313,95668787273862),(1314,837756402579324955),(1316,2040037),(1317,3481969),(1318,138553096110173),(1319,94905289007684416478355482),(1320,19647110820272602746191886),(1322,986407079945748630),(1323,37783211921949166198521888),(1324,986403780672577675),(1328,2170465435547780508135207559380998),(1329,11142315338119445266446),(1331,6235720160275852370055),(1332,50780788071051228687237254),(1333,19647258394225192691040270),(1335,986375739971518560),(1336,113263053447302),(1338,1116976274834137143),(1341,720663362091008139),(1343,9150422825756194070571),(1345,1715904447336824858),(1346,932333094467453063),(1348,1134992874514653275),(1351,131951999713310),(1352,87421308977176),(1353,76472970792326687528386754),(1356,3481963),(1358,3416427),(1360,14698438810),(1362,9335151511563212128460),(1363,1080943079768596527),(1364,14020088508102268911676),(1365,118761148981398),(1367,7084252354570109820987),(1368,14094229639),(1370,70730204160229228344852615),(1373,115462613680263),(1374,7084387452663326171179),(1377,1121528263107739816),(1379,100616052662419),(1380,7121280982050149761170),(1381,123617277192009961460531234),(1382,4612172457219889520669),(1383,720663361889640587),(1386,12953428128),(1387,7121262956105425625142),(1388,132504104591520),(1394,14094508182),(1395,309514329630174497402702397472),(1400,120410617782426),(1402,124806851911818),(1403,18136064199188913963876366),(1404,1292566082363932698),(1406,8634067138824709456076),(1407,11806479192865420607517),(1410,106115489833113),(1411,32342344752912628957028366),(1414,12765709902292852490266),(1416,29319845736440270149648410),(1419,12987070831177367224352),(1420,932333094467485841),(1423,1080977172481187894),(1424,131955221250102),(1426,106114214789265),(1429,139101174456480),(1430,4612122915974116999197),(1432,1139531116342124698),(1434,106115422724249),(1435,932332544376094859),(1439,6715317473095985897526),(1441,14497235079),(1446,100617260744872),(1451,61355900246275644908060686),(1453,819734303528837174),(1454,94904624852840169098043423),(1458,87421711687819),(1462,14094360711),(1464,10551785325185745502233),(1465,1558330689396105298),(1467,87971601760395),(1469,96718234826095207838384153),(1473,981886983818403975),(1475,12282150963),(1477,14020088505352482938909),(1479,309519165923766794971811274812),(1481,1860037229746470938),(1485,19647258430245742634549270),(1486,1139544860908806301),(1487,87971601719431),(1488,37783211944482009621430304),(1490,1085473625619144864),(1492,5132066196407620016681475903127746),(1493,14496743507),(1499,7383693401798483610300883088785451),(1500,864777996719628321),(1502,118761349963929),(1503,9335079443521531822237),(1504,8597155608787634299030),(1507,1139516820409286813),(1509,1558361475721682970),(1517,8412584596254762442891),(1519,132504104444049),(1520,7564079388915934544008),(1524,1950141653927059482),(1526,1135043461982617789),(1530,932356186828955787),(1534,8412710713539151020189),(1535,1139544862318362829),(1537,1121521666105114818),(1539,11806479192865622130720),(1540,11806479192865622065184),(1544,7969754636150751019153),(1547,123615100291544634567647238),(1549,986402128519151755),(1553,1085497268139040913),(1557,6715326495144419672203),(1558,932347937874485393),(1559,11806479192865420779552),(1561,139104932790485),(1563,106115020071065),(1565,8412701696994047139994),(1568,1026942225169875094),(1569,282280554205729115229634494482),(1573,106115489833105),(1575,117269494144196338226946082),(1576,37781330205425513064038426),(1577,122407096840658888262115334),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,1139531114798727325),(1596,65893947393870761792094364),(1597,1855536378965327904),(1598,94905289007702009469853725),(1599,66800715464475091397607563),(1606,9298023808193931911324),(1609,873796744135131270),(1611,115462546571407),(1612,115462546571398),(1619,16376332470),(1620,2031809),(1622,117111881121927),(1623,122406174417886809864421391),(1624,102815075917971),(1626,2398346971400487747601),(1627,1914088672081821738),(1629,2089335797133173826439968242941962),(1630,9335151499467107565724),(1632,309519165923789295375412863002),(1634,1769667),(1635,12550856851),(1636,132504104689837),(1638,1974499),(1639,8670987648569556943002),(1643,7158160955549053763722),(1644,856725237389638869256136818714),(1648,113262583488576),(1651,13825917006),(1652,1491040),(1655,16107618416),(1656,12214739023),(1657,16107815094),(1659,105565330923584),(1660,12886392896),(1662,131955221332032),(1663,106114214731921),(1664,86869002543134),(1666,131948241231951),(1667,136355549659257),(1668,7600896314770914394139),(1669,8855274911783164182555),(1670,12987070831177165439005),(1672,131955221053470),(1673,12215107614),(1675,7600923336362504347663),(1679,837768498281513018),(1680,788217906391621767),(1682,837748702038319162),(1686,927843785403801658),(1688,810742502202261534),(1689,105562780868672),(1690,105562780590144),(1691,13577312604388730609711),(1693,87421443252359),(1694,65289410570967669760229511),(1697,716157561896435770),(1698,837748703112208442),(1699,128652525052010),(1702,1080983771161567322),(1705,8855504605810728960144),(1706,87971601817747),(1710,1080977173152276544),(1711,1080977169931051024),(1713,824246152782233734),(1715,824246152782291087),(1716,986391685037899935),(1717,510083890325488161882828259462),(1719,1053921484756230223),(1720,16644964558),(1721,1116971880478941263),(1724,106113543643278),(1727,7416311777693990502540),(1728,16644964464),(1730,106115422920864),(1733,6530908598401405993108),(1737,16107815056),(1738,7969939295830436675730),(1740,869297544030838929),(1745,10604142622),(1748,136905372663977),(1753,11585037196439035723823),(1754,58034269170230913495998497),(1755,9298140884736309698590),(1756,8043694749126906568850),(1757,128106997809320),(1758,106114617516192),(1760,134704335896755),(1766,7121294485151041167390),(1769,8855121781696299016225),(1770,16711827657),(1773,106115422748829),(1774,896308694488260742),(1777,7121262966551994310710),(1778,7600878300365559554063),(1779,1121521666105172172),(1780,10067058771),(1781,1134993977985957921),(1783,837756402579759239),(1784,37783211921949165929889821),(1785,932333094467477639),(1789,1135020365459718241),(1790,79171683098703),(1795,12282093703),(1797,824246703410618515),(1801,7584137295),(1803,824246703410593945),(1804,139101174227101),(1806,106115020087453),(1810,13087727775),(1812,13355924648408021327914),(1816,12282380441),(1817,1139543211641249949),(1818,16107069552),(1819,6973661979718022447240),(1831,1012654900665982928595003260938),(1833,1058466323049701515),(1841,8412557571358731853959),(1847,12483739706),(1855,14496686215),(1857,37783211944481459865616416),(1859,1026919682631098536),(1860,927840490828922958),(1861,1491059),(1862,14630674522),(1865,12483190842),(1867,981897975645864011),(1868,264946977058585753522872246294),(1870,80273610948663),(1874,8633913996085943459883),(1875,98967590600800),(1876,47153494062834282639663137),(1877,702645114417979425),(1879,86871620321313),(1880,225322920576877649162462814222),(1881,54408008319310178454085665),(1882,98967590600806),(1883,139101174407328),(1884,139104395731126),(1886,16643940448),(1889,12322780866295170981919),(1891,11806425149670160719904),(1892,264943047090355745753244368913),(1895,23878056036510077672480790),(1897,12765561280206010277919),(1901,869298093786661009),(1902,27808651491857247890653210),(1910,27808651527885493341773846),(1911,1445740694684819470),(1912,12765583798204147130397),(1913,11584825526706189361181),(1917,106114684543129),(1918,131954281414720),(1925,52174511276858908223245567086349860904),(1927,8892109854235006476430),(1928,264946673646399610962649014286),(1929,15704965226),(1930,453113559839192391425502478367),(1932,86441553765684210439553055),(1934,282280555164973319511150526504),(1937,130872971697813208642609166),(1939,14508844000472858901004305),(1942,927847086018904097),(1949,1002758937318736161087940681743),(1952,10551893420373096783894),(1953,282280554095039643588122443799),(1954,626470506071704371203474423965),(1955,8892357563211104788625),(1957,23878683284360327426474001),(1958,1139543211641364653),(1960,7158160957197448724614),(1962,942176),(1965,9298140877039728304144),(1968,9298239962829606625341),(1969,12214992912),(1970,100065222598735),(1971,113261912653921),(1972,564566551271195428713596698780),(1974,991328),(1975,2031712),(1976,12802864628353636720666),(1977,309517351944682983435171766286),(1983,12282282137),(1985,1059696320886729280101571313679),(1986,12215091228),(1987,16644292638),(1988,12802864578875546091543),(1991,39880734559233546583228197735198982283),(1992,846779545893945483),(1993,1135039055814991951),(1995,7637672708777528352904),(1996,6235720156976579199116),(1997,792357796324418850233786949664),(2000,136349106462736),(2004,981886983952621703),(2006,66498483964537087903039633),(2008,66196547657538609962229900),(2009,264946673867810079443064709137),(2011,873798942822842502),(2012,9150639005139001606187),(2013,23878388113937700028153887),(2015,14631223386),(2020,37783396411922195417628704),(2022,166029410197518),(2026,1080977172749623354),(2030,8855491110951476633678),(2031,1080949678986092572),(2033,16644915306),(2034,1080962878159519856),(2036,9298212975316300472413),(2040,1974318),(2043,16644571200),(2046,309517351501898090115840081937),(2050,10551803340134145040398),(2051,32342344752912630030786589),(2058,7600896314764337471503),(2065,8855491099955487432747),(2068,132504104411281),(2069,15704416362),(2070,10551974491763392094230),(2078,8855301930079440609313),(2083,12215058456),(2084,139101174210705),(2088,711654513232846881),(2092,16644685902),(2094,8855247897882786537551),(2099,1139516820207952017),(2121,7600761203479598972961),(2122,8855139800492855271457),(2123,8855139800491848491041),(2126,940910601039015841510602686524),(2127,264946977058585738679398121486),(2128,16644522042),(2131,106114483200145),(2138,115462546841750),(2139,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35406b8de30489 0x142c55d802b011a 0x7b40f7811d0112 0x68c35a87f7018e) (w 0x1b6c28685770e66 0x15c442c849f10de 0xd6c0b78199034e 0x20fc26880c70eea)) (q (w 0x1f1c2a1888101ee 0x1cf45f48c40811b 0x21f404685770abe 0x21643fb886f0a1a) (w 0x134406381a70346 0x2362a1888101ee 0x232182c35b0609 0x52a046c30502de))) (q (q (w 0x110c43c887d0936 0x1134227802b104e 0x69c42c897310de 0x2344ae853b06c6) (w 0x21dc274883f01ee 0x2c82046c4d11102 0x234189808d199a 0x106c19d9096811b)) (q (w 0xc1628988228297 0x6441a822d1045 0x1060208162845b 0xc4e1918aaf1185) (w 0x11da19dc76f0d65 0xf8c20c435b9492 0xd8e6da883486bf 0x132a1b6c9a5013e)))) (q (q (q (w 0x24ac40a437b9b46 0x3342fd80b70aaa 0xcc3fd87fd100e 0x20342f9880f124e) (w 0x1b426c89630ff2 0x201423d847d00de 0xdec09a80330942 0x3e427e89270e1e)) (q (w 0xdf62f98a8e86f7 0xdf41ddc09f0955 0x249c280870f06f6 0x30221bdc0f909fa) (w 0x18ac1b889dd0632 0x8243aa881f0be6 0x1ad432486450df6 0x1ea438b821303e2))) (q (q (w 0x984411807704ca 0x12ac044809f0156 0x3e4215811d0946 0x4d427e89270066) (w 0x1734159407786b6 0x1a142ca86cd0c02 0x924604889b113e 0xace2fb85d08157)) (q (w 0x42844d185f71fc5 0xb3c05582b31256 0x27b41b5804f051e 0x263c76380b9147e) (w 0x1b7452582f1154e 0x7c435a86fb0d76 0x84445d40ab8112 0x22c444787b10f16))))) (q (q (q (q (w 0x2e410b80aa8173 0xcc08e895b0bee 0x82405b8135124e 0x253a055c5f30946) (w 0x26fc6c083cf1256 0x2ac45e8dd31146 0x1b9c0448135023a 0x8242f98033016e)) (q (w 0x17ec27e84d10946 0x40aa055c37b00ee 0x192444f85f70556 0x9d449980490173) (w 0x2ac4d28a3f13da 0x17cc2fd80b70dce 0xdec03b8033023a 0x236a03bc4ab0112))) (q (q (w 0x1682055c96d030a 0x246c48b87bb0c0a 0x5a4552891f1166 0x1e8c121849309d6) (w 0x3dba108c9270066 0x185c106416982d2 0x110c0b4865d0cbe 0x249c21582110996)) (q (w 0x17cc250835b016e 0x11ec23e806d0bf6 0x13f401980f908e2 0x249c7db8077026a) (w 0x1de07c842b09fa 0x5a6031806d03b9 0x1da106c23b10d9 0xc8c44740778a02)))) (q (q (q (w 0x9e416242118626 0x8f40ee42179236 0x90e140870e83bb 0x1344147c0771d15) (w 0xb1603b8d128567 0xb3e43d80ab10e1 0x5a610381690ca9 0x3c9c13cc4bf04f1)) (q (w 0x17ec67780b70636 0x65410683139ec6 0x5142f982c5023a 0xc8e07c8077000e) (w 0xdee30b8aa51919 0x9041bd806d0789 0x31e402380d501ae 0x11c403780630886))) (q (q (w 0xd6c215809f0776 0x47419183138626 0x17cc16285f70566 0x514280828f0996) (w 0xc8e07c8077000e 0xc4e26585f30625 0x3bf405b8cb51ec5 0x1841bdc3c707c6)) (q (w 0x3e5c0ca85f30bf6 0xc8c0aa81570626 0xacc2fb8501023a 0x1c0a2828f058a) (w 0x2142030c0f900ee 0xeec03a823b1afe 0xf0a0aac35b013e 0x12ac2fd806f06f6)))))) (q (q (q (q (q (w 0x33ba189c5f3032a 0x1b9c51f8f6304f2 0x2c403380b70892 0x6540aa83130112) (w 0x24ac4d040b18be6 0x47403080b10ada 0xa3c16282b309fa 0x1dc00381450a02)) (q (w 0x3bb47df406181f2 0x21f2058c4c31cde 0x3efc068892b064e 0x18405889a11cde) (w 0x13f415982c5051e 0x120a030c11d00ee 0x27c1dd847100c6 0x26946ed820a80c7))) (q (q (w 0xd6c03140b1840e 0x5560688e6e80c7 0x81c06380630162 0x10ac003814500c2) (w 0x132c280807701f2 0x5544f74061851e 0x33bc25f821680c7 0x17ec05b8f630be6)) (q (w 0x3e408e81b30266 0x2c603082c500ee 0xf141df81c10355 0x193432e82cf0c2e) (w 0x329a0d5c4c31342 0x7b20e0c3c50c2e 0x227c0e0816f11b6 0x2f840d589070156)))) (q (q (q (w 0x17ec1708463090e 0x474013802d014a 0xacc27e80770986 0x2c403082c50bee) (w 0x1dc07c81b3051e 0x41245f641ab80c2 0x55c30e865f03ca 0x51464982711b76)) (q (w 0x364013829d02a2 0x10dc24d849717c2 0x3e425585f3090e 0xacc28084fd00ee) (w 0x17dc0308769058a 0xa3c265842b0162 0x3a72013c1ab040e 0x18407c8027005a))) (q (q (w 0x17ec03b81ab018e 0x33a4016c141004f 0xb407c81b280c3 0x2c60138077827e) (w 0x8420a8c4bf1ec5 0x173434983c70786 0x2d944958a890bda 0x5447458fbf1342)) (q (w 0x1b40378f1319de 0x13f4058847b08fa 0x118c01680270986 0x1672030c5f300c2) (w 0x164c35640b1805a 0x2a641e186010b76 0x1a4c39583c71496 0x17b452685cd0a56))))) (q (q (q (q (w 0x3d8c05b892b0636 0x17ec4d08fbf19de 0x80411982391e26 0x6cc057806d00de) (w 0x3e426187a30be6 0x13f409f8463005a 0x9c03080b10a02 0x18474584ca80c3)) (q (w 0x11f40d94061805a 0x9c07c813f00c2 0x14045fa402d805a 0x9c03b8027005a) (w 0x3247c78070804f 0x7e40ca80750476 0x331431087411b2a 0xb63b480f31686))) (q (q (w 0x3cc0168c2d03f1 0x129c2fb87690bf6 0x3a2c01385030952 0x1860578330805b) (w 0xb62f980330059 0x7741f18e8b0ce5 0x1ec11e803303b6 0x3a2c3b488fa80db)) (q (w 0x25e403681950bee 0x9c01681590a3e 0xcc00381450026 0x1ec06a402d86b6) (w 0x25e411e8d9300ca 0x1a5a036c35b0026 0x446c98071866a 0x1b40ed83f107ea)))) (q (q (q (w 0x5640ae897900f6 0x1c0a2823d0026 0x1b61ad802d0066 0x1c0a2823d076d) (w 0xd6c5ed40778066 0x3ce26c80008163 0x1dc07cc0b11609 0x5b40198007028a)) (q (w 0xcc0038145047a 0x8f456a406d80da 0x1ec63f81e080ef 0x443078d9280f7) (w 0x1b4089802d00ee 0xd6c0198007028a 0x1c40168d9280ef 0x55c03b80b103aa))) (q (q (w 0xcc003814500da 0x1b62d589ba805b 0xb407c823d1395 0xb60198007028a) (w 0x1c60998cc504c5 0x1de1ad8c031b29 0x25e207cc35b0885 0xd6c4fa414586b6)) (q (w 0x55e1ad850482a3 0x4200ac35b0029 0xd6c005401186b6 0x5661ad8c028017) (w 0x1e320aec35b1751 0xd6c5fe416d86b6 0x7061ad857c8357 0x2a4a0eec35b177d))))))) (q (q (q (q (q (q (w 0xd6c6f3421786b6 0x9c61ad8e62847b 0x245213cc35b1881 0xd6c743428f86b6) (w 0xb161ad8c3a8567 0x109a167c35b0911 0xd6c7a342e186b6 0xc6e1ad83a48627)) (q (w 0x27a2191c35b1ed1 0xd6c217432786b6 0xdee1ad86628663 0x3021bec35b0add) (w 0xd6c7a240c186b6 0xcce1ad8332874b 0x9721dec35b12b1 0xd6c07b425d86b6))) (q (q (w 0xd6e0198ce881ef 0x1221f9cacb0819 0x9b6136827184e2 0x1182200c4710479) (w 0x5c220bc4230842 0x1ff20b8c4230842 0x108420b85310d86 0x193446a44278846)) (q (w 0x1ff410d88cc885f 0x12cc46644439156 0x5561bf8154889b 0x1f6415583cd136d) (w 0x69c0cb86551122 0xcc455816f0342 0x117e46c842f10ea 0x572230c64511a9)))) (q (q (q (w 0x113446e415d8ab6 0x11de2fb88c488e3 0xc6422f447d88e2 0x11ec3a685fb10ae) (w 0x11f421f85e70df2 0x23742688471118a 0x10bc43a80331156 0x215a23ec5f308bf)) (q (w 0x234404c84838bea 0x117c210841f02de 0xcc45587fd0436 0x1216466842f10ea) (w 0xa3c08e84ed0905 0x107c3fe821b090a 0x21d401988ab0842 0x231422f88cd085e))) (q (q (w 0x13bc0ce445f88fa 0x117c0a0828f0a16 0x676217887509a2 0x18a44958bff02b1) (w 0x117c2f9800088bf 0x67420e864511ca 0x1434359441d91aa 0x86c0ad8b171122)) (q (w 0x22ac210841f1d86 0x152421788750066 0x1dbc399872b0e36 0x674464817113a2) (w 0x1d743fa889082b7 0x17c42f988d9118a 0x215c0ad87fd0282 0x21d421184250bea))))) (q (q (q (q (w 0x6744648549085e 0x5c625886b282b7 0x23a4230815b11c9 0x11c40adc8cd083a) (w 0x107621788750412 0x107e1e3816f12e1 0xeb2230c46111c9 0x22405787fd0886)) (q (w 0x21d401984230842 0x22440ce88c9085e 0x1ff21d6c8c5083a 0x14c420b816f1356) (w 0x17041d6874b0e5a 0x236421f82ab0df2 0x108c212842108ee 0x674464841d1122))) (q (q (w 0x2314217887507da 0x1cb44cc87d8875b 0x15d421380a302de 0x224401988ab0282) (w 0x23140ce88c9083a 0x23a2213c42f10ea 0x176c39385cb11c6 0x2374212842111b2)) (q (w 0x1f441e385f702b6 0x1cac396811d1532 0x110c20b81850156 0x108c21084270ffa) (w 0x232420e88910066 0xeb442b88c5033a 0x10fa0cec42f10ea 0x67437c44178bf2)))) (q (q (q (w 0xfb41d68857082e 0x1184462842f10ea 0x56e0ad88dd089a 0x3bca0cec64911a9) (w 0x6740ad43ad879a 0x9b42c182b282b7 0x9b62b88afc833b 0x7ba1e6c6491171)) (q (w 0x393a049c0930306 0x38a220bc15b023e 0x1c6c54c8ec30b2e 0x22ca20ec4670e56) (w 0x10863fd8185161a 0x108446186331fed 0x16d466c84c30ed2 0x10743fd81850a4e))) (q (q (w 0xf3445c84a30ff6 0x42da20ec4670556 0x208a210c5b50946 0x117a211c32b16ca) (w 0x22b47fb84258002 0x10841e685270946 0x10ec2118d348843 0x194421144278946)) (q (w 0x230c21380b28847 0xaac2da84a30842 0x2ce45c8cf7083a 0x3d4220ec64d018d) (w 0x6441c386210856 0xe1e4528357032a 0x1722210c97503dd 0x17c466783c30bde)))))) (q (q (q (q (q (w 0x3e2160c2c108fe 0x68c4e744278992 0x110e0508204885f 0x1354285844b0a69) (w 0x117e23c874c889b 0xce2088c4cd0221 0x8c44294461827e 0x11de57c81ec88e3)) (q (w 0x16c2137c01704dd 0xf1c467892105b6 0x11f60c2847685b7 0x35aa0ebd0a703ad) (w 0x62400780090ca2 0x2d944ee4189826e 0x7b2241c6510656 0x12160ad81f11e76))) (q (q (w 0x234274895104a9 0x33ba243c6490c9a 0x1cea244ce35114a 0x33ba24fc1a5034e) (w 0x11e410b44a789f2 0x38d41674479889a 0x3c2a253c4a719de 0x1a44207840d0526)) (q (w 0x27641d644cb8e0a 0x8c46c943ada05a 0x192c28f86d4899b 0x4e2273c8870d46) (w 0x4e6273891b0012 0x139e4c890950aed 0x12c639c84b10a0d 0x3552275c5f7087d)))) (q (q (q (w 0x13ac67744ef840e 0x13366aa84cd1c6a 0x246c2738de91de1 0x1cb439c87e91216) (w 0x5ec1d580590fa2 0x4dc48587e90066 0x1662538139099a 0x16602c80d1110d)) (q (w 0x228c0cd864b0201 0x331c443410180b2 0x16602c88a30202 0xf1c1e787c91145) (w 0xcc45e80170012 0x4de0198cee8203 0x4e62338bb71c51 0x4a609483590725))) (q (q (w 0x22f44a781011ec1 0xd1c1d841018066 0x2c4439e84df0d22 0x4042a48b171d06) (w 0x7cc4518731129e 0x129c48580df0c9e 0x22f410d835906fe 0x246c02c880f0066)) (q (w 0x37e409850d09aa 0x136c4a781011f91 0x4ec06f894d08ae 0xd64253890b09aa) (w 0x203c01988bd0436 0x37e094891b00b2 0xc3a080c12b0a0d 0x56c530412989aa))))) (q (q (q (q (w 0x115e0ad868683e7 0x1b4a266c15b0d11 0x56c38544e782b6 0x13de0ad89fe89e7) (w 0x19f227cc15b0e21 0x56c340450182b6 0xdce0ad83728a0b 0x314a289c15b0ec5)) (q (w 0x56c60b452182b6 0x14ae0ad8cba8a4b 0x15522a7c15b0ea1 0x56c657455382b6) (w 0x4260ad81088aab 0x1722abc15b1139 0x56c00e405d82b6 0xb560ad82d4803b))) (q (q (w 0x13c21bcc15b06f1 0x56c38f44f182b6 0x56e0ad867e8ab7 0x196c14d88e119dd) (w 0x33ba14ac629052a 0x42b4c4a30412 0x253c14a89250a4e 0x1df4354880e852b)) (q (w 0x122412b85d70fea 0x12266778769198e 0x188c296841f0815 0x15243b688b70986) (w 0x1cf435f848919de 0x1cd43b8873313a2 0x258a14ac295162e 0x10141528387870e)))) (q (q (q (w 0x99c08e82cb1326 0x253413a894b04d2 0x229447088250fea 0x84c03580b7074e) (w 0x3d021d3c033117a 0x4740a182cb030e 0xc041d38393030f 0xd5c45e80b70426)) (q (w 0x23e4677803300d6 0x61c3fa441f901e 0x26cc02a81ec830f 0x1c1435f86a7003a) (w 0x1f142bb8a750e7a 0x4cc2a18077110e 0x14ec578811d0286 0x237c4208929051e))) (q (q (w 0x21bc28684a709a2 0x15da00ec21b03ce 0x1a94399814f0372 0x10cc5b886b90d6a) (w 0x15610d839b0246 0x1de1ab81430731 0xc94194883f1fc9 0xc042d78769016e)) (q (w 0x1e6c18d849b08e6 0x253c25a855f042e 0x142c59688f9088a 0x4cc0a281c31576) (w 0x1543e284350db6 0x740b781990fd2 0x22f446f81e70436 0x14344b9891b026e)))))))) (q (q (q (q (q (q (q (w 0x2ac403b888710de 0x10bc407401d89a2 0x33ba00ec973003a 0x129c39d890d12c6) (w 0x33ba00ec01d093e 0x175c20f4035806a 0xbac407405599de 0x22f41e0903d0436)) (q (w 0xd5c71840779236 0x15a402a87c519de 0x142401a850709aa 0x143414a8d80806b) (w 0x246c00e890b006a 0x61a00ec13700ee 0x203c1808213074e 0x4d40a080b70f8a))) (q (q (w 0x15a447c8cef00d6 0x7609b88bd003a 0x2b22016c00f0059 0xcc56b40358066) (w 0x1de51e8a0a80ab 0x150209bc0330845 0x11ec0d08c1b004e 0x61e23d874c829f)) (q (w 0x18cc0dcc0cd1edd 0x17dc2f987690ae2 0x38c00384370872 0x61c268800f032e) (w 0x70e0a784a30412 0x228c45486271141 0x19a43bb4213911e 0xec437686fb0ede)))) (q (q (q (w 0x188431183410426 0x1da42f980b70c36 0x19540b785f70bf6 0x53c00780e30a86) (w 0x11ec0e182170422 0x824019801309a2 0x61e0c381970946 0x227c4a0831918a1)) (q (w 0x5bc3248e350172 0x17ec05b85f3030e 0x19540198187079a 0x20da05cc0330342) (w 0x1c2a081c3804e 0xa560c3847b001e 0xa5205cc5fb0172 0x2e605c85fb032e))) (q (q (w 0x2dc6998627049d 0xc064d2902b1c6a 0xf0c15c80bb1265 0x2ee0198301078e) (w 0x112c27d89610371 0xe4c2a180bb0776 0x53c2f98027000e 0x14f452c857f0582)) (q (w 0x61c05c81a708f6 0x56449940b98bf6 0xf7401382e10a12 0x4c0d38a5913c6) (w 0x2ee05c818708f6 0x112c0e5414f852a 0x70c29b41b982a2 0x3c00980070372))))) (q (q (q (q (w 0x2ec05c818708f6 0x3e2fd814f00ca 0x24843f08b8b1131 0x192c06340b98c0a) (w 0x1504007859c8177 0x3a2c07b414f88f6 0x17dc0dcc769030f 0x3e0a781a7001e)) (q (w 0x230a0a7c4d10a75 0x1f2c6f5821b03ae 0x248410c87a1042a 0x120446841c3902a) (w 0x37045a641cb82a6 0x36a432f865d0dc2 0x230c10d892083af 0x99c41242198066))) (q (q (w 0x2642f988fe852b 0xa9436b89930812 0x4741348405070e 0x22941c982751486) (w 0xd5c1e3829511c2 0xa5605b80331186 0xd5c45282cb0725 0x188214ac2950583)) (q (w 0x17e43b481530c6a 0x1c2435b8911144e 0x5cc0b789dd03da 0xe4c08e82bf12c6) (w 0x82414a8357114a 0x120c1a9869882e7 0x1b5c7a584090f42 0xf1415282bd016e)))) (q (q (q (w 0x9d44ee83c7033e 0x1ef447088a50582 0xd5c0b988150412 0x27720b9c0331186) (w 0xd5c3de88a5140e 0x5cc10c8815040e 0x67c0c5821082e7 0xa4c1668c428433)) (q (w 0x32e31180ca852b 0x19aa15ec557162d 0x22ea15fc3d305a2 0x86c46142cb957a) (w 0x190c0de421b902a 0x279c2b181ae85a3 0xb8608e883a835f 0x2b61fd81dd0159))) (q (q (w 0x223a180c4bd0ab5 0x1a7a18dc8b1030a 0xcc05d43258a0a 0xe6601e816a8653) (w 0x2a121d3c6bd05a1 0x41421e0c0190e2a 0x17aa135ceaf04d6 0x1841e043dd842a)) (q (w 0x1861038eab1aaa 0x80431689df0fa9 0x1840548b9f01a2 0xcc063820707ba) (w 0x3aca030c21f0452 0x2c943ea8d991b0a 0x63422440d1840e 0x387485382b31a3e)))))) (q (q (q (q (q (w 0x81c592821f01a2 0x3874028905c81a3 0x31c70e90a71d12 0x81c59280610066) (w 0x52c849405181a2 0x146028820700c2 0x357c51589cb0f29 0x14475580611c3a)) (q (w 0x85413582070452 0x942028c519040e 0x2b3c41a40619aaa 0x2e7c1d58cb11a86) (w 0x146028835a81a3 0x31a0a5c64b01ed 0x81c20d418d8c8e 0x30dc8538272842b))) (q (q (w 0x4cc0168260843f 0x7640ea80568453 0x8a40b181c702d6 0xcd430780450576) (w 0x15e1038051043e 0x7561f883f5109d 0xd0c20586230c39 0x1cbc4e886910ede)) (q (w 0x347c0c2858b1da6 0xcc0a580c683b3 0x2c14028414b8b16 0x7642618620843f) (w 0x52c48285490652 0x1eac0ea858b1d4e 0xfe41f88dcd0666 0xcbc10f83c707c6)))) (q (q (q (w 0xcc0638057042a 0x34c41078ea680af 0x183c76d814b8352 0x6a602b8051040e) (w 0x31a0a5ccff0295 0x76601981d582aa 0x1440ec83e10295 0x205a02bc1a900ae)) (q (w 0x31c351851f0c96 0x15c0a5c0510066 0x6a6028832d00af 0x4c00b82810ffd) (w 0x10400541d9801a 0xb412140418266 0x15c10580510256 0x3ea4173835e841f))) (q (q (w 0xa7420942158082 0x37740ab421f82c6 0x87c00a808504ba 0x854107824301fa) (w 0x81c0ef81e500be 0x6a402b820b00a2 0x55c1db833282af 0x85610380570416)) (q (w 0x85412183b70161 0x82c0ab83f50082 0x81c02881a900ae 0xfd4020820f02c6) (w 0x82c028820702ae 0x90a058c1a900ae 0x55e10581970326 0xfd4020820f02cd))))) (q (q (q (q (w 0x15c1058051040e 0x295407c41678352 0x5140b280430056 0x55c0998041010a) (w 0x2c40b381df03ca 0x7641058051040e 0x34f2021c1a900ae 0xdea042c51d0266)) (q (w 0x6ac2b08085041e 0x7641058051040e 0x1422021c04300ae 0x81c025851d08b6) (w 0x58c107805700a2 0x12e0288207041e 0x3ea2042c6470e49 0x10c17381db166a))) (q (q (w 0x81c0d4804107ea 0x14402580570416 0x12c02083f50832 0x144103820b0352) (w 0x44121404380ae 0x8a45e0404b8016 0xa82058c51f0cbe 0x55e0b585090056)) (q (w 0x12c0ab802d00e1 0x81c28f865f0162 0x10c08781a903b2 0xb602b820b00a2) (w 0x31a021c4750589 0x15c0168033010a 0x6426a850a805b 0x4c44e18df30952)))) (q (q (q (w 0x2f44b980008033 0x88c2b3873e8097 0x142c0e084d5106a 0x1946f984a90032) (w 0x4c450a87131386 0x661038051005a 0x12c0d1876b01ed 0x19401980190002)) (q (w 0x14438982071386 0x2f1c1834019805a 0x81c6de835b0606 0x10470c81188097) (w 0x1e9c74e40578012 0x15c05e85f70ed2 0x644f086530096 0x4c401980c70922))) (q (q (w 0x1c4c10389c300ca 0x3bea00cc051005a 0x12e07880151b16 0x270c0328df31d39) (w 0x386453340578e26 0x12c02b80bd0016 0x1c4c4e180650262 0x18f46a9867a80af)) (q (w 0xfdc51688090832 0x15e098805704ce 0x217400d856704f1 0x1c4c01980c700ae) (w 0x1440168eb70262 0x29ba00cc019040e 0x12c70c81b11d52 0x6401f89f31a42))))))) (q (q (q (q (q (q (w 0x1c4c4e180650262 0x81c028802d1d6e 0x192c43386a28033 0x419c025825706ba) (w 0x3adc00c8b9f1656 0x1940988033018e 0xb438982071386 0x12c74e401980a2)) (q (w 0x270c5cf871300ca 0x3d200dc1eb0262 0x954435405789aa 0x2e940d8407184ae) (w 0x25cc0048d931456 0x2a1438980650036 0x462042c9c30262 0x24042804108d6))) (q (q (w 0x10609884910e26 0xc1c58281c714d1 0x1940258261106a 0x285400d87131386) (w 0x14401680410262 0x6e1038033018e 0x1b5428f82870c3d 0x6c13184d501f6)) (q (w 0x19401980c70082 0x6438982071386 0x1440168131142a 0xcc063864b0296) (w 0x6e3228dfc8033 0x39fc28f81271eda 0x6405080b51e5a 0x1424430850a805b)))) (q (q (q (w 0x81c01682028083 0x81c101402d827e 0x6405086748097 0x4fc1038203005a) (w 0x1463b48774805b 0x1282042c51f05a1 0x2692058c02d0032 0x81c05881330732)) (q (w 0x245a058c02d0032 0x381c06a40f19772 0x269432a8081040e 0xf428f81bd031a) (w 0x644d2800d028a 0x64250802d0162 0x64c29c402d805a 0x211c1d340b189a6))) (q (q (w 0x1d40cb8fb103c2 0x81c4ae80b106c6 0x269432a84a1005a 0x3c2058c6610032) (w 0x65c27a80f58c92 0x19540168363001e 0x18fa07bc0b10032 0x4ac08781ab028a)) (q (w 0x2c42b080f7002e 0x644d286550942 0x64c30381c28163 0x3de00c865509a6) (w 0x14f208cc21b1241 0xd8c0cb81190ac6 0x195401680b101ee 0x35fc07c40b18032))))) (q (q (q (q (w 0x1a423a8115024f 0xd8c2b1807502d2 0xb410380f70232 0x644d286550942) (w 0x4b207bc0b10852 0x1d410681e10226 0x11d47d881268233 0x1284103807500d2)) (q (w 0x10a400c89a50caa 0x6ac023825c824f 0xdd404741338ac2 0x134c187813303be) (w 0x81c0938363021e 0x269432a84a1005a 0x23e33084290032 0x23c0cb819306c5))) (q (q (w 0x6432a80b101ee 0x2a44383408f805a 0x20d4411822b080e 0x81c511802d0032) (w 0x25fc33a40b1811e 0x640588581040e 0xc1441a40b1811e 0x88409881fd0136)) (q (w 0xb400c80b1043a 0x2c604782071446 0x6840c7830514dd 0x81c0478a230162) (w 0x1fb2047c02d0032 0x147c32185fd044a 0x23c0d880fd177a 0x2a429a8019043a)))) (q (q (q (w 0x6c410e81310442 0x22ea058c08f0032 0x2c410140f78166 0x6410e8131040e) (w 0x12e098804a8163 0x2ef428f8ebd0a69 0x3f4058804b0152 0x4c4110808f0362)) (q (w 0x81c0ff8019043a 0x12e00c821d0262 0x4c4025809b0405 0x64103821d0442) (w 0x36414e804c8097 0x2b9407c404d81aa 0x11c40ea40b1942a 0x13bc11641278096))) (q (q (w 0x81c53d8019005a 0x49c00c86750262 0x147c495404b8096 0x4ce18480b6824f) (w 0x141a0a5c0270a05 0x12c0e4415789aa 0x3c3c56141638032 0x3e5c02280470022)) (q (w 0x19542508207013e 0x4ac0ab409f934a 0x205c04f836302af 0x128428f802d0002) (w 0x17cc4b0409f8032 0x9bc32a856503ba 0x27c00c84a10a3e 0x6b409a80ba82cb)))))) (q (q (q (q (q (w 0x7c21b804704ba 0x1954016809f02ca 0x81c250851f134a 0x3f47d6401f8032) (w 0x43c520850701f2 0x6407a409f8256 0x33c07c40f58096 0x7946dc82e9022a)) (q (w 0x11c09681190022 0x1d47cb80d9008a 0x1284103836306da 0x11e13789a50caa) (w 0x27e095844d013d 0x462067c1350839 0x116c06e80d50216 0x1d4067850908a2))) (q (q (w 0x205c04f8363008e 0xb400f80f51256 0x9bc4d28655011e 0x81c250851f01e2) (w 0x7e0b180190096 0x1d040c8810f0251 0x128400f802d06c6 0x11e00c826f0caa)) (q (w 0x7c32a83870fcd 0xf9c0ed404b8032 0x3e64008408f8226 0x1d404782b900ce) (w 0x19540238195134a 0x81c00f80190942 0x27e22580f8808f 0x3e42023c0470095)))) (q (q (q (w 0xfac1ce8363032a 0x7c016820700fe 0x644d286550942 0x128404280468097) (w 0x4d4608407f8032 0x11c4d2807f0176 0x19540ca808f0022 0x81c00f80190942)) (q (w 0x11415d40478096 0xd8c0c8808f002a 0x7c0168207008e 0x644d286550942) (w 0xd4408840478096 0x18fc02280f9002a 0x9740c8812b021e 0x1d40408363028a))) (q (q (w 0x2694137804b008e 0x6410384a10caa 0x7fa00ac01f005a 0x88409880d100ee) (w 0xb400c8207043a 0xa8a016c01f002a 0x101c33a80610456 0x7c00a802d05d6)) (q (w 0x3a7200ac2070032 0x32c423889ef1962 0x2d94011813f0462 0x7e13280708033) (w 0x2e7c6aa847100c5 0x6600c8b650462 0x132011c5dd0f01 0xcc789402d85de))))) (q (q (q (q (w 0x11e15a80b6808b 0x1832025c6cf162d 0x25dc480404d899e 0x184628892080c3) (w 0x1c6253873a80c7 0x1d64588f19115d 0x1de17d860305f1 0x190c4a283811f41)) (q (w 0x2162ab837880ff 0x23e256839f0d16 0x27e205dc15b06f1 0x26453140cf811e) (w 0x109a06ec8fd128e 0x10e0cb853b0086 0x13c2078c08f180d 0x342c07190050a86))) (q (q (w 0x210449484a70fd2 0x38e0f380990966 0x3d612a825709d1 0x3f612485b71081) (w 0x229a085c1af11d5 0x152c4e040dd81ba 0x4461528308821f 0x280a089c9270249)) (q (w 0x4668508115830a 0x25543f68563029d 0x2912094c17502de 0x191426889411662) (w 0x464850812902de 0x49208cc93303ce 0x4ae14781298286 0x3ee406e85991c51)))) (q (q (q (w 0x2a7436e85f11fc6 0x23f478c86b70d76 0x17cc05b890f127e 0x126433c40dd8bea) (w 0x26dc3cf83c7014a 0x17dc4a38fb91f66 0x2c4405b85430632 0x249c261850d0bf6)) (q (w 0x243c06680070bce 0x3744af891f129a 0x428408c89551342 0x3f8c126890681bb) (w 0xdfc2f8864520b2 0x26842f985f5016e 0x374683812d9266 0xaac65b413fa142))) (q (q (w 0x15ec2988fe30e56 0x29436384630bee 0x151c4c184bd09ee 0x130c05b8b110a8a) (w 0x44c2f385fb0a1a 0x19144918d81024a 0x24cc3228907122e 0x46485080dd025a)) (q (w 0x1c8a052c9a1027e 0x13a206ec4c7099a 0x17c43b48fe305ee 0x2640f786b713ae) (w 0x44e2fa80b720b2 0x13442f3825509d1 0x44a096c953001e 0x11e2089cd710be6))))))))) (q (q (q (q (q (q (q (q (w 0x4b43b4825715ea 0x1344089800f0bce 0x952089c1e70216 0x1f8a09fc6210c5e) (w 0x46449990a10226 0x2572052c9a1014a 0x142c0d5844516ae 0x4ac0948def15ca)) (q (w 0x44e26881e7024a 0xa08cc0991fe1 0x3b1c1b2831d063e 0x275c37d82271812) (w 0x25b423b86b70d6a 0xe0c283cf0cda 0xc08e88d30c31 0x16d41bf85f1129a))) (q (q (w 0x61405283cf1262 0x4a649988a7121e 0x301c60480e90529 0x275c37d82270766) (w 0x6141e786b70d6a 0x268409487b482c7 0x42840c289a88253 0xf3c7e48f6c82cb)) (q (w 0x36043c281ee82cf 0xf3c2f882c30132 0x29409481652142 0x4a42fb90588253) (w 0x3c642f988fc8253 0x11dc18c81631b02 0xd9c53f80b718a2 0xf3c1bf8931121e)))) (q (q (q (w 0x59c48341659fc6 0x428408a81650c8a 0x26844998129014a 0x157423f8050822b) (w 0x3db2028c7ed0eaa 0x53c0a180510256 0x1344167828f0e9a 0x24cc330817502de)) (q (w 0x14605290a1022a 0xd9414982cd019d 0x1bec39983b11812 0x11dc35b86b513ae) (w 0x24c41e781ed1736 0x118c08640cf9092 0x6ac222895d0712 0x3264572850b1bde))) (q (q (w 0x128c067811d051e 0x13440f3810b06fe 0x14343118ba0819f 0x259c34e80570a86) (w 0x1da457a875508be 0x23f4007812d0bce 0xf3c0f3810b019e 0x1bfa02bc91f09a2)) (q (w 0x179c82c81130712 0x13440f3810b024a 0x14402b8645122e 0x45405289332142) (w 0x37a458b40519342 0x1ad451387330a5a 0x7ba02bc5490d6e 0x2aac07c40a589e2))))) (q (q (q (q (w 0x1447fb40cf828a 0x2640e54051802a 0x184409c410b91fe 0x4365138a9d017e) (w 0x1d3c08686b706d1 0x248c270854509ce 0x12bc2ff86492056 0x17c4749893d095a)) (q (w 0x46449e410d8cc2 0x3a4c12783cf09fe 0x94212410d821a 0x205c68f41138c52) (w 0x14043bf41159b52 0x111c3b886fb147e 0x13b435b86b50b36 0xac71b41198dd6))) (q (q (w 0x78c64c8c970a16 0x274c08b80810986 0x1f0c286851f02b2 0x5fc08c811d0a6a) (w 0x38484f816f0306 0x119c2fa80b7202a 0x17c408d88a10f06 0x226c44984b50f12)) (q (w 0x152444a889f103a 0x44c03980011152 0x165c14640e183ce 0x2dc312810b1e32) (w 0x250447f89490bea 0x44e08985f10217 0x4742868bab1da5 0x3e0c4b68b170e5a)))) (q (q (q (w 0x1c3405b86b70e6a 0xf3c0c285f9010e 0x26404341198a92 0x12c2092c5f5016e) (w 0x11f437984c3023a 0x2dc15583b310aa 0x61409288f70bea 0x44c08c8549079e)) (q (w 0x386028810d01c2 0x232c212410d9d1a 0x46609d85348227 0x23c3dc81350751) (w 0x2ea092c903105e 0x60413d83250a4a 0x1bac0f78a6301d2 0x26e437d86b512f6))) (q (q (w 0x1cf42568125180e 0x29ac188830d0996 0x17d405b80990556 0x240c417890706fe) (w 0x44c48883cf11da 0x4342f88909112e 0x38d205dc0e100a2 0x2ec49e80e18966)) (q (w 0x8c0ac892a821b 0x12cc46f894f0047 0x1bf2043c099010e 0x23fc1e78c090e1a) (w 0x23e446383190046 0x42fc80b7010e 0x43405d80511faa 0x9fc27e8396810f)))))) (q (q (q (q (q (w 0x30649580c10c66 0x250c16b8f891d31 0x1524259818503ce 0x24bc0608f93079e) (w 0x44e0008fd50ed2 0x135c2cd824d1271 0x1aec36e871b00ee 0x44c05b8f190132)) (q (w 0x3d0a089cfd506fe 0x301c4b6822706ca 0xc7438286bf0d22 0x2aa41a58779063e) (w 0x23fc17683cf1fba 0x49647b88f911e2 0x2dc1aa859f11e5 0x249406085cb078e))) (q (q (w 0x44c47c8125000a 0x1da4497837f0002 0x2ec02880871faa 0x1605d8d4d021a) (w 0xc0b1836f0585 0x192400080231242 0x79c2da85f11236 0x233c44c837f00a2)) (q (w 0x24044778913122e 0x58c23e4003800a 0x17d405b836f0556 0x79c2128921079e) (w 0x244c467889906fe 0x14448c890111de 0x89c18f8f1c810f 0x1adc15489d71e2a)))) (q (q (q (w 0x25b433684770156 0x372055c3cf06fe 0x1cb404b80bf01d6 0x58c3e8899d0126) (w 0x276c2a680ab023a 0xdfc0608921079e 0x3c42049c9131066 0x25e0f382c90632)) (q (w 0x240447780010125 0x25c05b892f1d2e 0x24647aa80871236 0x240403080030ed2) (w 0xe02880051132 0xc41e40059d16 0x2744286833a80c3 0x119c2a48b0d0e42))) (q (q (w 0x6147898ce70216 0x1da400081f71cde 0x18400285d31f7e 0xc674800300a2) (w 0x146c2d483a08007 0x2914052400582a2 0x79c49188390fca 0x150c2b1864900c3)) (q (w 0x28cc16f83a4810f 0xa0c1ca4093878e 0xd8475a87170286 0x25e05681c50086) (w 0x25c3f28a450e51 0x79c0498f4b0f2e 0x40ac15586490132 0x24e2fa80b70be2))))) (q (q (q (q (w 0x308c5198f4b0f2d 0x216c75a85e31c66 0x24c28d85a91b52 0x2dc324902b0556) (w 0x1a6c04385f50be2 0x17d405b80991d26 0x145c220408780a2 0x15643f240938992)) (q (w 0x146c291406180c2 0xe5c3ed80d6812f 0x10c38b81431096 0xc2c07c80810356) (w 0x1847a58a6b0f2e 0x40ac4a082ab079e 0x24c2f8869b0c92 0x17d405b8099012e))) (q (q (w 0xc0438e9300a2 0x237a021c93d01c2 0x114c02140618966 0x21e3b586328087) (w 0x3412049c5f51fa9 0x37540d540978bea 0x1cc29d8af10ae2 0x3f7a043c4d1010e)) (q (w 0x121c08e8197075a 0x13a41a084d11932 0x50c85a40a58ed2 0x25c04385f9014a) (w 0x24c02885f509a2 0xec2049c0030086 0xd04311816f0f9e 0x25e310861b0a76)))) (q (q (q (w 0x1862fa80610125 0x163457881590cbd 0x534220409389a2 0x199428685cb022a) (w 0x2db409f40a58aee 0x1dc439980a50a86 0x5bc0f786b70d6a 0x18cc31188a90126)) (q (w 0x1e242f887691112 0x46425988a3096a 0xb62052c09909a2 0x2ae268862902da) (w 0x56427684451021 0xa3c5788463023a 0x1892056c4d10a82 0xd041d883b5079e))) (q (q (w 0x2ac2f887690c42 0x118c76140bb89a2 0x142c2b0844512ba 0x1c41b880bf86fa) (w 0x1c6c05d80e3032e 0x7bc35b86bb13ae 0x1cc25980ad02de 0x296052809909a2)) (q (w 0x150c15583cf0b85 0x1d9c4ee862302de 0x6bc25980710be2 0x224c0128aa113ce) (w 0x2940068013002e 0x1440f38061016e 0x24a009c0030086 0x17c447b4061918e))))))) (q (q (q (q (q (q (w 0x1adc4eb83b30556 0xc4c2f440a5912a 0x2044ae80d708e6 0x2c46f7802b0ac2) (w 0x4740448c990a16 0x1e3c05281ed03de 0xf3c030816f0d06 0x17d405580b711fe)) (q (w 0x1cc44a88c703ce 0x4272015c4d10f3a 0x20b435b834f0ee2 0x4740a1854303e2) (w 0x5bc684828f029e 0x1dac274406183ce 0xec47638341016e 0x1adc35a89d70df6))) (q (q (w 0xf3c47c806103de 0x23da030c89511fe 0x2dc4168553069e 0x342414780870286) (w 0x46444a88f102de 0x21e46380ab11fe 0xd042a18a830cd1 0x222431080970c46)) (q (w 0x23fc26887691fba 0x42d2052c8c70156 0x3e0c34781ed023a 0x21c05285f9016e) (w 0x2ac47f83cf00c2 0x134408c802b11f2 0x2254463805103ce 0x4e00180430026)))) (q (q (q (w 0x233c055402b9eaa 0xecc155803a8087 0x5bc0f786b713ae 0xb2447788cf015a) (w 0x10c49083cf03ce 0xc01585f5016e 0xee009889900a2 0x324c1c7809d0221)) (q (w 0x42d43c984cb0286 0x1de41858321063a 0x188c2a186670696 0x181444484e9012e) (w 0x244c1bf85f90ed2 0x24841e784d11236 0x10e44c88cf0156 0xb240568eef1d8d))) (q (q (w 0x24841e78043016e 0x233c44c81e70156 0xac01d891b11de 0xae00180510026) (w 0xee32f83310dc1 0xac001857f030d 0x1da401981868087 0x1e1c1e38c4a80c3)) (q (w 0x173437a84bf07be 0x114155888d0a92 0x117443d887d016e 0x21e019888700c2) (w 0x18cc43384d506b9 0x21c31889a1012f 0x5540fd87690066 0x12cc2fd8ce6810f))))) (q (q (q (q (w 0xcc443808706b6 0x1ccc1b98b16810f 0x1ad425e84b90ee2 0x25a04ec1ed0d6e) (w 0x55404340a58c62 0x2c62fb8b1e810f 0xcc0aa808710fa 0x117205dc5f5010f)) (q (w 0x5543b48033030e 0x3862f98de481bb 0x298c07784690a55 0x289c36e83b5161a) (w 0x1aec16983d113ae 0x3ac403e8af70d6e 0x22342a480e1133a 0x26840c3860910f6))) (q (q (w 0x554441887f01ba 0x11405d80b70556 0x21c0f380330ed2 0xcc67480870be2) (w 0xcc737407d802a 0x52c067407d80fa 0x21e07c844b028a 0x219c31980ff0069)) (q (w 0x2ee2fb8060806b 0x33e3e9817b0de9 0x33c19f8d5513dd 0xd405b888d0a92) (w 0xddc2fb87690bf6 0x1fdc4388e8b1342 0x21f4019887b00fa 0x55405d85f30066)))) (q (q (q (w 0x2ee2698100806b 0x2c82067c59505f1 0x17c40198155006a 0x3860198b2081bb) (w 0x38e07080331d71 0x3a9417f86c50fa5 0x21ec56c80b709c6 0x384071888d0372)) (q (w 0x21c443c80dd008a 0xcc01a81550fee 0xaac7f8403580fa 0x38613f80b681bb) (w 0x2f2071c285016d 0x29c05b40bd85e2 0x30e17880c2814f 0x209207fc2f11485))) (q (q (w 0xbc441b410185e2 0x436178884a8217 0x1d92088ccd7016d 0xbc448e411385e2) (w 0x4962ba80b6822b 0x25ba094c965016d 0xbc43ed412b85e2 0x4ee17887ae8273)) (q (w 0x2da0a2c2f11011 0xbc431b406b80d6 0x53638480b68297 0xa620a8c2f1058d) (w 0xef405b416385e2 0x59e3e680b682cb 0x2da01fc03f016d 0xb6c05b40a38146)))))) (q (q (q (q (q (w 0x5b6178818882d3 0x2da0bac2f103ad 0xcc05240b78182 0xcc2fb8884814b) (w 0x1e1c43e8a3702aa 0x1f43fb80350472 0x292060c03302aa 0x1da44d08e8b0c12)) (q (w 0x29601980c10b6a 0x18606085b500c1 0x41477882971a19 0x1bcc358872d0e72) (w 0x3741fe83b308ca 0x8dc3d6887f1d16 0x1f4c0bd855907aa 0x223402a88870466))) (q (q (w 0x21f406380350182 0xcc438807d0fee 0x294030887b02aa 0x33f401ac03302aa) (w 0x18600c879680ab 0x8e01180ab0001 0x15940ac8c3301f1 0x1ce43b7817080fb)) (q (w 0xdca052c6f30dda 0x10e40ae40c18a9e 0x37404f850281bb 0x11bc10b409f82b2) (w 0x2ea04fc09f086e 0x92c07e40bb8a3e 0x25c1ba852e81bb 0x2ac212409790ce)))) (q (q (q (w 0xd40288f868157 0x110c1958b8280a3 0x3ec08540f9827a 0x3ee0a089ab0726) (w 0x3fda082c0350595 0x17644db415d806a 0x57c59b816f0316 0xc6415584eb0282)) (q (w 0x1440aa8d812142 0x26840ae8fe31266 0xe20aec4030bee 0x6c41178053156a) (w 0x2a144938cad025a 0x3409e80b50672 0x24cc0ae80070012 0x26842fb876900a2))) (q (q (w 0x2d943f0400d802a 0x15da01cc675106a 0x17cc006405385aa 0x1da47458096801b) (w 0x154c0aa888d001a 0x21c443985f7110a 0x221c01a80c710fe 0x55443e840302aa)) (q (w 0x152405283b2816b 0x2d62f980b4825b 0x1c5a0aec0350799 0xfb4324809f09a6) (w 0x2d400685f7001e 0x5c62a98940813f 0x60681586490cb1 0x17dc201815d013e))))) (q (q (q (q (w 0x2d400683ed00e2 0x6bc14f4071801e 0x1c400b8893119e 0xfb42018035001e) (w 0x5e2fb800d016a 0x184c28083011621 0x25b45ae811f02b6 0x1c637d86b50dda)) (q (w 0x15544eb834516b9 0xe8c02d825f0db2 0xf241e58071131e 0x122c4db80950122) (w 0x241c4be8eb10f82 0x1f441c8923122e 0x192418c82ab0052 0x340aa8e352056))) (q (q (w 0x3a4c20185f7016a 0x5e6d1801702ba 0x100c0ae81811c69 0x114c00b405b8bee) (w 0x6bc243401780b6 0x20d440f8717053e 0x100c01a800f12a6 0x1da400680b507da)) (q (w 0x3bf202dc0170bee 0x24ac27d84010776 0x10fc41187690c66 0x2d41f685f7002e) (w 0x97a038c035001a 0x298c17a8555062a 0x275439b409f8a56 0x223c07580e91da6)))) (q (q (q (w 0x1cda0adc0351162 0x3bb435b80ef13ae 0xc6c447815b03da 0x1372077c0351162) (w 0x2c342bb84bd08ca 0x1b7c51387390a5a 0xf44077809f0db2 0x17342a483df07a6)) (q (w 0x208c02780711186 0x22cc18d88b1087e 0x22f445c88bb020a 0xd44478821116a) (w 0x16c201800d07da 0x1c605a85f7002e 0x13ec20083bb1a89 0x228c3b486331256))) (q (q (w 0x341f6843f103e 0x16542cc874481df 0x15da082c3190b6e 0x1ce43b8815b86e6) (w 0x1d7c3ac84bd0972 0x3ac296415d8c02 0x155435a89d1090a 0x56a04ac0950a42)) (q (w 0x3ae399876f0972 0x3ac4bd809500ed 0x16542d285a304be 0x84c1ec83d702ba) (w 0x3bc45485cd0a92 0x227c44c88970632 0x207444d88a11146 0x100c006864f006a)))))))) (q (q (q (q (q (q (w 0x1e440448eb080ef 0xaac20184bf0956 0xeec14484031a8e 0x95449584fb0802) (w 0x18cc433802506b2 0x1da400683ed0c52 0x17dc00b805b00ee 0x100c0388319016a)) (q (w 0x12e44e8846c804b 0x61437d853f097a 0x242460483cf009e 0x24644a487671fd2) (w 0x15142628ed281df 0x12f435b84f9144e 0x3dfc3e5811f03da 0x173c13a82770d16))) (q (q (w 0x13c08285b7013e 0x27e1558935109a 0xe54371828b01fd 0x25b41a0811d01d2) (w 0x1b7c4eb868f076a 0xf241e5809f0db2 0x120449a8911136e 0xc6400683ed02aa)) (q (w 0x240a04fc4030556 0x154c1e785890a7e 0xfb401a829f013e 0x10fc2018319001a) (w 0x27c4918170813f 0x10fc07782ab00c6 0x100c2518319004a 0x1c403b800d07da)))) (q (q (q (w 0x2d42fb801700b6 0x13ec20083ba804b 0x4b2031c6331256 0x1cec031894f079e) (w 0xcf47d980df0f36 0x246c81189431216 0x16c0388077004a 0x3405a83ed0806)) (q (w 0x9600b85f70ed2 0xd6412a80631309 0x20342a9881510ce 0x1fec3ff880f100a) (w 0x5c01287f9100e 0x2d41f680350ed2 0x5e20185f7001a 0x5a012c29f1069))) (q (q (w 0x260a00bc5f3002a 0x192448b80fb0152 0x3a2c1f680170806 0x25c446405b801a) (w 0x21f444388850aa6 0xd4439887110fe 0x16c006840302aa 0x91a038c5f70ed2)) (q (w 0x2ddc031851f0316 0x5040af892b166e 0x5c0aa803512a2 0x1f5a031c00d07da) (w 0x2cdc09b816f1982 0x13ac0a0815f0f16 0x22ec45988c3097e 0x55401a888f117a))))) (q (q (q (q (w 0x341f680170806 0x17dc3b4807100c6 0x1524109407780b6 0x3c4d588970432) (w 0x2264454881f015e 0xfb400b8403006a 0x1da40388063001a 0x1fa204bc05b0bee)) (q (w 0x103c05c892900a6 0x1dbc06e8f9b1d8e 0x1bc437686dd0df6 0x29341d886b10e72) (w 0x62c10c83410fa2 0x5044d5839302de 0x3c00b80af00ee 0x1da40318097004a))) (q (q (w 0x1c41f685f700b6 0x1ef401a8403001a 0x17cc00b805b00e2 0x10c3fb400d802a) (w 0x340aa803510e6 0x960068054802f 0xd4029c02b1a21 0x5e0128017001a)) (q (w 0x21cc3fb808d0005 0x1560068155006a 0x5c02a80530049 0x2c7a00bc00d006a) (w 0x24f2029c00d02aa 0x16e00680558966 0x18e00684591129 0x12cc2618a191129)))) (q (q (q (w 0x1bec28689d10a0e 0x29341088ec71412 0x1c618c800d006a 0x1c403bc4711b25) (w 0x3d5402d8e3480e3 0x1e003811080b7 0x25e71287bd019a 0xb0c0e78769016d)) (q (w 0x2a626890b4813f 0x28342618b730249 0x34b2057c1411932 0x2bc2d640b5801a) (w 0x5bc52687d10e5a 0x283409280a30432 0x1c0a0800d006a 0x2a4000809f016a))) (q (q (w 0x38940a0800d0f7a 0x5c02d8053012e 0x28e0068578800f 0x34057c1410151) (w 0x2de01190b6816b 0x28c01280b500e2 0x5c02981411c4a 0x1e006800700b6)) (q (w 0x25a012c09b0409 0x554003888700b6 0x3dc428a4053802e 0x11c44d587e902de) (w 0x253c1e78d93014e 0x4485809f08ce 0x22f447c81410152 0x221c00b88a3006a)))))) (w 0x34029805b02aa 0x14e00382c31286 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,65894058092349045755609119),(2,76473745654663023586459824),(3,1080966172734398496),(5,98967590600839),(6,1695930),(7,14698537099),(8,98967590600843),(9,510089331487931182941263364127),(10,33),(11,131953878876192),(12,10671595665),(13,79172958167119),(14,131953945624688),(15,76171477094560799264915570),(16,1121499123834839191),(17,9335174026810690650226),(18,716157013214765195),(19,14161666199),(20,136905305284761),(21,62266764097647847332380703),(22,63474509172498486212526214),(23,842273745229897842),(25,1581239),(26,1581242),(28,475417035495383504697979838492),(29,1121528812863602892),(31,12550660142),(32,981893580485443699),(33,62266764097610463937036319),(34,15705055338),(35,102815948431406),(36,136901748514982),(37,309514329630174497402702463008),(38,1121520566727778418),(40,16644522142),(41,1080966171660238880),(42,113257416106081),(43,86745962143575041993080858),(44,131952066846832),(45,16107651187),(46,1022662088029581465168818470943),(48,87421711335440),(49,1053944572620955691),(53,1080966727187955758),(54,136905372278937),(57,136903493533810),(58,5801308950768269715189291750260767),(59,1080977172548804765),(61,507612241893141447603477659787),(62,76473745551072534568910963),(63,136353267449971),(65,842273746303803527),(66,8276094665860160089348510792810521),(67,954876934147817625),(70,120408737988662),(71,3925101312742167678799194081404364583195639833),(73,1121516716758876274),(74,8377637925548612413358645560205327),(78,11419319741547127737991035696779125507128461312022),(79,76473745650158871786700846),(82,6389575557072351248608943141249056),(84,986401580373950578),(85,9335174030109225533554),(86,5050862267685057294061280285687839),(87,986401580374024306),(88,1080993115399790646),(89,58032387354604975325405231),(90,986390585257746546),(91,76473745650151175943503919),(93,136903895752851),(94,7600707155339020124207),(95,249951219058134201995262600484193705589419479428096031),(96,34712057846538332364166607396868133299494366806060),(97,7600770205733803311151),(98,124257364500594),(99,12214255649),(100,106115422724241),(101,124252666609747),(103,11142306355109513519118),(104,842261101920002144),(105,3894658446553275118810354003574920),(112,100616656707630),(113,100616522227758),(117,560806112307312164021452343855708721709088),(120,32156604310669429878189600942421055399524454105113),(121,8154442781860782784658),(122,8080547682886104432754),(123,70729244407051112283594799),(124,8043618186284040855687),(126,11142914320168420458531),(127,92370185011247),(128,842273746907447343),(129,824246153520562329),(130,747749939867752461023859564586),(131,113810125037713),(132,8782530966035846037480816169443342),(133,56221802796031451767660591),(134,56221802796031452371640367),(135,29319808766378283138105373),(136,7158160946752088260654),(137,594269253642724651172554178607),(138,9003065053097269018671),(140,113261979787378),(141,1121524962358108274),(147,139104932274290),(148,58639839069354975732744238),(149,5132029044302060202455005937057839),(153,792727004046802990),(155,824246153520488512),(156,11208302639),(157,579414578187585191953046585391),(159,4746643462651248569659384772214898),(162,75264487577453144441036847),(163,13825917041),(165,8634062628076712517679),(166,986391134677852206),(167,120960977158258),(168,70729097265501268687601711),(169,9298212975317508284491),(170,1523767),(171,118757524660338),(172,136903761952962),(174,170161124192880507379784287869516688785440),(175,716152614362857526),(176,990912328102273183),(177,972869889697169455),(178,626454183912689388502930833454),(179,7158178967747667476526),(180,623979815138858989345590190126),(182,7600882804521855770671),(185,1135009922716500082),(186,75264524574544975822774319),(188,9335174021861613166706),(190,8634062628076712550547),(206,9187320822454533054599),(214,8043708240133773901939),(217,100065357152390),(223,309519165923766780675810918429),(230,87421443252366),(232,12214993009),(238,1139532215182966941),(245,106114483224721),(249,264949393471234821048244518918),(250,8634062628074497851506),(252,16107618448),(253,1581171),(260,102816619053134),(270,105563586494497),(272,105563586428961),(286,136903762010316),(287,9150566931048664883227),(297,986402131606552718),(300,111234457600773039487164461),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(310,623992510040907897224212086940),(311,107215269904417),(312,1121499123834781831),(318,10847144912192706764806),(327,120406859235442),(328,1621361843598065703),(343,66497856833785376866967579),(344,9150296712868308394014),(345,98967590625448),(347,55011733035045336729772046),(350,8276094665860160089355107862577177),(351,114859537981668596111482906),(352,103366643867762),(353,1925166),(364,9187577545777785454786),(368,57127316186261854995341326),(369,1139513521673158810),(374,9298140911124588765262),(377,98968060395688),(382,623992510003987374281532899375),(393,1085466478256726161),(397,8043645209524696244251),(401,65893357062023359596052636),(403,8080516178031825715357),(412,932332544376094855),(419,36272091640008663909163026),(420,11289920815357093109778),(421,37782916774043986778521632),(422,100617462005907),(425,132503701987442),(427,102816619585650),(451,842273747042017394),(456,100615447625752),(486,12885844032),(502,136903090692231),(505,8296297847301297351307029624668192),(511,76473561092630749182853276),(513,1695790),(515,105563317084184),(523,15089589791725851959306),(528,19647110820264355939172366),(536,37782289539703984942719001),(541,13825925267),(555,1823976541990764550),(560,113810125045895),(568,100615985537169),(578,1002817873374779577945752330262),(582,199018786078797),(583,23878683261842879380979743),(585,1121516168143847539),(586,1135026963468754974),(592,105563720712225),(594,37783211994024354503131168),(605,1012672734756945604285812719641),(611,1522279351851835410),(616,14698569842),(620,981901281160478835),(621,139102516559986),(622,34458075608697675058839570),(626,279798327561762288056119066655),(628,124259512238194),(630,23879015370789649801011222),(633,1824012830304206920),(636,1837523629186318408),(649,36272091640008665385730100),(663,9335174029561348718773),(671,309520072249192106574746091552),(683,15052993577442018426905),(690,1121516167875862643),(693,1558361475721683018),(697,11585379519488806314010),(718,14698569910),(723,13282196222757367775272),(729,1139531115805499549),(732,7708172341677700124820318760296474),(735,1121528261295644839),(738,9335043406478376927403),(739,846779546564911218),(748,1116978473857425467),(751,102816619421760),(754,1135009920837574749),(758,16912924796),(770,1135039063197065312),(779,134704335839346),(781,134155586912370),(786,9298212957725321977899),(787,309519165923766780676683456544),(788,139104933027954),(793,1139547610090717298),(797,16644177936),(800,1134992874849968189),(808,824246153520504977),(824,58639654480303854760050802),(826,105563317993505),(839,3514655),(855,100615448510528),(856,3514653),(858,3383583),(868,3186983),(872,3350823),(877,1121516714007257202),(878,3481903),(884,3383607),(886,3383611),(887,1116993322700849286),(891,8080520683831348682891),(898,3547457),(905,106113543651481),(907,80273610948710),(908,3383631),(909,3481935),(915,13356005721448725102666),(918,3514715),(924,3514721),(928,7158178972145177116786),(931,132504104575136),(932,100617260425262),(934,120410080493682),(937,34155069282441135797829663),(948,1917155),(950,1017928977057505394),(952,3416445),(957,3383659),(985,139103389261938),(990,100615985455218),(993,65287528696793287098974222),(1000,15791237168294584082458),(1007,63774416067403188022100000),(1013,124259109585010),(1017,136904366006386),(1018,102816619348082),(1032,120411020378226),(1037,463044586721198944640872071222),(1041,864771402066083904),(1044,8634058098081557733406),(1057,1121520564580032626),(1070,121510196109427),(1071,9298280541410305564787),(1074,824246703410585742),(1075,1139547610090455154),(1092,134155586986098),(1115,1099002566443196530),(1119,846779546565165170),(1136,102816619479154),(1137,1139547610761625714),(1139,74053569464437609954656371),(1170,1139547609687883890),(1173,139104932790386),(1174,1139534962821079154),(1175,1121520564311597170),(1177,2031731),(1179,842261101920067731),(1182,13825368142),(1193,1017933924591100018),(1195,12282126450),(1201,842273747041992818),(1205,37783396411922195417620512),(1209,120406120915058),(1213,3383599),(1223,11806425149669892284448),(1227,824246703410520199),(1232,2031798),(1237,100615985512590),(1247,19647258394216945615552526),(1253,132504104542368),(1256,3383643),(1257,29319845736440270149992480),(1259,3416379),(1266,34154552733070276633559054),(1270,14508844018487257410486286),(1278,932347937941610635),(1284,29319845722916825407553568),(1286,824241204979908742),(1296,19647258394225192422604814),(1305,837755299443515453),(1306,19647110820264355939139598),(1307,927841585306451985),(1311,14508844000472858901004302),(1317,3481969),(1318,138553096110173),(1319,94905289007684416478355482),(1320,19647110820272602746191886),(1323,37783211921949166198521888),(1324,986403780672577675),(1336,113263053447302),(1358,3416427),(1368,14094229639),(1379,100616052662419),(1381,123617277192009961460531234),(1382,4612172457219889520669),(1395,309514329630174497402702397472),(1400,120410617782426),(1407,11806479192865420607517),(1411,32342344752912628957028366),(1416,29319845736440270149648410),(1419,12987070831177367224352),(1420,932333094467485841),(1423,1080977172481187894),(1424,131955221250102),(1426,106114214789265),(1430,4612122915974116999197),(1434,106115422724249),(1435,932332544376094859),(1439,6715317473095985897526),(1453,819734303528837174),(1469,96718234826095207838384153),(1473,981886983818403975),(1475,12282150963),(1479,309519165923766794971811274812),(1481,1860037229746470938),(1486,1139544860908806301),(1487,87971601719431),(1509,1558361475721682970),(1519,132504104444049),(1526,1135043461982617789),(1535,1139544862318362829),(1540,11806479192865622065184),(1557,6715326495144419672203),(1558,932347937874485393),(1559,11806479192865420779552),(1575,117269494144196338226946082),(1576,37781330205425513064038426),(1578,122105197422654854925770786),(1579,819754099772031030),(1580,1139531114798727325),(1597,1855536378965327904),(1598,94905289007702009469853725),(1612,115462546571398),(1620,2031809),(1630,9335151499467107565724),(1635,12550856851),(1636,132504104689837),(1638,1974499),(1648,113262583488576),(1651,13825917006),(1652,1491040),(1655,16107618416),(1656,12214739023),(1657,16107815094),(1660,12886392896),(1662,131955221332032),(1664,86869002543134),(1670,12987070831177165439005),(1672,131955221053470),(1673,12215107614),(1675,7600923336362504347663),(1682,837748702038319162),(1691,13577312604388730609711),(1693,87421443252359),(1710,1080977173152276544),(1713,824246152782233734),(1715,824246152782291087),(1716,986391685037899935),(1719,1053921484756230223),(1721,1116971880478941263),(1724,106113543643278),(1728,16644964464),(1730,106115422920864),(1737,16107815056),(1738,7969939295830436675730),(1745,10604142622),(1748,136905372663977),(1753,11585037196439035723823),(1755,9298140884736309698590),(1778,7600878300365559554063),(1784,37783211921949165929889821),(1785,932333094467477639),(1789,1135020365459718241),(1790,79171683098703),(1795,12282093703),(1797,824246703410618515),(1801,7584137295),(1803,824246703410593945),(1810,13087727775),(1816,12282380441),(1818,16107069552),(1833,1058466323049701515),(1857,37783211944481459865616416),(1860,927840490828922958),(1861,1491059),(1867,981897975645864011),(1870,80273610948663),(1874,8633913996085943459883),(1875,98967590600800),(1882,98967590600806),(1884,139104395731126),(1889,12322780866295170981919),(1892,264943047090355745753244368913),(1895,23878056036510077672480790),(1902,27808651491857247890653210),(1912,12765583798204147130397),(1925,52174511276858908223245567086349860904),(1929,15704965226),(1937,130872971697813208642609166),(1952,10551893420373096783894),(1957,23878683284360327426474001),(1958,1139543211641364653),(1962,942176),(1965,9298140877039728304144),(1969,12214992912),(1970,100065222598735),(1971,113261912653921),(1975,2031712),(1977,309517351944682983435171766286),(1986,12215091228),(1987,16644292638),(2011,873798942822842502),(2013,23878388113937700028153887),(2015,14631223386),(2022,166029410197518),(2033,16644915306),(2036,9298212975316300472413),(2040,1974318),(2043,16644571200),(2046,309517351501898090115840081937),(2051,32342344752912630030786589),(2068,132504104411281),(2069,15704416362),(2083,12215058456),(2092,16644685902),(2127,264946977058585738679398121486),(2128,16644522042),(2138,115462546841750),(2139,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x364a038c0071b01 0x1cb45e54097801a 0x5ec5c187d11932 0x11c46b387e91356) (w 0x1644858549012e 0x2dc4a783cf0282 0x554443801700e2 0x3402d805311be)) (q (w 0xd400388bd1146 0x16c00681410152 0x5c0aa8007110e 0x960d08024800f) (w 0x3a5c56680770fc1 0x248416189190c0a 0x2bc0008901013e 0x5c00688991ede))) (q (q (w 0x16c0aa800710fa 0x1660038f6e80a7 0x359c4d5816f0ae5 0x1bec37684b70f26) (w 0x10ec49083cf1812 0x23bc4678899016e 0x55443e8017001a 0x246c029831900b6)) (q (w 0x16401a80071166 0x1c43e80170282 0x1924046400782aa 0x1fea00bc1551106) (w 0x3401a888f00ea 0x6b401b839680a7 0x340a0843b0082 0x1e00a800680b3)))) (q (q (q (w 0x219456380651f6d 0x8ac01c405b9c2e 0x8740da8651026e 0x81c4cb805b080e) (w 0x44408686708073 0x40c0c5812f10ca 0xe411086751c16 0x5540638207006a)) (q (w 0x16e7f880068073 0xac00180430119 0xe0068155006a 0x147c0368163072d) (w 0xc43981350057 0x16c0038155006a 0x1abc05f404380a2 0x1c626881971046))) (q (q (w 0x1f5c52785f11175 0x1aec4eb871b00e2 0x2b40b781ef0d6e 0x1cc68b88af111e) (w 0x230c0aa88730232 0x1c45c86490156 0x3402d8003006a 0x143c060407180a2)) (q (w 0x15dc15f84ad095e 0x15244eb87710e66 0x22c435b86b50166 0x230c03880530636) (w 0x1c2ff86490156 0x22bc45a888f0c9e 0x22e402187b11166 0x144006805b0006))))) (q (q (q (q (w 0xe440154003806a 0x17c400340438f4a 0xc3418880f080a7 0x1bb462887390df6) (w 0x24c1d7816f0de6 0x203427482ab0682 0x201c3f880530ed2 0x1fdc02d80431002)) (q (w 0x2ac40a83cf02aa 0x3440588050c92 0x1fec3fc8051000e 0x144a038c0350006) (w 0x14fc288850f0baa 0xf3c1868a090696 0x1de287834680eb 0x12e1e7804b14ae))) (q (q (w 0xe8c1cf80751e15 0x36cc76e80ed0096 0x17c440688290556 0x1c44018db7014a) (w 0x19240558815079e 0x201c3fc864f100a 0x3440080350ff6 0x1fdc02d80431016)) (q (w 0x1c028800302aa 0x10e25680848007 0x3152001c0150005 0x645ad404b89e6) (w 0x5b40a0810a80a3 0x16c0018e8b001a 0x8140c7805880e3 0x5b4038813d021a)))) (q (q (q (w 0xc006805b1d16 0x1ce4686894080e3 0x56447387d117fe 0x1424299816f0a1a) (w 0x43401b8ab11356 0x1f9448b810b072e 0x10ec45c889f1466 0xd432480590282)) (q (w 0x16c0388007001a 0x540018e8b1266 0x268402cc0b5006f 0x6c6b940718006) (w 0x241a00dc00d20b2 0x1d6322894112d6 0x6e00180190035 0x21664c86170725))) (q (q (w 0x3d2c04280f90c75 0x3f8c49682ab07fe 0x1c2f88ff1199a 0x34000814120b2) (w 0x42847b7801b0bb2 0xdc00180711fee 0x1372042c0351342 0x12b458b80e5095e)) (q (w 0x1cb439c81bb1de2 0x243c11f87d10d62 0x1d449889550fda 0x6c2ec8085149a) (w 0x3fdc85081411ede 0x3401a807120b2 0x6e00189a1006e 0x1c67f48ec91eb5)))))) (q (q (q (q (q (w 0x24843c98ffd1231 0x1894087407591de 0x2163f7891102a6 0x22c200dc0150035) (w 0xd444788af01ee 0x1440014093801a 0x55443e800d10f2 0x43c7528ff080a3)) (q (w 0x21ec029888508ce 0x21f402887d3002e 0x21c401a8873000e 0x5e0aa800d10f2) (w 0x24c028c00300b2 0x14e00385f100b6 0x226400180191a49 0x2aa02cc00d112a))) (q (q (w 0x1c00d8037001a 0x14fc07680768127 0xc5c6d983b315ce 0xbb43c787b7014a) (w 0x55447688f700c6 0x37ec1e780390c9e 0x17c4028805b0126 0x1c01b801b0006)) (q (w 0x18e0298059001a 0x1e440528b871b65 0xf3c0a08f4b0f32 0x1dc1558d6e80ef) (w 0xf3c031807100ef 0x14c01c85f11bf6 0x144006809300b2 0xc0a0802b0032)))) (q (q (q (w 0x1c00d805b002e 0x1c2f8801900ea 0x24c02c80530072 0x166001800d00b6) (w 0x5bc588850d02e9 0x359c64c89ab0986 0x225444b8d2501f2 0x24c17e8a4d0072)) (q (w 0x342f8805900a2 0xc0a080370f7a 0x1c00d805b002e 0x23dc0528c7c80c7) (w 0x1c63ee88ff11da 0xc4c06b8139072d 0x28341c989ab00be 0x21403b80f91ace))) (q (q (w 0x5043de806300e2 0x293408d80530072 0x24c006805b05fa 0xc2f8805900a2) (w 0x1c01b80170036 0x9bc00987fe8007 0x22b40aa8877001a 0x1e00188cf006a)) (q (w 0xc0aa8e2510ed 0x1e1d58003800e 0xa006c3e90005 0x69c00140138e82) (w 0x6e0d28002802f 0xa01ac1990005 0x67c00140378346 0x1461dc80028073))))) (q (q (q (q (w 0xa029c1950005 0xefc00140598336 0x18e1e1800280b7 0xa038c3ef0005) (w 0x1c1a44075878a 0x1de1ab8002800f 0xa023c0470005 0xf84001408587ca)) (q (w 0x25e1f580028127 0xa04dc9370005 0x1db4001409f9036 0x29608080028147) (w 0xa053c1790005 0x210c00140a994b2 0x2be6b48002815b 0xa059cc590005))) (q (q (w 0x22dc00140b59ca6 0x2e659a8002816f 0xa05fc8bf0005 0x45400140c191c2) (w 0x3366648002818f 0xa06bc7f50005 0x4a400140dd998e 0x396095800281bf)) (q (w 0xa074c5c70005 0x258c00140ed8276 0x3c6191800281df 0xa07bc17d0005) (w 0x58400140f9864e 0x20e041800281f7 0xa035c06b0005 0xd4c00141018296)))) (q (q (q (w 0x42e10480028207 0xa086c14d0005 0x8400140498092 0x43e2f280028043) (w 0xa017c02f0005 0x314001411182a2 0x4565ce8002818b 0xa08dcf4d0005)) (q (w 0x361400141258bbe 0x4ae0b280028253 0xa096c6f70005 0x324001413782ce) (w 0x4ee61680028193 0xa01fc03f0005 0x674001414b93fa 0x5461388002829b))) (q (q (w 0xa0a9c3870005 0x5a400141558b66 0x586171800282b7 0xa0b1c1730005) (w 0xb04001401d803a 0xe068800282cb 0x1c40aa85630b89 0x51e0a3801c81a3)) (q (w 0x42a0aac40319e5 0x1ac49981678966 0x1220b4c1551ede 0x16fc1a640e181c2) (w 0x4dc00d80df0566 0x5a40708047029a 0x15403540df82aa 0x3d5402ac1550806))))))) (q (q (q (q (q (q (w 0x38c0178132829b 0x434202826305ca 0x29c4a980bf125e 0x37c07c814d00ee) (w 0xb0c3b4816901c2 0xbe7f881550066 0x552053c1dd03c5 0x4ac5f640bf9fe2)) (q (w 0x1bbc09b80e902a6 0x128c3f587490232 0x24cc0858077016e 0x37e05f82c30ed2) (w 0x1567aa8ff100a9 0x1547f8816700d5 0x43c5c740e3817e 0x11c131815b01de))) (q (q (w 0x58c08c87490986 0x2b443380a31d4e 0x240416187691232 0x384019802f01c6) (w 0x1ac08584a300ee 0x2fc06f80551fe2 0x344059402f807e 0x6c00b8716807f)) (q (w 0x6e2a48c7a802f 0x11e59281eb1d11 0x15612580fd1041 0x1ae3a1825904bd) (w 0x155a023c129008d 0x7cc17d40b38972 0x24f43248e12817f 0xcc1e640d19c6a)))) (q (q (q (w 0x36006852e81bf 0xa9417d82750091 0x30a03ac02100ea 0x14f40a880c380d2) (w 0x914002816101b6 0x124c17d803f054a 0x12485a82750272 0xbc01580dd0066)) (q (w 0x30a03ac02f00ea 0x1406d853d1c0e 0x42d4249803f048a 0x1a3c0f8811d0056) (w 0x26401980750dbe 0x1e5c024813901ba 0x37c324830b062e 0x160178e8b01a2))) (q (q (w 0x14c032805f01a5 0xcc0a181350e2e 0x5c08d815080bf 0x17c85a849310ba) (w 0x1e5c0248139000a 0x374324830b062e 0xbc74580d101be 0xf1c152805a800b)) (q (w 0x47401089bf13da 0x15dc0db81ee802f 0x1b7c0a487e50d1e 0xbe45288a21007e) (w 0x42d413a84931d9e 0x5c01587c10092 0x245c0028f230e7a 0x37c04c864901ba))))) (q (q (q (q (w 0x24f40178e8b01a2 0xc4404783f2800b 0x103a00bc043061a 0x5c010c4110976) (w 0x1ad437d87330086 0x47409a81f10f82 0xfe49188390132 0x16e37d8733002d)) (q (w 0x105c13e82ad05f5 0x2fa02fc1210da2 0xc4462786c904fa 0x1d41cf8c2e80eb) (w 0x17c021873d0e0a 0x3d0407381210622 0x26402d86b503de 0x8202fc05b12f6))) (q (q (w 0x1cf4021805d0df6 0xac3e0805f1e46 0x248c4a08917007e 0x26481586491072) (w 0x37c49e85f106fe 0x344745802f000a 0x1c64286801a800b 0x2642338ec30f86)) (q (w 0x368c00289328037 0x29a010c5f7000b 0xb4122807100a6 0xb608b84d900f2) (w 0x16142c38d371251 0x3fc134885e807f 0x115c03540538092 0xa2c1b58121023e)))) (q (q (q (w 0x3fc4f28a21147e 0xa402487c104ea 0x13c41c89230c9e 0x1d841f680dd0e2e) (w 0x12649d83191e46 0x34014843d0059 0x3741f6803300fa 0x1400785651d16)) (q (w 0x224045879700a6 0x1c5c01080df0092 0xfb4324802f01ba 0x142f980051d16) (w 0x1600a8da31266 0x358a006c559037d 0xfb40a08b3701ba 0x8600280d11d16))) (q (q (w 0x8401c80591ac5 0x140688e8b07da 0xa62f880219266 0xb609e8e070409) (w 0x74c123802b00fd 0x94034812d01f6 0x5044d5815f03fe 0xbc016810106fe)) (q (w 0xa47458021000a 0xa60a081ac804b 0x4f410280310081 0x1406e80288057) (w 0xaa014ce8b004a 0x3a2c01280290012 0x17cc0104009800a 0x20c0af40098012)))))) (q (q (q (q (q (w 0x1400480590072 0x42002ce8b06fe 0x2609480630126 0x22002c1fb0009) (w 0x2610089cb00ce 0x4611c80a10401 0x2c62010c239173d 0x8dc6f940258472)) (q (w 0xae00280228053 0x5bc077402d9342 0x2642728421054a 0xc64002810b1a02) (w 0x2641704031805e 0xc415880d702ca 0x14085802f0632 0xc62508cfd1b02))) (q (q (w 0xbc7a0811d01ad 0xc2020c0050216 0xae015802d0be2 0xb63db839b10f1) (w 0x33a4823805d0085 0x1bec18c8ce70bda 0x34444c787030e72 0x25ec5258055007e)) (q (w 0x33e44c786fb0e02 0x74250802f0056 0x338400e4031800a 0x3eec590403f800a) (w 0xbc002801d0632 0xe6c3fb402d805a 0xc401f802d0f4a 0x5c446402d8942)))) (q (q (q (w 0x5e43f887d0f5a 0x33a4823892300b5 0x3f3400b864d0bda 0x1ad436e86fb0e66) (w 0x26451a8f410d76 0xb62f8802c802f 0x54a018c4b30039 0x9d420282fb054a)) (q (w 0x3040b2826904ce 0xfe0178005014a 0x26402086bb0dba 0x10e01780050216) (w 0x42c25985f1101d 0x12840218805000a 0xada015c02b005a 0x2ac00e83190966))) (q (q (w 0xb60178099000a 0xa3c0fa80f71855 0x26840168ce68087 0x48c00b402d99f2) (w 0x16c76740178736 0x3d0427686b50b36 0x14343ef850a8093 0x47400d87c3088a)) (q (w 0x3efc2a484670092 0x206443f808d1106 0x17b46749047002e 0x1401780991e26) (w 0x1284015802d19ce 0x2ac688401799f2 0x14018401b800a 0x5e00b8d12805b))))) (q (q (q (q (w 0x146ae80ab1fed 0x9d406040319166 0x14017831905f2 0x30414d860a8093) (w 0x19bc20780f10616 0x46c08883c700e2 0x28c05b84e901e6 0x744ab8ccd0206)) (q (w 0x1403b802f09b6 0x1b7437d80310092 0x10404c86bb0d6a 0x5c085802f0056) (w 0x3e1a018c4a1000a 0xfc00dc0310036 0x14085802f0132 0x128402086bb0dba))) (q (q (w 0xb40854031802e 0x36a4052402d800a 0x125441489d30a1a 0x28c27484c31006) (w 0x42c03b802f199a 0x3e1c0028805005a 0xac250801b0062 0x33e40928017802e)) (q (w 0x14678801c8037 0x74c100402b99ce 0x1bc034826d015e 0x1d340a781f515e2) (w 0x1902016c03709a2 0x15ac30d403180c2 0x295c37d862313a2 0x152425a8031081a)))) (q (q (q (w 0x3efc326839b08ce 0x1478990470bda 0x15ac16c403f802a 0x1bec286862313a2) (w 0x5457f8b2d1be2 0x12c29f40418a92 0x197401d86230916 0x54286850f0a22)) (q (w 0x274c0658e828077 0xf6c020839f0076 0x12d43c380190fa6 0x223443d84670a92) (w 0x206443f88850f5a 0x54666802f007e 0x17c40558073005a 0x5c6748ce7000a))) (q (q (w 0x664d0802b0036 0x5c002814101ad 0x662fb80178032 0x5c251810b19f1) (w 0x4547c2401b800a 0x32f2015c5430a96 0x28241e3892503ba 0xc646748fbf0056)) (q (w 0x24ac286851b0036 0x128c08586291112 0x1ecc00e802f002e 0x268400280190ed2) (w 0x1400b84a30216 0xb625080170be6 0x564227897304a5 0x3142748d950026)))))))) (q (q (q (q (q (q (w 0x14251810b09a2 0x643b4803b801e 0x12e415e403f802e 0x26fc0848acb0e7a) (w 0x96c00340418632 0x115414885a7071a 0x34dc0bf86e50e86 0x1ba452581ed090a)) (q (w 0x20e437d87010d6a 0x48c326839b16f6 0x1e2e6802f000a 0x1c9c1eb85290c4d) (w 0xa9c2c985a504be 0x7b424281051a6e 0x1ad44bd877b1496 0x1262e686fb0e02))) (q (q (w 0x57404a85a301d5 0x21f412f85490082 0x103c1d1839f07b2 0xc6400280490822) (w 0x21fc40c85cd005e 0x13042a885b88083 0x13e404581e907ae 0x123452881f30e3a)) (q (w 0x164c2ca85a5082e 0x41469b82ad0b46 0x27443bd87711496 0x1bec37e870112f6) (w 0x4842e683190822 0x164c69b4049823e 0x25ec54e87570b7a 0xe7c0f981050db2)))) (q (q (q (w 0x48408f80490746 0x206443f88830082 0x411c7df85cd000e 0x128c0858f130bda) (w 0x344c0178005002e 0x42c00d801d0032 0xb400280170946 0x5c2f9803f0c9e)) (q (w 0x5c251810b1342 0x392003c015000a 0xdc007802d8672 0x2cdc016403f805e) (w 0x33a40158b1102de 0xfc4958fbf0a1a 0x18cc06384c3004e 0x128c085802f0c52))) (q (q (w 0x3b2013c0050ed2 0xbc01b800f08c2 0x5c0038019000a 0x15240188626801f) (w 0x9c2f68ce9097e 0x3c7df80191e26 0x17cc251810b19de 0x6c0028017000e)) (q (w 0x189a015c64d005e 0x7e42a4813b167e 0x3c4c01385ed19d2 0x33bc0078fbf0032) (w 0x1c2f984a30216 0xbc00d8005002e 0x128c08589a10056 0x1e00a8005002e))))) (q (q (q (q (w 0x1401980231341 0x3ae485b400f800e 0x3c0038033005e 0x142f88146801f) (w 0xbca00bc0070066 0x1440668415066e 0x40c019804309d2 0x3d8c5ef87e48033)) (q (w 0x33a432684b51ee6 0x6401985ed1f7e 0x1da400290b7001e 0x5c022802f0132) (w 0x1c0198ce7000e 0x3d8c5ef87d28033 0x6e01984b51ee6 0xcc00d808d10f5))) (q (q (w 0x21e4446888510fa 0x3c01980191bca 0xbc0028007216e 0x1c0198d13002e) (w 0x127411e892a801f 0x21449288e30c66 0x1400385f70ed2 0x5e00780071952)) (q (w 0x6621880c90fc9 0x186c28686230949 0x3d8c00c84c31b2a 0x17344058907097e) (w 0x33a432680c50076 0x1142f6904719de 0x1da42f980170066 0x1c00780050bee)))) (q (q (q (w 0x5dc06487d28033 0x152404e401b8066 0x2c4426f84c68047 0x105c39180b3094a) (w 0x47c02b81ef0122 0x3d8c00d8023023a 0x1401784bf0a92 0xcc2e6887f1032)) (q (w 0x221c01d887b10fa 0x1fdc3d6888d110a 0x17cc2fb87690032 0x3c00380330c9e) (w 0x1c01989a1002e 0x1c5c0088dfc801f 0x12cc001401191ea 0x746c98239008e))) (q (q (w 0x1c2f885f7001e 0x8e40044003800a 0x193425a80111ec6 0x1da4062803319ce) (w 0x1400390b7001e 0x3d92004c003005e 0x339c32687170042 0x31401980090072)) (q (w 0x1c00780030ed2 0x1c0198ce9000a 0xcc01281f88013 0x12fc0108f628023) (w 0x4401c864d0e2e 0x743b480c50066 0x242f98ce9000a 0xc003800f0066)))))) (q (q (q (q (q (w 0xc2f880b08007 0x315a004c0070066 0xcc11c81eb164a 0x742f98a368023) (w 0x2b40088787097e 0x2684019800510fa 0x21f400780090ed2 0x5400180070066)) (q (w 0x2ec05a80f48007 0x1400186db09a2 0x35743a98ce6800f 0x2c7c002801d005e) (w 0x262fb8d1119d2 0x3e51f83831469 0x1403b8e310005 0x262f880090023))) (q (q (w 0x5e00281570005 0xa3a004c0150011 0x16743194019823a 0x15c200dc769000a) (w 0x4c09f80a9092e 0x1b6c26880bb09d2 0x4e002804d0006 0x339a00dc01b0ed2)) (q (w 0x1114231808709da 0x1344408874d15e2 0x13401780030a3e 0xd400c80050ed2) (w 0x6600480050036 0x6e0018005024d 0xb7401e807b0365 0x5bc08980d901aa)))) (q (q (q (w 0x5c00780230112 0xbc002801d0632 0x3e04080030476 0x130c0f48b930df5) (w 0xe142838a51131e 0xf1c007811d0716 0x248c3f28627010e 0x1734006854919ce)) (q (w 0x7e42f6848f0c9a 0xc647898ce91f7e 0xc28f801d0fe6 0x6c67c802f000a) (w 0x2400c864f0ed2 0x17cc8038ce6801b 0x3d8a007c02f0fca 0x26425a909f055e))) (q (q (w 0x14017800119ce 0x25c7df85490006 0x3ad400785f30003 0x33a47df85ed0c9a) (w 0x2b4001806d1e26 0x1da4006801b000a 0x33a006c0190012 0x3ac12f897b012a)) (q (w 0xf5c1ec85a30b4a 0x15242e6862702ba 0x221c00d8319111a 0x21fc40c864f000a) (w 0x3e441802f10f6 0x21e40008b070fa5 0x17cc43d802f1bca 0x6c446806d18ae))))) (q (q (q (q (w 0x22143b480ad001e 0x64006887310fa 0x344c00280090006 0x600a80111342) (w 0x5aa004c01b1341 0x4c428f850914e2 0x41c0018d3b046a 0x3600080031342)) (q (w 0x3d9c674400f83f2 0x3600785f3001a 0x4006812f01ad 0x22000c003000a) (w 0x2004c0010066 0x4a003c0071952 0x1da400480030172 0xcc4d08001000e))) (q (q (w 0x7ac07840078002 0x90405c8b250252 0x3600380030002 0x462f8800f9b26) (w 0x2b4066806d01e1 0x1da400380030172 0x440028001001e 0x1e00080331342)) (q (w 0x1941308145003d 0x1401781cd0e26 0xc69d82370136 0x364c00380090002) (w 0xc00090290013 0x40c00580bc801f 0xbc3898d790072 0x8dc3a389cb000a)))) (q (q (w 0x2400780010006 0x74400e4007800e 0x4002800d0066 0x27a002c0070be6) (w 0xa404d814b1d3a 0x1c2518005046e 0x600080330006 0x10ac0004003885a)) (q (w 0x19340518876800b 0x400180050c92 0x111ae 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h40 h59 h92 h95 h107 h111 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3969,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z774 u95 95) u111 111),Z1548,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,Z949,Z1899,Z3319⟩,⟨⟨Z455,(R Z4124 u112 112),Z455,Z455⟩,(R u119 Z1162 119),(R u107 Z2211 107),Z3617⟩,⟨Z632,(R u59 Z1345 59),Z2541,Z3897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,Z791,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,(R u82 Z1012 82),(R Z1955 u104 104),Z3427⟩,⟨⟨Z517,(R Z4140 u112 112),Z517,Z517⟩,Z1202,Z2265,Z3703⟩,⟨Z659,Z1407,Z2652,Z3917⟩⟩,⟨⟨⟨Z175,Z4009,Z175,Z175⟩,Z820,(R u98 Z1742 98),Z3017⟩,⟨⟨Z351,Z4077,Z351,Z351⟩,Z1069,(R u40 Z2033 40),Z3488⟩,⟨⟨(R u107 Z557 107),(R Z4157 u115 115),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1235,(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z901 82),(R u98 Z1841 98),Z3177⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1108 82),(R u34 Z2131 34),Z3543⟩,⟨Z606,Z1286,Z2364,Z3832⟩,⟨Z721,Z1528,Z2793,(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1617,Z2898⟩,⟨⟨Z300,Z4047,Z300,Z300⟩,(R Z967 u115 115),Z1904,Z3327⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,(R Z1176 u95 95),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3632⟩,⟨Z645,(R u59 Z1357 59),(R u34 (R u18 Z2561 18) 34),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,Z795,(R u98 (R u65 Z1692 65) 98),Z2992⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,Z1032,(R u119 Z2003 119),Z3445⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1214,Z2285,Z3735⟩,⟨Z665,Z1418,Z2690,Z3921⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4013,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R Z1768 u43 43),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,Z1074,(R u107 Z2091 107),Z3495⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,Z1260,Z2332,Z3806⟩,⟨Z704,Z1501,(R Z2751 u125 125),Z3938⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z907 82),Z1872,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4101,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3572⟩,⟨(R Z615 u92 92),(R u18 Z1297 18),(R Z2376 u112 112),Z3861⟩,⟨Z735,Z1533,Z2801,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,Z782,(R (R Z1631 u31 31) u64 64),(R u59 Z2926 59)⟩,⟨⟨Z314,Z4051,Z314,Z314⟩,(R u18 Z974 18),(R u40 (R u34 Z1917 34) 40),Z3339⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,Z1187,Z2241,Z3641⟩,⟨Z650,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,Z805,(R u98 Z1730 98),Z2998⟩,⟨⟨Z342,Z4069,Z342,Z342⟩,Z1046,(R u40 Z2017 40),Z3456⟩,⟨⟨(R u107 Z545 107),Z4149,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1223,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z669,(R (R Z1470 u31 31) u61 61),(R Z2696 u115 115),Z3925⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4017,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1795 u115 115),(R u59 Z3074 59)⟩,⟨⟨Z393,Z4089,Z393,Z393⟩,(R u18 Z1083 18),(R u107 Z2102 107),Z3506⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1267,Z2341,Z3816⟩,⟨Z711,Z1507,Z2757,Z3943⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u82 Z914 82),Z1882,Z3222⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,(R u98 Z2157 98),Z3594⟩,⟨Z619,(R u18 Z1305 18),(R Z2381 u112 112),Z3874⟩,⟨(R (R Z749 u31 31) u47 47),Z1538,(R u127 (R u119 Z2834 119) 127),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3983,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z786,(R (R Z1656 u95 95) u128 128),Z2958⟩,⟨⟨Z320,(R Z4056 u112 112),Z320,Z320⟩,(R u82 Z999 82),(R u98 Z1937 98),Z3375⟩,⟨⟨(R Z510 u66 66),(R Z4136 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1191,(R u107 Z2253 107),Z3680⟩,⟨Z654,(R (R Z1393 u95 95) u123 123),(R u59 Z2609 59),Z3913⟩⟩,⟨⟨⟨Z139,(R Z4005 u115 115),Z139,Z139⟩,Z811,(R u98 Z1736 98),Z3010⟩,⟨⟨Z347,(R Z4073 u115 115),Z347,Z347⟩,Z1057,(R u40 Z2025 40),Z3463⟩,⟨⟨(R u107 Z551 107),(R Z4153 u115 115),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1227,(R Z2324 u111 111),Z3762⟩,⟨Z690,Z1479,Z2710,Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4021,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z890 18),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4093,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1094 18),Z2115,Z3538⟩,⟨Z595,Z1277,Z2345,Z3827⟩,⟨Z716,Z1515,Z2779,Z3947⟩⟩,⟨⟨⟨Z277,Z4038,Z277,Z277⟩,Z935,Z1892,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1154 u31 31) u55 55),Z2166,Z3613⟩,⟨Z625,(R u82 Z1323 82),Z2488,Z3879⟩,⟨Z755,Z1542,(R u127 (R u119 Z2847 119) 127),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3971,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z775 u95 95) u111 111),Z1551,(R u119 Z2886 119)⟩,⟨⟨Z289,(R Z4044 u115 115),Z289,Z289⟩,Z951,Z1900,Z3321⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u119 Z1165 119),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3618⟩,⟨Z633,(R u59 Z1350 59),(R u34 (R u18 Z2551 18) 34),Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3988,(R u1 Z102 1),(R u1 Z102 1)⟩,Z792,(R u34 (R u1 Z1668 1) 34),Z2965⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,(R Z1021 u92 92),Z1958,Z3432⟩,⟨⟨Z518,(R Z4141 u115 115),Z518,Z518⟩,Z1210,Z2269,Z3706⟩,⟨Z660,Z1411,Z2653,Z3918⟩⟩,⟨⟨⟨Z176,Z4010,Z176,Z176⟩,(R Z825 u112 112),(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z352,Z4078,Z352,Z352⟩,Z1070,Z2064,Z3489⟩,⟨⟨(R u107 Z558 107),Z4158,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1248,Z2329,Z3799⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),(R u119 Z2727 119),Z3935⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4027,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z902 82),Z1852,Z3197⟩,⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),(R u34 Z2132 34),Z3553⟩,⟨(R Z612 u92 92),Z1288,Z2365,Z3848⟩,⟨Z722,Z1529,Z2794,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z779,(R (R Z1628 u31 31) u64 64),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z308,Z4048,Z308,Z308⟩,Z970,Z1905,Z3328⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3635⟩,⟨Z646,(R u59 Z1361 59),(R u98 (R u82 Z2577 82) 98),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,Z796,(R u98 (R u65 Z1694 65) 98),Z2994⟩,⟨⟨Z336,Z4065,Z336,Z336⟩,Z1038,(R (R Z2006 u104 104) u111 111),Z3446⟩,⟨⟨(R u107 Z542 107),Z4146,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1216,(R (R Z2297 u47 47) u61 61),Z3738⟩,⟨Z666,Z1447,Z2691,Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4014,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z836 1) 18),(R u107 Z1777 107),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z385,Z4084,Z385,Z385⟩,Z1076,(R u107 Z2093 107),Z3496⟩,⟨⟨Z581,Z4162,Z581,Z581⟩,Z1262,Z2333,Z3808⟩,⟨Z706,Z1502,Z2753,Z3939⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z909 82),Z1874,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4102,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3582⟩,⟨(R Z616 u92 92),(R u18 Z1299 18),(R Z2377 u112 112),Z3866⟩,⟨(R Z746 u47 47),Z1534,Z2802,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3979,(R u65 Z30 65),(R u65 Z30 65)⟩,Z783,(R (R Z1653 u92 92) u95 95),(R u59 Z2928 59)⟩,⟨⟨Z315,Z4052,Z315,Z315⟩,(R u18 Z981 18),(R u40 (R u34 Z1918 34) 40),Z3341⟩,⟨⟨Z497,(R Z4133 u112 112),Z497,Z497⟩,Z1188,Z2242,Z3644⟩,⟨Z651,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u59 Z2596 59),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3999 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z806,(R u98 Z1731 98),Z3003⟩,⟨⟨Z343,(R Z4070 u112 112),Z343,Z343⟩,Z1048,(R u40 Z2019 40),Z3458⟩,⟨⟨(R u107 Z547 107),Z4150,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1224,Z2309,Z3758⟩,⟨Z670,(R (R Z1471 u31 31) u61 61),(R Z2697 u115 115),Z3926⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1810 34) 40),(R u59 Z3075 59)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R u18 Z1087 18),(R u107 Z2103 107),Z3517⟩,⟨⟨Z591,Z4166,Z591,Z591⟩,Z1268,Z2342,Z3817⟩,⟨Z713,Z1509,Z2762,Z3944⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4035,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1886,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1132,(R u98 Z2158 98),Z3595⟩,⟨Z620,(R u18 Z1306 18),(R u40 Z2446 40),Z3875⟩,⟨(R (R Z750 u31 31) u47 47),Z1539,(R u127 (R u119 Z2840 119) 127),Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,Z787,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z3378⟩,⟨⟨(R Z511 u66 66),(R Z4137 u112 112),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1192,(R u107 Z2257 107),Z3684⟩,⟨Z656,Z1400,(R u59 Z2614 59),Z3914⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4006 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,Z814,(R u98 Z1737 98),Z3013⟩,⟨⟨Z348,Z4074,Z348,Z348⟩,Z1059,(R u40 Z2026 40),Z3464⟩,⟨⟨(R u107 Z554 107),(R Z4154 u115 115),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1228,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z694,Z1481,(R (R Z2721 u55 55) u61 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4022,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z891 18),(R u98 Z1829 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4094,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1095 18),Z2117,Z3539⟩,⟨Z598,Z1280,Z2361,Z3829⟩,⟨Z718,Z1516,Z2781,Z3948⟩⟩,⟨⟨⟨Z282,Z4040,Z282,Z282⟩,Z936,Z1893,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1155 u31 31) u55 55),(R u107 Z2198 107),Z3614⟩,⟨Z628,(R u82 Z1331 82),Z2512,Z3881⟩,⟨(R Z771 u95 95),Z1545,(R u127 (R u119 Z2852 119) 127),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3972 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z776 u95 95) u111 111),Z1552,(R u119 Z2889 119)⟩,⟨⟨Z293,Z4045,Z293,Z293⟩,Z960,Z1901,Z3323⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1167,(R (R u107 Z2218 107) u111 111),Z3619⟩,⟨Z634,(R u59 Z1351 59),(R u34 (R u18 Z2557 18) 34),Z3900⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,Z793,(R u34 (R u1 Z1669 1) 34),Z2978⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,Z1023,(R (R Z1984 u47 47) u55 55),Z3434⟩,⟨⟨(R Z536 u43 43),(R Z4142 u115 115),(R Z536 u43 43),(R Z536 u43 43)⟩,Z1211,(R Z2275 u112 112),Z3729⟩,⟨Z663,Z1412,Z2654,Z3919⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R Z826 u112 112),Z1746,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z353,Z4079,Z353,Z353⟩,Z1071,Z2071,Z3491⟩,⟨⟨Z559,Z4159,Z559,Z559⟩,Z1254,Z2330,Z3801⟩,⟨Z702,(R (R Z1499 u95 95) u125 125),Z2736,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4028 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z903 82),Z1860,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1113 82),(R u34 Z2135 34),Z3560⟩,⟨Z613,(R u18 Z1290 18),Z2374,Z3849⟩,⟨Z723,Z1530,Z2795,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z780,(R (R Z1629 u31 31) u64 64),Z2912⟩,⟨⟨Z309,Z4049,Z309,Z309⟩,(R u18 Z971 18),(R u40 (R u34 Z1906 34) 40),Z3335⟩,⟨⟨Z475,Z4130,Z475,Z475⟩,Z1184,Z2223,Z3637⟩,⟨Z647,(R Z1362 u31 31),(R u98 (R u82 Z2583 82) 98),Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z797,(R u98 (R u65 Z1695 65) 98),Z2995⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,Z1039,(R u40 Z2013 40),Z3451⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1217,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z667,Z1455,Z2692,Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4015,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z838 1) 18),(R u107 Z1781 107),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z387,(R Z4085 u112 112),Z387,Z387⟩,(R u18 Z1077 18),(R u107 Z2094 107),Z3498⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,Z1264,Z2335,Z3809⟩,⟨Z707,Z1503,Z2755,Z3940⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z910 82),Z1875,Z3220⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3589⟩,⟨(R Z617 u92 92),(R u18 Z1302 18),(R Z2378 u112 112),Z3868⟩,⟨(R (R Z747 u31 31) u47 47),Z1535,Z2804,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z784,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2946⟩,⟨⟨Z317,Z4053,Z317,Z317⟩,(R u18 Z982 18),(R u34 Z1924 34),Z3352⟩,⟨⟨Z498,(R Z4134 u112 112),Z498,Z498⟩,Z1189,(R Z2247 u43 43),Z3661⟩,⟨Z652,(R (R Z1391 u92 92) u123 123),(R u59 Z2603 59),Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z808,(R u98 Z1732 98),Z3004⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,Z1051,(R u40 Z2020 40),Z3460⟩,⟨⟨(R u107 Z548 107),Z4151,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1225,Z2311,Z3759⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2700,Z3927⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4019,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1811 34) 40),(R u59 Z3081 59)⟩,⟨⟨(R Z401 u104 104),(R Z4091 u115 115),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1088 18),(R u107 Z2106 107),Z3521⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,Z1273,Z2343,Z3823⟩,⟨Z714,Z1510,Z2773,Z3945⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,Z917,Z1887,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4108 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3596⟩,⟨Z621,(R u82 Z1319 82),(R u40 Z2453 40),Z3877⟩,⟨Z751,Z1540,(R u127 (R u119 Z2841 119) 127),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3985,(R u1 Z89 1),(R u1 Z89 1)⟩,Z789,Z1659,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,(R u82 Z1008 82),(R u98 Z1948 98),Z3380⟩,⟨⟨Z512,(R Z4138 u112 112),Z512,Z512⟩,Z1197,(R u107 Z2258 107),Z3696⟩,⟨Z657,Z1401,(R Z2617 u55 55),Z3915⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,Z815,(R u98 Z1739 98),Z3015⟩,⟨⟨Z349,Z4075,Z349,Z349⟩,Z1063,(R u40 Z2028 40),Z3465⟩,⟨⟨Z555,(R Z4155 u115 115),Z555,Z555⟩,Z1230,(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z695,Z1490,(R (R Z2722 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z894 18),(R u98 Z1839 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4095,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3540⟩,⟨Z600,Z1282,Z2362,Z3830⟩,⟨Z719,Z1525,Z2787,Z3949⟩⟩,⟨⟨⟨Z283,(R Z4041 u112 112),Z283,Z283⟩,Z941,Z1894,Z3317⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1156,(R u107 Z2200 107),Z3615⟩,⟨Z630,(R u82 Z1332 82),(R Z2537 u115 115),Z3895⟩,⟨(R Z772 u111 111),Z1546,(R u119 (R Z2855 u115 115) 119),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,Z777,Z1606,(R u119 Z2892 119)⟩,⟨⟨(R Z296 u66 66),Z4046,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z966 u115 115),Z1903,Z3325⟩,⟨⟨Z463,(R Z4127 u115 115),Z463,Z463⟩,(R u119 Z1168 119),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3620⟩,⟨Z643,(R u59 Z1356 59),(R u34 (R u18 Z2560 18) 34),Z3901⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,Z794,(R u98 (R u65 Z1689 65) 98),Z2989⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1027,(R u119 Z1996 119),Z3439⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,Z1213,Z2276,Z3733⟩,⟨Z664,Z1413,Z2671,Z3920⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,(R Z829 u112 112),Z1765,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z380,Z4080,Z380,Z380⟩,Z1072,(R Z2088 u43 43),Z3493⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,Z1259,Z2331,Z3803⟩,⟨Z703,Z1500,(R u119 Z2739 119),Z3937⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4029,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z906 82),Z1866,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4100,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1114 82),(R u34 Z2137 34),Z3561⟩,⟨(R Z614 u92 92),(R u18 Z1293 18),Z2375,Z3854⟩,⟨Z724,Z1532,Z2799,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z781,(R (R Z1630 u31 31) u64 64),Z2922⟩,⟨⟨Z310,Z4050,Z310,Z310⟩,(R u18 Z972 18),(R u40 (R u34 Z1916 34) 40),Z3337⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1185,Z2236,Z3639⟩,⟨Z648,Z1381,(R u98 (R u82 Z2586 82) 98),Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,Z804,(R u34 (R Z1729 u2 2) 34),Z2997⟩,⟨⟨Z341,Z4067,Z341,Z341⟩,Z1043,(R u40 Z2016 40),Z3452⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,Z1222,(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z668,(R (R Z1469 u31 31) u61 61),Z2693,Z3924⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R u18 (R u1 Z840 1) 18),(R u107 Z1790 107),Z3071⟩,⟨⟨Z391,(R Z4086 u112 112),Z391,Z391⟩,(R u18 Z1081 18),Z2096,Z3500⟩,⟨⟨Z588,Z4164,Z588,Z588⟩,Z1265,Z2339,Z3813⟩,⟨Z709,Z1504,Z2756,Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z912 82),Z1880,Z3221⟩,⟨⟨(R u1 Z426 1),(R Z4105 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1126,(R u98 Z2154 98),Z3591⟩,⟨Z618,(R u18 Z1303 18),(R Z2379 u112 112),Z3873⟩,⟨(R (R Z748 u31 31) u47 47),Z1536,Z2805,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z785,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2948⟩,⟨⟨Z318,Z4055,Z318,Z318⟩,(R u82 Z997 82),(R u98 Z1936 98),Z3357⟩,⟨⟨(R Z509 u66 66),(R (R Z4135 u112 112) u115 115),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1190,(R u107 Z2252 107),Z3668⟩,⟨Z653,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u59 Z2608 59),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,Z809,(R u98 Z1735 98),Z3007⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,Z1052,(R u40 Z2021 40),Z3462⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,Z1226,(R (R Z2323 u111 111) u125 125),Z3761⟩,⟨Z681,Z1478,Z2707,Z3928⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z3111⟩,⟨⟨(R Z402 u104 104),(R Z4092 u115 115),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1089 18),Z2109,Z3536⟩,⟨Z593,Z1274,Z2344,Z3826⟩,⟨Z715,Z1513,Z2776,Z3946⟩⟩,⟨⟨⟨Z276,Z4037,Z276,Z276⟩,Z924,Z1888,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4109,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3602⟩,⟨Z622,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3878⟩,⟨Z752,Z1541,(R u127 (R u119 Z2846 119) 127),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,Z790,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z330,(R Z4059 u115 115),Z330,Z330⟩,(R u82 Z1009 82),(R u98 Z1949 98),Z3424⟩,⟨⟨Z513,(R Z4139 u112 112),Z513,Z513⟩,Z1200,(R u107 Z2259 107),Z3697⟩,⟨Z658,Z1406,Z2647,Z3916⟩⟩,⟨⟨⟨Z173,Z4008,Z173,Z173⟩,Z817,(R u98 Z1740 98),Z3016⟩,⟨⟨Z350,Z4076,Z350,Z350⟩,Z1064,(R u40 Z2031 40),Z3467⟩,⟨⟨(R u107 Z556 107),(R Z4156 u115 115),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1231,(R Z2327 u125 125),Z3765⟩,⟨Z697,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4025 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3542⟩,⟨Z604,Z1285,Z2363,Z3831⟩,⟨Z720,Z1527,Z2788,Z3951⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z948,Z1898,Z3318⟩,⟨⟨(R u65 Z452 65),Z4113,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u119 Z1159 119),(R u107 Z2205 107),Z3616⟩,⟨Z631,Z1341,(R Z2538 u115 115),Z3896⟩,⟨(R (R Z773 u95 95) u111 111),Z1547,Z2859,Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
