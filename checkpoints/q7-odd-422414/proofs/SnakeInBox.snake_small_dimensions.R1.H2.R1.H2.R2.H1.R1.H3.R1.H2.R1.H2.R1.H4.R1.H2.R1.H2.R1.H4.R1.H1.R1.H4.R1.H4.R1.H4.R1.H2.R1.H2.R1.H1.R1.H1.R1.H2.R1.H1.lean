import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119858445107246) (lf 155655) (lf 155655)) (lf 1400875) (lf 15906480269) (lf 139104597409980)) (node (node (lf 25840603750407) (lf 128657222615126) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607917) (lf 16711868629) (lf 3211577)) (node (lf 118207768879239) (lf 136901614297257) (lf 1044962122311188646) (lf 3285391)) (node (lf 1302683) (lf 1679561) (lf 16175169712) (lf 128653061865496))) (node (node (node (lf 4765048839) (lf 128655075131446) (lf 4765048839) (lf 4765048839)) (lf 6862972516324592599178) (lf 7583948817) (lf 3449251)) (node (node (lf 113811198697607) (lf 16912449637) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 1794139) (lf 3342663)) (node (lf 1261038683667218440) (lf 12685107355) (lf 136904835915945) (lf 3424633)) (node (lf 1581201) (lf 127007083520135) (lf 134156727894194) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 133605361361107) (lf 3408159)) (node (lf 3422724115) (lf 93091568025198314593337364) (lf 68725718491165) (lf 3424599)) (node (lf 120407194837147) (lf 139101174472891) (lf 129758144512202) (lf 3309953)) (node (lf 1368103) (lf 1646729) (lf 139104664576181) (lf 133051511095326))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 11879702671) (lf 14295916693) (lf 3457325)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 133056612294818) (lf 3424615)) (node (lf 10478164980977407000588) (lf 1532063) (lf 130307900154029) (lf 136349106503696)) (node (lf 6715398561535624495238) (lf 129207314800843) (lf 136905574121656) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 32438747488267) (lf 5302181903) (lf 8658067569)) (node (node (lf 87420906365067) (lf 138552827412566) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607889) (lf 1761433) (lf 3473723)) (node (lf 100615985488007) (lf 9150449853405299277976) (lf 66528037642343) (lf 3539313)) (node (lf 10671579279) (lf 1630279) (lf 64329148555315) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 1728595) (lf 3383707)) (node (node (lf 7600842271574581174410) (lf 136354877866086) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602810945683) (lf 12765570287955624935450) (lf 3440975)) (node (lf 17044376608779) (lf 12550824091) (lf 132506789159081) (lf 3219847)) (node (lf 417827) (lf 127008023044231) (lf 68727597867123) (lf 95668115193886))) (node (node (node (lf 2885902347) (lf 14631305306) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 120410953375891) (lf 3522847)) (node (lf 5570256915) (lf 16443154611) (lf 6376087583) (lf 3359067)) (node (lf 120407194820755) (lf 139101174472885) (lf 1941613) (lf 10939924496)) (node (lf 56628540203047) (lf 58829040082955) (lf 139104664330421) (lf 11678277678))) (node (node (node (lf 9887797121271134789642) (lf 117661569302606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11745419407) (lf 52232641470535) (lf 3457327)) (node (lf 17044108140551) (lf 12282290327) (lf 958565) (lf 3178857)) (node (lf 12684861595) (lf 864793395251757214) (lf 1080994218401956012) (lf 10200834072)) (node (lf 3288670247) (lf 981897982156300426) (lf 68727329366077) (lf 16241279011)))) (node (node (node (node (lf 89070240874630) (lf 102266795671606) (lf 89070240874630) (lf 89070240874630)) (lf 90067113590792198824411146) (lf 13893189830) (lf 3187075)) (node (node (lf 113809185431687) (lf 133055537627226) (lf 113809185431687) (lf 113809185431687)) (lf 32439284441139) (lf 2040021) (lf 3350935)) (node (lf 7895918115861830975622) (lf 33539064422427) (lf 66527500754985) (lf 3473779)) (node (lf 1302673) (lf 47834057990151) (lf 1666395641519816754) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 90673421238059478307651596) (lf 63227623530515) (lf 3244301)) (node (node (lf 3288473615) (lf 136355146301546) (lf 3288473615) (lf 3288473615)) (lf 6863008549520194945170) (lf 120410617757850) (lf 3211601)) (node (lf 32437539397643) (lf 1548349) (lf 1925227) (lf 3441021)) (node (lf 1466531) (lf 1035945575462789254) (lf 68727329415221) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 16107700336) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417102) (lf 1089988771796639890) (lf 3260709)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 1859683) (lf 3539291)) (node (lf 120409073868939) (lf 139100905906333) (lf 68727060930637) (lf 12886081552)) (node (lf 88859811084653856798556166) (lf 58829979607051) (lf 2039929) (lf 1572899))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 1540282755446259734) (lf 3277107)) (node (lf 30238650327059) (lf 66524279136309) (lf 56631493189671) (lf 3391851)) (node (lf 52228882915343) (lf 1581233) (lf 70926084186217) (lf 102264782405656)) (node (lf 7046832169) (lf 1679437) (lf 14020102025498824769596) (lf 16912449571)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 113813011087502) (lf 3293443)) (node (node (lf 113810124955787) (lf 15704342629) (lf 113810124955787) (lf 113810124955787)) (lf 32439284424723) (lf 1646745) (lf 3227973)) (node (lf 7896026205551422750854) (lf 1414163272302936090) (lf 136905372803303) (lf 3342709)) (node (lf 1286289) (lf 118211393167559) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 40133852274697) (lf 128655343566906) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 102158438002440724053245970) (lf 3424537)) (node (node (lf 11879456911) (lf 138554572243056) (lf 11879456911) (lf 11879456911)) (lf 4094074931) (lf 68725718605909) (lf 3342675)) (node (lf 32437673615371) (lf 68723570860077) (lf 1630362445917274154) (lf 3441023)) (node (lf 1417385) (lf 1646791) (lf 139104933028083) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 13825065027) (lf 10403045515) (lf 10403045515)) (lf 11879702699) (lf 7852499029) (lf 3309863)) (node (lf 14161240211) (lf 30239992635415) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 1286173) (lf 1581231) (lf 132507057873101) (lf 126453501706256)) (node (lf 127004935774343) (lf 113813212455051) (lf 1693419988130267192) (lf 14362001443))) (node (node (node (lf 43433863553039) (lf 138552290541646) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 14430036119) (lf 3408183)) (node (lf 47832446984199) (lf 66524279021593) (lf 1612345298024710182) (lf 3539307)) (node (lf 1288081172555055126) (lf 614467) (lf 70926084153393) (lf 117657945423896)) (node (lf 15637749927) (lf 630797) (lf 16980541676) (lf 12886327342))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 129756131049612) (lf 1056863)) (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 132503030833297) (lf 14430150809) (lf 3359035)) (node (lf 100615985488019) (lf 136902151184565) (lf 127558852591782) (lf 3375473)) (node (lf 10671546511) (lf 1745097) (lf 16175136944) (lf 131951596797976))) (node (node (node (lf 79187223900077411688054791) (lf 131953610063926) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 7583932433) (lf 3482023)) (node (node (lf 113811198828687) (lf 128658296356966) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 50033349713947) (lf 3162443)) (node (lf 1253513) (lf 103916399648939) (lf 128108608430249) (lf 3449251)) (node (lf 864778000343957648) (lf 127008023109831) (lf 134156727763122) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 1572931) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 120410819158163) (lf 3440927)) (node (lf 3422740499) (lf 12416622771) (lf 12839352759550854397980) (lf 3473751)) (node (lf 120407060603027) (lf 139100906021045) (lf 129758144512170) (lf 83572547584016)) (node (lf 30239724216359) (lf 15638012041) (lf 134706483601589) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 11745452199) (lf 2007253) (lf 3359023)) (node (lf 954862087250813074) (lf 12416639155) (lf 827491) (lf 3457383)) (node (lf 10478164998020038606868) (lf 1499311) (lf 139104396091597) (lf 138548129792016)) (node (lf 8486322024707362447522) (lf 120410416439435) (lf 2072701) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 52232104534087) (lf 8658034801)) (node (node (lf 113809185431691) (lf 126458467762266) (lf 113809185431691) (lf 113809185431691)) (lf 7084346957107568115856) (lf 16711868617) (lf 3506491)) (node (lf 118208171532423) (lf 1531963) (lf 62129454243913) (lf 3359091)) (node (lf 10671546511) (lf 56630151028807) (lf 64329148424243) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 12886425658) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 50033618231379) (lf 3424519)) (node (node (lf 7600842271574581174406) (lf 138553901154406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133603213631667) (lf 12765570287405265141786) (lf 3457359)) (node (lf 32437673631771) (lf 12550758555) (lf 1080992019110232232) (lf 3375485)) (node (lf 811043) (lf 1035945575865450695) (lf 66528306159701) (lf 100066161770526))) (node (node (node (lf 5033385995) (lf 1572965) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 133605092909203) (lf 3178789)) (node (lf 5570453523) (lf 12685090997) (lf 6376054863) (lf 3391835)) (node (lf 120407194820747) (lf 139101174472877) (lf 68727060930667) (lf 95667175669776)) (node (lf 56628003266567) (lf 58829979639883) (lf 1135043461982863540) (lf 12214255651))) (node (node (node (lf 774704907479523466) (lf 119860592590926) (lf 774704907479523466) (lf 774704907479523466)) (lf 792729753094504590) (lf 52232641470487) (lf 3506479)) (node (lf 30238650343447) (lf 828762948696850582) (lf 1892455) (lf 3309929)) (node (lf 846763051944411276) (lf 12953559217) (lf 1135037413930401964) (lf 10939990040)) (node (lf 3825541159) (lf 1053955576194228362) (lf 68727329235005) (lf 16241680498)))) (node (node (node (node (lf 1105927) (lf 12886392886) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 3195139)) (node (node (lf 113810124972175) (lf 136354072559706) (lf 113810124972175) (lf 113810124972175)) (lf 63225610018867) (lf 1745049) (lf 3547567)) (node (lf 7896026205551489900690) (lf 32439015923739) (lf 66528037642313) (lf 3506547)) (node (lf 1581215) (lf 56630151012359) (lf 1666395641519685682) (lf 12886179868))) (node (node (node (lf 7305658333200028598407) (lf 119859250413626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 63228026216531) (lf 3457297)) (node (node (lf 1140957193) (lf 138554169589866) (lf 1140957193) (lf 1140957193)) (lf 8929043885775664726162) (lf 14698561690) (lf 3244369)) (node (lf 50031738724379) (lf 33539064504349) (lf 59930564976683) (lf 3359103)) (node (lf 1859747) (lf 598087) (lf 68727597867093) (lf 113260301500446))) (node (node (node (lf 10403029131) (lf 16241918066) (lf 10403029131) (lf 10403029131)) (lf 1360113478899384334) (lf 1089990970819895442) (lf 3309861)) (node (lf 12013723795) (lf 1499191) (lf 63229100089443) (lf 3244381)) (node (lf 6862900449933387776138) (lf 7084401006900703232156) (lf 68727060930605) (lf 113259361976336)) (node (lf 88859811120682653817520134) (lf 99739700883462732043010058) (lf 1693423836756607080) (lf 1573027))) (node (node (node (lf 25839664226311) (lf 131955220676686) (lf 25839664226311) (lf 25839664226311)) (lf 26941189333009) (lf 12617996332616565440534) (lf 3309875)) (node (lf 47832446984211) (lf 31339772715033) (lf 1612345848116297798) (lf 3441003)) (node (lf 52228882882575) (lf 12953559225) (lf 62129722695729) (lf 12886147096)) (node (lf 7046897705) (lf 630859) (lf 14020102025498287898684) (lf 16912769148)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 7583948877) (lf 3326211)) (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 63225878470707) (lf 2039961) (lf 3293509)) (node (lf 31337759285257) (lf 1414162721943142426) (lf 132506789404873) (lf 3252619)) (node (lf 1581213) (lf 127007486189767) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 92918464454791) (lf 131953878499386) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 120410953392339) (lf 3490073)) (node (node (lf 11879456909) (lf 136355683172466) (lf 11879456909) (lf 11879456909)) (lf 3557187605) (lf 51133398294557) (lf 3391829)) (node (lf 50029859659787) (lf 68723570860061) (lf 1630361895557480490) (lf 3473791)) (node (lf 1482921) (lf 15638012103) (lf 136905641320661) (lf 126454441230366))) (node (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (lf 97318524510351) (lf 12544308438262509879316) (lf 3326247)) (node (lf 14161436819) (lf 1396146674501828646) (lf 133606435250403) (lf 3309923)) (node (lf 51129237069845) (lf 1581215) (lf 132507057873069) (lf 128652524994576)) (node (lf 127005875364007) (lf 129207314784459) (lf 1693423836756508728) (lf 14362632278))) (node (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 118211661586583) (lf 3424567)) (node (lf 87421443301523) (lf 11511025036863824265240) (lf 128108608643239) (lf 3178861)) (node (lf 1288081172555055118) (lf 680003) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 12416589993) (lf 7315628109) (lf 139104597409980) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 1695823) (lf 25636634718)) (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607913) (lf 1761481) (lf 3391803)) (node (lf 118208171532435) (lf 136902151184553) (lf 127008761233574) (lf 3441009)) (node (lf 1302671) (lf 1745101) (lf 132506990739632) (lf 133051108442136))) (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 7583899665) (lf 3514795)) (node (node (lf 6420178585566483398790) (lf 131956831289446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602945179827) (lf 12765570287955625001034) (lf 3244363)) (node (lf 1269787) (lf 103916399648923) (lf 136905372803273) (lf 3539321)) (node (lf 319523) (lf 118211393151111) (lf 133605831098546) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 13825998926) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 133604958691475) (lf 3473695)) (node (lf 5570224147) (lf 12685058227) (lf 6376087639) (lf 3490135)) (node (lf 120407060603019) (lf 139100906021037) (lf 129758144315562) (lf 85771570872336)) (node (lf 56628540153895) (lf 1663051) (lf 139104933028053) (lf 138549069316126))) (node (node (node (lf 15944059559947) (lf 16643981379) (lf 15944059559947) (lf 15944059559947)) (lf 96218744414351) (lf 16443416725) (lf 3408175)) (node (lf 1237015) (lf 12282388647) (lf 860261) (lf 3506535)) (node (lf 10478164998020038606860) (lf 1499295) (lf 139104396091565) (lf 85772107743256)) (node (lf 8486322024707295297670) (lf 129206509461643) (lf 70926889558077) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 136351119769646) (lf 1335435) (lf 1335435)) (lf 58827026554891) (lf 12322848423038629232654) (lf 1729453183732744304)) (node (node (lf 87420906365063) (lf 128657491050586) (lf 87420906365063) (lf 87420906365063)) (lf 8855234388183685070992) (lf 14430052505) (lf 3522875)) (node (lf 118209782210711) (lf 33539064487979) (lf 62129454243881) (lf 3391859)) (node (lf 1302685) (lf 56630687899719) (lf 63228563054643) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 47834460741651) (lf 3522823)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 120410684874907) (lf 3490127)) (node (lf 50029859676187) (lf 102816351084699) (lf 1117020816129196200) (lf 3391869)) (node (lf 1368227) (lf 963883583378350214) (lf 66528306159669) (lf 102265185058846))) (node (node (node (lf 5033517067) (lf 15436611686) (lf 5033517067) (lf 5033517067)) (lf 25841409253391) (lf 133605361344659) (lf 3195173)) (node (lf 82814444134824463330082835) (lf 16443187381) (lf 6376054815) (lf 3440987)) (node (lf 120409073901723) (lf 139101174472861) (lf 62129722712109) (lf 100065222246416)) (node (lf 56628540137479) (lf 50033081278475) (lf 1117027414004367540) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 13825253454) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 1540282755446358086) (lf 3522863)) (node (lf 47830836387863) (lf 1515577) (lf 57731273482279) (lf 3342697)) (node (lf 1302559) (lf 1581245) (lf 1135039063399170220) (lf 95667712540696)) (node (lf 7046766631) (lf 1053962173263995018) (lf 14020102025498824900700) (lf 16643981347)))) (node (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (lf 129204361732267) (lf 13893189774) (lf 3227907)) (node (node (lf 113811198713999) (lf 138553095848026) (lf 113811198713999) (lf 113811198713999)) (lf 63225878454323) (lf 16711852185) (lf 3178821)) (node (lf 7896026202252887867526) (lf 1414163272303001642) (lf 66528037642281) (lf 3178869)) (node (lf 12953297049) (lf 98530627489893313900199942) (lf 1666395090623021106) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 12483076154) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 50033618214931) (lf 3522833)) (node (node (lf 3288473609) (lf 133057014022256) (lf 3288473609) (lf 3288473609)) (lf 1482805) (lf 14698496154) (lf 3293521)) (node (lf 32437673615379) (lf 68723570860085) (lf 1630362445917470794) (lf 3383707)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 68727597867061) (lf 117658348077086))) (node (node (node (lf 11476770955) (lf 16644571256) (lf 11476770955) (lf 11476770955)) (lf 1360112928808026126) (lf 6241820755) (lf 3326245)) (node (lf 14161207443) (lf 31339772796967) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 8043618172539944263826) (lf 1581243) (lf 110016824881924623227781164) (lf 117657408552976)) (node (lf 127005338443943) (lf 120410416455883) (lf 13872528070710125199416) (lf 13825064995))) (node (node (node (lf 25840603766799) (lf 133054732320846) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688745) (lf 14430134471) (lf 3391797)) (node (lf 30238650327047) (lf 66524279136297) (lf 1612345848116297766) (lf 3457387)) (node (lf 1288046537603203086) (lf 12953559217) (lf 8657969261) (lf 10201096216)) (node (lf 11879653543) (lf 7315497035) (lf 14020088509751603462204) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 7583948873) (lf 3350935)) (node (node (lf 96217938911367) (lf 16241279077) (lf 96217938911367) (lf 96217938911367)) (lf 63225610002451) (lf 16711753881) (lf 3342661)) (node (lf 1261021641035644936) (lf 12685107379) (lf 132506789404841) (lf 3375481)) (node (lf 1253521) (lf 113812943986823) (lf 133605898215603) (lf 131951865233436))) (node (node (node (lf 900812294652502150) (lf 133053390143546) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 133605092925651) (lf 3522841)) (node (node (lf 792713258540826760) (lf 138554706460786) (lf 792713258540826760) (lf 792713258540826760)) (lf 4094107701) (lf 68725718605853) (lf 3359063)) (node (lf 50031738740763) (lf 11658900734477227950124) (lf 130307900334283) (lf 3506559)) (node (lf 1482925) (lf 13490512009) (lf 136905641320629) (lf 128653464518686))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 11879702695) (lf 1745107) (lf 3162411)) (node (lf 15944596496403) (lf 1396146674501828630) (lf 128658297348258) (lf 3342691)) (node (lf 51131384569877) (lf 1532087) (lf 139104127639757) (lf 131951059927056)) (node (lf 127005338427527) (lf 120410282221707) (lf 16712114409) (lf 14631067738))) (node (node (node (lf 43432789794827) (lf 14362124374) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607919) (lf 118211594469526) (lf 3506487)) (node (lf 118207768879251) (lf 11511308765289616048152) (lf 127558852821190) (lf 3244397)) (node (lf 1288081172555022350) (lf 811075) (lf 16175169768) (lf 10201374744)) (node (lf 15637815465) (lf 15906480331) (lf 16980541628) (lf 113261375242286))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 5302214727) (lf 8658067577)) (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 132503030800529) (lf 2040023) (lf 3440955)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 1908841) (lf 3482023)) (node (lf 87421577519247) (lf 14228750536) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 1513271052682756168) (lf 3547567)) (node (node (lf 7600842263877932630150) (lf 133056342933606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133603213615283) (lf 12765570287955625000986) (lf 3293515)) (node (lf 17044376608787) (lf 12550824107) (lf 136905372803241) (lf 3187075)) (node (lf 352291) (lf 127007486173319) (lf 2007157) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 14362869846) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 133605361377491) (lf 3490079)) (node (lf 3422773267) (lf 12148170901) (lf 6376087631) (lf 3539287)) (node (lf 120409073885339) (lf 139100906021021) (lf 129207784521898) (lf 86871082516496)) (node (lf 30239724199943) (lf 50033081294923) (lf 139104933028021) (lf 11677319203))) (node (node (node (lf 24740957921293) (lf 16912449603) (lf 24740957921293) (lf 24740957921293)) (lf 11745452175) (lf 1761367) (lf 3440943)) (node (lf 17044108140563) (lf 12282388631) (lf 893029) (lf 3539303)) (node (lf 10537361549) (lf 1433759) (lf 132507057627309) (lf 86871619387416)) (node (lf 1384489) (lf 129207314768011) (lf 70926889361469) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 138550143057966) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 113813078204559) (lf 3162371)) (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 16711868569) (lf 3277117)) (node (lf 118209782145159) (lf 33539064487963) (lf 66527500755017) (lf 3424627)) (node (lf 1302681) (lf 56630687948871) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 63228026200147) (lf 3391755)) (node (node (lf 1140973581) (lf 133056611369066) (lf 1140973581) (lf 1140973581)) (lf 133603213598867) (lf 14698561738) (lf 3178833)) (node (lf 32437539397651) (lf 846779546229620890) (lf 1117024664621220008) (lf 3416479)) (node (lf 1400995) (lf 1035941177416278150) (lf 68727329415253) (lf 12886196254))) (node (node (node (lf 80396297311661228071944203) (lf 15705047146) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1360113478899417126) (lf 981902380739747986) (lf 3227941)) (node (lf 14161191059) (lf 16443220149) (lf 6375989279) (lf 3490139)) (node (lf 120409073868947) (lf 139100905971869) (lf 68726792478765) (lf 102264245534736)) (node (lf 88858040197222780681601030) (lf 58829174300683) (lf 1135043461982617780) (lf 12483584058))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189365777) (lf 1540282755446358038) (lf 3162419)) (node (lf 47832447000599) (lf 31339772813337) (lf 57731273252903) (lf 3359083)) (node (lf 17044242358287) (lf 12953526449) (lf 1974385) (lf 100065759117336)) (node (lf 3825606697) (lf 1053962173398212746) (lf 14020102025498824900668) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 13893157006) (lf 3260675)) (node (node (lf 96217938911371) (lf 15435874405) (lf 96217938911371) (lf 96217938911371)) (lf 63225475784723) (lf 2040009) (lf 3195205)) (node (lf 7896026205551489900678) (lf 1414163272303001626) (lf 108807751488355205353373736) (lf 3277173)) (node (lf 1286297) (lf 98531217821732469624815622) (lf 134706483716307) (lf 119857237147676))) (node (node (node (lf 22541666230281) (lf 126456320278586) (lf 22541666230281) (lf 22541666230281)) (lf 11611234445) (lf 102157552558725185994768402) (lf 3424531)) (node (node (lf 10035244958226898321416) (lf 136355548954736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3825639475) (lf 120410617757850) (lf 3293523)) (node (lf 50029859659795) (lf 33539064438813) (lf 1630362445917470762) (lf 3408255)) (node (lf 1482915) (lf 860233) (lf 112434676557187076642734132) (lf 119857371365406))) (node (node (node (lf 13624254603) (lf 16913006716) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 7852433491) (lf 3211559)) (node (lf 12013756563) (lf 31339772698647) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 8043618172539944263818) (lf 1581239) (lf 139104396091627) (lf 119856431841296)) (node (lf 127005875314855) (lf 129206509478091) (lf 1693423836756607032) (lf 13825761358))) (node (node (node (lf 43432789811215) (lf 136353267253326) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688721) (lf 14430134423) (lf 3359031)) (node (lf 47832447049751) (lf 66524279136281) (lf 1612345848116068390) (lf 3506539)) (node (lf 10551960965571011592206) (lf 581699) (lf 7584194609) (lf 113259898847256)) (node (lf 11342766217) (lf 761933) (lf 139104664527037) (lf 102266258800686)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 5302198289) (lf 3416479)) (node (node (lf 113810124955783) (lf 16643981413) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 1117010369560772760) (lf 3211591)) (node (lf 1261038683667218452) (lf 12685107371) (lf 136904835915977) (lf 3408249)) (node (lf 1581209) (lf 127008023060679) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 118211795902611) (lf 3391773)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 68725718556701) (lf 3408215)) (node (lf 50031738707979) (lf 106115557187741) (lf 130307900137643) (lf 3539327)) (node (lf 98967590600866) (lf 1908937) (lf 139104664576213) (lf 131951999451166))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 16443416787) (lf 3309867)) (node (lf 29139004497941) (lf 1396146674501730326) (lf 133056343859362) (lf 3359079)) (node (lf 10478020865789331144716) (lf 1532079) (lf 139104127639725) (lf 133050571571216)) (node (lf 127005875298439) (lf 129206375243915) (lf 136905641238713) (lf 15436374118))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849681) (lf 1761493) (lf 3522871)) (node (lf 87421443301511) (lf 136901614297269) (lf 127558852821158) (lf 3342701)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 132506990739632) (lf 126454038577176)) (node (lf 15637749897) (lf 13758980237) (lf 16980476092) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23063a882770ff1 0x1b7a461c07504a1 0x1c8c33348c58e6a 0x232602d8414918f) (w 0x5e2465c2370805 0x1c8c39048cd827a 0x1c843918704919f 0x1c8626d84fc8e0b)) (q (w 0x198a246c48d070d 0x14242e946638e6a 0x18a4399860491a3 0x235639a871c91a7) (w 0x1cca46bc0710829 0x231438e48d98e6a 0x142446884f311b7 0x237e39a868291bb))) (q (q (w 0x6d434d86d50ca5 0x188c37148e186fe 0x1c72472c4f911c7 0x239e30288d991b2) (w 0x235433b48e991a2 0x23ae1f084ae91ab 0x1042476c3890821 0x7e429748ef8746)) (q (w 0x23ce02c841491e3 0x23de1f188f5896a 0x192247cc3d70829 0x23f60bd88fb8c4e) (w 0x93a47fc091082d 0x198c38149018392 0x241601484169207 0x1cfa483c73d0c09)))) (q (q (q (w 0x242632486050c4e 0x242e33487070c89 0x1eb2486c389082d 0x243210dc7a90436) (w 0x11341f6490f80e2 0x4f40bd49118022 0x245610582509227 0x4248bc7a90f5a)) (q (w 0x19ba157c1b1055e 0x6d4150864b0e4e 0xb3616685ce8cdf 0x181c2da83350bdd) (w 0x9d428a857a9233 0x176c382857a9237 0x181c382c54b0a12 0x247e485817a923b))) (q (q (w 0x17ea490c2c30561 0x15f2491c2350472 0x1c6c34c49258aae 0x130e261837f0da6) (w 0x2102369c5b90b45 0x20aa19fc857067e 0xcfe19f834d068e 0x249e1ad83590f51)) (q (w 0x1caa494c7db0021 0x1c1c355492b8c52 0x1ab636b86ac8d57 0x188433d492d8cd6) (w 0x24be26287b68c43 0x24c60a181450021 0x1a2a364c7350d91 0x1cbc34249338c4a))))) (q (q (q (q (w 0x1b3a49bc641126b 0x1f7400849339266 0x1b26364872a8fbb 0x4249cc7d30021) (w 0x187434e47cf8f9e 0x24f639c86049277 0x123249fc3d50969 0x188c33444838906)) (q (w 0x55c0058154891b 0x1f14266888882ab 0x1ecc266886882af 0x1ebc266884690d3) (w 0x133c26587b49283 0x52c008486990d2 0x1cd433b49438292 0x251e1478316928b))) (q (q (w 0xb7c4a4c6250cf9 0x1c8c360494b8c8e 0x11c44a6c6430d83 0x1c7439a86bc929f) (w 0x254e310864292a3 0x1cea3e6c7cd0021 0x181433489558e0e 0x19b24abc2530cd3)) (q (w 0x2566129866d8c4e 0x1b04354495b8d8e 0x257e397872c92bb 0x1932312c6250c8d) (w 0x191e0da86810e52 0x6fa0bbc94f02ed 0x1a541bf47db8fb6 0x1fce3f981be92c3)))) (q (q (q (w 0x18760da861d0ca9 0x195642280991271 0x16824b1c9350cf1 0x136c2a149658b72) (w 0x25a639786ca92cf 0x181c3e2496b8d7e 0x25be4a9817492db 0x105a4b8c60710a9)) (q (w 0x182c42a49738746 0x25de355864492eb 0x25e6441851910fd 0x1b0a4bdc5630b01) (w 0x231c33d497d91c6 0x231e16f82530cf7 0x25fe3c486090f05 0x26063d484cd0ffd))) (q (q (w 0x105c208805d0149 0x26164a7817c9307 0x1aa24c3c7a90ffe 0x133c3d446a98e46) (w 0x24bc3da49898ffa 0x1334264887a925f 0xf8c257492f925e 0x263621988529317)) (q (w 0x224e3e184c91125 0x21da4c7c50909ed 0x221a4c8c7c3099e 0x424c9c7c3099a) (w 0x1f5c00849958f92 0x265e26987bc8faf 0x242c0be49998f82 0x159c2be499b84a6)))))) (q (q (q (q (q (w 0x7d40fc8582933b 0x1cf636b873c933f 0x160a4d0c90902f9 0x9042a249a3877e) (w 0x1cd437749a5846a 0x105a4d4c71d134f 0x141c2c149ab874e 0xcec1058318935b)) (q (w 0x240e481857a935f 0x1c2a4d8c7230e1d 0x15242c049b38e6a 0x26de0fd828a936b) (w 0x1c344dcc72f0cf1 0x24ae495870a9377 0x424dec71d0bb5 0x220a4dfc10b020a))) (q (q (w 0x27062a4854b0b02 0xb6a4e1c02f082d 0xa6c10582550cf6 0x271e393860e938b) (w 0x27260da80030c96 0x17524e5c205041a 0x16a43e149cd8a0e 0x1c36397870c939f)) (q (w 0xb724e8c9b30e39 0x175a4ddc5911376 0x180c38586290e3a 0xb7446a85d68e17) (w 0x180c385859308d6 0x1c2e105825488d7 0x1f124e9c5490af9 0x183c00149cf939e)))) (q (q (q (w 0x40c008460f8c22 0xc420b41038212 0x18462d485928213 0x275616f88d50bb5) (w 0x1a144ebc72f0cc9 0x78e0d681e293b3 0x276e41f820b1019 0x277601380d10021)) (q (w 0x9524efc29b0635 0x189c34649e18392 0x1a360e484f88c4f 0x1caa26fc1b309bd) (w 0x1842a349e391be 0xf8420c49e580be 0x27a61f0841493cf 0x27ae02d805d0a8d))) (q (q (w 0x26f24f6c5a908d5 0x14242ed49bd8a12 0x27c62ab854293df 0x17f24f9c5a70bf1) (w 0x27de2d389f58662 0x17324fcc5570bf1 0x25bc16e49fb88c6 0x27124b7c2f701d6)) (q (w 0x15244f949fd8392 0x169c2fe49ff8b1e 0x280e0a784b29403 0x1a24502c7070de9) (w 0x17fc16785f8940f 0x282e14d83169413 0x283629c8a070631 0x14da507c72f0de1))))) (q (q (q (q (w 0x42503c319140e 0x1bca07dc0ff01f6 0xc5207fc70f0e46 0x146c2be470f8c4e) (w 0x1bc64eb86f09423 0x160a4ebc53b04a2 0x169c2eb4a1384da 0x1a8e39386a2942b)) (q (w 0x265250bc5a910f1 0x12da50cc09f0146 0x28c3fc4a1b87c2 0x180c4f74a1d9282) (w 0x287e0e082de93df 0x12d406c814b1271 0xf844a08031095e 0x131442484cb108a))) (q (q (w 0x21141f08411108e 0x211c26288490996 0x288e20888449443 0x12d2512c8470996) (w 0x1f4c51280311286 0x250442384c51092 0x289e17b8854944b 0x215a514c4171089)) (q (w 0x28b62a48a2b8bfe 0xc6429c83310676 0x132c0848844945f 0xe6c27e4109908e) (w 0x244422184e1070e 0x12cc1f1801107aa 0xd9c0f081e503f2 0x1f4c084894306ca)))) (q (q (q (w 0x21145128a211282 0x211c26288490996 0x134446089d68213 0x267c10584fd10a2) (w 0x7940f0882b03f2 0x2874207836506c2 0x1c4051809f0126 0x21144a087d30212)) (q (w 0x288442788470996 0xe1a084ca25078a 0x11f41cc840f88fe 0xf5400884490887) (w 0x1ebc264884907c6 0x13241f188489223 0x43408387af1272 0x275c1b2891093af))) (q (q (w 0x1eba488c1090fa6 0x21144ebc4cf06ca 0x11741c349119222 0x28862428443143b) (w 0xa401889d71451 0x12da488c911144b 0x1c8c3704a31888e 0x240e48182529467)) (q (w 0x211422488f51271 0x132442484af11eb 0x28944eb83650f5e 0x1e4a488c1091222) (w 0xc423e49d78676 0x250c25b4a25805a 0x28de0518414946b 0x1ebc26484af1091))))))) (q (q (q (q (q (q (w 0x24443e981e5146e 0x104a51cc10911de 0x28e451dc0290062 0x21245128a349473) (w 0x211426784c70f5e 0x28d608487d31472 0x1956422809f0ca9 0x13243d74a39882a)) (q (w 0x23d40f28849146e 0x1f4c42288ef1476 0x23d651a89110212 0x16a419885fd10ad) (w 0x1a142eb83170b4e 0x19e4314861f0e3a 0x20ac14d82db0cee 0xbdc25a8125029a))) (q (q (w 0x1224243877310aa 0x244440981c10c06 0x111c42984cf0f5e 0x28d447a84c71092) (w 0xf54207461f8212 0x1ebc26488490cef 0xe8c1cc81e506ce 0x187c48881090fa6)) (q (w 0xf741c346858062 0x12cc224843b1272 0x250c1b381e5073e 0x1ebc42487d30062) (w 0x1a1442284cf098e 0x1a1630f89110212 0xeba47ac4210ea1 0x23d442843af8772)))) (q (q (q (w 0x211251dc191146b 0x4143d784cf0cee 0x187c084844908fa 0x138427e46778d0a) (w 0x112c21f838707ae 0x26fc0f0847d03f2 0x132442287af0146 0x244433b8849098e)) (q (w 0x187c02e80110d0a 0x422051c1090fa6 0x1214051443f890a 0x9a40f240a38212) (w 0x28e48887d30146 0x19dc42484c71451 0x1f4c00880a30d0a 0x105a0f2c109090a))) (q (q (w 0x28e05186778d0a 0x131c42483dd081d 0x187c0f2843f0212 0x794051884483cb) (w 0x28c01486768147 0x213c03c89c483cb 0xf6c3a8882b0ff2 0x6441b0836705ee)) (q (w 0x214c3b9838710aa 0x111c2448485090e 0x4240e08a250876 0x28c30f89111026) (w 0x131c42484cf0f5e 0x28ba051c1e5108a 0x14b2084c6830dde 0x7962be858103fa))))) (q (q (q (q (w 0x14e42a4854b10a2 0xc6434486230dea 0x6044a0440f8676 0x6040aa443f8886) (w 0x131c424415587aa 0x110e1eb83db108a 0x187e23f8485070d 0x188e42284cb108e)) (q (w 0x21242628a21108d 0x188e221862307c2 0x211426781810f5d 0x12b421f415582aa) (w 0x1840aa83eb07da 0xe9423e41558c46 0x5044988941087f 0x1eba33bc7d3095a))) (q (q (w 0x1a0e42484c9031a 0x19dc3d784cf1089 0x1eba33bc6830282 0x21141f784cf029a) (w 0x10fc49c43ef80c2 0x12b40a6814f1282 0xd843d7414d80c2 0xfbc0a688490992)) (q (w 0x536311867702aa 0x13844fe85051099 0xe1c17b8443109e 0x121c242847510aa) (w 0x111c21d807910a6 0x12cc41587f91026 0xd9c1b287510ee6 0x211c0c8818f06c2)))) (q (q (q (w 0x131c26587af1092 0x53405187d3099e 0x55633d824e8147 0xe1a1f7c497070d) (w 0x105c22e84438772 0x21140a683d50966 0x1c7450a414d8146 0xbdc42b86290bf2)) (q (w 0x82c42a840f0212 0x105c42784870746 0x1dcc1fe83d70266 0x20ac3fc88130f26) (w 0xd940c6818f1442 0x1ebc242836106ce 0x212426284c9108e 0x180c0518845029a))) (q (q (w 0x6143d74109878a 0x103e08484c9029b 0x2122311c9b90d95 0x6144a0440f881e) (w 0x42420783d50c3e 0xc260dc83088213 0x28e08480a31089 0x1ebc05181810969)) (q (w 0x28c2098845099e 0x103e105882a8213 0x6143d784cf1445 0x1042084c0a30212) (w 0x212426388450146 0x24c46041098212 0x19de06c84ae8c53 0x105401580591272)))))) (q (q (q (q (q (w 0x19ee42481090146 0x212423a80a3095d 0x211426588470212 0xd9440941098cf6) (w 0x212408484b48cf7 0x256439241098146 0x28c0c284148d07 0x13243d784c7108a)) (q (w 0x134c42740a38212 0xf542094109909a 0x34449c802f0c3e 0x12cc42287d313ba) (w 0x1f4c4df87af099e 0x18425746858146 0x14d2342c6850966 0x11dc05146ef93fe))) (q (q (w 0xb0c18346858d0a 0x187c1ec84128587 0x1f4c4df884508f2 0x1ebc08284c70caa) (w 0x28c34288490992 0x61c2658a2888f3 0x13144248943005e 0x1f4c23c8941108e)) (q (w 0x281429c46858146 0x212434284b28deb 0x1a1623c8847098a 0x35408a86551385) (w 0xf8c07d81030d0a 0x21144a080a30fa6 0x211c26288490996 0x35451c40fb88f2)))) (q (q (q (w 0x132c42289410146 0x40e07d8479108e 0x250c0c3802f0825 0xbc08184b6805f) (w 0x21144a080a30fa6 0x211c26288490996 0x942017c0fb08f2 0x1a0c4f740a3891a)) (q (w 0x1dac00840fb8392 0xc4e386948207 0xe401a811586fe 0x47c09080e101ba) (w 0xa4414c89c8830f 0x3ee13b80fa88f3 0x17fa341c9d913bd 0x118c2fc46858662))) (q (q (w 0x1f4e22e84ae8ed7 0x24463fe84cb0ffd 0x20020aac15505c1 0xeb2498c7ff098a) (w 0xf6c25a49418772 0x256622084b29287 0x1d324dcc3e10821 0x54a4dfc7f500ea)) (q (w 0x5e24e2c0d7064a 0x19024e3c4cd01da 0x23642eb49dd8e5e 0x27fe2d489fd8c0a) (w 0xb72511c9690e6d 0x10cc14d84a70c46 0x289626d859e8c47 0xfaa514c9370631))))) (q (q (q (q (w 0x28be25984af00c2 0x28e616e895302f9 0xc4e29d83130b29 0x14d251ec2850afd) (w 0x14642c14a3f8a96 0x1b2e4ee86ca9483 0x277621a842b0229 0x290e24c8493070d)) (q (w 0x12a2522c49107dd 0x5e2523c3cb025a 0xe8c23e4a498256 0x105c01489829497) (w 0x23ce03088f2949b 0xf5c527c55d0a81 0x294e1ea841494a3 0xb724a4c9490d89))) (q (q (w 0x155c407495392a6 0x295630586071012 0x295e237894d02f9 0x3dc4a7c94f02f1) (w 0x296e28e84fe94b3 0x5ac3c64a5d83ae 0x17b42f784bd0662 0x181439e86c494bf)) (q (w 0x2332530c4710e7b 0x1cdc3024a639212 0x1cb4397873694cb 0x299e2f687378c0a) (w 0x17ba34ec69d06fd 0x76452d4a698e56 0x13fa0ecc1bf0ada 0x25543714a5b8062)))) (q (q (q (w 0x14244aac4f30c0a 0x249c3fc4a6b9012 0x29be1aa87f894db 0x1fe2538c08b0829) (w 0xe1430f4a73833e 0x29d41d8841094eb 0x29e60b68a6c94ef 0x298253dc6d70d89)) (q (w 0x1fd45368a6181ee 0x29fe1c784c714fb 0x1ff210fc21f055d 0x1fe253fc80514fe) (w 0x1cec3024a8186ae 0x29ae53588049507 0x11fc3ff8a8114fd 0x88253bc80114ee))) (q (q (w 0x1cfa542c2b10016 0x181418d8a878c4e 0x29de2578a769513 0x1ea2545c8e91011) (w 0x118c2cf4a8d86c2 0x29dc548c53d151f 0x19fe349867e94ef 0x2a4e30282dd0e7e)) (q (w 0x29254ac0ef05ee 0xac2084a97833a 0x2a0453f8a99882a 0x29dc4008a750ffe) (w 0xcec18b4a759522 0x2a462578a7494ff 0x1f241948a810561 0x167c2d289590b86)))))))) (q (q (q (q (q (q (q (w 0x1c53a8a910a7a 0xcb41104a7594ee 0x2a4633f82e094ef 0x29d653a84db151d) (w 0x29d452a84911019 0x104454c83b094eb 0x16c10f82209537 0x1ea4493862880b7)) (q (w 0x1cec2bd86050992 0x1b8c39a87070e06 0x203428484f30dbe 0x16c2a384d1090e) (w 0x18a640288090f92 0x134424388dd1019 0x18a42d185a50b4e 0x105454c8a9b0712))) (q (q (w 0x201440486090822 0x6843a54629901e 0x202436fc4210ff2 0x15843148a9d8ffa) (w 0xe1c1fe855d0ab2 0x2332314c54914ea 0x1fdc3d4864901da 0x1cfc1ae83650d26)) (q (w 0xe3c3b6860514fa 0x131c24387ff0936 0x29f609e8a888c93 0x200253bc05f14ed) (w 0xff43148a9f895e 0x2a12314ca75070e 0x13fc01881d7043e 0x6fc2e7852109fa)))) (q (q (q (w 0x167c2d285470592 0x15742b0862909b6 0x1f2453a838707fa 0x29d607b81788c53) (w 0xe3c542c73d08d9 0x182454d87fd1222 0x29141fe855d101e 0x121c3ff84291012)) (q (w 0x2912550c8050c52 0x2a865508aa38ab2 0x1042552c4210e95 0x1b7c3fe4aa788ea) (w 0x1a5236fc809154e 0x13641bf86d90e4e 0x2344279841d0b66 0x1cd436b871d0dca))) (q (q (w 0x142423686bd0d8a 0x2a6c3fe8911071e 0x157440786df0ffe 0x1f1c3fd83f107fa) (w 0x10a429885871006 0x20344048a550c52 0x18a450e88051542 0x1a542ac8a1c8d2b)) (q (w 0x142427946958c52 0x1b16360846e8d7b 0x16f41c38561037d 0x8842a346df88be) (w 0xff42b0800b1543 0x13fa553c387089e 0x1682554c52103ae 0x2872555c5bd054a))))) (q (q (q (q (w 0x29dc25a4aad8aba 0xe1c1fe85610a8e 0x261a53bc4db0882 0xe2420a80f700e2) (w 0x13f43fa83ad0f52 0x2aa41fe800706c2 0xe1c2278aa70a42 0x136c3e4845f0dbe)) (q (w 0x1ffc26284a10d2a 0x113a36fc629090e 0x168406d8aa788ba 0x1a5426d84a10dbe) (w 0x88236fc629090e 0x151c25a805f0656 0x11041c383fd0ac2 0x18a43e486df1002))) (q (q (w 0xdfa36fc69509b6 0xc41d646998d32 0x2ac627e8aaf89fe 0x1052559c3a70a09) (w 0x23c4282405b80b6 0x169c52f48f189fa 0x36c067880f0b42 0x113c2ae840101b2)) (q (w 0x136c3148549070e 0x18a252fc4a10d2a 0x1afc2364ab588ea 0x297c396c72d0e5e) (w 0x1ffc1c486290852 0x23c455a84a11262 0x117436f869509b6 0x14bc52d4a5f8c52)))) (q (q (q (w 0x173c02f81bb0022 0x15742d08547096a 0x11341c38a7707fa 0x23c452f88010882) (w 0x136c31487c90dbe 0x16c2a346df8d2a 0x16e26d801107ca 0x24161d389050a09)) (q (w 0x2a8202dc4db00b6 0x7842824a5b87d2 0xa9c52d8005075a 0x2ac428e81bf054a) (w 0x1f2402d4a5b89b6 0x117c2d08a5b0ab6 0xe1c2228441087a 0x1f2436f855b0ab2))) (q (q (w 0x16e34a84db0c52 0x203c3048aa31011 0x16c52a880d155a 0x67c3b6405b8c52) (w 0x18a63fa87f905ee 0x151234ac5b90bf1 0x4f418d46df9192 0x203a52dc7f714ab)) (q (w 0x2a6a52fc6090d2a 0x2a861c38a7787ae 0x202452f86491009 0xf6c257464980b6) (w 0x14aa55ac801155b 0x6643a54ab783f2 0xa942d14ab98842 0x19243fe4abb8b7a)))))) (q (q (q (q (q (w 0xe1c55a84871542 0x1a6e34d837e8c93 0x2a7c55ec4c90c09 0x1b8c383873b14da) (w 0x1044268838909e6 0x142430583d70a82 0x176a371c8051012 0x1cee17b8abd11b2)) (q (w 0x13cc2d384d10b3d 0x1c8c38e86e111a2 0x182c39987390e6a 0xb242e748d98a12) (w 0x181254fc59f0b4a 0x2024406860b11b2 0x24ec32d48d9900a 0x16cc17c81cf06fe))) (q (q (w 0x1b8446885db09ea 0x1ce439a87230e3a 0x1ea439d8abd0e66 0x182c40187c70ff6) (w 0x2a7c268880d0a12 0x239c2ed41cf8bc6 0x4343fa82f70cb7 0xe2c1c9847d039e)) (q (w 0x182c26388d90712 0x2014404880d0a12 0x1ff4244876d156a 0xe1c1f8805b0dc6) (w 0x2552086c649101a 0x131455087fd071e 0x202440685090c16 0x178c54f84d1100a)))) (q (q (q (w 0x2ad408687ff0c92 0x144110410d870e 0x26942018415063e 0x174a028c3d70a8a) (w 0x1443fe84c711ce 0x1f242fc85ff0b4e 0x1424305838700b6 0x20144048649101a)) (q (w 0x2ab4400810d101e 0x7b428b4051870e 0x1fe2086c4f309f2 0x7b62c081cf86e2) (w 0x1602028c05100b6 0x141c2be438b8466 0x192636b86ce8727 0x1b3e02883851489))) (q (q (w 0x1fda371c0ed14d9 0x2a1c3024733951a 0xe2e1c585448e6b 0x202239cc0f705b9) (w 0x2a2c402473b83ca 0x239e231805091b3 0xa3c100832714b5 0x255623f80509277)) (q (w 0x1fd249dc93b14d9 0x2a0654a8a5b9502 0x168c14784930eda 0x203447389550ffe) (w 0x1cca473c0510d9e 0xc5a399c12d0266 0x11fc48849558e6a 0x2a2e2648a6c950f))))) (q (q (q (q (w 0x239c54388eb1002 0x18c1f448e780a2 0x1b7a543c5430a82 0x1aa437046df87ca) (w 0x1b862df85f88d53 0x20344738607101e 0x14602d80510d9e 0x1b3e3028a23094d)) (q (w 0x239e19182350441 0x288e24385dd1561 0xe1c1eb85ff153e 0x18c473859f151e) (w 0x259c26d85a50a82 0x1463e4805b00a2 0x26823e4c5190af9 0x1dc0bd4a8d80ee))) (q (q (w 0x297c305880c951f 0x2ad650e805094bf 0x78226ec1b309b9 0x6cc27041e1835a) (w 0xace0d882b289c3 0xac2110c1af0441 0x6c449042b18362 0x286604c8a189243)) (q (w 0x2342473c1b111cd 0xddc1cb48d18c16 0xf4e1bc83d2872f 0x145a109c1a70425) (w 0x13a42db451789ca 0xa8e0d482a28b6f 0xa7a150c1a90541 0x139c2aa429f8352)))) (q (q (q (w 0x10de1bd84368aab 0x84221cc37b0871 0x6940e94211834e 0x7460d281d083a7) (w 0x135a1cac3770729 0x6ac26a44d78356 0x13660d584d889ab 0x246a466c4c91199)) (q (w 0x182c46e491b8c16 0x19be0d4866e91bb 0x27724e5c1a71395 0x26044c349dd86f6) (w 0x76600481d8930f 0xa30cc6190005 0x184c001461b8c36 0x185630a80028c27))) (q (q (w 0x8a001c6170005 0x18b401146178c56 0x13e317804e8047 0x6d2066c6370199) (w 0x19340da462b8c96 0x18be32781b48c5b 0x6d231bc6510369 0x198411841b58ca6)) (q (w 0xb0633a82c08463 0x116a1bfc69706fd 0x1cfc302445b8d76 0x18363a0860c8c0b) (w 0x13a31fc72f0c7d 0x1cbc160404f8e5e 0x116e397845a8583 0x185a31cc7230c71))))))) (q (q (q (q (q (q (w 0x1c8c06646178e46 0x18ce3838632819b 0x18ea118c7070461 0x1a4c31a463b8dae) (w 0x18f6349863c8c6b 0x1b62011c6930045 0x1c9c32e464b8e4e 0x184e39486128c9b)) (q (w 0xdfa316c7290c59 0x1c6c30a437f8e52 0x18be38d862e8c2b 0xa327c71b0d31) (w 0x1c0431b40038e02 0x194636a86a68c6f 0x1ada329c6d50d69 0x1b5430c465d8daa))) (q (q (w 0x198636a869a8c33 0x4230dc6910c35 0x6dc00841ad835a 0x6ce0d98010836f) (w 0x420d7c1af0021 0x1e9c00841b18362 0x1a463ef80108ceb 0x42349c7eb0021)) (q (w 0x1fbc00846978fce 0x1a6e3f180108d33 0x6fa008c7490021 0x340df40098012) (w 0x3e00781be801b 0x13520dfc37d09ad 0xdf426c44d586fa 0x6fe27181be89af)))) (q (q (q (w 0x135a26ac4e309a9 0x133453a44d789c6 0x1a9e2668a6089b3 0x13ca311c4c50c45) (w 0x10a454246b592fa 0xb4400746b780a2 0x1fe41b5836f0502 0x7f42ee8a5f1012)) (q (w 0x20240f2857d0b02 0x1ff41c786b714be 0x113c55080cf01b6 0x14402d89310ffe) (w 0xb4655a8385100a 0x16742a187351275 0x1fd21b7c05100b6 0x70417682f705d6))) (q (q (w 0x1cea35bc4f50bb6 0x28cc46786b70a12 0x11dc406876d127a 0x134440284870912) (w 0xdbc028805b0b42 0x79446c880c86df 0xdbc02d85a7090e 0xf5c50c841486df)) (q (w 0x131c26487fd0f52 0x2ad4028844b06de 0x202424381e486df 0x16c168836f14be) (w 0x232c11042d19002 0x151425a805f0656 0x2ad402d82d107b6 0xdbe0ef82b085a3))))) (q (q (q (q (w 0xea41108505037a 0x36c0d88327089e 0x1dc39988fc8d6f 0x1d2c3d4878d0e4a) (w 0x6740c781970ba6 0x131c558849f0a0e 0x23c235dc80d0ffa 0x288c35d847503da)) (q (w 0x18c35b85a10b4e 0xf6c40083d7070a 0x15040288967143a 0x146168805b09b6) (w 0x36c0d883a9089d 0x297c0f6880885a3 0x160a028c05b00a2 0x15ac11f81b90a5a))) (q (q (w 0x7b60998a7e80b7 0x14b602884dd0b3d 0x17f235bc38708c6 0x1b563fc86bb86da) (w 0x1ada36bc607101e 0x6c235bc38708ba 0x271a36cc00d0012 0x6343b687a9027a)) (q (w 0x24d40f6878d032e 0x1c064838a650c4a 0x18a454980eb14d9 0x104c3fe47078fea) (w 0x12ac03883c50796 0x29b438dc13d02f6 0x192438382ab0fee 0x1c1e14789070c4a)))) (q (q (q (w 0x1c8e3d48a19082d 0x1c1c26384c90ffa 0x113c23a84890eda 0x201c26e85a101b6) (w 0x200435b838500a2 0x1ea2383c52d0852 0x11b40c783890e36 0x2032393c7ff093e)) (q (w 0x36c2d047078e0e 0x1cbe2438729889e 0xe1426e87070a5a 0x17e2296c0510d6e) (w 0x182c40788090ac6 0x1cbc40647078c0e 0x1374296859f0e0e 0x14b602886b7070a))) (q (q (w 0x1c1e4008a8b11b1 0x1c1c397c56303c9 0x1adc1c284dd153e 0x14b440685a700a2) (w 0x143c28888e08e0f 0x1fe41aa87f68e6b 0xf442a785348e77 0xe3433089dd036a)) (q (w 0x7ac17781cd09e2 0x2a4c17084710856 0xaac3fa80ef08de 0x1fdc5078a7b0cfe) (w 0x1c0453289070c0a 0x126c3ff89310eda 0x200c2d2828f090e 0x201426e87c70ff6)))))) (q (q (q (q (q (w 0x201c40086b707e2 0x1c1c2dc880f00a2 0xd943d441cd8a5a 0x1c9c31484750e36) (w 0x25a43128a7b0bae 0x234c53289070e3a 0x1c8a1c6c80d0852 0x13243fe844b08ea)) (q (w 0x1fdc1c684c71262 0x200435b838514de 0x7342d38051100e 0x1b8c237438d8a5a) (w 0xf463b6890714f6 0x121c24d87ff1262 0x7360e68429071a 0x182c407872f1011))) (q (q (w 0xe3635b880d0c0e 0xc6425485330be9 0x190449a896912be 0x4f44e384bd0676) (w 0x66c3d4876d0f1a 0x121c3ff8193033e 0x203c3fc83550fee 0x144403838d0b72)) (q (w 0x19ca215c6030b4e 0x10ac0e644f18c32 0x54a0e6c8010a5a 0x17fc192816914f2) (w 0xc962d280d7153e 0x241c31289c714d9 0x1ffc488876d0857 0xff419284870936)))) (q (q (q (w 0x12bc09283dd07aa 0xc961c284dd0966 0x14b62eb895108dd 0x2a6a2fac12b062d) (w 0xe3c3fe862987aa 0x10a44838a7b08da 0xc9440284470ffe 0x1b8e02886b7039a)) (q (w 0x1b8c4c0818f093d 0x1adc1928447070a 0x104a371c1cd00a2 0x1ff43d483d51432) (w 0x11bc1c4838f01da 0x1c0639e841388da 0x1db438086291221 0x11343ff86e30936))) (q (q (w 0x20141928429088e 0xc9635b81cd00a2 0xa14004438d871a 0x20243fc85850502) (w 0xf741fe81b114be 0x12bc06b85bd0bba 0x1b8e259859f0b4a 0x1dc25a83d50ff9)) (q (w 0x3b44e3817d024a 0x6840c9874b0f52 0x104c36388fb0ff2 0x1db43718429089a) (w 0xe34243849b0ffe 0x137440283250c06 0x73635b81cd00a2 0x1362192c95d0819))))) (q (q (q (q (w 0x117c2d2438d825a 0x181c40644138b42 0x1ade2df85bb101e 0x1b8e206897702f5) (w 0x1d2c3c68077025a 0x1ea2380c1a10336 0x1741f6470782f6 0x1c8e20b84110e37)) (q (w 0x1ffc3b68a811019 0xa3c23f8493148a 0x1c9e1c384630b46 0x15f42c1823f0ad5) (w 0x1cf60cd87f88ad7 0x17e42fe82410ad1 0xe1c22e87268e7f 0x11fc53c89808e4f))) (q (q (w 0x1c9e1c387270e83 0x12a23a4c3c50829 0x12f409985f30d92 0x12f452346c98676) (w 0x1f7e55c878c8f4f 0xf2c39dc6c90e75 0x201c404854b0fbe 0x1a9c52d47df80a2)) (q (w 0x10443ff838914da 0x1cf43c647e391de 0x1ff43f183c50e76 0x20242a581cd0fbe) (w 0x5e2028c051100e 0x29cc24f473b9212 0x1f8e39383850fbf 0x14640e7c1cf0b05)))) (q (q (q (w 0x1fae0e687e30fcf 0x16023f7c0eb14c5 0x1fbc3fb48cb86e2 0x249c1ab83550fea) (w 0x1fac244876d0ff2 0x244ca405180a2 0x168a3f5c00d001e 0x16e436a47ef8852)) (q (w 0x14440787e30dab 0x1fd61b685fe8fc7 0x1fd247ec8ef07fa 0x24ee40487f58ac6) (w 0x1d2c47e87fd0842 0x203c0e687f90342 0x1463f1872700a2 0x1e343f1c12d138d))) (q (q (w 0x23f60cf819b0eda 0x17fa362c6c50c85 0x232c40449518682 0xf541fe87fd0842) (w 0x1d2c24f8447095e 0x25761c281a1033e 0x17fc28e823b0515 0x25de2b1857d0b02)) (q (w 0x144400895d0ff1 0x294c3fe495d8e4e 0x160a4bec07100ee 0x25f44d04a1d86e2) (w 0x67c3d4876d01da 0x25f60d0874b0326 0x288e09284290965 0x121c3ff897d0ff1))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c028880112ba 0x414225847c80a3 0x1ea41d184171432 0x24c426384c90ffa) (w 0x113450c49319002 0x24441ea8415095e 0xea423e49119302 0x5244ca810b12bb)) (q (w 0x12bc1ee83d51312 0x24c448884470966 0x1460e6872700a2 0x1adc24886d71019) (w 0x1fe235bc051070e 0x181c305880f1276 0x182436a880e8daf 0x14435b86d7101a))) (q (q (w 0x1b543f388088dab 0x1adc0e686d7101a 0x3bc296405180a2 0x29b447e87f88a5b) (w 0x10cc25386d111f6 0x1b2c25346b78e66 0x1ea43b6812d138e 0x105a36ac193033e)) (q (w 0x1b5e02e80050762 0x1cce54d872787da 0x17c40f6858b094d 0x24462ad85808fcf) (w 0x24c62a382390ad9 0x23f43d4493b8a82 0x3b4362497d8326 0x64c3d4843311fa)))) (q (q (q (w 0x14b2362c19f0eda 0x3b452b452d85ee 0x291e076846e91fb 0x11b429a8a050d85) (w 0x10cc1e5838f09a6 0x1ffc36287f894a7 0x144405838708fe 0x23444d48a3e94bf)) (q (w 0x5da4d4c5a909a6 0x26520bbc38f00ee 0x23ce25688f31532 0x1db43d4807711f9) (w 0x10aa47ec19f0326 0x1db4215c4b3024a 0x11fc22e84930ffe 0x1d041c38a5f1002))) (q (q (w 0x4ac5474741870e 0x64c3a5878d0f52 0x26563fc81a10336 0x15462a9855111c1) (w 0x1b5252fc4330ffd 0x1b560cd878d097a 0x12ca530c5c50e7d 0x4cc3f34a6d824a)) (q (w 0x12f425347e7897a 0xb3c2ff4a73825a 0x173616785cc94eb 0x174a53fc02b08f9) (w 0x129436688cf0726 0x17e42e685fe9503 0x2a061e28a808b9b 0x2a2e2c0823b0bfd))))) (q (q (q (q (w 0x173237fc61d0dfd 0x152c2f64ab58ed6 0xe7c28d84fc9573 0x2afe1448582957b) (w 0x1502560c4db153d 0x10f42cf4ac389b6 0x17042d04ac58b7e 0x2b261f384b4958f)) (q (w 0x134427e4145828a 0xf6c2a04acb8b1e 0x43c4ae4acd8ab2 0x2b4630e86ec959f) (w 0x13fa55cc5a91571 0x2492569c5050776 0x3642284ad5877e 0xf6c5568ad7896a))) (q (q (w 0xefc2b54ad9870a 0x168c092894695b7 0x2c22749478966 0x23ec4ca4add87d2) (w 0x296a3fbc7f70c0a 0x29bc3fb499585ee 0x296e1c7846c8fef 0x10aa537c0ed1341)) (q (w 0x23643b68acb0852 0x26c424c83b9077e 0x6fa215c5a9127a 0x146c2b54acb8c96) (w 0x10a42c94adf8702 0xf1425a4ae18966 0x2b9626a858e95c7 0x12d2573c5630b99)))) (q (q (q (w 0x114400580d907d6 0x2a9440443eb945e 0x2ba601881e0954b 0x12d421483c50ddd) (w 0x2ba427e46ef8966 0x15642be4ae989fe 0x2bb62ac854095d7 0x12062458481070d)) (q (w 0x2ac2245c51f09f9 0xe1a577c4fd0772 0x12ba24ac49d092a 0x26942ff449d95ae) (w 0x15741c349a58abe 0x171c17f85e095af 0x293e1ed8a4e95e3 0x2bce2e383430bf9))) (q (q (w 0x2bd6315864d0421 0x2bde49e89b10b1d 0x249257cc50709ed 0xf142a04afb8a0e) (w 0xe0c1c2874095fb 0x296e2198a5a95ff 0x1ffc219849b07a1 0x11342d243d1890e)) (q (w 0x2c0e12085fc9603 0x5e2582c3290561 0xff42574b0781d6 0x2c2e47184f29613) (w 0x1a52586c5650bf5 0x167a587c3870ac6 0xf5c20847298e52 0x23b61e288ec9623)))))) (q (q (q (q (q (w 0x12723f3c33b0fcd 0x1782589c8eb08ba 0xe8c27e4b158b4e 0x10441dc8a9a962f) (w 0x2c6e18f82209633 0x1c1e0388a190e0d 0x88250cc3d50939 0x134c2794b1d8472)) (q (w 0x2c862af85fa963f 0x2862530ca61070d 0xa4c2c84b23870a 0x15742e64b258b62) (w 0x23242a34b27870e 0x2bb2594c3e51193 0x3644794aed87ae 0x2cae2d485f091e7))) (q (q (w 0x1faa596c37f0d3d 0x13d2597c34b0692 0x5f2598c511038a 0xd342fe4b3381ee) (w 0x2cd659785fc869b 0x13ca59bc445070d 0x1c420b4b398712 0x2cf628385029677)) (q (w 0x105259fc0d70965 0x16ec2cf4b4187ca 0xff42be4b43887a 0x2d1e28c88ef168b) (w 0xe241768a1f0a05 0x287e1c08a7685db 0x2b5453bc76b070d 0x1c6c20b4b498aae)))) (q (q (q (w 0x233238dc3a311de 0xff402d4b4b81ee 0x2d165a2856a80b7 0x28f202dc05b03c9) (w 0x155c2c04a3d8a3a 0xa7e338829e969b 0x13cc338c5070ad5 0x105c20a838907aa)) (q (w 0x2d460ef8ab2969f 0x140a229c45d08a5 0x3445254b5383ea 0xefc4784b5581b2) (w 0x29ec3894b5789fa 0x2b9e1c28ae696b3 0x1ea2245c39b0915 0x494383817b0292))) (q (q (w 0x7d40f0470780e2 0x148418085e096b7 0x11d41fe841096bb 0x24fc47984ae96bf) (w 0x242438348f387aa 0xe761ce84168e0f 0x12aa484c43308dd 0x105c1e283a314be)) (q (w 0x10cc2364a5f882a 0x1ffc53787a896c3 0x2d8e2d488d894df 0x295e076843314ad) (w 0x10440768389130d 0x291424383d50ffe 0x234c4de4b658f52 0x10441eb84e0937b))))) (q (q (q (q (w 0x2d8a5b3c38111e2 0x121c1d1880d03ca 0x2d9a5b1c7f70ffa 0x1fdc3fe88d90746) (w 0x60c52548d9901a 0x141421480b9149a 0x16c2708a810b02 0x105c20883d707fa)) (q (w 0x2d8c2a48a668307 0x20342d488d90306 0x1ff424384850c3e 0x200425e85870fee) (w 0x60e39e878d101e 0x12f40c186b70ffd 0x1cf43c6880f1002 0x1ade49983188307))) (q (q (w 0x105423a87070961 0x1ff430f83d50822 0x29e45b247078fee 0xf543b6841500e2) (w 0x1ff446cca450936 0xe043ef49338fee 0x10ac3a047df95fe 0x1ffc499880d0fbe)) (q (w 0x10ae40781830e0e 0xefc1dc89b90ad5 0x1c1c2158a190e82 0x161c3fb87fd15fe) (w 0x61453741838306 0xee43b6841700e2 0x1fdc3fe84850932 0x60e0c1880b00a2)))) (q (q (q (w 0x1ea2215c4870939 0x12643b68a57030a 0x105c03884850ffe 0x2c9c3fb87fd0772) (w 0x202c1e8818315fe 0x20142698a6a8e0f 0x1ff420b8a5f0712 0x4b40bd80710fee)) (q (w 0x1cf43c68a790f52 0x241c324860511f6 0x1c1c40383d1101a 0x1fe21e8c80b1002) (w 0x7f42ee8601165e 0x29142b185810afa 0x2b9c3a047078306 0x1c8a383c7070306))) (q (q (w 0x1cf61c083b915aa 0x1fdc3fe83d10e0e 0x265440643d18306 0x14424c876d092e) (w 0x1c8440285090cb6 0xe043fb87fd0e46 0x20341dc83bf1012 0x1cf41e88051092e)) (q (w 0x1fdc3fe83d100a2 0x187c53741838306 0x105c0388a430eda 0x60c47987410772) (w 0x60e53c87f70ffa 0xf4629385dd1669 0x2cbc383c5c70bf9 0x160c2b282850fd6))))))) (q (q (q (q (q (q (w 0x295a1e8c3d10afa 0x1ffc3b6892700ee 0x73440584870936 0x181c40685250a32) (w 0x20243fc82890e96 0x201a3a0c1830c12 0x121c2ac87ff14a6 0x20343048809148a)) (q (w 0x1d042c085490c0e 0x149440281cd1016 0x182440487fd0a32 0x73c0c18607101a) (w 0x203c30488091002 0x15742fc41cd8306 0x1d0652285dd039f 0x1ad23efc0eb1471))) (q (q (w 0x201c1c78a5b09a6 0x141c28c8741100a 0x158c3ff880b0afa 0x125c522848700a2) (w 0x2da3a0c7fd1002 0x18741cb8067002a 0xdfc34e82f90d3e 0x169c25d841f0bb2)) (q (w 0x1fac30084a9056a 0x25a446786330e02 0x7f4140837509d6 0x190c32283cb04da) (w 0x201c2c081e50c82 0x2c9c1f88563151e 0x11fc30f8077025a 0x1db43d4878d0e96)))) (q (q (q (w 0x64c0cd81a10ffe 0x14440586c5033e 0x1fec4018507077e 0x5640687f90f8e) (w 0x202c25dc5c10bf9 0x1fac3ff87f90d8a 0x1594142861f165e 0x542be85830ac6)) (q (w 0x17042fd40158ff2 0x20043a080148bb3 0x5654e81cd0ffa 0x188a0e6c6270631) (w 0x1b543fc462381de 0x202c24387ff0866 0x181c406849700a2 0x18ce40788010306))) (q (q (w 0x190c3d486c1148d 0x17e236ac97d0326 0x1c062b1857d0bba 0x202c21986d50ff1) (w 0x126c02887ff0eda 0x1b564008497090e 0x1b143ff8ae70c3d 0x18cc40080511016)) (q (w 0x20343fc860b1012 0x202439e81830daa 0x60c36a880d0c16 0x28ba00ac633002a) (w 0x158c2ab838708ba 0x201428c84fc8c67 0x3b44c38389071e 0x1d2c0c987a900ee))))) (q (q (q (q (w 0x1ffc56c876d09c2 0x121c24d80510342 0x20343fc8497148a 0x1b1630486071012) (w 0x1fe40d083d11549 0x543fe86c5101e 0x18cc55a43d18306 0x10a447e463380a2)) (q (w 0x121456a8a2f0ffe 0x6843a586330702 0x203430587f91012 0x1ff4362880f07a2) (w 0x521e8c0150306 0x260a319c3d111b2 0x160c003851d0762 0x2cbc1ba834102a6))) (q (q (w 0x11742fe898b0966 0x66c0c9838708c6 0xdd6479861f0342 0x20241ba83711345) (w 0x181c305880f0ff2 0x60c1e88633101a 0xffc0364015802a 0x60e09984a680db)) (q (w 0x151a1bac4db11e1 0xcec2f943d189b6 0x144c28a85508c67 0x4d409c861a8a2b) (w 0x4dc09d86188aa3 0x3c00687cc8d8b 0xa412f8b5a8dab 0x1d2e13085808e83)))) (q (q (q (w 0x167a36ac0090da9 0x136c3c6c46308ba 0x1fde04d84188f8f 0x1ff62a382670829) (w 0x12d2401c3e11625 0x3b44c246778cee 0x201e5758a44900b 0xc961c7832514b5)) (q (w 0x202e255896b08d9 0x20362ed88db09ed 0x203e56184db1261 0x2bbc46cc3bf070d) (w 0x168246dc4db0f8e 0x5ea479c2a70b7a 0x249a47ec12d0992 0x29420a49318392))) (q (q (w 0x25ae19d878a9267 0x16a1d2c3a511fd 0xa6c4dd48ff95b6 0x261611e806a92fb) (w 0xba4c3c29b0b21 0xd5c017499586aa 0x141c0e089d49377 0x6c24eac4fd0a0a)) (q (w 0xb2415840d381a6 0x17ba50cc5a50b3e 0xebc23e4a478a9e 0x29ae22385a494bf) (w 0x111c2cf82c90b49 0x29bc15885a494df 0x7e40f04a6f888e 0xba53cc4fd0a0a)))))) (q (q (q (q (q (w 0xff420a4a8186b6 0x2a964ec8318953b 0xc5256ac09f1355 0x9424ecc25113b2) (w 0x2c742a046838d06 0x1bc429c4adb8a8e 0x2bae1df85028de3 0x29e257fc3a30a09)) (q (w 0x134c2c74b1d8746 0x2cd613b874e965f 0x15125adc29b0b25 0x18aa5b1c3c50a92) (w 0x2cb41ca464d8c9a 0x1c342c94b2d86ee 0x2d9e336824e96cb 0x105a5b4c29b05b5))) (q (q (w 0x138c4e44b6b88ea 0xac1d74b6d86fa 0xac28243af88fa 0xa6c4f64b6f8052) (w 0x15ac1dd841693db 0x2dce28c84fe96e3 0x2dd614883350629 0x21245bbc35b125d)) (q (w 0xe6c5754b79898a 0xec61dc83b095d7 0x15f25bdc4d30b21 0xc742fe4b7d8a4a) (w 0x17825bfc5b90b42 0x2dfc46cc92111b2 0x16e42d0859f01b6 0x2dfe2dc81cf0f1a)))) (q (q (q (w 0x6e40fd85830ad9 0xe1c1df85e1060e 0x23cc1aa8543092a 0x36c5bf88d9064e) (w 0xc1e3c685a10b3e 0x23662a183fd0a8d 0x2e0641784210e9d 0x2e0442b86091511)) (q (w 0x11d41d64b8190a2 0x1410e8b2914f2 0x8041478b809707 0x2f454c83a910d2) (w 0x4945b78259004a 0x77428282d1096a 0x6f41108367035e 0xd6406d83270562))) (q (q (w 0x15642958b830442 0x6ec1c083fd0802 0x236419382b1037a 0x14142954b8181b6) (w 0x11d412c82630b02 0xf6c1ef87290442 0x6f42f08b810a82 0xc9c15889210376)) (q (w 0x2dfc183838111b2 0x1e342d0859f01b6 0x1e40438746860f 0x1ecc03a8752864f) (w 0x21c4d0452b864e 0x2e0607b846e8ea7 0x20ec3df812b0f39 0x2e1e2ad8542970b))))) (q (q (q (q (w 0x103251cc0f71471 0x2e2643988a5071e 0x12d42b683850e51 0x2e2e031805f0a82) (w 0x1eba387c70f0c09 0x197a5c6c845010e 0x1a4a108c2110c32 0x1f3a349c00d0012)) (q (w 0x1f3e007800d0012 0x19d25c7c4210f65 0x2e460078009001a 0x24e25c9c4210e8d) (w 0x10844224b95801e 0x345ca4b978ea2 0x104c1664b958012 0x27449c42cd8b42))) (q (q (w 0x2b4c1d64097812e 0x2e6e26d85049733 0x2e76426838f108d 0x17e25cfc4db09fd) (w 0x17fc2e54b039606 0x15fe2ab857e8b97 0x2e8630e86dd037d 0x187a52fc44b14bd)) (q (w 0xe3c40b4ba387fa 0x2e9e269881e974b 0xf1e1e683c713b9 0x1fba1e6c4210f05) (w 0x108443547ef8b4e 0x1ef24eec757111e 0x8e45c84ba98a96 0x2eb610a8b869757)))) (q (q (q (w 0x2ade2f083bf156d 0x21a25d7c5090af5 0x29d44fc4bb188fa 0xd543d74a758aae) (w 0x17f41a487ae9767 0x2ed62938b910bba 0x2e442c182850f5d 0xb2c2f04bb7976a)) (q (w 0x2ed45db85c70bfa 0x171e1e584a88597 0x13ca5dac1470965 0x120455346a98d52) (w 0x14f41fe85a101b6 0x2ede10585368a7b 0x1c825dcc3570f5d 0x1d9a5ddc3bf0772))) (q (q (w 0x1eac4fe82f70912 0xf7c2638675055a 0x15745278ac30f6e 0x1f1c3e18a9f0c16) (w 0x136c2d2859f0b4e 0xac40058ada977b 0x2e445dfc1d703aa 0x167c2d285bd043e)) (q (w 0x2e2c33a4bc189b6 0x19d25c5c0db0b36 0x2de45424b839706 0x2e440eb8b83089a) (w 0x10a45c585a10b7a 0x1ed426d88d91782 0x15743e286090ac2 0x1f1c1c383d71586)))))))) (q (q (q (q (q (q (q (w 0x2e2c2d04a858f7e 0x2a1427f4b838b3e 0x2b0c2ae8b830bba 0x1f1c1c38aed07ae) (w 0xe9c1d1838909b6 0xf5c59b4a858736 0x8e410c8ac30cea 0x2a161cd83a7150a)) (q (w 0xf941c384450ce9 0x136c542854711b2 0x13fa542c39b074e 0x2f045c88b378a42) (w 0x23641eb8ac30ac2 0x167c2dd85bd070e 0xe6c1d384db150a 0x12f439685ec8ac3))) (q (q (w 0x1edc497816b0f16 0x10a43da844d01b2 0x2a1659486748e5b 0x169c2e782cf0e59) (w 0x2a1422680cf0e52 0x10042ae87c5153e 0x1efc561860b0a92 0x136c1c28aed07ae)) (q (w 0xcc40b542cf8f86 0x2efc27f472d8f16 0x8e410f8b910a3a 0x136c5618547101e) (w 0x9040b5878a950b 0x15242b686c90486 0x1f1c1c346c98f8a 0xe9c1cd8561059e)))) (q (q (q (w 0xfa2167c3890746 0xb3c3d984a1177a 0x158425987b68ac3 0x2b4c28e83ad0f7e) (w 0x2e4411081d509fe 0x158603182cf09b6 0xfa42ff8385153d 0x35c2b082350966)) (q (w 0x136c00380db0552 0x1586031853f059e 0x17fc2c0823b1721 0xd8c1104b838a3a) (w 0x2e0c2978b8b8372 0x2a7c39485c10562 0x14fc1f4838505a2 0x19d41d083a91562))) (q (q (w 0x136c16780630ac2 0xc540b5896a9707 0x29945448935024a 0x2e2c5c88237046a) (w 0x16fc15887c50c0e 0x11042cf85c308ca 0x21a45c183db070e 0x158433a83a90742)) (q (w 0x1f0c16784db0f5a 0x8de14780630402 0x15861ed8959070d 0xe1416885ff153d) (w 0xcb41d0856107d2 0x136c11b8323055e 0x8de031853f059e 0xabe1d68007089d))))) (q (q (q (q (w 0xb461d4844b0ce9 0xc8e1c383db055d 0xe84543844d0ce9 0x104c16883230702) (w 0x14fc03182370b4a 0x19d211bc2cf09b6 0x2b74196c44d07ce 0x103449682528ac3)) (q (w 0x2f41aa83271182 0x2c4f580570562 0x2cfc33a4327878a 0x7543d4832707d2) (w 0x1efc5c881f503ae 0x2a7c16485570abe 0x7042b0859f0b4a 0xe841de8ad310d2))) (q (q (w 0x1ecc1c48383073e 0x8dc46c8543059e 0x2e1c297432789b6 0xea40ec8ab10372) (w 0x170c2df8b3f0cea 0xb3c1f384410b3e 0xc9c1c384130a86 0xef626d823711b2)) (q (w 0x17b42f784bd0e59 0x119430388d30e56 0x2b142cf87c50b4e 0x15c03083ad087a) (w 0x1edc1f484c7000a 0x15241938387077a 0x136c11b854311b2 0x8de3e182cf0f66)))) (q (q (q (w 0x2b142cf85c31509 0x136c1c28413087a 0xef623a8a9e864f 0xeb419383870aba) (w 0x8dc56182cf000a 0x2b5c54f443d89b6 0x136c1d482d1064e 0x2a7a193c2371586)) (q (w 0x136c1c382af0aba 0xb3c21e83270f8e 0x76221ec2371586 0x11042cf85c30b7e) (w 0x2f45c941d9870a 0x10043df852f03fa 0x940ec8387159a 0x1ecc55883ad16de))) (q (q (w 0x151c5618239059e 0x9621e84db046e 0x94518805f064d 0x136c11b8547087a) (w 0x10842c187be804b 0x920ecc0bd0e8e 0x14845d540258772 0xc8c55888d91586)) (q (w 0x136c16883b9070e 0x942de85bb059e 0x75410f8220846f 0x2e4429084ff0062) (w 0x19d2193c02509b6 0x13fc5748031055a 0xc9c0dc82150bba 0x16f42dd838711b2)))))) (q (q (q (q (q (w 0xee426d85a5004a 0xa941834031846e 0xc9e26d82378b42 0xd8c56d87c70645) (w 0x167c2d080db0562 0xaac183432389b6 0x19d41d083270646 0x167c2d082d101b6)) (q (w 0x9416784db0062 0x157c49189668063 0x16841528aa91722 0xb4626d85b916fe) (w 0x151c1f3853d0b3d 0x9401882190a86 0x16ec221432389b6 0x2e4410c88d90646))) (q (q (w 0x9401882a51552 0x2364221432389b6 0x16ec2de82b1043e 0xc4005800509b6) (w 0xc8c1838323004a 0x76210fc02509b6 0x1545c881f503ee 0x15820ecc7b30472)) (q (w 0x151c46c8387073e 0x16940188005059e 0x7de26d821f0826 0x2b0c4f582cf03b1) (w 0x2e4429084ff00c6 0x16f401881f70432 0x136c012821f0b42 0x156428d8386804b)))) (q (q (q (w 0x14bc1c0880e8063 0x16f40ecc5c10062 0x2e4415285a10826 0x87410c8ac314f2) (w 0x14140fc800500c6 0x7de012872109b6 0x88406d81dd0ce9 0x16f4479859f0b42)) (q (w 0x19d40ee82208433 0x167c2d080db054e 0x87c2e181d8843f 0x8e429f8b910432) (w 0x1c8426d850503f2 0x8820ecc1f7004a 0x882167c1db06ba 0xc8e0fb81bd1766))) (q (q (w 0x12ac09981970f15 0xe8646785d2864f 0x14b43b383270d9a 0x112c3db87b5125e) (w 0x77410d8675065a 0xb3c3d58323048a 0x2a7c3e284290c0e 0x1f0c2d385c30b82)) (q (w 0x14140de8219043e 0x94390850709b6 0x76456183c503ee 0x86e1b786748433) (w 0x17742e7421f81b6 0x7dc10f85a10826 0x8645c885e3042e 0x1c8426d850503f2))))) (q (q (q (q (w 0xab453c421f804a 0x86e282821b000e 0x1f1411a81d90bfd 0x85410d85a5043e) (w 0x8645c8821703ee 0x1c8426d850503f2 0x155c5ab41d9804a 0x7642a1802505a2)) (q (w 0xd7c15841f789b6 0x240a10ac1bd03b6 0x2f43a3852b04ee 0x141c10d89eb07ca) (w 0x9428281c10e42 0x7642a185490a8e 0x193210cc7a909b6 0x11410982f105ea))) (q (q (w 0x19fc127825305b6 0x9dc2bd87090cda 0x29e45b780bd0e8e 0x86418582ab0f56) (w 0x168414782150f52 0x14bc1c183c30b9e 0x14c43dc87a50f86 0x14140fc81c10a0e)) (q (w 0x18242a480250e42 0x88c0de87c50f7e 0x23642b68243047e 0x136c0ec854303ee) (w 0xe1c2dd83068433 0x236401287210a3e 0x1b2210fc4db03b2 0xaac3d6821b00c2)))) (q (q (q (w 0x11845bc87b7043e 0x167c10a87b50882 0xe1c2dd84131686 0x18240de82190a3e) (w 0x141439087bf0ada 0xf1446c8543004a 0x1f1426d81d90a8e 0x1f1c01841f783ee)) (q (w 0x9439081f7042b 0x7de26d81d90a86 0xc45c882a90825 0x1c8428281f9170e) (w 0x136c0ec8543004a 0x16ec1ba421983ee 0x147c1c3421b8706 0x2e442af821b153e))) (q (q (w 0x7e406d82a90b3e 0x150c01287210a0a 0x7dc26d81d911b2 0x157c2e741f78432) (w 0x17042b6421b9722 0xe1c28f821b037a 0x8640fb85a10826 0x7e40ec854311b2)) (q (w 0x136c01287210a0a 0xe401b88e0804b 0x134c4728a82806f 0x7de5c787be83b3) (w 0x1f0210cc92b0bdd 0x2d642ca4025804a 0x2dc210dc4331212 0x149c2c1421f8702))))))) (q (q (q (q (q (q (w 0xc8e2ae85fe85a3 0x24ca193c087102d 0xcb61ad83591532 0x1b21b7c5c9070d) (w 0x3c36c406d80ae 0x10f63038b2a875b 0x2422221c4cd1701 0x13245394461898a)) (q (w 0x147e2678a8e88cb 0x244a296c4c70f4d 0x131c52d453d8992 0x17262668b328ac3) (w 0x8422f6c1ab16d9 0x182c4744211834e 0x1b2630389fe8c9b 0x202a314c3810c51))) (q (q (w 0x139428a46cd898a 0x1b662648a568a2b 0x2012384c4e50e69 0xb3c175472d899a) (w 0x5de2658176859f 0x2aa215c4910855 0x45a054c0a9000a 0x2d82055c113000e)) (q (w 0x182c55c4113898a 0xc962658324822f 0x168239ac4cb14a5 0x29fa3d3c4130b9e) (w 0x1c0a94805804e 0x9fc2c1480b800a 0x1c8426d8aae91c3 0x23a626984f491cb)))) (q (q (q (w 0x135a479c38f09ed 0x6845c949038dba 0x13fc569852e9213 0x7de0fb87469227) (w 0x1d1a491c4210ec1 0x1a0417d492b8342 0x24243d942fb8c5a 0x150403182208d03)) (q (w 0x2b2c29b49098a86 0xcec21e492d8c56 0x150c46c856c9267 0x3400786988adb) (w 0x2e6428246998012 0x27fe1e584aa92d7 0x294e44285a91111 0x160252bc3e11531))) (q (q (w 0xf0c01e4a5b8aca 0x1be200806e8787 0x2c3204ac0950179 0x21d2200c5650b96) (w 0x1982539c75f0842 0x3c0d94425884a 0x6b253fc009001a 0x89c57a4a85801e)) (q (w 0x2abe2d48826951f 0x175212dc25b0829 0x111c2cf4ab18a12 0x106e20d869c9573) (w 0x10f234ec2770e8d 0x17c239bc6070e6e 0x192439584a70fde 0x160a253c90711a6))))) (q (q (q (q (w 0x14742c147ef850a 0x1eca56bc2851597 0xc142f04add871e 0x2c3614d82dc95eb) (w 0x29fa10cc2190b21 0x2bd62f08af50606 0x2cae17f830114fd 0x17e02f80631461)) (q (w 0x24006800f0205 0x34004869a8207 0x240d7469b801e 0x243eb4a31801e) (w 0x205a599c00f001a 0xe1a59fc86f0392 0x14942fe85c512f6 0x4ac3cb4b438b06))) (q (q (w 0x2d860bd853d16b3 0x1bc610586f11229 0x134c5db80ff0b21 0x146457440ff8536) (w 0x2d0e1b88b4296db 0x13d42c885071629 0x134c0e488e31362 0xc5434886890d0e)) (q (w 0xb4c122820b16da 0xd643f54b158536 0xcc44f8869b162a 0x1a4c0d783410f9e) (w 0x2453f83ad12ca 0xd241a5800f001a 0xd5c36a43419686 0x2d0c1a4834b0682)))) (q (q (q (w 0x1a4e4d886428683 0x149c2f085f70b09 0xd061a082851686 0x28322c2c5b90bc1) (w 0x4f45ac45f78416 0xdce1b983408d37 0xdcc2be85df0bf5 0x158c52243418682)) (q (w 0x3ac3bc43418682 0x82c410437381ee 0x4f43c545df9022 0x13243d945fb8266) (w 0x4b43c846d5898e 0x1dbc07688188fd7 0x243484a0d86e6 0x266a348c00d001e))) (q (q (w 0x1eb407580750392 0x2c563b8874f106e 0x12ca5a1cb670c09 0x133c3714b59888e) (w 0x2d9e3048a828dc7 0x2c1a5b8c0f705bd 0xa641704b798256 0x7ac15f81b49703)) (q (w 0x21c4cd4b8389d2 0x2d6e2198b5a9717 0x19fc2ea84ed16d1 0x2e3e46986050e3a) (w 0x2eda460c8c110a1 0x118c24f4b998a96 0xc260de83089757 0x5ea35bc6b70951)))))) (q (q (q (q (q (w 0x15b25d9c13d00ea 0xf9c2a3456d8446 0x2efe36d81be977b 0x16d62d485b51741) (w 0x1872559c1dd1565 0x27a25e0c2f505e2 0x2b4c1c34bc380e2 0x22145298986978b)) (q (w 0x29c61f18a70978f 0x26aa5e4c44d1405 0x1c43a44bcb8122 0x2f3e5028536979b) (w 0x183a5e8c3e10ced 0x14642f04bd38272 0x2cde0ea8b3697ab 0x160a5ebc12b0f29))) (q (q (w 0x2d9a5ecc88312f2 0x18125b3c54b179e 0xf5c2a241cd839a 0x24ba5eec55917b7) (w 0x1f225efc86907c2 0x4f44aa4be18a92 0x2f8e3da887b125e 0x113e2d28413089d)) (q (w 0x14ce2f985330951 0x4ac5f2c19b0f29 0xc6449b817e97cf 0x2fae28d858297d3) (w 0x9aa5f6c0f50c1d 0x14742bf426b8402 0x27362d389cc97df 0x14a61c385290b05)))) (q (q (q (w 0xe1a5f8c323070d 0x9a420b4bf3873a 0x2fde22b85b697eb 0x2554386812515c1) (w 0x17f2570cbe314ca 0x17f25f1c2c50592 0xcdc3154bf98b72 0x2ac63058ab097f7)) (q (w 0x211a5fec34b0fb5 0x232456d4bff86b2 0x2be2600c3e11193 0xed428b4c038712) (w 0x13da602c4f509f2 0x15245db49ad935a 0x232626d88c8980f 0x302617a81c305b5))) (q (q (w 0x302e09a82991511 0x303612a816f05c1 0x30340e381c30bd9 0x2a2418a81390672) (w 0x19fc3368b751816 0x17b2605c6050c4e 0xb8417a80f101ea 0x181433f81c9171e)) (q (w 0x70c5b44b8f8536 0x135436e8bc10c3a 0x14c45708335171e 0x181433f87d910fa) (w 0xa6c60582030412 0x4d45e943358f6a 0x71c0e1862b15c3 0xc545ba8c0d0672))))) (q (q (w 0x189c33f866d1512 0xbd42f64b8f8c0a 0x2784464887e97a7 0x1a2424687ff1032) (w 0x24d4532886917be 0x2ffc44488870c0e 0x29944348bdf11ae 0x22244438607126a)) (q (w 0x302e0d087549193 0x281c2f785b504de 0x95413681c31382 0x1f6443e89e104a2) (w 0x1cac344848d0c0e 0x2dac31911be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,11677712430),(17,130868802688602808906743815),(18,1058472916629209118),(23,1572959),(24,8892398125847945208020),(27,16617053857904990317674203731435069449),(39,126033247002113479417102347),(40,133604085973038),(45,76171477306278366437531848),(47,1094495120404078731),(54,111611974123661),(55,1067447680156934282),(74,7637744776267170939016),(75,864787346394071183),(81,1914056233065988110),(84,927837191354318991),(85,963870386419859607),(102,127242468005662085500534803),(105,98416425255046),(125,2454451367624075605922269527941134),(127,287236849716500806075570118703),(129,810742502202212376),(132,1053968769527734371),(134,7302553858654636807934968194465862),(137,1540294300586926150),(138,2028448957264014187361744988487686),(139,114852565094406983399596124),(162,129207314391179),(166,12886073374),(170,16624574910307145563291670),(171,1135024764445753439),(187,31133049944346941448175633),(193,104575551798932480008347677),(195,381132867843024945416319464148066944294922),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,99515601338502),(223,194621209362531),(230,4722789854223926640666),(231,139104597401805),(232,10847144907794660253702),(233,10847144912192706764806),(236,38689869460746878073749542),(240,819750800968704134),(241,1035927981531660455),(242,1117025214578606280),(246,11585118278274758623261),(251,1080977170870960158),(264,163425616307353245215308726278),(265,10994736881380184383498),(266,8966203117640938758375),(268,316950433269082905973854011442),(269,34760233299147434435690518),(271,9298244509316563935374),(272,837765199746654346),(280,128452353101016640017219596),(283,9187577560622870315189),(301,932356185419800747),(309,792729752825872427),(335,14757656497436332810258),(336,11289920813158069854226),(337,11289920815357093109778),(343,65894353330339971014918343),(344,837769598330101906),(345,1089971177462849682),(352,126034796609696959604080660),(353,7084382990303103352984),(357,9335174030106943537182),(358,9298276039463032791218),(359,571983915489858026226276548746),(360,136905372336297),(374,93700311349817185785012246),(381,247605237042488134778759692312),(387,9187577560622870315190),(388,1116998273120706712),(393,7505387856700126030729720984199195),(401,139103993176252),(402,34760417753075173089165326),(403,7600878243190485016591),(406,932356186493288586),(410,175867426349986655972222974969877495192754868044881967),(415,103914385932346),(416,139104932995265),(422,139104597057693),(439,1139545409590984885),(441,963853886832238615),(442,74962367014719950362837190),(447,14499591248083033849922),(453,1085497268340605101),(454,10551947485560401289245),(457,16175169641),(458,12027664488512367419398),(459,12027736550504451858438),(462,113812943519879),(464,1896085819988279400),(466,118211392708743),(470,98968060395688),(471,8486470663288824971407),(472,126458200121478),(478,76171477315281166639202503),(481,1049431082355728518),(483,2028466291749516073564784185065478),(486,1080947478754426897),(488,1094503917571096746),(489,12175256455500821782538),(501,73148646149317541506957516),(503,16711844044),(512,76473708765689468830515373),(519,864793390217551915),(521,133605831123122),(525,123314603015258981706301506),(530,122407908650548009623896081),(533,136905439797450),(539,12470404365078758055954),(540,12470512451469814947858),(542,14020088512500852293692),(543,968389382498336903),(545,1540278906819895327),(551,8966135553199758000274),(553,133055538421906),(557,15385107025613780828180),(560,1540294300586926102),(562,12765709898993713274909),(565,299616552599009877521965965362),(572,16616688732438838669006218255830958086),(576,16711868620),(577,14430077081),(581,1121523315976560841),(582,3481903),(586,16711778457),(590,1089991520709935306),(595,4929066279031579845472555744329754),(605,139104529907893),(609,247616118703174372530829410332),(618,194620672491619),(619,194621209395299),(620,1288077325875011610),(622,15705358563),(623,16242229475),(624,16242262243),(632,11326598117525976858630),(650,2535600816102142132265419658395682),(651,13282196226605859799080),(655,1288072926217846801),(660,1085484072120484009),(661,927828394320977935),(662,104576695564619044209549341),(665,517286689427102108695301729244003095109658),(670,1288079525166702606),(680,123615100291544634567647238),(682,13429788193594314162220),(688,12618090917005437362255),(693,1135039612953886924),(694,9298240006267967193133),(703,1139543212648366256),(706,1139547611231748280),(730,19549736591373774940443692832208648266049002881038),(731,13724936103172250435636),(739,104576031423286146071388186),(740,1288077325875011598),(741,9150688575525389566132),(742,1139547061408858324),(748,1139544312226742453),(751,8633913996085943459883),(758,29922832695026112912244742),(762,11584825526706189361181),(763,32644945066126123295170586),(765,711654509138894875),(770,28992077918),(774,1819525176280154224),(775,14351864145614343323654),(776,13651153631026661179442),(777,14499438098204019736582),(778,14647012050793696149510),(779,127242025229758921382625287),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,1761484),(784,3449143),(785,2332704912893443004169322554933273),(786,3514655),(787,3547451),(788,1035948325181448397),(789,14315123789751604543522),(790,14499591230488700059682),(791,14647165183078376472610),(793,114852675792881974466011165),(794,3547409),(795,14794739135668052885538),(796,3449113),(797,3514649),(798,3547417),(799,3416349),(803,11548112178695171801122),(804,3514715),(805,3187043),(806,544999334170386526),(807,14647165200672710262850),(808,3318091),(809,3318097),(810,864778549428609102),(813,576527279736995896),(814,3318099),(816,14942313105852063088706),(817,3383599),(820,20335034462),(822,3547439),(823,282280554095039643588122443794),(824,1135039612953657449),(826,711649014735487006),(827,14698496147),(829,12886204470),(831,3547447),(832,927847636714528798),(833,284744042720834825738631987214),(834,16980475965),(838,13208332681418425950255),(840,1035926881885814886),(841,3039519),(842,139104933011692),(843,1080944184179867760),(844,1116991675178483832),(845,981870484633411611),(846,5829819707764255350814),(849,3187019),(851,576508585757302815),(852,1508763056686776390),(853,3481935),(854,3514703),(858,1544791853705740358),(859,232760536037143348928926007322),(861,16980541633),(862,13208413754460270772294),(864,3449175),(866,122407096840658888262115334),(868,563016481593081912),(869,2842911),(870,3357699279667662995482),(871,4722789871818260496410),(873,1139547611231568050),(874,113260301639771),(875,8486466158039729242251),(876,4243161012350123974670),(879,129758144356491),(880,139104530301141),(881,2914918868503522131982),(887,916185046192895401651203825762),(888,32644945066125572801159182),(890,1914089222441615402),(895,13466573562360965169186),(896,139104932995277),(898,316950433453541338962274484272),(899,139104932561077),(900,2454431560583041301546289728946210),(901,11142315338119445266446),(902,3416435),(903,4722789854223926706218),(909,8634116677871190270156),(912,1094503917638443206),(913,1053962173465329862),(915,579425459663930110101102878920),(916,9003105606939157643476),(918,391851652568784910),(919,9335169526511208865992),(921,70730646931632093518201032),(922,34760602292582301121044559),(923,4612231017210527318076),(924,11437373169657520209951),(925,576512431430516758),(926,1139543211507310793),(927,1139544862251368652),(928,100067437764751),(932,13892698187),(933,132506990272655),(937,4722789864668481708054),(949,16980476117),(966,16309305557),(979,9298276039463032750258),(995,133606435250389),(996,136905372827879),(998,819735405792378934),(999,837768498281513018),(1001,14698586314),(1003,927821796849270862),(1005,963869287847886934),(1006,981864992377716826),(1007,28411823044005510452027406),(1009,10551947485558790660121),(1011,63145348290971402350547985950191345693),(1013,6862891406993494630427),(1015,132506721984681),(1017,1135006073687965820),(1018,139104395829441),(1019,932356186829086859),(1022,1058470171139195055),(1025,1090000317138518223),(1026,118211594018951),(1027,136905372819688),(1029,837756402579759239),(1030,38690090808164962095530022),(1031,76171292834334579537576138),(1076,117661569892447),(1097,1117012564959494239),(1120,1080969475363307569),(1121,11142049619144025038865),(1122,3383655),(1123,16926990832651539683917838),(1124,428797658032888980410843381831554625617962),(1125,16175169729),(1126,1288079525166702614),(1127,3449209),(1128,1693419988130340967),(1129,27717009502),(1130,3088695),(1131,13893189647),(1132,129207784546474),(1133,8966176092743230144716),(1134,4464634545523806453830),(1135,3383611),(1136,132506721837201),(1137,3481959),(1138,73450914556265487358607560),(1139,851278747542053002),(1140,13208386729564038815782),(1141,129207314825423),(1142,13892149319),(1143,127008023109834),(1144,9150666051479267770566),(1145,13208337187767973437478),(1146,105562780868687),(1147,14698537099),(1148,129206509478030),(1149,3547423),(1150,1288079523287638030),(1151,76171477306278366437540043),(1152,11142297321521979711530),(1153,224308023345251),(1154,127008761307271),(1155,28723642462),(1156,8707921672960638042284),(1157,2482463),(1158,13892698183),(1159,13892116495),(1160,132506923172013),(1161,9150666051479267508390),(1162,11142315338119512449038),(1163,747772005199160331514836926478),(1164,14020088512500382261301),(1165,13577348635934796931113),(1166,37783396483988588098682928),(1167,1364642366220353550),(1168,837771247731761298),(1169,1116971880479072335),(1170,139104396075240),(1171,12952387614),(1172,963850593868234838),(1173,106113475526672),(1174,492747810991224017340240771176099479879714),(1175,119861130018911),(1176,869251356622643230),(1177,114852565094406981989916701),(1178,3416379),(1179,2580767),(1180,105562915291270),(1181,9298240006267967471818),(1182,28186771550),(1183,120410416455834),(1184,117661570228358),(1185,129207314784410),(1186,3383607),(1187,94909679945351480543248443),(1188,2810167),(1189,1292563883072208918),(1190,2810143),(1191,3468379737509964496918),(1192,139104060186811),(1193,1292563883072307222),(1194,4722789854223926706202),(1195,4722789847626051534862),(1196,133605361361050),(1197,1544761063621574670),(1198,1040449725516660871),(1199,3416445),(1200,14315123807345938333762),(1201,2580791),(1202,1139547611231699122),(1203,1094504467595583658),(1204,3416411),(1205,8523413693231168536710),(1206,1134993976173994014),(1207,36572035410387666129330190),(1208,136352327803005),(1209,127008023109774),(1210,136352327802993),(1211,76473450461713050054803600),(1212,9187528005075795230806),(1213,139104395829424),(1214,35063091961346402097225750),(1215,1135039057694302232),(1216,963865988372881454),(1217,7637843854910089724038),(1218,797222905616375946),(1219,13651113095330338922551),(1220,927837191353917486),(1221,120410617798795),(1222,1089976669047545939),(1223,13208413754460270542886),(1224,1117005967889727583),(1225,1117010365936238687),(1226,1531999),(1227,8633787858466026315806),(1228,8929278060856559296542),(1229,28411527860064937010446350),(1230,132506722082989),(1231,16174620839),(1232,576512431430483982),(1233,16174882992),(1234,139103993151661),(1235,3383659),(1236,37783396492999086157127754),(1237,127007485706375),(1238,13208954221050171277350),(1239,94905289007684416478355482),(1240,3449203),(1241,3383667),(1242,16174678125),(1243,7084382987553988771984),(1244,129207314800838),(1245,1499231),(1246,4722911480553876996152),(1247,6715398548333900587023),(1248,7895999165808897777750),(1249,113809588076679),(1250,6973675491067398676618),(1251,1288077324264357913),(1252,2028404384168011861222355525255174),(1253,2170465435547780508135207559380998),(1254,13873055053439984148536),(1255,9298275992726473170974),(1256,3088755),(1257,16175136877),(1258,571996609764141094017264181270),(1259,864776898751209531),(1260,18136064235226508149735438),(1261,9150422825756194070571),(1262,1080983771161952346),(1263,11585073224686030372890),(1265,3121467),(1266,129207784136843),(1267,1058466322848465038),(1268,129207314800782),(1269,129207784038539),(1270,309521584070567438007828676663),(1271,13872496541113814605880),(1272,1139543212648317098),(1273,16980476021),(1274,16980541501),(1275,16979501117),(1276,139104597450987),(1277,136355885498548),(1278,576527280542302264),(1279,104576031423285595711594522),(1280,16980082805),(1281,120410617634963),(1282,3481963),(1284,16980476085),(1285,11585073225236054728730),(1286,963870386016215063),(1287,3416427),(1288,132506990731465),(1289,16175136817),(1290,1693488158656634936),(1291,9298086821201158496334),(1292,8966135548799832473746),(1293,1058466323049865370),(1294,16175136961),(1295,1058472370632253645),(1296,118211393192086),(1297,14697521179),(1298,1099011915513651410),(1299,1116998264529805337),(1300,1292566082363932698),(1301,129755258519676),(1302,105565733748845),(1303,1053962723422486732),(1304,810742502403670154),(1305,3449191),(1306,131954281414735),(1307,113813010899103),(1308,28412966746644430125785102),(1309,131954281537615),(1310,1085497268072095913),(1311,13356005721448725102666),(1312,136905372786864),(1313,1671321),(1314,2040012),(1315,114852675792886373519163437),(1316,10551960980964509982742),(1317,1040449725517127830),(1318,7637843854910693818512),(1319,1139539913509396685),(1320,1139539913509298381),(1321,9298249001915302977622),(1322,11584965138294637936671),(1323,129207314800775),(1324,3468379737511575150618),(1325,139104395591853),(1326,1085494518957400233),(1327,73450730012249808406995078),(1328,9335174029561348849864),(1329,4722789871266356781078),(1330,27918336094),(1331,4722929496601989464156),(1332,15200693646216236204092),(1333,1094498968963571890),(1334,14698561563),(1335,73450582456316567458594962),(1336,120410415964299),(1337,1089984369185931377),(1338,139104396075189),(1339,139104060276936),(1340,8523413684433464967302),(1341,3514711),(1342,38689094625413996025823263),(1343,124806650757288),(1344,1302623),(1345,28455207006),(1346,6641602578041531351174),(1347,8707921672962785788108),(1348,4722789853673566847002),(1349,139104396083373),(1350,4722789864667407892497),(1351,2028392006581302911773276692037642),(1352,1950088878576943126),(1353,4722789852024635015190),(1354,38690090763120168722120729),(1355,6420178590514285723782),(1356,13893189767),(1357,1035945575932575944),(1358,130306021105806),(1359,9298276039463033012434),(1360,8671005660219757420744),(1361,136905372836075),(1362,1364623676401860634),(1363,119861130453138),(1364,1121523315976364201),(1365,1121529913046130869),(1366,129207314825421),(1367,9150404784419448447030),(1368,13872496542763753201720),(1369,1040455772629491847),(1370,139104865894636),(1371,9187577558973266985127),(1372,1099011914909573335),(1373,1121529911972389045),(1374,1085494518957662409),(1375,132506721984657),(1376,76171477315286115515269330),(1377,1094504467595583690),(1378,1139544311555875029),(1379,1139544311555596466),(1380,129207314366603),(1381,132506654736553),(1382,1085496717980950733),(1383,1040449725516931207),(1384,13318999609771288756258),(1385,127008761258150),(1386,127007485845639),(1387,132506654875817),(1388,1090000317138518221),(1389,8670987639222433071242),(1390,7600770183740147687454),(1391,1135039612953878729),(1392,117570471193471488694116358),(1393,14698102859),(1394,111838699131638170830815314),(1395,1139547061408899277),(1396,8560329705972183711912),(1397,127007486189734),(1398,1085496717980852429),(1399,1044962122311319758),(1400,1139547610493149365),(1401,139104932552885),(1402,9187577554575019221164),(1403,4722888963654916227154),(1404,1612416766616059942),(1405,139104396075113),(1406,129758144512075),(1407,1040455773166624934),(1408,1094498968963268755),(1409,16980541613),(1410,819754100241686674),(1411,10551960978765486702617),(1412,130306826453197),(1413,1914087023150121030),(1414,11437499272096421175318),(1415,9335174031211086119112),(1416,129206509478086),(1417,8929282597998741283018),(1418,38219077798237607465094493431413473327),(1419,1044962122311327951),(1420,126458200187082),(1421,851275998628765834),(1422,69823804979453883109982342),(1423,13208386729564038815814),(1424,1139544861915447469),(1425,1089991520709894349),(1426,13651153627726985224245),(1427,9335169527061300281544),(1428,129207784562827),(1429,1121521114201645228),(1430,247614002861602096447494873094),(1431,13651113095330943262802),(1432,13208413748962376736809),(1433,927840490828922958),(1434,6862837375892594237487),(1435,1121523315976298665),(1436,1612398074985767010),(1437,13893156879),(1438,127006881923177),(1439,8486430115490425069607),(1440,129206508961931),(1441,4722789847626051567654),(1442,1135039612953886923),(1443,9187564043225576104141),(1444,139104396075212),(1445,10551947485560669921311),(1446,139104396075184),(1447,7261726632733512537841696343122018),(1448,1040455772629557383),(1449,1044962120431968425),(1450,1040449725315375251),(1451,1117024664487215302),(1452,133605361377434),(1453,111829918476942290041921591),(1454,1121530463137489065),(1455,1067471323348459725),(1456,86446239585475346231975950),(1457,129204025663563),(1458,1878064824006098994),(1459,4612194984015730294826),(1460,11437499272096421175334),(1461,118211661652110),(1462,75264524642109965081100456),(1463,127008760782983),(1464,11437373169657520111647),(1465,1121528813870399654),(1466,11585118260682304167978),(1467,119861130305631),(1468,86441664356074460052430873),(1469,13651113095330943262770),(1470,136905372827849),(1471,9335174031210683580598),(1472,11437247068317056942099),(1473,14905496164052754554914),(1474,8855274911783164182555),(1475,1085496717980573866),(1476,6774919088359350094984720541106190),(1477,28412671562706054902177814),(1478,927847086958174223),(1479,1427417850506677007530128195947216313386287135),(1480,810742502202261534),(1481,711647913545687070),(1482,105565197271208),(1483,113262583742577),(1484,109412398870107956040917039),(1485,1094503917571063974),(1486,1035945574924935239),(1487,1094503917638443174),(1488,282281160255261575416230772770),(1489,15906562251),(1490,7600878270131204579382),(1491,8486321992267675230262),(1492,8633787863964255625246),(1493,1117027412125221016),(1494,1085496717980590253),(1495,111225898316026438285582384),(1496,7748560361343505580127),(1497,86441664500191848225300497),(1498,120410617634973),(1499,13355929156955920621615),(1500,12282216478),(1501,133606435250377),(1502,1058470171944239243),(1503,222109000056931),(1504,123617129618052973334986786),(1505,129207314800655),(1506,1040455772965273766),(1507,7505115548278825726657081645686839),(1508,133605361148051),(1509,127007485730951),(1510,13892149263),(1511,1914089222441812010),(1512,129207314800787),(1513,2454416691398852932159992309563398),(1514,1121530463808970936),(1515,7895909072372517560347),(1516,9187442415792154263638),(1517,1062978718568915114),(1518,1085496716705767594),(1519,1058463573800632415),(1520,136905372786797),(1521,16980025523),(1522,117660696887324),(1523,7896075705558730268699),(1524,232750863449850680044907839502),(1525,132506654941360),(1526,963137299869344482792256454666),(1527,9335137998015349260457),(1528,1139539912569716924),(1529,954876934147391623),(1530,113812742463655),(1531,13724936103172250427444),(1532,139104933011644),(1533,960671695881713977011655163933),(1534,76472454166387487000559702),(1535,14362730582),(1536,8670987648569691291822),(1537,1612416773058781222),(1538,891425031574052344718489354278),(1539,13356510121307851415599),(1540,11437526291494759424041),(1541,117660696887312),(1542,6288294709540321106910483858055195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d44f0c0751815 0x206418c88c91102 0x1ed45f38bff0ffe 0x22244438831108e) (w 0x232619d8be48b6b 0x211c44488310b6a 0x241c312817a8b6b 0x281e5f389e10c0e)) (q (w 0x2c625f2c0f117d9 0x281c4348bdf07a2 0x16d4100820b1102 0x1ed444487ff110e) (w 0x16d64188bff108e 0x95413681c917b1 0x94413b8a0784a2 0x2f6419d8aa497b3))) (q (q (w 0x1d540cd80750f2a 0x1ed45f388190342 0x5fc24d8a0c954b 0x2fb64838bd98c4a) (w 0x11e2607c4d71809 0x80c10481c70386 0x9b455185809823 0x18244418c1104a6)) (q (w 0x1f6443e885b17da 0x82c4408be71032 0x244614089109547 0x2f9c18b8bd90d15) (w 0x2a8c5ec866a97db 0x1ed44648be717da 0x222442385b5154a 0x2a8e5ff87ff1062)))) (q (q (q (w 0xf445ecc6291489 0x2a8c434892f17be 0x804105888113c2 0x22243ff85b5154a) (w 0x20c45ff88470f6a 0x23ac4e088808b6b 0x1cac2c985ef0852 0x9b434388df1362)) (q (w 0x181c14d89d9062a 0x21a449789e11192 0x216c3038a53171e 0x1ed444487d910fa) (w 0x281a2c9c8850536 0x278440c8689091a 0xa6c3da8be70636 0x9dc4ec46879032))) (q (q (w 0x1e543aa833b00ea 0x221c343819b0342 0xa6c3da88890b26 0x2f1a2c9c819110a) (w 0x221449e83351362 0xcd652988890c0e 0x152426888c90431 0xcd45ef85450a8e)) (q (w 0xa6c444860714a6 0x232418b4219910a 0x2f9c0bd8641126a 0x2784442829b1112) (w 0xcd63ff87b51032 0xcd44978ad91489 0x82c4408219110e 0x20c42da85930402))))) (q (q (q (q (w 0x211c5ff87ff1032 0xcd6105870e8433 0x866423835b0431 0x11e430d89031661) (w 0x192c26a45938532 0x15fc44145b58c56 0x16445fb85948d0f 0x192c38c84d50d13)) (q (w 0x2dfa387c62b0c3a 0x273427f471989b6 0x1ed23cac4db0b42 0x23260b7888986b6) (w 0xd6c0ca8bd70f69 0x232416f82f70ef2 0x6560e4831904aa 0x9b428385090d0d))) (q (q (w 0x5c00f825309ee 0x94c136857e89ef 0x141c284801b1106 0x1b7426b84f509f2) (w 0x164c27b82df1782 0x22040ca82090406 0x7243ec887d10b6 0x13de1a48bfc832b)) (q (w 0x6d426a85ad0b21 0x1ec30c457f8db6 0x36c15845938102 0x164c0c887b48d0f) (w 0x2f12481c7d910b6 0x1ed24e0c4db0b7e 0x2f9c44449cd941a 0x199633289350632)))) (q (q (q (w 0x19fc18c88c905bd 0x23265328605126a 0x9d43aa89030369 0x2d34441827104ee) (w 0x199412a824f04da 0xa6414887d910fa 0x234c5278b769207 0x2b4c209871d070e)) (q (w 0x72443f84db0f2a 0x27323cac8850382 0x19fc16f8193033e 0x20643ca860513b3) (w 0x13dc2ec87da940f 0x155c5a68281050a 0x237c46281948bb3 0x65614d8663128a))) (q (q (w 0x21fc1e8835b17bd 0x1c744f743d1910a 0x176444183d1032a 0x1e544818201140e) (w 0xa6c442828f1102 0x258c16f41959032 0x1ed40b881730632 0x199412a835b1192)) (q (w 0x1d40ba41718416 0x6841e8c75502e7 0xc6434586638c4a 0xb641ad87b517ce) (w 0x20640ca820b02e2 0xd6c4f087b482e3 0x656105866504aa 0x1ed45f389e117d1)))))) (q (q (q (q (q (w 0x82c0ca82d906b6 0x182c44185d91102 0xa6c44281710c06 0x276440c41719032) (w 0x176650a85fc832b 0x5ca0cac1950e4a 0x684392875511f6 0xb641ad87b50bb2)) (q (w 0x5c41878331032a 0x189458341739032 0x1de450682df0cfa 0x6560cf88891032) (w 0xe1c3ed851b0fdd 0x15942b185bf0b82 0x72443f85ff0bfa 0x180c3058883032a))) (q (q (w 0x5c4198830f02e6 0x206414d8885110e 0xbdc0cf877882e3 0x1ffc40c883102e2) (w 0x211c443821917fe 0x1d5403a896e82e3 0x1ed40cf81a10ef2 0x221c40c87b517ce)) (q (w 0x211c0b887ff06b6 0x13d20b8cbff1062 0x13dc5fc417395f6 0x11341584195860a) (w 0x13744b287290b3e 0x15741a484f70a42 0x291424885f917f2 0x8642dc81950b0a)))) (q (q (q (w 0x19f20cac84702e2 0x67c5068b0d0cc6 0xc163da8be71032 0x6843128a0d07a1) (w 0x2064505868b033e 0x1c3a1e8c7b517ce 0x82c10182e10392 0x190c341870d0c42)) (q (w 0x1d413b81750c82 0x28341798c0b0536 0xf4415e819f0ef2 0x178c3ec887d060a) (w 0x20641a088830ba2 0x22140c987b517ce 0x20c40b88847032a 0x5c610c8bff0ffe))) (q (q (w 0x16020bac90b04a1 0x82c18a419584fe 0x24e04984148433 0x2492182c4d30b29) (w 0xa9456343d183fa 0x27022ecc4db09ef 0x1bfc2aa46638aba 0x2994507853a8ccb)) (q (w 0x1bb4602468389a6 0x1e56043853c8dff 0x17f23ecc2ad1601 0x2f3429c47ef93f6) (w 0xa8e27882a28fff 0x13c60be890b04a9 0x21f61bb837b08e5 0xa8e0d480c70545))))) (q (q (q (q (w 0x221e07b895309b1 0xb42444c38f0d19 0x2e344d048c9850e 0x1d1246fc7af002a) (w 0x1484281490380ea 0xc9e19387aa924b 0x1d9a4a2ca270ee5 0x258e2338a0d01de)) (q (w 0x5f210bc217170d 0x28c24e0c0ed010e 0x16e439449d9801a 0x27ee2ae8bda93c3) (w 0xeb24abc1c912ad 0x1512503c283050e 0x1e43a84a1587ce 0x23ec47e4a27908a))) (q (q (w 0x28c6147895491fb 0x21ee43d80f71035 0x22c2164c2c90759 0xa1c56549db93b6) (w 0x2a8e14d895494a7 0x2a9626e81df0365 0x14e2479c1c911e5 0xd3c3e749b5936a)) (q (w 0x3c34b435186a2 0x296a57dc00d0012 0x23641c34a5b8476 0x2dde2b187c89603) (w 0xbf219fc33f0f25 0x16f42f042fd8c8e 0x20ac1058a7c8c8f 0x2952155c28f0556)))) (q (q (q (w 0x8cc4ec4a558416 0x23a25bfc1fd14fb 0x23f43684b878392 0xeb4007844e91fb) (w 0xd2c1a48a7e9783 0x1a743df4bc58a42 0x23ec129817b0d3b 0xeb42274bc78cda)) (q (w 0x1f0c09589ae979b 0x2f5e41f88bf0f42 0x2f6e41d820b1159 0xa32296c8fd0a59) (w 0x20ea146c1bb037a 0x4ac3a248fd966a 0x1d165c282770e9e 0x2f3259ac2851699))) (q (q (w 0x28f25e6c00f14fe 0x1d43a74a3d8aae 0x2fb62ab890897cf 0x1c6c47783fd0b01) (w 0x22e045841697ef 0x2ff6083810f0365 0x2d5a5ebcbd71161 0x82c4594bff8746)) (q (w 0xff425a4c0b9082 0x340048a849827 0x2c861a58b20950b 0x2c8255bc5b9156d) (w 0x172e1a5855f0b96 0x20ca590c2710369 0x1e5a60ac791025a 0x1bba60bca49119a))))))) (q (q (q (q (q (q (w 0x7f427f46ef89a6 0x6bc2a34c1983ae 0x247e48f82509837 0x1ba0ffc1ff0785) (w 0x914460406f8486 0x23060d28b828787 0xd424b1c2d312c5 0x6f42e54351868e)) (q (w 0x2e0e2678b8a8b97 0x10025c5c60b175d 0x69c5474401837a 0x28e62668a38951f) (w 0x27025d7c1a91821 0x133452c44cb8996 0x1d163a2869c9383 0x11e2332c4e70cc9))) (q (q (w 0x133c3a944798352 0x29664f48b4e8ea7 0x1cfa263c4c70b8d 0x13245d945c78b7e) (w 0x86e262821a969f 0x2012155c4c90555 0x8e44ec445388a6 0x17f4573836e898b)) (q (w 0x2de50980b69767 0x292256ecadd0f75 0x9dc3ad4c1181da 0x2e8260ec20b17b6) (w 0x2e6448d891909c6 0x21f442d49198a96 0xe001829e90fb 0x1eea14fc5a90f11)))) (q (q (q (w 0x20dc3bf87991822 0x84596479990fe 0x16ac596483789ea 0x109621184249237) (w 0x187a12dc25b0a89 0x12ba5d0c447155a 0xcec2fa4c1f888e 0x24ce25e89328beb)) (q (w 0x19bc32b800103a5 0x2eda000c1a90c5a 0x7a400084e309ce 0xc6412a822b0572) (w 0x1234105891514aa 0x19043228935141e 0x245c3de4001827a 0x494259869a89cf))) (q (q (w 0x17ec34d87b68c5b 0x245e03c89148cdf 0x308604380010f29 0x21125dec21d1779) (w 0x27fe427884913fe 0x213a182c4330609 0x308e426885303b2 0x1002612c72f070d)) (q (w 0x10065f689f1046a 0x6dc0d889f10f4d 0x792613c1b3035e 0x1c8c208838107fa) (w 0x214c377884e9853 0x2e7442246ef909a 0x35c06c85a49857 0x30b60a1893881b3))))) (q (q (q (q (w 0x22020c3c3f1030d 0x2912440c7bd099a 0x133c4354c2f87aa 0x2a6236ac6d50f6e) (w 0x133c437486b87aa 0x1a743824c318f76 0x1efc3de87a90f8a 0x133c43947058c06)) (q (w 0x133c3bb4c338f7e 0x51c0b54c358ece 0x222c26487ba828f 0x225426487c49117) (w 0x114e0038452986f 0x1f5e33a84cf0fad 0x30e63e284cf10f1 0x1f7633a84c90fb9))) (q (q (w 0x30ee44784c90f7d 0x1ea640084c90f51 0x1d9a400c487153d 0x1efa61ec77b0992) (w 0x30fe3dd87c11352 0x19d2620c9a91109 0x1eea33ac929099a 0x1efa43fc87f099a)) (q (w 0x2cba494c883099a 0x237438e84691366 0x1f044cc89cf11a2 0x11a64408993099a) (w 0x142430183a10e61 0x30fc26488908743 0x1cc661d888b1352 0x223644684c90f79)))) (q (q (q (w 0x2ad2621c4c90ead 0x311623b861f1612 0x12ba08bc3a1022d 0x133c43a43a187ba) (w 0x1ef42678870988f 0x311e62387c09893 0x16a459789d111a1 0x45a4e8c4871322)) (q (w 0x9dc62141178b52 0x223461d891d0e0a 0x1f02382c7a9186e 0x2372621c8910992) (w 0x9043f748dd91da 0x15a2476cab5037a 0x2c8c55a88ed1006 0xe141fe849c8ad3))) (q (q (w 0x2c645ef88fe9007 0x23fe4978629148a 0x312e23f84851849 0x31362088475095d) (w 0x68a625c4871895 0xefc5a24c4f82d6 0x314658c83e100b6 0x5461ee81510969)) (q (w 0x280a5a0c0991681 0x5460a887d70892 0x111c23a84e111e1 0x20bc26787ac98a7) (w 0xe861d08a2e905f 0xf9e51783e7095d 0x9dc34e84cd0ea9 0x13343d64c559252)))))) (q (q (q (q (q (w 0x277c3c748319062 0x17bc258833b024a 0x9b42c0854907fa 0x19b4313895f122a) (w 0x141c2e987250e3e 0x2624574852b0416 0x6840cd89bb0c06 0x121c4c885a9005e)) (q (w 0x133c40b49df90d2 0x277a267c9bb0f56 0xbc214835915ae 0x312430f829b0c22) (w 0x16a42eb871d1366 0x122461a82f71872 0x121c4c88603099e 0x265441749df90d2))) (q (q (w 0x187c6238ae713be 0x26562708869090e 0x2c3419d80eb0f15 0x5443eb882f0286) (w 0x314c1d484b30742 0x19fc30f848511e2 0x1c7c4af85ef0e4a 0x122461a82f70bae)) (q (w 0x31242a584cf10d2 0x26442d486031866 0x68401741519872 0x17346298b088743) (w 0x311c270899502a2 0x121c30f848508fe 0x2b345ab415190d2 0x1c744d9858f09a2)))) (q (q (q (w 0x10a423a85a90bae 0x5445938aad1872 0x121423f8c470c06 0x122461a82f70c3e) (w 0x133c43484871322 0x10a402d84ae82a3 0x175c38e89b3165e 0x180c5738c390b52)) (q (w 0x30d417b861f090a 0x21a424389910912 0x30c46238c49099e 0x11544368b2c8e4b) (w 0x27444d483b3080e 0x187c1f88467022e 0x231427a86bd0042 0x30d417b89ef0e3a))) (q (q (w 0x142426788690912 0x45e6238c4909a6 0x102c1d984e91235 0x15242148535165e) (w 0x30e462285cd1762 0x13d41c48021022e 0x23144d389b30d7a 0x30cc28489ef0e3a)) (q (w 0x311c62484d30e4a 0x187c1f8847f08ce 0x26442448c3505ee 0x30c42678869090e) (w 0xcac46c402182a2 0x26cc308829b105e 0x10a461989ef0e3a 0x2ab44a18acd1872))))) (q (q (q (q (w 0x30c426f8021164e 0x187c61a82f702a2 0x311c244847f090a 0x21a42438991099e) (w 0x45e0cf802e8043 0x54626782f7186a 0x1d9a195c3d50c3d 0x1eac4f682f7022e)) (q (w 0x3132205c9bb099a 0x2062392c0210656 0x23c64dd87ab099a 0x19d4270890511fd) (w 0x2416270890491ff 0x241443f84691881 0x264c33a88ff1252 0x22040ab8b23148a))) (q (q (w 0xf14010898b0e4a 0x102c3e04469895e 0x26ec0b88831099a 0x102c50184688817) (w 0x2c8c522899302ae 0x2d5a205c7250042 0x3102234c3b915be 0x314461f8929099a)) (q (w 0x127c1e2846910fe 0x290c205845d093a 0x845918a451326 0x1c9444084e102ae) (w 0x845ef8b128817 0xd3c1a1880a88d3 0x146c28e80091766 0x26ac1d380290a02)))) (q (q (q (w 0x26642d3897c8a03 0x258c4a285fd0f82 0x20c40cd8169099a 0x23c44dd880b02e2) (w 0x2442318bf291ff 0x2ed419081a30bfa 0x140443f88ff06aa 0x15a447684e11486)) (q (w 0x2c8c52284690816 0xc8625980210e4a 0x17f449a83311415 0x11ac16e85a70cf2) (w 0x1f043b3829b05ee 0x5c441884cd12c6 0x49419086751406 0x290c47889bb0966))) (q (q (w 0x11a420588f71326 0x843928b23148a 0x2e413089828643 0x1c1dc89a3082e) (w 0xc8422e8451093e 0x2914234840b0ad2 0x843928b231486 0x1d5426687468043)) (q (w 0xff43a085808643 0x23bc57f89730e36 0x1eac264881a8817 0x72454744699376) (w 0x17bc29a804d09ca 0xa6c14984f309f2 0xe242a48b310a6e 0x30a40f284d316f6)))))))) (q (q (q (q (q (q (q (w 0x26cc4af840b1116 0x1c7438f88c5134e 0x121461e82f70bae 0x24bc4dd86030912) (w 0x224c2d484690daa 0x1384010888d1886 0x1b5446e873088d7 0x222c2698c3b0b52)) (q (w 0x24bc2358bff1886 0x8444688930daa 0xf5c30f446b89c2 0x14062ac861e8993) (w 0x121426488ef03ca 0x1c6e26488ee8ad3 0x1ea238fc2670a8d 0x23144c781c90ffa))) (q (q (w 0x2344208871d0712 0x1b54234892f0992 0x30ec38d888b09be 0x16a436a892f0ad2) (w 0x30dc2358c431126 0x45c61e446b8042 0x11aa08bc46905ee 0x11ae010892f090e)) (q (w 0x102e270840b17fd 0x1c8c20883fd1569 0x1c7446286bd0712 0x134c6258c3b13de) (w 0x26ec08b840b1116 0x11ac36a8c43125e 0x121c0108893111a 0x2c9a08bc021125e)))) (q (q (q (w 0x45c243847f090a 0x86010892f08d6 0x160408bc371005d 0x1f5c072895c8817) (w 0x168c14780d705ba 0x19fc46785d70b4e 0xbdc30186f90de6 0x11ae2678489186a)) (q (w 0x11ac51f840b1865 0x12cc2578061078a 0x134426e8021088e 0x28bc1c28b09153e) (w 0x111c62489911872 0x111c257832b0042 0x13343bc446b8042 0xbdc017819f0ece))) (q (q (w 0x269c29a44cd91e2 0x1e342ed84d10e3a 0xf145a283870a0e 0x152430184af1612) (w 0xe1c4358674899f 0x102c2678441089a 0x23dc266888115be 0xda2267c02110d2)) (q (w 0x293433a81a11792 0x2bac20b82690052 0x23dc4dd849f0772 0xb72392c02110d2) (w 0x1be40b8867f12c6 0x168c29a828f0652 0x1c943c6846309a2 0x12bc1e283d51486))))) (q (q (q (q (w 0x21a401089bb0966 0x1cc64c984cd11e2 0x1c9433a886b1485 0x152c3988441089a) (w 0x8447b84cf1252 0x55c4c9888110d2 0xe8462a44cf88d6 0x1d1e1ac802e8743)) (q (w 0x24a448e83a11302 0x1334267887f18a2 0x55c4c9888110d2 0x2a6433a415788d6) (w 0xe8643488f70cee 0x20bc4c4820b0a75 0x269c4a8835909a2 0x271438e802f14d6))) (q (q (w 0x5442d381690bae 0x28bc58485f90bfe 0x55c3018c491322 0x12cc2578061078a) (w 0x12bc1958021088e 0x1cc20a8c021088e 0x1c9420584410a92 0x45c4d1446b8042)) (q (w 0x11ac26e878d070e 0x841d083d51486 0x45e0a8888110d2 0x12cc2d280d91609) (w 0x3ec4c0446b9376 0x19d404880a10642 0x21fc26e846b089a 0x23c420b872500e2)))) (q (q (q (w 0x290c1f18929099a 0xe1c1dc873f0b82 0x264c1d083d50b8e 0x8408b815110d2) (w 0x258c4e640fb82ae 0x21a461783a0822f 0x8207dc0fb090e 0xe820a8c0fb1742)) (q (w 0x3ee07d815117be 0x54647783fd0815 0x312c61484751001 0x11fc243815109ba) (w 0x39452541518c3e 0xa40d682df0896 0x176c28385030382 0x1be4379867f119e))) (q (q (w 0xba0abc3a30c06 0x30dc017c5ff06da 0xf642688157147e 0x25cc5ab83c507fa) (w 0x8436a88ef0746 0x122461e82f70c3e 0x11a449784871126 0x1420abc0fb1876)) (q (w 0xe244c781c90e8e 0x121401086d50822 0xbdc4f7871d118a 0x121c4498489187a) (w 0xc8607d8469125e 0x1f741d280a10e09 0x11fc54f844b16d6 0x222c26e832107b2)))))) (q (q (q (q (q (w 0x54461d888d02ae 0x11a42448c3d05ee 0x187c01084871126 0xbc07d86d5125e) (w 0x30ec30f832107fa 0x1b540a881571116 0x3ec4468021125e 0x1ea4268871e8043)) (q (w 0x203446281c90d7a 0xe244f785090e3a 0x105420882f71116 0x12242648c3d11de) (w 0x30ec44984690c06 0x1b5424380210ad2 0x304a010c0fb125e 0x14c035402f8302))) (q (q (w 0x11fc5d08b2680a7 0x86540802080d7 0x3ee1c28441145d 0xda0a8c14b1591) (w 0xde08f812101be 0xb420abc51915dd 0x2db428c84ff03ea 0x37c14882c085a3)) (q (w 0xb061d389e681bf 0x204a190c557150d 0x181c45c43a1928a 0x10843a143a58c16) (w 0x181c30488b687b3 0x11a65c987be8817 0x84099833b0d6d 0x28c4253446b8796)))) (q (q (q (w 0x952253c1330042 0x133601081c90cd2 0x2142253c33b094d 0x2ea43df44cf8c12) (w 0xe961d288be8c07 0x2142334c3cb147d 0x84469467592ea 0xe8454988128d6f)) (q (w 0x252c0bc46d58042 0x24dc18d46f38042 0x21dc30588728e0b 0x22c430588ac8e3f) (w 0x1f0c30587be8e4b 0x1d1e1b88b4c8e63 0x1d56454860b1149 0x215a3bcc60b1245))) (q (q (w 0xd6c3d647a992e2 0xe9620583a48faf 0x1d441e580790819 0x1f760108845109e) (w 0x1ff63ac81c90e99 0x2e3442684cd1025 0x7560ea89249003 0x20361d481dd0a09)) (q (w 0x208a267c4cf10ad 0x24f2417c8a50392 0x8436748318042 0x24cc4f181ec8d9f) (w 0x5e6010817890d3 0x11b20bec02102f9 0x840bd446d8042 0x5fe010817e82f7))))) (q (q (q (q (w 0x1292254c0210951 0x8423844a58042 0x11ce010847288e3 0x12aa237c02108dd) (w 0x8420644ab8042 0x21ae01089a0881b 0x1b2243fc0211335 0x8452446c98042)) (q (w 0x222e0108a929103 0x27f2446c0211529 0x8430248938042 0x23160108a648c0b) (w 0x2a0a468c021120d 0x8454448d38042 0x1cee010873a91bb 0x523f3c0210fcd))) (q (q (w 0x845c440158042 0x60e010818291db 0x2bda0ecc02103b1 0x8432648f18042) (w 0x23fe0108b068c9b 0x2d82482c02114cd 0x8458a49078042 0x1cde01087369237)) (q (w 0x2de248ec02112a9 0x845b349238042 0x14ce0108532924b 0x2e3a19ac0210669) (w 0x845f449298042 0x1a0e0108682925f 0x255a499c0211685 0x8446f493d8042)))) (q (q (q (w 0x73601081cc91bf 0x2f1a4a2c0211519 0x843ef494b8042 0x25460108aa28fbf) (w 0x26f248fc021123d 0x8427849558042 0x255e0108c1689e3 0x30423ccc0210f31)) (q (w 0x8432d495d8042 0x21f6010887c8cb7 0x27fa4b1c0211845 0x844a749718042) (w 0x860108a62929f 0x21fa4bac3630029 0x1b2c254497d8392 0x221454d87e3078a))) (q (q (w 0x64c3e04981825a 0xe2403888530e5a 0x26261fe8411082a 0x1f043cf84bd1301) (w 0xd040c9819b117a 0x26243e486291122 0x2914442849b0f0a 0x260624b8853090e)) (q (w 0x13824a7c0ed129d 0x229c28c84fd100e 0x1dc39681770712 0x260443a81a10ebe) (w 0x1f040cf878501da 0x1f0409588530326 0x20f20bbc8530326 0x5de429817706aa))))))) (q (q (q (q (q (q (w 0x5de0bb84871109 0x5dc4c0c19b0f3d 0x7ec161417790a6 0x2f542c18af51656) (w 0x159c2ac84dd0a32 0x3bc54886e683f7 0x204c42684f30392 0xb0e6158773108e)) (q (w 0x1dcc373c72d0f5d 0x211c1b2852b1856 0x281c13c80510586 0x125c24d848714fe) (w 0x11c2161c4d1051e 0x3bc372898994f6 0x1dcc409884d09e6 0xa9c15281711856))) (q (q (w 0x134424d84870586 0x100c02a85448587 0x2ac01981b307be 0xaa40f1835b0152) (w 0xa0401f83ad054a 0xeac161828904fa 0x137428385271542 0x7ec2c087c90afa)) (q (w 0x121c2d1859f148a 0x1eaa02ac49b092e 0x1eea055ca0d022e 0x10341c7877f0996) (w 0x80459f8545078a 0x23ec355825104a6 0x11bc36386c30cda 0x25f44bc41178a56)))) (q (q (q (w 0x2ac08b87b51032 0xd6c1ab80510a56 0x121c2b7828904fa 0x45e136849b092e) (w 0x30ac42686b508d9 0x141c2c08117108e 0x13744038aa10ab2 0x29142688497090e)) (q (w 0x6044e387ae822f 0xf2c42484b5024a 0x1b0c47d8a050a6a 0x204c077846f0d8e) (w 0x7ee3b9884f108a 0x105405c8261136d 0x2bd4595884703f6 0x15242b383fd0b06))) (q (q (w 0x1f2428c8bd509b6 0x121c2688a45022e 0x45e02a84290936 0x13f447b83a70359) (w 0x121c28c815709fe 0x1ad62438bd88587 0x78e12e82e503c5 0xa2c153819106d1)) (q (w 0x68a12ec371075a 0x38c0b582a786c2 0x6f411d82830562 0x9fc1b38c4e8477) (w 0xeb412e82c5058e 0xca11dc3710476 0xb9c50380a9007e 0x8ec152836506c6))))) (q (q (q (q (w 0x160429381b103c6 0xffc5a284ad07ba 0x36c587849b07fa 0x125c24386b50756) (w 0x59c0294033948a 0x160420180bb047a 0x14e1718920807f 0x1ecc47989270f5d)) (q (w 0x238c0bc87ab0f76 0x11bc36386c311f6 0xeb415281710156 0x14c2f085070a4e) (w 0xca40c0803f0ace 0x2b3401984b5024a 0x1ad4214849b148a 0x1542d080db0586))) (q (q (w 0xce24381170e52 0x204201fc18d0f25 0x235c3ee40539236 0x212433686ad122a) (w 0x14dc58486f90dee 0x82c26885970712 0xa1c02884ff0a06 0x20ac5ca827b133e)) (q (w 0x160c1368371109e 0x16f42be8549168a 0x17745228497161e 0x3044e540558066) (w 0x47c16e80350576 0x12e41e940a98242 0x10b40fd845b080a 0x46c01c86190cc2)))) (q (q (q (w 0x93405b4039806a 0x374060806905c2 0x1cc0e3802280d3 0xe408e80691396) (w 0x18bc0da86a30c62 0x2d1405482ef0c56 0x19fc31e86350d7e 0x81410685350d8e)) (q (w 0x11c43618a050a6e 0x204c2be854901de 0x213c3a884d10712 0x212c3e888430ee6) (w 0x140c1ae884710ae 0xa14143805109fe 0x8e0f3827b03ea 0xeb453f82c3089d))) (q (q (w 0xfc402a8023001e 0x169c24d8487148a 0xcc2ee85830b7a 0x29144ce8497161e) (w 0x11c2011c0330bba 0xe607781c912b6 0xe440983650dcd 0x30ac422875100f2)) (q (w 0x1444238773109a 0x9b413d8285050e 0x1e401c87cc80ab 0x441c7805106ae) (w 0x34599828904fa 0x243488103001e 0x9b402a8b950fb6 0x2d142be85671632)))))) (q (q (q (q (q (w 0x125c2438a450b06 0x125c58780230936 0x201c01985dd0b7a 0x2f02004c0330bba) (w 0x1032006c7290b7a 0xe2a007c38f0d52 0x124400440118ab6 0xcec10c400982ee)) (q (w 0x215c42787931056 0x160440183868047 0x1244243849706e2 0x1eaa019c0090b0e) (w 0x1b443138a0b06ae 0x17ec25e833b0306 0x1e2c3e287ad0866 0x206a028c3410f6e))) (q (q (w 0x190449a8a0b06ae 0x22543bd895d0676 0x14434d83410f2e 0x64c0cd819f0012) (w 0x23343f540558066 0x1b04230406982f2 0xcc02880690c86 0x1460c9819b0012)) (q (w 0xce01980551065 0xcc02883570155 0xce0cf819308ce 0x121c028c35702e1) (w 0x2a61ac801480ab 0xce1aa803300a9 0x5202ac07702f9 0xff41c340b786ce)))) (q (q (q (w 0x224425984b50876 0x2ee0bd853d024a 0x5ea060c0cf02d5 0x5d40be40cf8256) (w 0x44208bc0750207 0x452088c0050016 0x292a08ac4550192 0x8fc520411b8892)) (q (w 0x141c47941678f92 0x5d61ad885282d7 0x5fc0bbc62511a1 0x78e5d782de8307) (w 0xf20fdcbaf04a5 0x82c46e403d8782 0x8f613b88c28477 0x215a11fc0770ea1))) (q (q (w 0x12f401f425d8b52 0xaee21986ce850b 0xb0e14d812b110d 0xb1e09e812d067d) (w 0x1f0a171c4330955 0x134c45842cb8596 0xcfe13d801485cf 0x201a1c5c6cb0955)) (q (w 0x1c439643ab8a32 0xf0620884150712 0x1eba1eec3670345 0x1e4c0c68199047e) (w 0x10cc19284a5097a 0x21142b086bf12d2 0x213424b84911542 0x212442b88070a32))))) (q (q (q (q (w 0x133c004858715b2 0x1ea42438847148a 0x156428c84df15fa 0x29140048587100e) (w 0xa2a11fc4cf0f52 0x59c52084ff03ea 0x211458c8a370a32 0x64424383c50796)) (q (w 0x1184077867a864b 0x121c423849b0ee6 0xffe3d484cf0012 0x1afc4b483250949) (w 0x215c427828507fe 0x10cc2c3823f09c2 0x133c0048487108e 0x2c7c42642858f52))) (q (q (w 0x2d141c485070a32 0x1c44228415082e 0x6643a886d900aa 0x23ec47187e30f26) (w 0x3b423086c70d86 0x211c00482850f5e 0x1ea424d8773090e 0x15611f884f099e)) (q (w 0x1d42142c3d50781 0x21c03b87f9032a 0x21143e48c2b0e5a 0x1dcc02a8849050a) (w 0x291424388470936 0x1d420cac4cf0f52 0x200c0ca42858332 0x21240048587090e)))) (q (q (q (w 0x133c3d48a4500aa 0xc961b387f8832b 0x6543d78191144e 0xff41c9800e832b) (w 0x134c0ca842b078a 0x211c0048587109a 0x212411f884f090e 0x133c3d48a4500aa)) (q (w 0x13842438157108a 0x133c0048587047e 0x1544248b230f52 0x242c38487148a) (w 0x1ba007c7a9099e 0x15620a80bd00ae 0x2e5202bc27f0129 0x296c145409594b6))) (q (q (w 0x1604130897682af 0x30941c389730ac6 0x121c33a847f090a 0x1f2450f4195801e) (w 0x1cca11fcb7d070e 0x29042c185630a4a 0xe321c9cb4d0b02 0x19d21e0c12d0716)) (q (w 0x6140d143ff892e 0x10ae24c83b9082e 0x1bc44158347028d 0x2940dd800701c6) (w 0x9b400780150516 0x30425940e380e2 0x2e541a781b70286 0x213c071827b0142))))))))) (q (q (q (q (q (q (q (q (w 0x268c24c842b031a 0x26e42a48383082e 0x1b41f183c50772 0x3c1df857d0aca) (w 0xffc208873d07fe 0x68a036c00f0772 0x17f452181690302 0x1dca060c00f08c6)) (q (w 0x30425940e3929e 0xf54036838708ba 0x23dc33b89388183 0x1dca060c0c11532) (w 0x1ebc52188470e5a 0x65404d809912ee 0x160204dc00f00e2 0x158c2018197130a))) (q (q (w 0x5320a3c387093e 0x211c3b9814d8e5a 0x2a6c04d81470926 0x1c42088389032a) (w 0x26e036800f082a 0x124454d8b77070d 0x3c0ca806d0136 0x51e4a6846e8137)) (q (w 0x10541c480710299 0x65442387730822 0x26e04d86750936 0x1c4450285750a69) (w 0x27cc2c7414d89a6 0x214c21984d3029a 0x214452283fd0d2a 0x65442383c5001e)))) (q (q (q (w 0x53604d80c11092 0x177429381570c01 0x3c2b183930afa 0x53439380c1032a) (w 0x26c42680c1032a 0x536298824500da 0x55e33a872f0e4d 0x6540078531029a)) (q (w 0x53604d80c100da 0x2d241c384910ce9 0x26c036800f07ae 0x13cc2b8853482d3) (w 0x105c4718a050712 0x1b6423780710d86 0x134c1b387af01da 0xff434a88530866))) (q (q (w 0x214424d8a450ee6 0x65442383c5001e 0x26c42680c11092 0x5a4427814d002a) (w 0x1b5c38083ec829b 0x26c0608195001e 0x55c0a6816900da 0x1b40ca800f02d2)) (q (w 0x1eba0a6c09b0182 0x55e099813d007e 0x17f40d1c347054d 0x55c36641b7801e) (w 0xa9e423882b0866 0x17dc00a4347836e 0x20ac0ab82b106c6 0x2f8c3708549109e))))) (q (q (q (q (w 0x17f4198845d0b46 0x105c1c4834710a6 0xe141f6800b00ba 0x124c0b480c11092) (w 0x3c0ca809b078a 0x168c2fe831d08c6 0x105c1c4834710a6 0x5a41f6884900ba)) (q (w 0xe14231845d0926 0xf140608195001e 0x25dc00742b18136 0x28245ca43478cea) (w 0x15f428e834704f2 0x127c52183fd0b02 0x1b40ca800f0cea 0x1b6158814d0136))) (q (q (w 0x13f41c481a3054d 0x17fc27088530bba 0xff442486950bf2 0x1b424d8169148a) (w 0x30404d83c5029a 0x2122036c00f032a 0x494096809b927e 0x1a5436c88528183)) (q (w 0xf541fe80711092 0x253c1c48411082e 0x1ebc3b980c1108e 0x3c2438a450f26) (w 0x1b40ce81990322 0x127c05c8972829b 0xe041c285630b02 0x6565088a7682d3)))) (q (q (q (w 0xee40d1c0b9082d 0x52153c38717d6 0x1bc1e285f700ae 0x15e2a48a71095e) (w 0x15c391838901c5 0xd0c423882b0c5a 0x118c22e85fd0662 0x6542b28b95054e)) (q (w 0x5a430f8b49109e 0x19d43d78a53007a 0x6440078bcb029a 0x1be036819d0332) (w 0x202c02b81bb0079 0x6640c8882b06a6 0x1dac2b2806d033a 0x118c2fe8331109e))) (q (q (w 0x1b5c1f684b3024a 0x2d240378c4b1632 0x3c22e8383070a 0xa1c02a403d8cea) (w 0x24e45ca80910076 0xfb401e8a030686 0x1b5c5a485fd0aca 0xe14231845d0ed6)) (q (w 0x2c6403681990706 0x1bc33a800f1896 0xee40d189a28077 0x19d4625803b093e) (w 0x1bc036819d001e 0x212434a898c8077 0x3c58c862907fa 0x271c32186c108de)))))) (q (q (q (q (q (w 0xe1c0cc87930182 0x1dcc07684970922 0x1b40c887af033a 0x1bc01d8487108e) (w 0xf617583688077 0xc5a02ac03b1089 0xc74313882b02ae 0x1e3426885350df2)) (q (w 0xec51788490796 0x1b842a4884f00aa 0x168c14785fd0662 0x3c1c28b4908c6) (w 0x3bc409405788ba 0xa1c0db406d8ee6 0x2e54426851d0b06 0x15242b283430e6a))) (q (q (w 0x55c4158ab50bfa 0x118c35f89690956 0x213c02a83cb0926 0x211c02b88530866) (w 0x2d24517884908fe 0x3c01d838508ba 0x55c2fb406f8922 0x1524198835d1056)) (q (w 0xf2c2318ab50bfa 0x14140ed8015109e 0x1b427081130712 0x1584426849308c2) (w 0x11fc423805500de 0x28bc424805710a6 0x3c01d845d1692 0x2bba02bc3850922)))) (q (q (q (w 0x1be1c3861f077e 0x212439a85491569 0x187c426884707d6 0x213c01d8845001e) (w 0x304270806e8183 0xec0078ae71692 0x2914037c85300ae 0x1be037800f0e02)) (q (w 0x15c00784eb1849 0xefc03785870012 0x213428e80948183 0x3c2ff8a090182) (w 0xe3c01c40958afa 0x140c0e088c68073 0xec4228039109a 0x15c1c383b9077e))) (q (q (w 0x211c03683a11026 0x161c0048a430c3e 0x9b44d1403980de 0x1dcc1b280388183) (w 0x2542b180151486 0x140c6154039801e 0x3b45c1872d0382 0xec42280390f5e)) (q (w 0xee41df861f108e 0x1dcc00a8057070e 0x3c04a85631486 0x289c0c88b8c8073) (w 0x38c060803881c7 0x15c1c3803b002a 0xe600780950ac6 0x17042fe834f07b9))))) (q (q (q (q (w 0x23844d1827b172a 0x290c1c383bf0072 0x15c04a85650ac6 0x208a01cc06f001e) (w 0x2334415405786c6 0x1ebc47d80ab06be 0x14d41b386f906c6 0x1a544f0854909a2)) (q (w 0x19d4248849b090e 0x1be250800f0072 0x23343c983510bf9 0x1dcc24388470fc6) (w 0x3c01c86750936 0x3061b387ae812b 0x2cdc57785dd012a 0xe433a84870076))) (q (q (w 0x640638210812b 0x86c29d83130452 0xe3c39a84f90086 0x218445288ed09a6) (w 0x1b0c50288e30d56 0x1afc4b484ab0e1a 0x38e1e5843308de 0x38c2ba87351099)) (q (w 0x11bc36388fb012a 0x14c427082450076 0xf2c03788530866 0xe433a8487108e) (w 0x1bc07680c080df 0x126c3b98487108e 0x1eba037c0390cea 0x121c42380ed1476)))) (q (q (q (w 0xe433a849b0ee6 0x30601c8850812b 0x1ebc2ee82c70bf9 0xec2f1836115de) (w 0x3c01c8675090e 0x1ebc0c888f481c7 0x82c071882a829b 0x161c270806f002a)) (q (w 0x1afc4b484ab0a62 0x211c219809508de 0xf2c01c8675090e 0x14e42ba885081c7) (w 0x11bc3618a0501c6 0x121c4238433012a 0x2561e580390cea 0x644060c8f50181))) (q (q (w 0x23ec26587af01c7 0x152426885350df2 0x254429869513c2 0x126c3b98487108e) (w 0x3c01c86750922 0x1bc00a83cb0942 0x2e3409686e2812b 0x6640c887930f5e)) (q (w 0x541e5803b0182 0x254426838f00de 0xe433a8487108e 0x11bc4a6817880df) (w 0x2c2425a8429024a 0x13f4615409587fa 0x1dcc01d894f0712 0x177429884e10936))))))) (q (q (q (q (q (q (w 0x1bc42488030bf2 0x3c1ff8491070e 0xe433a8487108e 0x12cc09280e30f5e) (w 0x1bba060c06f1092 0x1afc502870d09fa 0x211c076846f0d86 0x1774270849b0ee6)) (q (w 0xe1c24388030bf2 0x19d400783ff0922 0x1c4a0814d0072 0x30421484ad08a2) (w 0x1244243803b093a 0x1bc42485310cea 0x1a5201dc03910a2 0x19d42488387005e))) (q (q (w 0xbe007803907fe 0xbc3d780ed0129 0x1bc424803b0d2a 0x126c3b98487108e) (w 0xffc33a8491070e 0x152017c00f0072 0x1e4a01dc0391476 0x23ec4e3406f850a)) (q (w 0x3b416384610d8e 0x2b64424803b0f5e 0x157434a85ff10a6 0xe1c02a802f109e) (w 0x126c24888470ee6 0xe433a83ff090e 0xb82007c00f0bc6 0xd7c00a402f8536)))) (q (q (q (w 0xee1b380a68073 0x1f7a02ac1970f25 0x1d40bd40a78536 0x255c03488328183) (w 0x16444d8883080d3 0x536076846e81c7 0x11ca0abc4bd094d 0x2d94462416994f6)) (q (w 0x68e1aa8846832b 0x211a0dbc6f511a5 0x3c468405180a2 0x846181864683b7) (w 0x29a210dca0511a5 0x8a62a586090d6e 0x2562153c9e909b9 0x68c0b842b1824a))) (q (q (w 0x68e1aa800e82e3 0x12ca0dbc3cb036d 0x1f0a163c59b0652 0xfcc1e9430392da) (w 0x5c10389c8863b 0x1cec0bd8319008a 0x231449a88d10c4a 0xd1e20e841a8653)) (q (w 0xd3e1c7898911a1 0x3a1a8c5a91209 0xd64404438386b6 0x1efc0d0875d00ea) (w 0x4821c9c00f0706 0x190c0818639016a 0x25bc3798881175e 0x20ec5c282f701d6))))) (q (q (q (q (w 0xd641aa88231012 0x1efc44d886106ae 0x121403540b58f3a 0xe4c05a88b680d7) (w 0x6843ae81930336 0x2d6007819f0f06 0x486070845502c1 0x1cb41f883b30cc2)) (q (w 0x220c52280ed08de 0x21842f1860d090e 0x17440cf87831136 0x6843ae8065016a) (w 0x190c36086410c7e 0x66c3ce812902f6 0x3c0c987bf0726 0xfae1aa883a87bb))) (q (q (w 0x5960b283ff8676 0x100e007819b0f3a 0x2ab4456820f07d5 0x223c522846f0852) (w 0x1efc0948403097a 0x66c3ce80650326 0x3b400781a10eba 0x67c3c184871106)) (q (w 0x83e00781930f7e 0x1b0410783dd1171 0x1904321863f009e 0xe4c094806502f6) (w 0x6843ae81930f7e 0x2d4007819b0f3a 0x83e1d9872c8253 0x4821eec3f11489)))) (q (q (q (w 0x38408e846f0166 0x3b410783dd0cc2 0x218430684871106 0x1e740d0875d1136) (w 0x17440cf87830336 0x18e4320863f016a 0xe4c0bd86430d82 0x48600781930f7e)) (q (w 0x58a08ec0ed0239 0xf7625f80e107fe 0x67c3c1819b0f3a 0xe4c0bd86410c7e) (w 0xfae00781930f7e 0x2d41ffc4871105 0x5842f3815e8807 0x183c06e811d0166))) (q (q (w 0x109c37184030722 0x21841bf89610d62 0x6843ae889b0fca 0x67c3c1819b0f3a) (w 0x18e4320863f0252 0x1efc1c9817b0c86 0x4841f5800f0326 0x4a610783fe8167)) (q (w 0x2cc1fb83f902c9 0x190431f81210252 0x64c3df839302f6 0x67c3c1819b0f3a) (w 0x472059c0b5001e 0x183c327803501c2 0x2e12070c6af0d66 0x64c059811d86aa)))))) (q (q (q (q (q (w 0x472059c00f0336 0x476007819b0326 0x101c243894f1105 0x2d40cf87830243) (w 0x64c3df811d0166 0x10d4232415f801e 0x109c32980e10c1a 0x57c18e83ff041e)) (q (w 0x1d7444d87e510c2 0x1e0c0cd879d0342 0xfcc05a85d1033e 0x18e432089690166) (w 0xe4c08e817b0c86 0x38600781930f7e 0x218420f83dd0c9d 0x18fc3ce800f1136))) (q (q (w 0x57e1c9817b0c82 0x1abc0af8129084d 0x1a9432886a30c1a 0x1e0c0cd81a10eba) (w 0xfcc05a85d1033e 0x1efc1c9811d0166 0x21ca094c00f0326 0x4a40708041065a)) (q (w 0x2cc1e2800f0342 0x2d40cf87830242 0x2cc0c987bf023a 0xfd43324041801e) (w 0x38600788c48167 0x1eda08ec21b0a75 0x44e089847110f6 0x2372090ca910c09)))) (q (q (q (w 0x24dc2fa41298536 0x58614d892302bf 0x59623889491619 0x17d4095893702fd) (w 0x86e2ac823e841f 0x27c45f682331699 0x17fc11a85428467 0x8fe0bb853c846b)) (q (w 0xc761f2821d0a8d 0x2d32196c17702f5 0x2ec2ff425984b2 0x8644948331117a) (w 0x9540e082d915a6 0x23ec31388a7110a 0x181426680f70cda 0x1fa444e88630ea6))) (q (q (w 0x82c0ba87c1010e 0x14e205dc53109c2 0x17fc23c8549079e 0xcc419b81c3038e) (w 0x123418c831b04aa 0x19043228935141e 0x66c3cf812b02f6 0x1f04043889d10c6)) (q (w 0xd6400a820b02ea 0x22ea10cc357104a 0x182430388b50012 0xdfc10c88bc86ff) (w 0x541ab88250176 0x68453940bb86b2 0x2ad210cc405116a 0x8641a083918aae))))) (q (q (q (q (w 0x1e1205dc0bb115e 0xdfc3a980eb033e 0x5d43e080bb117a 0xd6400a8357104a) (w 0x1d40ce875e8177 0x4ac491817b0f0a 0x209441e81750f82 0x214c1ac801506ae)) (q (w 0x214c4c0860511f6 0x160460388ae8433 0x6fc48f826d169a 0x18ac23c864b00f6) (w 0x71c5d78319066e 0xb7c14881c90386 0xd0445d82f705ba 0x543f4889d10c6))) (q (q (w 0x24d409580eb06b2 0x190c3108641141e 0x1f040cf87851246 0x1e7c1ab882502ea) (w 0x27ec52243938336 0x8f448a8201115e 0x6843af807504ee 0x19142468359002a)) (q (w 0x1f040cf87851246 0x1e7c1ab882502ea 0x22d430588bb0336 0x8641bf88bd0726) (w 0x20f442980bb10ea 0x3ac01040bb86aa 0x8661e88b4c82eb 0x10321bfc075123d)))) (q (q (q (w 0x1d443f4393810e 0x9e613c83ac879f 0x1f12071c4d301c5 0xf4642087a3019e) (w 0x5ea1eec35d1055 0x28fa000c13d0002 0x16f45ea43e5878a 0x3bc23842ff85fe)) (q (w 0x6be06b81ae87d7 0x22021f9c6c11061 0x182c34c415f82be 0x181c3f943f795f6) (w 0x4ac1bf43f98d32 0x100e303887687ff 0xe8c225810708f9 0x21340718852880f))) (q (q (w 0xe1a071c00f109e 0x774569441b9346 0x22e0458982883b 0x3a213c5b90b3d) (w 0xe142e340338066 0xf9e4c583e68857 0x11aa216c30b1839 0xccc06f4435897a)) (q (w 0x22e002808a81bf 0x44a08ac37b0229 0x3c36a411388ce 0x116e305895488a3) (w 0x37a232c00f12c5 0x181c1a840df85de 0x1ae243806a86a3 0x2002235c00f11bd)))))))) (q (q (q (q (q (q (w 0x3c1554493801e 0x105c1c484728557 0x2c745b789728933 0x12b60388972894f) (w 0x12d2267c339148d 0x2d227ecab51746 0x4ac41f40b58ef2 0x5b45c2860b0f42)) (q (w 0x1d84305875c8a0b 0x1d8c30387608a3b 0x149e072817c8a4b 0x21022adc3490975) (w 0x1e722b0c83f0c0e 0x20fa2b3c7a10c16 0x1e722b8c83b0c16 0x15f22bac7a30c12))) (q (q (w 0x23642ac858116fe 0x1dec075881a8afb 0x171e17b88928b37 0x17864838c1502f5) (w 0xc822f3c0eb09e1 0x90434a43218afa 0x1dc11f45f797f2 0x212442287511056)) (q (w 0x18363d78077801e 0x18b63df808710e5 0x11b213cc27b04f1 0x13142a3462f871e) (w 0x12140f246318a82 0x52c0a489388c6b 0x207c07b87ba8297 0x191e214846e8c7b)))) (q (q (q (w 0x8de31885bd046d 0x11b42218ba50c79 0x110e2368add08de 0xd3a236c3fb0985) (w 0x1eb2261c7b50156 0xa6c434463d86aa 0x134458588d28ca3 0x234c355840c8ca7)) (q (w 0x4b42fd87908ceb 0x2842096c69b1066 0x82c0e645fb8aca 0x282c4fb8b5a8d2b) (w 0x2fba34cc70d126a 0x9dc45b427b84f6 0x211426587728d37 0xe241ba8c2a8997))) (q (q (w 0x1aa635588d28d47 0x13ca357c0330ae9 0xd5c3c944f3906e 0x297a358c2f70f1e) (w 0x1ac43b246b3800e 0x82403f84cc8d63 0x3ce0798b808d7f 0x1b0e0f981eb09e9)) (q (w 0x86a11ac55f0469 0x5dc067421b870a 0x1b2e26d80d882ef 0x29fa366c5630bfd) (w 0x17ec281899f0976 0xe1c1cf851b157a 0x2e9c41044bb8d9a 0x17ee10589008a37))))) (q (q (q (q (w 0x181235ec3b30d79 0x40449c46cd801e 0x14042a240fd81fa 0x1406356840c8203) (w 0x9b4519816b0b05 0x1084428893d1062 0x52450d416b801e 0x1b3e4228655089a)) (q (w 0x19d60078b9d0ce9 0x24e40a5844d0965 0xea044c08d0112 0x1c4044867516de) (w 0xee1e286cf080a 0x113404b836115b5 0x136c4f5803b096e 0xec57186748077))) (q (q (w 0xee36780710312 0x111c402814b16b1 0x5ac3a8403b8076 0xff424386348113) (w 0x8041e1810107d2 0x3c03884cd127a 0xa45cd884d000a 0xec046809d002a)) (q (w 0x25e33d802b013e 0x25c42380890cf5 0x2740468655002a 0x2e6c426800700e2) (w 0x84a044c0290056 0x1b1409e808d8cbe 0x24f40c182250276 0x4f41ee4097899a)))) (q (q (q (w 0x210c04b817f1026 0x3c30288fb0fa2 0xd7411f882a813b 0x27407b81019026) (w 0x1ebc03885310026 0x213400a88470112 0x3c014802b1736 0xfcc239409d9092)) (q (w 0x1aa4206841f078e 0x30ac1b1881301ee 0x23c0508751108a 0x3c0388847013a) (w 0x2e6c00987d11096 0x2243d780290056 0xd7c03b409d9092 0x2243d7808f0142))) (q (q (w 0x3c0758096811f 0x1dcc42487d11086 0x1c404780150202 0x2134009800f0a62) (w 0x122442480890f5e 0xa40158b9b013a 0x23c01589b8811f 0x2762238804812f)) (q (w 0x12dc050c3c50ce9 0x18ba080c09d00e2 0x12ba0b5c00f07e6 0x4943718189878a) (w 0x1c40b584290202 0x27442387af109a 0x22404b88451856 0xac5cd808f013a)))))) (q (q (q (q (q (w 0x16461640298052 0x211403886748057 0xac25b83c51436 0x51449c402b8052) (w 0x119c014802b089a 0x17425a402b89d6 0x12dc050884480bb 0x17449c844d1436)) (q (w 0x13ac233802900e2 0x20ac007817680bb 0x53c3c987af00e2 0xac02e80591272) (w 0x482015c03b0052 0x25ac14780f70382 0x1f6450d85a51026 0x27ac49c844d0d96))) (q (q (w 0x119c015884d09b6 0xec3d78029001e 0x24e43658b588057 0x211c01484db13d6) (w 0x2d64423403b8056 0x23ac1d7405d8056 0x17402c893901a2 0xac42384470052)) (q (w 0x193442840298076 0xee2848b868057 0xe1a02cc9e91091 0x113a02ec7c71776) (w 0x213c26e88490556 0x2a641c383d707aa 0x1ebc048839d1356 0xd8c00a835706ca)))) (q (q (q (w 0x8ec15888488113 0x1374209828f0556 0x1ebc007884f1796 0xd5c1ae882b06ca) (w 0x82047c363002a 0x67404bc77301da 0x22404789e91092 0x1ebc0488847001e)) (q (w 0xd5c1ae882b06ca 0x1ebc00780968113 0x23e1ab8849033a 0x2f2c10586831099) (w 0x27a425a884f078a 0x211c007880b011e 0x5441583650122 0xd74044885306c6))) (q (q (w 0xd5c49c819906ae 0x23e2838b388113 0xf0c54c83c51369 0x1234502891504da) (w 0x3c427820b11a6 0x5403a835d1056 0xd943d7875106c6 0x8fc424409186ae)) (q (w 0xd74415800f07c2 0xd943d7875100ea 0xd5c1b180150122 0xd5c49c80891532) (w 0x1d7403a87be8113 0x9e01389c28123 0x22204bc3d715b5 0x11ba04ec005000e))))) (q (q (q (w 0x121c04e40a194f6 0x4061ab86cc813b 0x10e2087c10f087d 0x10a4308412188aa) (w 0x5ae15b857e828b 0x1b220bbc19f0f25 0x5de3d081770d62 0x24544808593177d)) (q (w 0x13340df42b18416 0x18ac0da864b0b26 0x2e64158827104ea 0x2f1457a42b18416) (w 0x73c2fe8b0309ba 0x291424885b913c2 0xe763fa861e86bf 0x7041008ad31601))) (q (w 0x29e423d8a18875f 0x2a1453f8b72878f 0x160412d822087bb 0x2f741eb85590022) (w 0x96e07588cc8023 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,1338782651207984607975840436797446),(4,16712081522),(6,616567590146571189319584022696),(7,1572993),(8,8892389103253648261258),(10,1425454),(16,576510784042164246),(17,777502515631795554164232568879),(18,1058472916629209118),(19,13892771975),(20,1094503916765708431),(21,1080969471806308455),(23,11437499272096353927190),(24,8892398125847945208020),(25,16712081537),(27,3122240454699491197496891871067355355661123601),(28,1531950),(29,886401642377635721902182293551),(30,475425196925401661345327464598),(31,12886204444),(32,16107184240),(39,126033247002113479417102347),(40,14362820694),(41,4665414777546453007189362027659311),(42,12886155292),(43,131953140301878),(44,1058459724771606618),(45,76171477306278366437531848),(46,133606435250380),(47,1094495120404078731),(52,10552519497145680912406),(53,139103993290967),(54,864791194214522903),(55,12885131280),(59,8043708263226202521631),(68,963884131992879242),(69,932353986195079307),(70,14905446625006609326090),(71,1612416773058781282),(72,8855148803294063091727),(73,113813010768017),(74,8744743091962502176790),(75,71032730763038616022532234),(77,932357835693703258),(78,136903090692231),(80,235851083300886),(81,1914056233065988110),(83,34758794281953104282984462),(84,1581102),(85,963870386419859479),(89,307042983687451524422865059874),(90,1117024658647949391),(91,1302574),(93,16241926258),(96,1288055334031802385),(102,127242468005662085500534803),(103,1288061931101593614),(105,98416425255046),(108,133605830647955),(111,126034796605192810220724249),(112,3408064),(113,8929278100444950724658),(121,11437373171306787553299),(125,1094503367010066638),(126,968379483269816458),(127,287236849716500806075570118703),(128,3539127),(129,1771099123350428106766),(132,1053968769527734371),(134,7302553858654636807934968194465862),(135,968389382498607239),(136,963857191877664907),(137,103371201177208933120139334),(138,2028471242300489109506482273075206),(139,1771099123350428106769),(141,8523382168583599734931),(142,576519582752784426),(144,12470512455318239862802),(148,4722884429266077171738),(150,8043618172539943247899),(162,13651540942794041221170),(163,157785757728790),(165,986393882181984390),(166,1540278906819698713),(168,129207314407563),(170,16624574910307145563291670),(171,8965694149300729634845),(175,4611951758295274070038),(176,37783174879836731571675161),(178,34759827362673827502284822),(179,136905372786861),(180,1932092074401251350),(181,4505254168113135039341533031769144145050140706),(184,14362787926),(185,108208195993507317894889510),(186,4722776342875020189721),(187,1116978477884399644),(188,157232243359766),(189,157232243359758),(190,157232243326990),(191,1288046537603203086),(193,576477796478664718),(195,381150314447247452924791416790467154681866),(196,14698561611),(202,576524531696025650),(209,1532033),(214,91819019944070),(215,806238351946498182),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,4722852930459380867114),(223,194621209362531),(230,576493741612023834),(231,139104597401805),(232,10847144907794660253702),(233,10847144912192706764806),(234,1121523314097250473),(236,4722884455657577693222),(237,3506368),(240,819750800968704134),(241,51509613241051774149857492653679403030),(242,1117025214578606280),(246,11585118278274758623261),(251,1080977170870960158),(253,50180385245266858240042181398203031566),(255,128103306305670),(263,37781108803954885181751310),(264,1121529913448865973),(265,10994736881380184383498),(266,8966203117640938758375),(267,1085496717980688557),(268,139104396075177),(269,9187564045424532250829),(271,9298244509316563935374),(272,837765199746654346),(276,563013732679901244),(280,128452353101016640017219596),(281,9335137998015013798062),(282,139103993348269),(283,9187573052624592257192),(285,4722848400468722704410),(286,11142342353119804121105),(287,576510784042164238),(300,1139543212647899307),(301,10551947470167238500377),(302,1135012667334762611),(309,792729752825872427),(316,1085466478256726191),(317,9335137998015349252265),(322,12886188048),(326,1080963428250927248),(335,9297843626821280489496),(336,11289920813158069854226),(337,282270278373146871828672757766),(339,1035952723563503758),(341,601696894284350849942334857247),(343,65894353330339971014918343),(344,18180337976085584042765346105809986261731377621192816791379986),(345,1089971177462849682),(349,4722884447410435317786),(352,8671010166567827783815),(353,34759827313132582266462237),(355,1103515514066919603),(356,134702188298408),(357,9335137963375833579550),(358,9298276039463032791218),(359,571983915489858026226276548746),(360,9187564043226314096814),(369,12765664862997775466522),(371,9150638968851158327395),(374,93700311349817185785012246),(381,247605237042488134778759692312),(382,297135834677144667480610062360),(383,9187573055923462529205),(385,1135043456143466526),(386,111829881547431942942285874),(387,9187577560622870315190),(388,1116998273120706712),(393,7505387856700126030729720984199195),(398,1058470171138973835),(400,76473450479738995181469876),(401,139103993176252),(402,12886204462),(403,7600878300365559554063),(404,1427393350175690777636576004053539818154704914),(405,120410953343179),(406,70370824765454),(410,4722848401019082522671),(415,132503030800430),(416,139104932995265),(419,15053052125886106165314),(422,139104597057693),(423,576517382991372310),(424,563016481593196636),(431,9335174031209542631617),(439,1139545409590984885),(441,963853886832238615),(442,74962367014719950362837190),(447,1771099123350428139537),(449,1302657),(453,1292583126337929242),(454,10551947485560401289245),(456,1139547061408899307),(457,12322780866295170981919),(458,12027664488512367419398),(459,12027736550504451858438),(462,139104395911361),(464,1116998272919207993),(466,138555110064257),(469,136905372819687),(470,98968060395688),(471,8671010170416453214247),(472,126458200121478),(478,76171477315281166639202503),(480,27506272499037494252396573),(481,1080969473349263407),(483,40379986168199147558125788063388024966),(486,1080947478754426897),(487,1771099121151404851217),(488,86447494099215538185011214),(489,12175256455500821782538),(492,684626315781464088),(494,9187564043223227007144),(498,13356357008817132494946),(499,120410617774219),(501,1540278906014588953),(503,16711844044),(507,9150666023438097121409),(508,9298276004824792498305),(511,17833426938439130755080209),(512,626472622208528154501192302766),(513,1117005965943611470),(515,8966158069548157690003),(517,136355549028477),(519,864793390217551915),(521,133605831123122),(525,132505379897520),(526,1040455772226838663),(530,14942371661443848749073),(531,1139547611231699154),(533,1139544312495554773),(534,72544182901655031775617067),(538,37782879876059936313393181),(539,12470404365078758055954),(540,12470512451469814947858),(542,14020088512500852293692),(545,103371644007166290231484498),(551,8966135553199758000274),(552,9150449851754151821334),(553,1089990971020664967),(557,66528037625912),(560,1540294300586926102),(562,8929278100444950347814),(564,1080950781651836958),(565,927847088032825366),(566,269901155141203033518137425948),(567,188022327492630),(568,188022327394326),(569,1540278906820018198),(572,2028404386284037923462673126735878),(576,16711868620),(577,14430077081),(581,1121523315976560841),(582,3481903),(585,69520835551190740497719338),(586,16711778457),(588,12618505269611363713046),(590,1089991520709935306),(594,1558296054712647754),(595,8523413693780991590574),(596,1558296054712582170),(597,1558295504352788506),(598,127008023109647),(605,76473524293739636361691324),(609,529893348768790968095509962782),(610,130304208887976),(611,12765628834750780792858),(612,129207046365387),(613,86445797025779051504459807),(614,4722830383870988599310),(615,114852675792886373519155245),(618,194620672491619),(619,194621209395299),(620,1288077325875011610),(622,15705358563),(623,16242229475),(624,16242262243),(627,747786512751789650465547075598),(632,1734183115005848895502),(633,59485062437019639940397353020015870024),(635,1139544311555612853),(638,9335169527060226564250),(640,1932087675817869326),(642,74962256091017690671734811),(650,2535600816102142132265419658395682),(651,13282196226605859799080),(653,8634112154473641828406),(654,1117024658647949328),(655,1288072926217846801),(658,1135043455203942416),(659,157240296464398),(660,1085484072120484009),(661,927828394320977935),(662,37782879876059934434238478),(665,63145347830456800377835441619514777626),(670,1288079525166702606),(680,123615100291544634567647238),(682,13429788193594314162220),(685,139104529948853),(688,1135043458022514746),(691,1117024659453255708),(692,1117025214511374543),(693,1135039612953886924),(694,9298240006267967193133),(696,1117024661466521658),(698,1135039057962737692),(702,1085496717980836020),(703,549957784193497929607120731413282958934050),(706,1139547611231748280),(713,122406174417886809864421391),(717,8043600154838469697559),(730,262474119626695491017844785186),(731,13724936103172250435636),(739,576527280541982745),(740,1288077325875011598),(741,9335169527061300125869),(742,1139547061408858324),(748,9335147005214604058805),(751,8633913996085943459883),(752,10552519497145680912398),(755,16624464202816157001129998),(758,29922832695026112912244742),(762,11585118260681968443421),(763,139104933011629),(765,91277847448039477437923375),(769,8855491084563197567006),(770,3539072),(774,8043708263226202636432),(775,14351864145614343323654),(776,13651153631026661179442),(777,14499438098204019736582),(778,14647012050793696149510),(779,127242025229758921382625287),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,1761484),(784,3449143),(785,2332704912893443004169322554933273),(786,3514655),(787,3547451),(788,1035948325181448397),(789,14315123789751604543522),(790,8855364983772758269967),(792,1058470170803470504),(793,114852675792881974466011165),(794,1117025214578606295),(795,14794739135668052885538),(796,3449113),(797,3514649),(798,106113475756062),(799,3416349),(803,188030649032726),(804,3514715),(805,3187043),(806,66528239034471),(807,14647165200672710262850),(808,37783396492986988307603485),(809,1022387491137445958),(813,70376865202232),(814,3318099),(816,14942313105852063088706),(817,76473598089726430331855014),(818,307042983687456028022492430370),(820,109412398870107956041179215),(822,3547439),(823,981871590654828571),(824,1135039612953657449),(827,14698496147),(831,3547447),(832,927847636714528798),(834,16980475965),(835,950361788171845811),(836,921139219441970303187357696050),(838,13208332681418425950255),(840,1035926881885814886),(841,3039519),(842,4722848401019082498074),(843,1080944184179867760),(844,1032518461565258786913173037082),(845,9150665990444492906513),(846,8855148803289835233310),(849,5030639293108927070428496643227719),(851,576508585757302815),(853,3481935),(854,3514703),(855,1135044005765062684),(857,8966153565948462940307),(858,136904634491087),(859,3383424),(861,16980541633),(862,13208413754460270772297),(863,38689426612764127604891659),(864,3449175),(865,1612345298024603689),(866,122407096840658888262115334),(868,68727597850680),(869,1094503917570711699),(873,1139547611231568050),(879,129758144356491),(880,139104530301141),(881,2914918868503522131982),(889,2066283055127776673814),(895,1010267275345448851108805279782),(898,1292565532004139034),(899,139104932561077),(900,2454431560583041301546289728946210),(901,11142315338119445266446),(902,3416435),(903,4125806661722910743014263376384913609589063714),(908,9335174031210683621558),(909,129208120172751),(911,1117024662808698958),(912,1094503917638443206),(913,1053962173465329862),(914,1117024664687747178),(916,9003105606939157643476),(919,9335169526511208865992),(920,1117024659587473438),(923,563016481593065532),(924,11437373169657520209951),(925,70370824765462),(927,1139544862251368652),(928,100067437764751),(930,594267439737468380210417491995),(931,139104396075201),(932,13892698187),(933,132506990272655),(937,576504186167091222),(938,1117024664419311718),(966,16309305557),(970,10551947481162623344671),(972,708171223601909578370112487526),(979,9298276039463032750258),(996,136905372827879),(998,819735405792378934),(999,837768498281513018),(1001,14698586314),(1003,106115354804254),(1004,1094498968963309715),(1007,2066283061724846432270),(1011,7708172398800220013494626989596701),(1015,1139547061408465076),(1018,139104395829441),(1019,932356186829086859),(1022,8486322008206566809616),(1023,13356375013869389955087),(1025,1090001416650145997),(1030,1040455773166362759),(1031,76171292834334579537576138),(1047,8855473083357954695207),(1048,3440768),(1077,70370824732686),(1085,8043744286519219970071),(1086,188030850195478),(1087,1771099121151404851214),(1088,1288061931101593622),(1092,108202661326189092844003375),(1093,576491542320398358),(1094,4722911466257004249113),(1097,70376865300536),(1120,1819518574713471015),(1122,3408000),(1124,136905372278929),(1125,16175169729),(1126,1288079525166702614),(1127,3449209),(1128,3506304),(1129,3473536),(1130,3088695),(1131,13893189647),(1132,129207784546474),(1133,8966176092743230144716),(1137,3481959),(1138,73450914556265487358607560),(1139,851278747542053002),(1140,13208386729564038815782),(1143,127008023109834),(1144,576524531696156754),(1145,108202698242195238399959087),(1146,105562780868687),(1147,14698537099),(1148,129206509478030),(1149,3547423),(1150,8855274904080005603375),(1151,1288059732078313497),(1152,11142297321521979711530),(1153,5756032695184325312527),(1156,8707921672960638042284),(1157,2482463),(1158,13892698183),(1159,13892116495),(1160,132506923311277),(1161,9150666051479267508390),(1162,11142315338119512449038),(1163,91277847339953085911261201),(1164,34714767716475112885402438281566097306805923577890),(1166,576493741612089370),(1167,1771099123350428139534),(1169,10551803352778528759833),(1170,563012083009732650),(1171,12952387614),(1172,174245343079359018887799839951105105870879),(1173,106113475526672),(1174,492747810991224017340240771176099479879714),(1175,18136064199188363872485390),(1176,869251356622643230),(1177,576487143736950822),(1178,3416379),(1180,105562915291270),(1181,9298240006267967471818),(1182,4722830383871055749134),(1183,120410416455834),(1185,129207314784410),(1186,576504185093275665),(1187,94909679945351480543248443),(1189,1072128615400135867292757213198),(1192,4722884429816101527578),(1193,1292563883072307222),(1196,133605361361050),(1199,3416445),(1200,14315123807345938333762),(1202,1139547611231699122),(1203,1094504467595583658),(1204,3416411),(1207,36572035410387666129330190),(1208,104580717454789901032243226),(1209,127008023109774),(1210,1499182),(1211,76473450461713050054803600),(1213,139104395829424),(1214,31131869213123432016953358),(1215,1135039057694302232),(1217,7637843854910089724038),(1219,13651113095330338922551),(1223,13208413754460270542886),(1227,8633787858466026315806),(1234,139103993151661),(1238,13208954221050171277350),(1239,94905289007684416478355482),(1240,3449203),(1244,129207314800838),(1247,6715398548333900587023),(1248,391851654179446810),(1251,1288077324264357913),(1253,2170465435547780508135207559380998),(1255,9298275992726473170974),(1257,16175136877),(1258,571996609764141094017264181270),(1259,864776898751209531),(1260,98967590625448),(1261,9150639005139001606187),(1262,1080983771161952346),(1264,76473745663672971553325268),(1265,3121467),(1266,129207784136843),(1268,129207314800782),(1272,1139543212648317098),(1274,16980541501),(1275,16979501117),(1276,139104597450987),(1280,16980082805),(1282,3481963),(1284,16980476085),(1285,11585073225236054728730),(1287,3416427),(1289,16175136817),(1290,1062978719373934731),(1291,9298086821201158496334),(1292,8966135548799832473746),(1294,16175136961),(1296,118211393192086),(1297,14697521179),(1298,1099011915513651410),(1300,1292566082363932698),(1301,129755258519676),(1302,105565733748845),(1303,1053962723422486732),(1305,3449191),(1306,131954281414735),(1308,3209985700644520189966),(1309,131954281537615),(1310,9335137998015349399721),(1311,13356005721448725102666),(1312,136905372786864),(1313,1671321),(1314,2040012),(1317,1040449725517127830),(1318,7637843854910693818512),(1319,1139539913509396685),(1320,1139539913509298381),(1321,132506654679185),(1322,94904624852840169098043423),(1323,129207314800775),(1324,886441239347285044121161228386),(1326,1085494518957400233),(1328,9335174029561348849864),(1333,1094498968963571890),(1334,14698561563),(1335,73450582456316567458594962),(1338,139104396075189),(1340,8523413684433464967302),(1341,3514711),(1342,98967926169768),(1343,124806650757288),(1346,98967590600871),(1347,8707921672962785788108),(1349,139104396083373),(1355,6420178590514285723782),(1358,130306021105806),(1359,9298276039463033012434),(1362,8634098644228005576842),(1363,119861130453138),(1364,1121523315976364201),(1365,1121529913046130869),(1366,129207314825421),(1367,9150404784419448447030),(1368,13872496542763753201720),(1369,1040455772629491847),(1370,139104865894636),(1371,76473745663680668939780263),(1372,1099011914909573335),(1373,1121529911972389045),(1374,1085494518957662409),(1375,132506721984657),(1376,76171477315286115515269330),(1377,1094504467595583690),(1378,1139544311555875029),(1379,1139544311555596466),(1381,132506654736553),(1382,1085496717980950733),(1383,1040449725516931207),(1384,13318999609771288756258),(1385,127008761258150),(1386,127007485845639),(1387,132506654875817),(1388,1090000317138518221),(1389,8670987639222433071242),(1390,8486430102296889712670),(1391,1135039612953878729),(1392,117570471193471488694116358),(1393,14698102859),(1394,111838699131638170830815314),(1395,1139547061408899277),(1396,8560329705972183711912),(1398,1085496717980852429),(1399,1044962122311319758),(1400,1139547610493149365),(1401,139104932552885),(1404,1612416766616059942),(1407,1040455773166624934),(1409,16980541613),(1412,130306826453197),(1414,11437499272096421175318),(1416,129206509478086),(1419,1044962122311327951),(1421,851275998628765834),(1424,1000289707586574404256400736290),(1425,1089991520709894349),(1426,13651153627726985224245),(1427,9335169527061300281544),(1428,129207784562827),(1429,1121521114201645228),(1432,13208413748962376736809),(1434,1139543212648046761),(1435,1121523315976298665),(1437,13893156879),(1438,127006881923177),(1440,129206509101195),(1442,1135039612953886923),(1443,9187564043225576104141),(1444,139104396075212),(1445,10551947485560669921311),(1446,139104396075184),(1447,10551947470166701629457),(1448,1040455772629557383),(1449,1044962120431968425),(1450,1040449725315375251),(1451,1117024664487215302),(1452,133605361377434),(1453,111829918476942290041921591),(1454,1121530463137489065),(1455,1067471323348459725),(1457,129204025663563),(1460,11437499272096421175334),(1461,118211661652110),(1464,11437373169657520111647),(1465,1121528813870399654),(1466,11585118260682304167978),(1467,1139547611097522381),(1469,13651113095330943262770),(1475,108203104088588605979025455),(1477,13577348635934797389872),(1478,927847086958174223),(1480,810742502202261534),(1482,105565197271208),(1483,113262583742577),(1485,1094503917571063974),(1487,1094503917638443174),(1488,133606435152087),(1493,1117027412125221016),(1494,1085496717980590253),(1495,247607957310063223079140941863),(1499,13355929156955920621615),(1500,12282216478),(1501,133606435250377),(1502,1058470171944280203),(1505,129207314800655),(1508,133605361148051),(1509,127007485730951),(1510,8966099522201434030248),(1511,1914089222441812010),(1512,129207314800787),(1513,2454416691398852932159992309563398),(1514,1121530463808970936),(1515,6369300612288459074867893543829551),(1517,8855491099955487432747),(1520,136905372786797),(1522,117570471175457090184601610),(1523,6862837345655286128655),(1526,76473450479738993033724076),(1528,1139539912569716924),(1530,113812742463655),(1531,72846414748459278966317232),(1532,139104933011644),(1533,960671695881713977011655163933),(1534,1022435325195247754),(1535,9150666051479267893455),(1536,8670987648569691291822),(1537,1612416773058781222),(1538,891425031574052344718489354278),(1540,11437526291494759424041),(1541,9298212957725321977899),(1542,6288294709540321106910483858055195),(1543,59822521789457141373682874577469112358),(1548,1040455771018895529),(1549,8670987639219748421766),(1551,133605361377482),(1552,2312459644815663563120083932143647),(1554,9335169526511208923336),(1555,74962367019223544285446278),(1556,74962293200719308108980422),(1557,1035945575865385031),(1559,136903896195275),(1573,139104396034263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc22581051495 0x2664b9809f0132 0x3ac47f82f712a5 0xfa613b8116813f) (w 0x191424681fb07fd 0x28143ff41fb819e 0x12aa1f9c8d310d6 0x192409b873b018a)) (q (w 0x2ec429413791a2 0x103617b82de8177 0x1cba20fc1fd16a5 0x17a42c8443f8702) (w 0x12ae09987928897 0x1652189c3c50625 0x183c32782970862 0x155433286fb0dfa))) (q (q (w 0x6c11681f10ae6 0x95449983b5008e 0x238c302866d11d2 0xfd4462870d11a6) (w 0x193214bc4d3023a 0x1e1c2c38b27053e 0x178c3298a9e853f 0x1b7c1338b1a8863)) (q (w 0x15742ff89a50a8a 0xa7c05d84310f12 0xe2423a877f0a12 0xf5c58888ef082a) (w 0x182c23f861f090a 0x99e3bb84870f0e 0x169c2cf8b5f0bf1 0x1e0c26e861f0c9a)))) (q (q (q (w 0x121c3c387771896 0x91c4ba429f8efe 0xecc0d0898f0742 0x6d421286610e86) (w 0xafc2d981ef044a 0x193422d857b0a72 0x1dd43b485090a96 0x1adc38183f10efa)) (q (w 0x181c4698a0511c6 0xf1424387870f02 0x7943c141ef8c3e 0x121424383fd03de) (w 0xa7c3c4877f0c3e 0x1ddc1de841083df 0x121c14f84dd08fe 0x1af427941ef83de))) (q (q (w 0x193446985ab11c6 0x119c3be860b0a12 0x121c3c3861f07e2 0x89c38442478176) (w 0x174c2f78537057a 0x115438e872b140a 0xd4447886b711a6 0x15242d486070d92)) (q (w 0x1da439781e50f12 0x134c3c383f10eea 0x91c3c141e58efe 0x7bc05d84d303ca) (w 0x187c24384850efe 0xd944c141e58f02 0x2fdc3a0825f0172 0x13842298bff15fe))))) (q (q (q (q (w 0x25cc1d184870b0e 0x1ddc0f288ef07aa 0xdc43b941ef8c3e 0x23bc1ea8bf7048f) (w 0x97e30f877703ca 0x17e42cb85271495 0x26451f87670f12 0x97c3c18b5709a2)) (q (w 0x181446988fb140a 0xf141d18781090e 0x23bc4b9807107fa 0x2ec30f877703ca) (w 0xdac5fb409983de 0x182c3c487830bfe 0x2643c3800f0c0e 0x79447783d507fa))) (q (q (w 0x2663bb84870c3e 0x2642b482670f05 0xf6204cc4870eee 0x79604c87730342) (w 0x7943c185590c69 0x16020f2c61f090e 0x7be30f8559048e 0x91e3b983550ee1)) (q (w 0x18ac217864b15c9 0x97e2d4822f0a2a 0x19840da8339048d 0xaf412f83510972) (w 0x26c43be87750ed2 0x144c0f9860b1062 0x1454330816a848f 0x17c42f784b90aa6)))) (q (q (q (w 0x1df43ba8769048e 0x26c435b872b0b52 0x144c0f9860b1062 0x163c2688b5682d7) (w 0x1dec556842908ea 0x1c744d885d302d6 0x16a436486b71062 0x14c430f83f10176)) (q (w 0x1e1c30581e509d6 0x5ae0f78783090e 0x5ac1ba84751581 0x11fc24284870bc6) (w 0x1dca0b5c1ef03ca 0xf7c18f822106b2 0x136c2a08967046a 0x1e24593855d0bfe))) (q (q (w 0x121c0f2847f02d6 0x1dca0b5c4850c3e 0x111c4a341e586aa 0x141c4e9878283df) (w 0x91e2e982290bde 0x16a40f7c1ef0175 0x121c3c382470b4e 0x1c7430286270ee2)) (q (w 0x1e040f286b70e56 0x66c3b9424782d6 0x1dc4123833b0eca 0x2d6427e424783ca) (w 0xff460f425f890e 0x4a419880bb0bfe 0x1dbc3b6820b0d2a 0x4943b9835706b2)))))) (q (q (q (q (q (w 0x187c123878904be 0x5ac0f287710f02 0x1e243fa8782848f 0x91c00786070c16) (w 0x91e24387870c3e 0x1d0c04c87f50799 0x97e3b9861f0342 0x1d9c3b680790a59)) (q (w 0x64c1ac87430eca 0x2643b981a10336 0x91c3bd816b0f02 0x1cda03cc25f0f12) (w 0x16a411440998676 0x91e269866882d7 0x97e304833b1239 0x99e26d8acd11b5))) (q (q (w 0x2ea14fcb9b0175 0x82c494435197f2 0xa4414c82b086d7 0xdac3368a050536) (w 0x2ea148c60511a6 0x288c0ca42b194d6 0x1d5a1dec29b0252 0xf363db888f07d2)) (q (w 0x2084408820b07fd 0xf6600a878f0e9a 0x1cec435812b17cd 0x1e021efc86b1206) (w 0x6843ad43e9833e 0x78c04f43f180ea 0xd420f1c12b05ee 0x7242e88c0b0e1e)))) (q (q (q (w 0x24d418b83310e1a 0x2b84126817f0c82 0x69c10181c30c56 0x217c44c8baf038e) (w 0x5418585df0416 0x22218c00f06ae 0x18242f28bdb0b22 0x24d438683170862)) (q (w 0x2b8426a817f0c82 0x69c30e862b0dba 0x71c0e1824d0406 0x217c44c8baf0392) (w 0x5418585df0416 0x22b2004c00f06ae 0x18840f1417f8066 0x1ef449180eb0c86))) (q (q (w 0x20840cd81930f36 0x217c44c800f06ae 0x20e40bf89db07d2 0x3c1aa8245001e) (w 0x1f7c177800882ff 0xfc407581fb10fe 0x1e6c3ad842d0f7a 0x66c0d081930f02)) (q (w 0xd5c4108245033e 0xd5441c885f1132 0x3c0bf856f0e4a 0x5fe20188788013) (w 0x78e3b186090eb9 0x71c14e82931395 0xfa616f82dd0386 0xd5c41486091045))))) (q (q (q (q (w 0x18240204403801e 0x226c30488a08083 0x1f1430487be885b 0x79607581e48863) (w 0x22e4455827712f9 0x209a020c04100ea 0x3c1ab88230c16 0x58c22a842488a7)) (q (w 0x37409380cd067a 0x6d431b89cb0d1e 0x82c0d387df05de 0x70c3218609040a) (w 0x190431f887f038e 0x33603a80eb02fa 0x33416a81871489 0x5f443f86430c72))) (q (q (w 0x23f43d680eb00ea 0x64c3b887910e9e 0x15c40cf819b0342 0x177c41a882d17b6) (w 0x69c00783570346 0x336004820d0416 0x158c2df85290f9d 0x156c2ff85fd0aca)) (q (w 0xfa405d837106da 0xbdc0be86430c42 0x1d3c4ed856100ea 0x67c0d080330ee2) (w 0x9140078835105a 0x33606680090416 0x3763c486070f0d 0x332093c00f033e)))) (q (q (q (w 0x2042066c00f06aa 0x58e00783570346 0x3ac0d1819f0ee1 0x82c0b1800f019a) (w 0x64c31e40cd8012 0x334004820b001e 0x20a430388268013 0x149408b80eb019b)) (q (w 0x64c01981270606 0x1e20b1c00f06ae 0xb740b8818781d6 0x94433386210e72) (w 0xb56007835700ea 0x6842b383ff0a39 0x22da19ec00f0336 0x9dc03a878312de))) (q (q (w 0x68419e85050a3a 0x1cc4229819f0336 0x3c1ad83550ae2 0x4b438285e087d3) (w 0x9dc3ef878287ff 0x33216ac2d500ea 0x149409380750fbe 0x6840c983570606)) (q (w 0xb540f14425801e 0x109401984030862 0x3c0cf81930342 0x87c02d841485ab) (w 0xc0c043817f00b7 0x78a0bfc0710066 0x3c21880750342 0x1d40d08524843f))))))) (q (q (q (q (q (q (w 0x87c0bf8a410606 0x684007417f801e 0x23f410788b8843f 0x2aa107c10304ee) (w 0x78c10780eb00f2 0x67c0cd81a10d5e 0x100c1d2800f06ae 0x83c0f144678862)) (q (w 0x3c1ab80cc841f 0x72403a85e6819b 0x64c06685250606 0x12160078033024e) (w 0x12be45586071151 0x1d409580eb125d 0x49c0c987a30606 0x12de066800f0336))) (q (q (w 0x1d40958a29019d 0x228449688b28973 0x15845eb829b0c0e 0x13ce0d480cd0012) (w 0x19427980b3009d 0xb5423c830f0572 0x228443384b70f46 0x283c5eb860705ee)) (q (w 0x6940e38641126a 0x9cc07584f102fa 0x3342b0830304de 0x49c0b18525090a) (w 0x240cd81a10066 0xd6c0bf83550ade 0x169405d404f801e 0x9b4144816280cb)))) (q (q (q (w 0x13e004800f009e 0x3a093ca1d001d 0x2eac35d417f873a 0x49c0cf83bf02fe) (w 0x13e007804f0682 0x199207dc0fb0175 0x18645db853b0792 0xa640e481c7037e)) (q (w 0x23f414d83fe824f 0x13c004812d123e 0x2d605a871e82ff 0xf4406786091075) (w 0x64c0cd84310aea 0x79431282d5801e 0x2412a84f10cd6 0x64c02784310806))) (q (q (w 0x163403241e5801e 0x20ba1cec42909a2 0x95412887fd04ee 0x13c004800f06ae) (w 0x147425c873084a3 0x2400781a10326 0x1d421843bf809e 0xd2438343c983c6)) (q (w 0xf3434c864087a3 0x13c004812d00d2 0x29140d0819b012a 0xd545fc80bb0bfe) (w 0xd6c24380ab02e2 0x1a624d800f06ae 0x6843a788fd022d 0x126c24380ab00d2))))) (q (q (q (q (w 0xd6c027800906ae 0x552034c00f06aa 0x1eec34e84ff0382 0x1eb414d80ff0342) (w 0x121c2ee80690156 0x17f42a485a70936 0x2fe405d84e10bfe 0x3c1ab835506b6)) (q (w 0x5fa034c04f0012 0x121c0d088030336 0x17f424b85c5070e 0xd545fc80bb0bfe) (w 0x1a41ad87bd07e2 0xd541ec4069801e 0x208c3a6827702b2 0x9140078357009e))) (q (q (w 0x3fc0cd878e81ff 0x1a400783570342 0x4b61ad87aa81ff 0x3c1ab806901fe) (w 0xcf2034c00f06da 0x1cc40d185710012 0x1a4027800f06b6 0x94448580c081ff)) (q (w 0xc3c0d0851d00ea 0x15c400484eb07d2 0x3c1ad87310346 0x14da0aac069009e) (w 0x192c0df853b0166 0x226c320862b141e 0x9dc06083330fca 0x66c28e87450ace)))) (q (q (q (w 0x1c942f180090342 0x1cc40f381a30ae2 0x1a4027800f06b6 0x159a059c1550456) (w 0x3fc059819b077e 0x13c0d18571001e 0x66c2b340b380d2 0x954325812681ff)) (q (w 0x6d431582f70fbe 0x22dc3c18a0f091a 0x19143f2889b10c2 0xccc13982770c82) (w 0x141403a837f0182 0x14742b38731077e 0x67c0d0819b0326 0x178c00483f70446))) (q (q (w 0x68c2b8872508a6 0x13c05d855b00d2 0x1472059c0b3001e 0x189406081278342) (w 0x3c282831b0d16 0x2cc2b8829b0012 0x2ce027806908a6 0xd5405983830e61)) (q (w 0x66c0278069001e 0xd241fb4069801e 0x12e2059c00f0696 0x8f447e88b90676) (w 0x191416c848d022e 0x100c00482d508ce 0x10c40cd857503c6 0x6840c983c903ca)))))) (q (q (q (q (q (w 0x1a4007804f033e 0x2102004c00f06aa 0xb7a027c83b0c12 0x1c3a034c1c305e6) (w 0xb7418b80bb057a 0x4ac0fd82030e32 0x1dfc49a870d0c42 0x72432086430ee2)) (q (w 0x172430483550386 0x1d413b810310fe 0x1e0c4bf81710156 0x1da43a187650ece) (w 0x1dbc3ba877d00f2 0x1744004853106ae 0x3c0c9819b0342 0x1a4c49141038066))) (q (q (w 0x13a427187b90b22 0x125c5f841178536 0x12441b6800902ab 0xcdc3874159801e) (w 0xb0c50587f105de 0x5fe095829b02c2 0x2410783af05c1 0x824009847883cb)) (q (w 0xcec1c4892f14f2 0x9bc21488b908e6 0xa3c0fd85a504ee 0x136c18385bb03ca) (w 0x21f4095817f0176 0xd54243804f02e2 0x1c3431086c100d2 0x5f43208643126a)))) (q (q (q (w 0xf242ba843101d6 0x13ac0ac842d03c6 0x24298824506ae 0x64c0cd81a10ba2) (w 0x13e0818033001e 0x78c21880eb0081 0xd5c47e80528083 0x25c5224053801e)) (q (w 0x9145fc84df1652 0x104004836d0346 0x6840c980330206 0x1e62034c04f001e) (w 0x56647d894b0392 0x10cc0ac86c70885 0x14ac007835702e2 0x66c337848713ba))) (q (q (w 0x68c5fc80bb00a6 0x40c027804106da 0x64c0d080690066 0x293c1f74053801e) (w 0x12445fc84df00a6 0x24027804106da 0xcc00781930342 0x73c52240418206)) (q (w 0xdb42488154809f 0x3c00480410806 0x3ac1e740338066 0x9b414485250083) (w 0x14e06683a5001e 0x185c25783891735 0x4c01a84f503c2 0xa6c23c80bb09ae))))) (q (q (q (q (w 0x141c0d185610412 0x227c30e86dd0b06 0xb8416f82f710ca 0x190c0d386211466) (w 0x5f4139826f09e2 0x10403a80eb00a6 0x6840c985250606 0xd5c1d280cd01ba)) (q (w 0x242988245001e 0x1a6a009c2b50066 0x3ac379804105ee 0x2d3422985050a3a) (w 0x2400781a10336 0x15c2029c30b006b 0x240298355169a 0x2d343984053801e))) (q (q (w 0x182c3c140698706 0x14c3c38b4d0207 0x14e019800900d2 0x1e1c3058a750f05) (w 0x220aac0090066 0x5fe009815994ea 0x9140bf81a10519 0x4e007801300a6)) (q (w 0xd6c2b080a70605 0x14e066800f06aa 0x2422053c8cb001d 0x58a0bfc35509b6) (w 0x934125800f0342 0x17402980ba82c7 0x33417b81c9095e 0x29c2ac803301ba)))) (q (q (q (w 0x56400981630012 0x5841aa856080a7 0x66c0c987a10606 0x22fc06680dd001e) (w 0x29e019805302b2 0x29c05d8215173d 0x72425781c10012 0x5640198013019a)) (q (w 0x58e1aa8908814f 0x1e8418182d702bd 0x3c0cd8193084a 0x158414d88bf019a) (w 0x12bc0bf80bb06aa 0x9140de80cd0392 0x29c0198009001e 0x14e009815900a6))) (q (q (w 0x80c08b809f0e1d 0x190449a870d0636 0x66c2b385051102 0x136c07580bb0536) (w 0x15c41ad89130e62 0x70c0e487550346 0xe94205845302aa 0x4c0e081a500a6)) (q (w 0xcc298800f056a 0x157c2ff40138012 0x2cc004801307ee 0xd545f640538066) (w 0x24122800f14fe 0x27c1408b4c813f 0x4c004800f00a6 0xe9448883f880a7)))))))) (q (q (q (q (q (q (q (w 0x24007801300a6 0x181c44f40138066 0x2b5c1d240539142 0x27e00780330026) (w 0x192c3768161181d 0x187445f87a10ac2 0xbbc17b83550c56 0x10416f81a704de)) (q (w 0x27c25781c9090a 0x15bc0f385310336 0x190c519862100a6 0x1d406680eb02fa) (w 0x149406e83830606 0xe94009800f043e 0x2c9a020c0330012 0x140c5cd852308fe))) (q (q (w 0x1a40e0803480a7 0xd600480330082 0x14c05683a30169 0x4c020800f147a) (w 0x2892029c0090066 0xe2433184730852 0x1fbc26d8b9b02c6 0x1b0401a805302e2)) (q (w 0xd5c075817d0c86 0x3c0dc81bb048a 0x10403480750346 0xd600480330026) (w 0x49a029c1030f0d 0x28f42298053006a 0x3c00480130082 0x2e7c3f740358066)))) (q (q (q (w 0xd40dd81f503fa 0x2400980410066 0x13d201ac00f06da 0x192c43f84d70af2) (w 0x80c23c862b0102 0x72400485310412 0x9c423c40698536 0x954480808100f6)) (q (w 0x219444f87ed00d2 0xbbc17b82e1116e 0x1bcc3108a33091a 0x248c09586430c8a) (w 0x3ac1aa85710392 0x114c007835b0e62 0x4c0f3800f01fe 0x14c01a80330eaa))) (q (q (w 0xcc0098041166a 0x3c0cf8009001e 0x4e36980ba8013 0x2a2019c18706e5) (w 0x2ea004c00f0012 0x5ac428400f8d66 0xcb201ac857109e 0x2892020c009010e)) (q (w 0x2ea029cac10b86 0xa9405d4069888e 0x29e15480ba813f 0x2ea056c5bd0175) (w 0x168405d40b38b82 0x3362cf80ba816b 0x2ea06ec5a30175 0x161c27040ff89b6))))) (q (q (q (q (w 0x45e2cc80ba8207 0xaca093c59d0175 0x16e405d41558b0e 0x58600485d682b3) (w 0x174a0b1c0090bb5 0x242ea416b8012 0x61e22080ba82ff 0x2ea0d1c4450175)) (q (w 0x242f941b9889a 0x78e004857a839f 0x2ea0f2c0090bdd 0x2443541fb855a) (w 0x8262c384de83fb 0x222a107c9590175 0x2444642158012 0x88e55d80ba843f))) (q (q (w 0x1a9a115c6e10175 0x10ac05d42518012 0x9ce56080ba84df 0x2ea140c5870b99) (w 0x1c8405d4289958a 0xa9600486b6851b 0x1812154c0091125 0x2441842ad8012)) (q (w 0xb0e00488c48567 0x234a16ac00911a1 0x104c05d42dd8012 0xc0e004873a85e7) (w 0x2ea18dc0090fcd 0x161c24e432d9586 0xd2639480ba867b 0x2c9a1a5c58715b1)))) (q (q (q (w 0x161c55a43738b0e 0xe0e2c38ae686ff 0x2ea1bac3750175 0x29bc05d43a58f1a) (w 0xc1e18380ba875f 0x27521dfc80f0175 0x236c05d43c98012 0x76600481d8879b)) (q (w 0x2ea1e7c00911e1 0x259405d42cd859a 0xfa63d380ba87b3 0x2ea1f7c8e50175) (w 0x2b1c05d43f19572 0xfe62c280ba87ef 0x2ea1ffca190175 0x2448e405f80be))) (q (q (w 0x102e5ac80ba8807 0xcd2209c0090a65 0x176405d43358012 0x10ae27b80ba884b) (w 0x2ea216caab0175 0x161c5914431889e 0x11165e480ba8883 0x24f2223c0091265)) (q (w 0x243a9444d8012 0x73600481cc889f 0x2ea229c0091289 0x244a842ab8556) (w 0x11e62c385ca88cf 0x2ea242ca250175 0x2adc05d44919742 0x12be004865a893b)))))) (q (q (q (q (q (w 0x119225bc0090c65 0x1f6405d44658b0e 0x10062c384008973 0x2ea010c0090041) (w 0x36405d44db984e 0x133600484cc81b3 0x55a26fcc1f0175 0xaea0abc0bb0012)) (q (w 0x2f3405d42bb8012 0x13ce4f080ba89c3 0x2ea006c00d0175 0x240944427884e) (w 0xca600483288253 0xd3a0bac00902e9 0x84405d434f8012 0x476004811c8423))) (q (q (w 0x6da163c2c70175 0x240c141b78012 0xbfe17f80ba8307 0x652071c58701c5) (w 0x2426741958012 0x101e20380ba899f 0x2ea27bc5f70175 0x2426144fd8ab6)) (q (w 0x8ee004823a8987 0x8fa282c0090b8d 0x1a8c05d423f8012 0x8de11b80ba8a27) (w 0x2ea28ec0090d7d 0x2eec05d44bb8976 0x149600486948a47 0x2ea293c6cb0175)))) (q (q (q (w 0xa405d405d80ba 0xf1e1e380ba8053 0x2ea1c8c5870721 0x241f9435f86be) (w 0x4de004813687e7 0x2ea14bc009052d 0x241b5426784ce 0xa46004829086d7)) (q (w 0xf7a1dec0090779 0x14c05d40098012 0x20ac52a884e80a7 0xc6205dc8490f5e) (w 0x4cc25e833b0826 0x17f42b1836e8267 0x134c5e743198bfe 0x16240f2436f85ba))) (q (q (w 0x104e4f181e487bf 0x213c42284350f25 0x1ef44cb8bb6886b 0x67c01945298f76) (w 0x204c14d80e28a5b 0x213c5c388128a67 0xa6c11d453b909a 0x15161aa88128a83)) (q (w 0x26fa2a9c54903c9 0x64c3d580cf06b2 0x1e3c16a86250342 0x151640985451022) (w 0x9f6520827d05a1 0x25cc57f8269094d 0xcf63e9833c84d3 0x1556055819f1025))))) (q (q (q (q (w 0x7922adc18f0741 0x10f62d4843d08da 0x11b62a2819b1025 0x151623086c10565) (w 0x204a2afc28f01b9 0xab22b0c01506b2 0x15a60bd856791f6 0x11322b2c5651515)) (q (w 0x238c16e457180ea 0x12ae25588488aeb 0x102a0a3c14702f9 0xfc206cc3af01b2) (w 0xb1e06c82b1058e 0x11f41d4849109b9 0x1eaa163c2c700d2 0xb1c072810b0606))) (q (q (w 0x42e03484b3024a 0x205c37183270ac1 0xee4231838707aa 0x1eac23e80dd0712) (w 0x1f340a480d101ae 0xf1409280610216 0x18603484df0966 0x155206ec5a70abd)) (q (w 0x5aa030c06102da 0xbdc364410b8ce2 0xebe4b482c2858f 0x21521dcc4330329) (w 0x275c42b4035806a 0xaec2f5819487e3 0xaee14d843308ce 0xdba231c3890e45)))) (q (q (q (w 0x1aac16e45558a96 0x158610085428abf 0x12622b8c2770ae1 0xe2a24cc2b30d82) (w 0x212441588cd027a 0x15e659d81fc8717 0x15ee23b80d50111 0x10a407283c50715)) (q (w 0xe2e1ae8bb906ae 0xe2c2c2c7f70115 0xf8c2c2438b8af6 0xb521c5c57b0716) (w 0xd74028416982d2 0x15ee1c4816887c7 0x11ec07283e30852 0x9c08c438b8716))) (q (q (w 0x20aa013c38b01aa 0x1d40fe40d587e2 0x9e23b80268233 0x11cc0b8438b86ca) (w 0x10a4072838908f6 0x62c20b82d514f6 0x1052013c0270716 0xccc5fd418b968a)) (q (w 0x4c409783350c1e 0x70c0e385410536 0xe2e077840c838f 0x13bc28385030f75) (w 0xfac25781c10712 0x19fc3b382f70716 0x1ed416a8a7b055a 0x54105811c87c7))))))) (q (q (q (q (q (q (w 0xd64416837d06f2 0x2d1c24043f186aa 0xfc61f88842881b 0x172239c3591085) (w 0xe4a23bc0ff15da 0xde61bc83770abe 0xdec1bb80f702d1 0xdec38d885a86f7)) (q (w 0x21621bdc3f110be 0x11cc3fd837b06f2 0x1ec41ad884286f3 0x15d427c437986f2) (w 0xddc23987fb0392 0xdde1bc885d06fa 0x210a1bcc0ff1801 0xdde1bb881506ae))) (q (q (w 0x2d32133c47704cd 0x297421289f114fa 0xb34167437b81fe 0xe920dec1bd013e) (w 0x9b422342cd81fe 0x236401885810402 0xb34291838706ea 0x5407f828d0382)) (q (w 0xc1a0eec29f03ba 0xa3407f81dd0bba 0x1720eec29f03be 0xa7c13181df91b2) (w 0x7760ee80ff14f2 0xefa131c0ff03bd 0xbcc018852f0702 0x18c404f842d0856)))) (q (q (q (w 0x3fc1318063065a 0x77414f828d03f2 0x27e07f8b568063 0x3fc17285dd0169) (w 0xdec0de83e883f3 0x7e404f82e905ca 0x774146829f01fe 0xc607f81df0062)) (q (w 0xaba04fc55d00b9 0x2a1c1c081bd88ea 0x3fc018809f0456 0xe6c1eb838683bb) (w 0x66403b802483bf 0xdb4473835306ce 0x8d45048065063e 0x18c0ef81dd0bfe))) (q (q (w 0x3fc04f822b065a 0xfba031c2630062 0x33413984870bba 0x18c01880ff037a) (w 0x77c543838100ef 0xe94196803101fe 0xb3403b409f81fe 0xd74005822080ef)) (q (w 0x95c1648ae90862 0xefc2c1834903ea 0xe0456983bb073e 0x14fc031803101fe) (w 0xb34131809f0472 0x9405584f08017 0x6ec2e7849b030a 0x5404b835d03c2))))) (q (q (q (q (w 0x18c10081c104ca 0xd241c38b29074e 0x105403880ff0746 0x14fc018800b00ee) (w 0x25e1668263013e 0x6f60dd85210b9d 0x13fc0de800d1225 0x2bb41d180970692)) (q (w 0xb34005838700ee 0x98c031809f0472 0x5ea005c0ff0062 0x472006c07d0276) (w 0x192018c5310212 0xebc4b884290556 0x10143d78493027a 0xc429884dd0942))) (q (q (w 0x18e1b283cb0416 0x128425586850a49 0x25e0f885ec80ef 0x15242c0857710a1) (w 0x724223826d036e 0x82c42680631026 0x10d403b885680c7 0x1de20285310416)) (q (w 0x82c03b8549036d 0x27e21d838680ef 0x4ee25a867702a5 0x5c20a9c35510a1) (w 0x6de1c483a304a2 0x2a083c1070235 0x6f61d4847d00d2 0x17c20581af0561)))) (q (q (q (w 0x6f402e88d90016 0x1fc307405f81fe 0x5aa03fc377010a 0x2cc242416b8a1e) (w 0x169c05a405380a6 0x29d419040b3851e 0xb41d4829e835f 0x2cf4257402d837a)) (q (w 0x7761ac8850837b 0x22da0efc35710a1 0x7145b482f5091e 0x114441860f0c56) (w 0xc0c06784d901ea 0xcdc19988ff0f06 0x100c09486250c42 0x2fc14d82d50566))) (q (q (w 0x1efc092889b0fca 0x1e740a7883b0292 0x77c41188a50286 0xa9c00740bf86ee) (w 0x3e06b80d10562 0x3c44180f70605 0x5243df812500e2 0x15a405f81df1046)) (q (w 0x3e0a487bf024a 0x220c5aa862d0151 0xc0c31280f7019e 0x20ec3df812505aa) (w 0x5240a1879d029e 0x214400783571046 0x2fe0ee8014801f 0x12ca068c35b10a1)))))) (q (q (q (q (q (w 0x4a60dc80d7801e 0x22e20a4c0f703f9 0x14e42a485e90c02 0x65425a85a7078a) (w 0xcc450280d70852 0x22b45ed833505ba 0x4a441d829b001e 0x220a094cbd1002a)) (q (w 0x3dc24c4147828e 0x1efc22488830852 0x15e038805706ce 0x3dc02b8429028d) (w 0xd9c3df83631046 0x208a02bc4491106 0x54c02b81df0252 0x2fa007c00f0966))) (q (q (w 0x77c41180f7089e 0x220c3df800f10e6 0x3c22480d6801f 0x41402f400f81a2) (w 0x2fe0e4838a80af 0x12741ec84fb07f1 0x272a068cb2b05d6 0xddc30a40d786ee)) (q (w 0x4a61bb8618820b 0x25820a3c3770c35 0xddc307414f86ee 0x6561bb861282a7) (w 0x1b120e2c3770a29 0xddc2a841dd86ee 0x7861bb859283bf 0x2b820fac37717c9)))) (q (q (q (w 0xddc15141f986ee 0xde1bb80368443 0xd1a115c3770651 0xddc001423986ee) (w 0x9461bb82908007 0xdaa12bc377052d 0xddc21e426386ee 0x71e1bb81c684cb)) (q (w 0x852146c1250605 0x33a06ec2a901ba 0xa4641587930ace 0x4ac0e642978f5e) (w 0x20ac23388128547 0xaa614e82e0854f 0x6cc47b8bd11835 0x53a155c67711ee))) (q (q (w 0x49c567414f82a6 0x1b7c008412789ba 0x162c05040118ab2 0x3bc282821505aa) (w 0x25cc02840a185ee 0xabe207884e81df 0xaaa164c1530c55 0xb3652b82ab87c2)) (q (w 0x1a5a167c0ff07fd 0x95c1b742e59796 0xe3c28082d485d3 0xc7e2518168860f) (w 0x164210ec21d1429 0x39c094432189da 0x212409e882a8653 0xd1e075844e865b))))) (q (q (q (q (w 0x5da1b3ca010a09 0x7840da41778ca2 0xdd60ca869e86d7 0xdde60485b50b21) (w 0xdf622481430961 0x119a1cfc28f0669 0x55419743a58cde 0x1fe03f862a82ab)) (q (w 0x11ba1d7cb6b08f9 0x20c0ef43bb9446 0x56c0ae8a0a877f 0x19e431d8935023e) (w 0x76208fcb0d0cfa 0x4720adc0190036 0x52025c0490096 0xa3c1ce415d83aa))) (q (q (w 0x7560e4888905c2 0x141c32188cf02c5 0xf2e0948658873b 0x10cc41943d783a2) (w 0xfa62c8858f0536 0x65403e81390305 0xb8417a81d10cae 0xab433f829b161a)) (q (w 0x58c46a8b688307 0x3dc01741638a0e 0x6560078696805f 0x7460d381a504a9) (w 0xf22030c0f700c1 0x51c36e43c98712 0x10400a43ef89ae 0x8040e643f186c6)))) (q (q (q (w 0xcc244805087f3 0xd8c4098b4b07ff 0x20ac0108795002a 0x101642482d50c4a) (w 0x14202ac0550ee5 0x103e07280f700be 0xb8a202c4051089 0x1c44b980510e92)) (q (w 0x4f4070823f12d2 0x10ae20284259056 0xe8c5fb80b91499 0x19ca216c97315fe) (w 0x30c150c2a103c2 0x149411f80210572 0xdec3e8884f0476 0x10ac1698363002a))) (q (q (w 0x2fda1bdc82b027a 0xe8c23b841704c2 0x136c05383f684c3 0x2eb418e8ab309c2) (w 0x29e13080ff04f6 0x1c8c20b85630e95 0x9ec1c489c084f7 0x98402880a71026)) (q (w 0x20ac09e837b06d2 0x29e215816d080a 0x2ff4184812705d5 0x107c05c828b014a) (w 0x12245fb808b154a 0xe8c23b8973085a 0x10140b68363080e 0x3b43b9408b8856))))))))) (q (q (q (q (q (q (q (q (w 0x1d440108127833a 0x213c000826180ea 0x22c0288363002a 0x11dc16984eb1056) (w 0x96a045c42b080a 0x1e41d08b45073a 0x204c42a84890822 0x10ac1d184771056)) (q (w 0x96e0458405014e 0x2b2a13dcbf5053d 0xbcc02984e104f2 0x9ec1cd83870346) (w 0xc7426d8aed175a 0x118a029c0ff1566 0x1dcc24f83eb070a 0x1b040998793032e))) (q (q (w 0x190c49a896912be 0x215c4278b4b0c82 0x1440538adf1026 0x96c029882b0116) (w 0x5b41b4842b080a 0x7040b140538116 0x2122045caff162e 0x7d4315405380a6)) (q (w 0x1c407b80ee814f 0x3be409823f0042 0x213a0b1c42b1091 0xb4c4ba8c210016) (w 0x68e415884909d6 0x25c426386b90241 0x3c407b884f028e 0x1924041807d081e)))) (q (q (q (w 0x204c16a823f0042 0x1f440b188450346 0x486415832d1092 0x3fc42784ad0001) (w 0x25d416984eb17fe 0x68e0ce87728003 0x98411f425b8ea2 0x58c4ba800100a2)) (q (w 0x484029882b1092 0x2124415812101de 0x14e0db8b3a8003 0x102a077c1290cbd) (w 0xb415880d313ca 0x172069c0ff00be 0xb3a02ec0ff149e 0x48610781870a4e))) (q (q (w 0x58e07f80d904cd 0x3b40c3c1970ee5 0x7c0ef86a1072e 0x12d41e283930766) (w 0xa4416a81250d5a 0x5b45c6844f0082 0x20ac3e8800109d6 0x203449c41b7908a)) (q (w 0x2ab425983e70286 0x1644214879309a2 0x215c2d486110bea 0xab44d8862700d6) (w 0xa6c42a80010566 0x60a0a1c82b1026 0xc0c0fe81350106 0x204c0a1805101ee))))) (q (q (q (q (w 0x13ac0db801512ea 0x211442a882b0fa2 0x3b409580548107 0x25d4415844f07e2) (w 0x211400080d300a2 0x107449c40558106 0x5a42358513177a 0x17413984290372)) (q (w 0x4840b1840f00a2 0x3fc02a881301b2 0xb340b680010106 0xf2c0e940558002) (w 0x28ba00ec1e9003a 0x40c55e8383013e 0x245400e870a80bb 0x2e342278139026a))) (q (q (w 0x5b4169897507e2 0x19b442287d109d6 0x41c0d6401d855a 0x20e5a888f715fe) (w 0x22c08d80fd0741 0x27e409885511ee 0x1a40418bfd1495 0x149400a40d391ee)) (q (w 0x134405a40fd86c6 0x133c2a785a70a6e 0xefc1814107840e 0x74427411b83fa) (w 0xdfa00ec0551056 0x19dc1e285390a92 0x20ac42780890416 0xd8c00a80e1141e)))) (q (q (q (w 0x40c00088f70106 0x1052090c01d00aa 0xe141ea849f152e 0x16a438e810b11ee) (w 0x25d442b82a5048a 0x5b456f808310aa 0x1540818b510002 0xa12041c121003a)) (q (w 0xd410580d5047a 0xab4336882b109e 0x20c1b18195002a 0x2d4400088f70242) (w 0x20e00e80550206 0x134408e83c50ced 0x213c044820b0972 0x1541b180151056))) (q (q (w 0x20c00e80d311ee 0xcc228401d8002 0x34e0ce87508107 0x4ac491851f04b5) (w 0xcc22987508217 0x42c3c981970332 0x189440988451056 0x204a085c01d05aa)) (q (w 0x7bc02840838106 0x4ac11484d90b4e 0x215c415879301aa 0x12d40df83e48243) (w 0xc0c08d81250dba 0x5944878a388237 0x58e19584de8287 0x1441d080330285)))))) (q (q (q (q (q (w 0x42c1c1861f1486 0x74409882b0536 0x65c44087928287 0xb5404180f70c4a) (w 0x42c0a18bff00a2 0x20ac14d80550206 0x592041c01d1026 0x40c0cb83a10792)) (q (w 0x3dc0af879301ee 0x2acc49c809f00a2 0x20c42b8263002a 0x42c47b81030536) (w 0x20ac42587d10002 0x204c02a884f10aa 0x14c0fe4083803a 0x204c0b1805101ee))) (q (q (w 0x74000810b0106 0x100412c89f08003 0x5200ec0010412 0x10a4189405384d6) (w 0x27e0fc862a8107 0x42e103854f0a6d 0x89c18180a705f5 0x14d41b7804d0622)) (q (w 0xaf41598a330d86 0x49425a832c8287 0x6d4074832882bf 0x13418882270606) (w 0x1b0c29a836f0286 0x13615e82b31466 0x100c06182950455 0x20c25940e98606)))) (q (q (q (w 0x20e092832d02be 0xdbc1868a0101c5 0x28b4198884f109a 0x74000882b0662) (w 0x20c415414390ae 0x38450782b31362 0x20c07e82a68107 0x74084884f0286)) (q (w 0x7642b80011056 0x26e4038823f1091 0x66414840fd882e 0x211421084090ea2) (w 0x2144415838901fa 0xcc40940fd803a 0x543a8819d06c6 0xc0c0bd824b0162))) (q (q (w 0x2e5a0a1c2d50c4a 0x57c3c983e10332 0x263c0a1832d0256 0x21444158b8b01fa) (w 0xa94381884d10aa 0x400e82b31466 0x17e422f828081fb 0x50e092832d0966)) (q (w 0x28b419885610399 0x82407e85490286 0x3f600088571056 0x2edc1b7826d00a5) (w 0x1b0c0bf40539716 0x17e419885a701d2 0x1c402985491456 0x13d40e0808302f6))))) (q (q (q (q (w 0x283c07e8109109e 0x1c0c38e86251466 0xb5415980e10a12 0x215c00e8851054a) (w 0x2154415884b0fa2 0x12ca00ec001109a 0x16a40f2830f028a 0x18d40284053824a)) (q (w 0x15242148773029a 0x1e4c02984b3032e 0x20ac092832d0256 0x29ec152872b10aa) (w 0x415989b105aa 0x1834264841481d3 0x1dcc4e380510332 0x212418d8793032e))) (q (q (w 0xa94395882b02da 0x1c415686270c92 0x3f616a862502f6 0x6642c080d50aa5) (w 0x147c00a875104fe 0x178c0b68845171a 0x1c407e89e902f6 0x742d480e902f6)) (q (w 0x1894152872b10aa 0x16a4426802b05aa 0xae0008855003a 0xc3c39b845504c9) (w 0x52074c13d0256 0x6643a88363169e 0x20ac42481330f26 0x2e344ba40fd909e)))) (q (q (q (w 0x3f452c817b02da 0xab431386490bc6 0x14cc074817b00e2 0xacc519871d02d6) (w 0x38c08483cf109a 0xa9439585a90056 0x212c4158855003a 0x3a600082d50c4a)) (q (w 0xd4558854b0099 0x42442780e910a2 0x38438e8a0f0056 0x20ac42587d1054a) (w 0x16a42f18001109a 0x21da00ec855003a 0x5bc1a7402b882e 0xe646124035860e))) (q (q (w 0x13626e82891852 0x3a63bf819d0eb1 0x1a408781b10561 0x14207ec4b911ee) (w 0x23e43b989c71442 0x5403a8751033a 0xffa087c07106c6 0x43c409813d81ee)) (q (w 0x39411f832d080a 0x189441588490042 0x49c21c410f85aa 0x31422a81470d72) (w 0x18344b884c700fa 0xcb43e8816d108a 0x8411f8017109e 0xb54324882b1092))))))) (q (q (q (q (q (q (w 0xfb400283b080fb 0x1054026843f082e 0xcc4115400580b6 0xafc17c80e70bfa) (w 0x193422d87730b4e 0x213c42587d10912 0x5403a875081cf 0x204c3b98363033a)) (q (w 0x39c02880f701da 0x2c414240e79056 0x4cc2a587931716 0x1442880e710ae) (w 0x1cac324862700fa 0xb5415680710e06 0x213c010823f054a 0x74424832d021e))) (q (q (w 0x442688551056 0xa601489e8800b 0x14461580ed02d1 0x12cc24887730852) (w 0x4940958793032e 0x25d403040b19056 0xf1401a40e78082 0x49424884b500a2)) (q (w 0x1244073805081db 0x7442280ed0606 0xa40028001109a 0x362073c005003a) (w 0x12e404440ed81fa 0x29b41f840899026 0x3f6422806901b2 0xfc40928ae30069)))) (q (q (q (w 0x1441a780f71026 0xd6426884501fa 0x1e4c214814d030d 0x22207ec12b14da) (w 0x3b402880fd09b2 0x189453d803511ee 0x1407384dd05aa 0x16000801d1056)) (q (w 0x762548b63039d 0x2a1201ac1170079 0x104c18b403d82ce 0x12cc14785a7024a) (w 0x17e2032c065019a 0x169c214873f1612 0x1fc2044c5910b2a 0x69c0d587e1124a))) (q (q (w 0x7ac0d283d6819b 0xa6c586813505c2 0x166c29e877081cf 0x1444b9848f00e2) (w 0x1cfa076c0f701d6 0x7040de40fd87aa 0x1e62448078821f 0x45e1ab810304f9)) (q (w 0x10da093c1c9005d 0x4ae2ca859108ae 0x5ea0a1c1ab07dd 0xe244d6414591ae) (w 0xae4150817a829b 0x149418186250186 0xe520afc2d50476 0x3dc07a80f106ea))))) (q (q (q (q (w 0xa7414980d682cb 0x18840fe82e10102 0xadc110416d8566 0x72404082e105be) (w 0x4a404640438086 0x13342268049044a 0x23607880f502de 0x19fc0bc804302f9)) (q (w 0x14b4408404391f6 0x1244028417986ae 0xd3c028406180c2 0x60e30f80aa82fb) (w 0x220bec0d902f9 0x33a004c19b0342 0x5e4296878f137e 0x540d0819b0012))) (q (q (w 0xd5c1ac82d50c4a 0x292067c7d70013 0x23dc4f48a5706b2 0x14a4269844a82f3) (w 0x95c34641878f76 0x14a426981c9032b 0x283c1598a330f76 0x82c3d287b90586)) (q (w 0xce405782308357 0x2dea057c919122a 0x6b64378877142e 0x6aa0cac195176d) (w 0x26c414d8335030e 0x61e1618a0f0566 0xcdc097807f0e15 0xcd42a081c70666)))) (q (q (q (w 0x1fe156866d0536 0x50c07c81d502d1 0xe3c444851d01e6 0xab433f85310392) (w 0x472097c2b31466 0x36403484d10312 0x27dc1de40698416 0x5410583350287)) (q (w 0x920c4c29b06b2 0x1a1c21341ab86b6 0xdb41a841b787b2 0x61e0c38926837b) (w 0x1464108816707b9 0xc840bf41bf822e 0x73614d85a916d2 0x1eea0e9c9f50749))) (q (q (w 0x1d9c17b800908b6 0x243e187bf033e 0x4ea0f4c35b03bf 0x11320f5c3e111ee) (w 0x1a020f7c69d0a56 0x243df819b03d6 0x7be0f7892683d7 0x121c028869906bd)) (q (w 0x1edc0fcc19b0cde 0x243d682c303d6 0xa6c04441eb8326 0xd5c1e881b7132e) (w 0xb0a107c0090f5a 0x83c3db87ad03f2 0x137415989b10f76 0x7a41ad800903d6)))))) (q (q (q (q (q (w 0x66c0ab878a83d7 0x261a0fcc7b70f8a 0x1eb43dd8997139e 0x4cc0cd878a841f) (w 0x1f143de82118f6e 0x1edc1d281568443 0x5e60d081788453 0x8a63c5833b0451)) (q (w 0x684114817903dd 0x1eb43dd87c50336 0x12c20bcc35b0012 0x165409283c50852) (w 0x265c14d8467147e 0xb0c50782b31362 0x30bc09d41ef8f7a 0x10a4221822b91ee))) (q (q (w 0x7bc06c806500a2 0x1e2c099833b0f6e 0x1f143de86030336 0xd5c3d687bf0f76) (w 0x192453d84dd0012 0x1cac156862705aa 0xd6c032c179054a 0xb7a0bcc1eb03d2)) (q (w 0x10fc0c182f71262 0x1f0c3dd819f0ece 0xd5c00482ad0cfe 0x7e20c1c35b02f2) (w 0x1edc0cd878b0ca2 0x1f0c3e287ad059a 0x1eda0f4c0090306 0xbdc0e6849102ae)))) (q (q (q (w 0x66c3b384c30f16 0x19fc38e89b1033e 0x1ecc15682a50566 0x1eec3e287c303d2) (w 0x60c00483570f5a 0x141c25741e986b6 0x1edc06c86290ad6 0x1d9c3c582f70266)) (q (w 0x1eb426e819f0336 0x1f1416a86490f86 0x1cac15686270f7a 0xacc4d8820f054a) (w 0x130a0f5c00906ae 0x241ab819f01b2 0x83c0f587b30422 0x1924313872b1362))) (q (q (w 0xb5415682a50566 0x1eb43dd87c50f7a 0x7a41ad84dd0012 0x8a20c1c18302f2) (w 0x66c3e287ad059a 0x249a0f4c0090682 0x2ac56e816903aa 0x28cc24381d580a2)) (q (w 0x1ecc15682b30cfe 0xd5c3dd819f03d2 0x1ef20f4c35b0012 0x61e00487ad030e) (w 0x1ecc0c380d903a9 0x1e2c09987b70d6a 0x19fc313872b1466 0xacc0cf819b0c92))))) (q (q (q (q (w 0x1ef416a82ad054a 0xd5c3d687bb0f8a 0x7a426e83410012 0x5e40c1818786b6) (w 0x87c035805082f3 0x1d9c3d680250536 0x5fa035c009033e 0x37c25f8053038a)) (q (w 0x97c38e872b1362 0xa9415982c30132 0x1e9403587c5139e 0x1eb4012829b0f7e) (w 0x1d9c17b819b0f16 0x14e00487c3033e 0x144055811f0c45 0x1d9c17b87ad06ae))) (q (q (w 0x1a02035c0090f86 0x1edc337806b0e36 0x67c0cd878b00a6 0x1efc3d68179004a) (w 0x191c06e40538012 0x1a7429584e680d7 0x3f409d4099802a 0x19c11840dd91ee)) (q (w 0x130401b820b0d3a 0x58c25b80ab124e 0x273c301833b0b66 0x14142d380dd0f8a) (w 0x1ef43d687a50f72 0x1cac16a863b05ba 0x24ac0d08357054a 0x1d9c17b819b0f16)))) (q (q (q (w 0xde00487c3033e 0x19b401b83590131 0xde00481a1055a 0x187c47783fd0bf1) (w 0x1f0c28283e30b4e 0x4cc3e286810ece 0x66c3c580370f6e 0x1924313872b033e)) (q (w 0x1ef416a82ad054a 0x5e43d687bf00a6 0x91405240538012 0x266122828a80cf) (w 0x25da052c24506d1 0x91456d40dd848a 0x3f61228a7881bf 0x300208fc2451211))) (q (q (w 0x9141194183848a 0x75612282d0838b 0x129a0f4cb370029 0x9141e341eb848a) (w 0x5610e801483df 0xde201ac2450069 0x243c4c741f9848a 0x8465048b90841f)) (q (w 0xddc10183390629 0x19fc31389b105e2 0xa6c15682b30d92 0xce41cf81068407) (w 0xcf210ec919020f 0x240d583e10e36 0x6260c481bc8357 0x5c45c880a109f9)))))))) (q (q (q (q (q (q (w 0x1f0c2b2861f15ae 0x4ec1ea818900a6 0x66c3d687670f7a 0xd5c0cf81ab0326) (w 0x28647b81790012 0xb3401b819b0455 0x273c28287c2806f 0x2ac1dd4117822e)) (q (w 0x2a40b189af02e2 0x29ec313878b022e 0xb54156819b0ece 0x1f143de8037033e) (w 0xb3400483570f5a 0xde0bc80a106b6 0x8a2050c34d03a5 0x169c05087c50336))) (q (q (w 0x1edc38d817116b6 0x26c400483570f5a 0xdc0bc800b0566 0x2ac2a240a186b6) (w 0xf8a08bc48702e2 0x45c3e182f70116 0x1f0a045c7670206 0x22c0de836d06ce)) (q (w 0x22e1ab819f0ece 0x1cac32486270265 0xa9416a82ad0f16 0x1edc04587c50336) (w 0xdc00487ad0f7a 0xde1ad81790142 0x77a045c389021d 0x28f410840a18e8e)))) (q (q (q (w 0x9423c80530aae 0x1d9a050c0090142 0x5e4012819f058e 0x243e180a10f8a) (w 0x43e0d084688143 0x28401b87b30682 0x61c03241178012 0xdc08787b280cb)) (q (w 0x45c03283ab0012 0x14a032c35b0142 0x174055405386b6 0x25ec20d405d961a) (w 0xdc02e80fb06e2 0xd5c03282ad0cfe 0xbdc3d6817900a6 0x243e1819f0ece))) (q (q (w 0x2862a080a880bb 0x2841b6847f0975 0x67c02e866f07c6 0x1eb43de87c30336) (w 0x14c0bc80650012 0x71c054405d86b6 0x127a050c67f16d2 0x3ec4d781250816)) (q (w 0x66c3c580a10152 0x1f0c3e2876705ee 0x189c3d287b90f7a 0xdc1ad8adf055a) (w 0x19402e80530012 0x14e0cf80cf02f2 0x1924152872b0441 0xd6c156862705aa))))) (q (q (q (q (w 0x19400480cf00a6 0x240fb405380ba 0xde0d0835b006e 0xdc0c38ad7037d) (w 0x24096805300ca 0x143d7400986ae 0x14e05b80378012 0xb6a02ec0091055)) (q (w 0x1c745588b690166 0x1344156867f054a 0x28cc28481c909ea 0x21442ad80658566) (w 0x28600482d3109a 0x134442681c902e5 0x28cc02e80a1038a 0x14c01b80090566))) (q (q (w 0x12f41fc801c8143 0xa9439588490956 0x763c982d50c92 0x63c0368491108d) (w 0xb7c0c680d5003a 0xa9438e82d3039a 0xacc4d882ad0cfe 0x2442b884d1056)) (q (w 0x2442681c90ab6 0x284029803705a6 0x28400488548143 0x17245e1832c8143) (w 0x1202054c00909b2 0x1eba059c20914a2 0x292054c0090152 0x43e16980cf8012)))) (q (q (q (w 0x3e40a987150b6d 0x4fc2528459057e 0x2d6c16d82e101e6 0xa6c0e486990866) (w 0x20ac3e8884d1092 0x19fc16185e30012 0x26c416a8649055a 0x2d0406f83c50566)) (q (w 0x60c528848102e2 0x2842e882d30412 0x13a4271859081f3 0x21340978844822f) (w 0x3ba096c0091056 0x69c11382130186 0xb6c16f8045002e 0x724226890116d2))) (q (q (w 0x23ec05b80a8802f 0xb4c0598171055a 0x288c19640458142 0x23ec07b84d902d2) (w 0x1eba059c009055a 0x2ce059812f816e 0x2424381711856 0x11602280a105a6)) (q (w 0x136400c81a5013d 0x13a04fc5c9005e 0x284022804f82b2 0x1b209fc10f008b) (w 0x121c0b8842101a6 0x214442281c905c2 0xab433f82d3109a 0x4fc07c805d0536)))))) (q (q (q (q (q (w 0x13c05080450012 0x123c3b940458142 0x16209fc0eb01f3 0x1660fe802100e2) (w 0xb4c0548171027e 0x1ebc05082ad11f6 0x23d2054c05d0012 0x66451a413f8332)) (q (w 0x17d43c980a9108a 0x215c415829b0f5e 0x241568627008a 0xfa0a9c0b70153) (w 0x1b20b1c84903da 0x121c0b88173831e 0x2a442681c905c2 0xb4c004805d0536))) (q (q (w 0x2840a982ad0cfe 0x213409387ae8153 0xa60048028824f 0x2405841538152) (w 0xb4c0a980610606 0x18600487af0152 0x24424813d0041 0x1ebc030805d0163)) (q (w 0x121c0b840618012 0xb4c096c12d02f3 0x18405b81530142 0x7442b40a98152) (w 0x2a4004818d01aa 0x76022806100ba 0x2912022ca511691 0x46050801d0022)))) (q (q (q (w 0x5c200ec4870141 0x7461582d30166 0x49a00ec0090022 0xb84243817102e6) (w 0xb4c004884d0392 0xa6c05082ad0cfe 0x72030c01d00ba 0x2841698061025a)) (q (w 0x12ac15d40118022 0x154097401d9092 0x1eba030c0090022 0x1540c680a18012) (w 0xdca054c0090022 0xe0430f40b388fe 0x288c42440b38166 0x215c0bb861104be))) (q (q (w 0x26c442a829b0166 0x1e4c02e88510566 0x1dca054c0090152 0x2a40b8821f031e) (w 0x15405082d310aa 0x17414d80090022 0x16442d389f88143 0xacc4d881c509a2)) (q (w 0x215c2d482028153 0x4427585310152 0x20ac14d884b0fa2 0x215405080610012) (w 0x15c0f740618012 0xb607f802d00be 0x37c02bc3db0799 0xb400581f902a2))))) (w 0x2402a8025016e 0x184169801101fe 0x16c481004b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019714067316767),(1,143617366974359995321851920390),(2,136352328269855),(4,1581242),(5,129208120197234),(6,1288079526508879883),(7,131956093378672),(8,129208052826167),(9,1139547609016713330),(10,1062978719373680686),(11,51513710409124042249651836107134205999),(14,539799891323714466234963025975),(16,50031738740758),(17,777502515631795554164232568879),(18,136355213951031),(19,14161666199),(20,1058466322848366706),(21,1117001568769474638),(22,1058464123623784503),(23,93695994163116321102151711),(24,8486367028263948730410),(25,83566574952471),(26,40712211953318274462212936599759372335),(27,16644522142),(28,1531950),(29,886401642377635721902182293551),(30,9187564043223226974375),(31,12886204444),(32,43433863667738),(33,1072090532207288853196399960086),(34,1139543212648317135),(37,58830448975883),(38,5132063720829772909830683879923826),(39,139104932946034),(40,14362820694),(41,16644522030),(43,71032915284527497791234162),(44,8670902065323430895638),(45,76171477306278366437564558),(46,1523770),(49,69520318659500675223216175),(50,36574175471406391864254511),(51,5829819724262903169071),(52,542282723832809359955435413551),(53,103367622202574822183460886),(54,864791194214522903),(55,12885131280),(59,58034195207588390975791151),(60,1761304),(62,70730204155719032922587167),(63,19109822904847642720704557271883202589),(65,58035302048270407935713307),(68,916152102484763146818283126834),(69,1040398039141253159),(70,2150190451166623591223145204506647),(71,1612416773058781282),(72,8855148803294063091727),(73,113813010768017),(74,8744743091962502176790),(75,259997331082647404038888439814),(76,7084346956007787855919),(77,932357835693703258),(78,136903090692231),(79,421997657215537724161153539272163365027871),(81,1914056233065988110),(82,864793395251626031),(83,2028377149487147582856308617043978),(85,963870386419859479),(86,136905640812658),(87,1432403508107330042181900375915180327583513747115590950093642937942033),(88,981886977308024863),(90,134155586650226),(91,1302574),(93,777497074875311477974374957103),(95,93696215596118192817561625),(96,1288055334031802385),(102,138554169499683),(103,102266796490799),(104,5132066196407361559579368845656178),(105,12886155280),(106,1135012671697158205),(107,264949393471234821048244518918),(108,8338914727845095194738),(110,76473450461713050054557743),(112,3408064),(113,8634112159971267207218),(115,421969244703354975981790823339307602886662),(116,126450682494992),(118,47524951741296243967051165669704065047),(119,1346594981489491974),(121,11437373171306787553299),(124,136903627636760),(125,1053962723623813234),(126,8523413684433464639535),(127,129208120270962),(128,3539127),(129,15705333875),(130,1787947744971800582),(131,940943842255763620476385353773),(132,1053968769527734371),(133,13356005718149585920045),(134,7302553858654636807934968194465862),(135,102265185034287),(136,963857191877664907),(137,103371201177208933120139334),(138,2028471242300489109506482273075206),(139,203417369485362),(140,25840603807761),(141,4036732989058965439352877135718020267873918998),(142,58830449360938),(143,8707921672960638025775),(144,3501606321072189577176555473745190848511270943),(148,1823976541990764550),(149,916177787546131378791088799762),(151,12885278750),(153,940939013525403961419945697309),(155,50032745373715),(157,8080583733674698309770),(158,102258272624663),(159,105563653283919),(161,76472638282477076295901226),(162,1288143306437681178),(163,1841990940500246534),(164,47832447049742),(165,986393882181984390),(166,13208954233699454214182),(167,247613398103517339262421909510),(170,465521978768795551508016021619),(171,563012631691485213),(172,139104933027954),(173,517972787932028935),(174,1121523314097201198),(175,282282669899700414925834018842),(176,206716307144760),(177,94908720484943075597574194),(178,193140409412957761349448032266),(179,136905372786861),(180,47834259308566),(181,1693419988130259017),(182,19109822904840388723010964683852341270),(184,14362787926),(186,409860005374976025),(188,16711598166),(189,157232243359758),(190,559615093308624298432929587222),(191,1693419988130267192),(193,8670987648569691291695),(197,9298244509318241706126),(202,270913261951396899402534614981561110813514900795867170),(209,12886089752),(214,7505115550092805134704699698167858),(215,9335137998015014060238),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,76473745587089785239273586),(220,120410684416114),(227,2332742053813671624023010051375133),(231,1711436585126035516),(232,166029410197518),(234,9187564043226314096687),(236,517972787932479526),(237,3506368),(238,14942272545964605792262),(240,14942074387581001416719),(241,1657386792527921200),(242,1711436585663037500),(244,1121523315976249390),(245,8523413693780991590447),(250,14351814606019314769930),(253,100617327632498),(254,2080555022),(255,128103306305670),(260,15436898419),(263,108206498352553511121895439),(265,10994736881380184383498),(266,30790016974870),(267,1085496717980688557),(268,139104396075177),(269,9187564045424532250829),(270,4237642543515028428393852329292736487647207458),(273,1121511768218574962),(282,139103993348269),(283,9187537018878160076914),(284,1837530777085706319),(286,11142342353119804121105),(287,50031738740750),(291,896306371617738378730550288463),(296,2535581007247792588184223685558303),(302,1135012667334762611),(308,1040455773166624950),(311,1139542662825287794),(326,10402127894),(331,864793393640996878),(337,270248416054075421),(338,413),(339,7084387493898434871322),(340,11437499269896189689875),(341,129207314800774),(342,432),(343,1053947878403596331),(345,420),(352,8671010166567827783815),(353,416),(356,247603725516224686323537100806),(357,9335137963375833579550),(358,15772377295),(362,428),(366,424),(369,12765664862997775466522),(370,72544072504965201241653360),(371,9150638968851158327395),(372,20605366676720917908702815054700265506),(374,93700311349817185785012246),(382,297135834677144667480610062360),(383,9187564043223428407410),(385,2080587798),(386,111829881547431942942285874),(396,1139543210299195573),(397,940939013525403965817992208413),(399,3357699275819103510550),(401,139103993176252),(402,12886204462),(403,7600878300365559554063),(406,981890284365537307),(410,481918149437308975),(415,132503030800430),(419,355814610286403609),(420,9003029041347177382002),(421,1058466323318284403),(437,2028369720335754596056372753874959),(439,517973337956999210),(446,986406529451401363),(449,1139547061341495411),(453,11437526309087280939033),(454,10551947485560401289245),(456,1139547061341741171),(458,12027664488512367419398),(464,1116998272919207993),(469,136905372819687),(470,98968060395688),(471,968387732626915470),(476,522480784801194034),(478,8080196385067437056042),(480,27506272499037494252396573),(481,1080969473349263407),(489,12175256455500821782538),(492,1139547610090455154),(494,9187564043223227007144),(495,114852565067381536404766771),(500,916141522391061676920597569591),(501,1540278906014588953),(505,7637438494102201294870),(517,120410952908914),(518,1121528813870309583),(530,69823103899584741348433951),(539,12470404365078758055954),(544,986405980031524979),(546,120409073803378),(547,26391433527334),(550,463901001410535438),(551,43433863667734),(552,9150449851754151821334),(560,1540294300586926102),(562,8634112159971199729702),(566,1490998),(567,188022327492630),(568,188022327394326),(576,16711868620),(577,14430077081),(581,1121523315976560841),(582,3481903),(585,69520835551190740497719338),(586,16711778457),(588,932323194030407702),(597,981890282352500763),(610,130304208887976),(613,86445797025779051504459807),(614,463901001343385614),(618,194620672491619),(620,1288077325875011610),(622,15705358563),(633,76473745587107379573063794),(635,139104932438130),(642,66528238559257),(651,13282196226605859799080),(653,8634112154473641828406),(654,3800385095994014294027),(658,481918149437284378),(669,886435798775146797732618633263),(672,4243233054552609906714),(682,4612203994514123972650),(690,16980517037),(694,9298240006267967193133),(696,4169428061659701960721),(700,113812741283862),(701,109407246106646),(702,1085496717980836020),(703,549957784193497929607120731413282958934050),(740,1288077325875011598),(758,29922832695026112912244742),(762,11585118260681968443421),(765,91277847448039477437923375),(783,1761484),(784,3449143),(786,3514655),(787,3547451),(789,14315123789751604543522),(795,14794739135668052885538),(803,188030649032726),(804,3514715),(814,3318099),(822,3547439),(831,3547447),(836,921139219441970303187357696050),(838,13208332681418425950255),(840,1035926881885814886),(858,136904634491087),(865,1612345298024603689),(868,68727597850680),(895,1010267275345448851108805279782),(899,139104932561077),(902,3416435),(909,129208120172751),(923,563016481593065532),(924,11437373169657520209951),(927,1139544862251368652),(996,136905372827879),(1085,8043744286519219970071),(1092,108202661326189092844003375),(1120,1819518574713471015),(1124,136905372278929),(1132,129207784546474),(1137,3481959),(1145,108202698242195238399959087),(1147,14698537099),(1148,129206509478030),(1149,3547423),(1158,13892698183),(1162,11142315338119512449038),(1163,91277847339953085911261201),(1180,105562915291270),(1181,9298240006267967471818),(1183,120410416455834),(1185,129207314784410),(1204,3416411),(1209,127008023109774),(1210,1499182),(1227,8633787858466026315806),(1234,139103993151661),(1240,3449203),(1248,391851654179446810),(1255,9298275992726473170974),(1260,98967590625448),(1268,129207314800782),(1272,1139543212648317098),(1284,16980476085),(1287,3416427),(1289,16175136817),(1305,3449191),(1309,131954281537615),(1311,13356005721448725102666),(1312,136905372786864),(1314,2040012),(1317,1040449725517127830),(1320,1139539913509298381),(1321,132506654679185),(1326,1085494518957400233),(1328,9335174029561348849864),(1334,14698561563),(1341,3514711),(1343,124806650757288),(1358,130306021105806),(1363,119861130453138),(1364,1121523315976364201),(1367,9150404784419448447030),(1375,132506721984657),(1384,13318999609771288756258),(1386,127007485845639),(1391,1135039612953878729),(1398,1085496717980852429),(1399,1044962122311319758),(1400,1139547610493149365),(1401,139104932552885),(1404,1612416766616059942),(1409,16980541613),(1414,11437499272096421175318),(1424,1000289707586574404256400736290),(1426,13651153627726985224245),(1432,13208413748962376736809),(1437,13893156879),(1442,1135039612953886923),(1444,139104396075212),(1446,139104396075184),(1454,1121530463137489065),(1460,11437499272096421175334),(1464,11437373169657520111647),(1465,1121528813870399654),(1466,11585118260682304167978),(1467,1139547611097522381),(1475,108203104088588605979025455),(1477,13577348635934797389872),(1478,927847086958174223),(1482,105565197271208),(1499,13355929156955920621615),(1505,129207314800655),(1509,127007485730951),(1513,2454416691398852932159992309563398),(1514,1121530463808970936),(1520,136905372786797),(1535,9150666051479267893455),(1537,1612416773058781222),(1538,891425031574052344718489354278),(1540,11437526291494759424041),(1542,6288294709540321106910483858055195),(1548,1040455771018895529),(1559,136903896195275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6cc53f83a902b9 0x282409d837d134a 0xb42ae83db002a 0x240128011014a) (w 0x1484577401585a6 0xacc4d883e8805b 0x28240f489d880ab 0x29142ae88d9023e)) (q (w 0x1574522405f846a 0x5041a940619412 0xd2c4a18323002a 0x18402f8009148a) (w 0x291200ac0250022 0x9400a89a507b6 0x1860308a7e802b 0x92050ca450049))) (q (q (w 0xe2408940a9890e 0x29ec00480a502ba 0x169c0b883e90e26 0x54050855d0bf2) (w 0xb4c008805f09a2 0xc8c1a9818d004a 0x17c03080a10376 0x2a40048011004a)) (q (w 0x121c02a817080c3 0x540308b030b4e 0x44169805f09a2 0x3b402c4015804a) (w 0x4416980090f5e 0x15601282ad11f6 0x16624384411489 0x15602e802500aa)))) (q (q (q (w 0x1540c6801d10ad 0x5c400a800900ba 0xb4c0128059090e 0x17d409f8792803b) (w 0x1ebc14d82ad0c4e 0x20ac42b8851108a 0x7600e80150012 0xa9c09289431489)) (q (w 0x54169818d01aa 0x189c0b180250012 0x20ac42b829b055a 0x5600e80150012) (w 0x5401283ab0021 0xb402b8236802b 0x3fc0058487059a 0x4600a8011004a))) (q (q (w 0x42200ac90d03b1 0x26c404480110012 0x17414d80110566 0x12c4019828c803b) (w 0xf143c98429032e 0x42451f85f50b2a 0x215c428812f109e 0x26c415686270012)) (q (w 0x441618a0f0566 0x7600e805d0536 0x213c002830502f1 0x2442687af1092) (w 0x4415989b105a6 0x17414d801d016e 0x17ec2b98bb6803b 0x214442781090a76))))) (q (q (q (q (w 0x2441582d3109a 0xacc51982ad0cda 0x7400882c3141e 0x5c40368450803b) (w 0x4ba012cbff031e 0x6004801d0002 0x136409c801901cd 0x4bc01780f70b92)) (q (w 0xb4c000848702e2 0x23ec415801d09d6 0x600482ad0cfe 0xef200cc44114c1) (w 0x215a016c5fd0b4e 0x82c19a80bb0286 0x213c3d7829b04a2 0x20ac3e8884b10a2))) (q (q (w 0x415686270012 0x24fc530402f8022 0x211403f803e80ab 0xb4c42a80251812) (w 0x45c156867f0206 0x213c3e882b31362 0x15425540258536 0xfe092848b031a)) (q (w 0x2114016813f0955 0xcd41988025007e 0x2144427820b0a82 0x400e81030012) (w 0x17414d802f0022 0x240c68022803b 0x4400082ad0c4e 0x7402e829b005e)))) (q (q (q (w 0x6dc16287068003 0x4169801d87b2 0xb613b8916804b 0x2122017c00910a1) (w 0x840b885f9012a 0x1ebc2438a45027a 0xb4c0298159016e 0x86000800900ba)) (q (w 0x212201fc08b07d5 0x43c981210266 0x215c427885100ba 0x189c47d82a50e56) (w 0x4416a8649055a 0x8409781970012 0x191c0b840558012 0x212409280d90966))) (q (q (w 0x1ebc01981750606 0x29ec02e800105a6 0x1dcc00884dd05aa 0x2402a83250012) (w 0x12d4617884480af 0xc0c42481250236 0x1f4402e803302ea 0x442b884f10a2)) (q (w 0x1dcc00882c3141e 0x13ac02a812f0012 0x14c004802100ae 0x2a7202ac10f0043) (w 0x169c2fc873f030a 0x15e00880550a0a 0x211401681910ea1 0x21540c7877300ae)))))) (q (q (q (q (q (w 0x1740048851109e 0x19b400880550042 0x2e2c057402d855a 0x152c10583c30ea2) (w 0xe84032821c80af 0x215442b8057033a 0x1cac38182dd0002 0xb0c50782ad0cda)) (q (w 0xa944278851019a 0xb4c008802d0012 0x213a016c02100ba 0x13442fc8549176e) (w 0x174004802502b2 0xb41618a0f0002 0x53a000c0110042 0xedc21180730262))) (q (q (w 0xa6425f891503c6 0xf0c3a88525039e 0x24c06a80230f26 0x1cac3818055031a) (w 0xab4313866d054a 0x14e41e2884b0fa2 0x215c2a5805d0416 0x24428884f0002)) (q (w 0x4401082c3141e 0x451d88448003 0x2112000c0550012 0x21244278063009a) (w 0x24e40dc84b28043 0x9656a88f70296 0x2da40c681c70f25 0xab433f884b0fa2)))) (q (q (q (w 0x5c40348020805b 0x19fc42a884d017e 0xe840168773055a 0x1ebc02982d3031e) (w 0x20ac008884f000a 0x187a010c0090002 0x4004819101ba 0x5c4036806a809b)) (q (w 0xe840168021009a 0x14c0ed8a7b031e 0x20ac42788550f5e 0x24002801105a6) (w 0x13656885168043 0x42410581c90329 0x28cc3e8884f109a 0xa6c08b82c3141e))) (q (q (w 0xb2a02ac2b31362 0x42b280b7027a 0xab433f8b0d0ba2 0x2402a805d0042) (w 0x15e02e85e30022 0x81c1b7822f0629 0x1a2436187170c6e 0x38c4268109057e)) (q (w 0xab431387d1109e 0xacc4d881171466 0x2402e829b00ae 0x842e885e30022) (w 0x4416984dd003a 0x2ddc522401d8042 0x760108001003a 0x8642a825d01c5))))) (q (q (q (q (w 0x3ac02bc0f902e1 0xa6c1698b0d0e72 0xc0c09a843680b3 0x6d407581750cba) (w 0x16436182fd013e 0x16bc2d8810b0b2a 0x213408488570f5e 0x23ec3e8884f01c6)) (q (w 0x283c51982ad0cfe 0xa6c08b85d10586 0x16605b82b31362 0x15419a85e9176d) (w 0x283c42780e30212 0x15602e829b0586 0x20ac14d80590041 0x86008801d0012))) (q (q (w 0x84008800900a9 0xe2457c8b448043 0x2c202ac417082a 0x24002805d0d6a) (w 0x1f409e817c80b3 0x21343d78059108a 0x4426e82d30012 0x17e05b80598042)) (q (w 0x23cc4448085012d 0x3cc02a88450a3a 0xb4c06c810702e2 0x19fc152872b09ba) (w 0xb0c50782b31466 0x2dd40e4866d0bf6 0x1c442b82ad0c4e 0x174427820b099a)))) (q (q (q (w 0x4400e8009109a 0x86010800100be 0x8406a84ab0a49 0x74004884f031a) (w 0x16402f805d0022 0xe840cb80228043 0x74169802d0536 0x143d7882b0022)) (q (w 0x9425540238012 0x20ac0c680d50a4a 0x9600e80210012 0x3ec24f81810815) (w 0x63403b402d831e 0x94422802d1092 0x20ac3d78adf0046 0xab431380050042))) (q (q (w 0x740048001109e 0xe2a002c0530022 0xab433f82f7007e 0x5e200ec2d514f6) (w 0x704170849b00da 0xb4c081829b16e6 0x2f5417684708047 0x126c0b880ad00da)) (q (w 0x160c19f8487172a 0x1464169802302ce 0xab433f8021000a 0x2441582d514f6) (w 0x2eda011c0110002 0x8c0ea84d117c2 0x20ac42782c3141e 0x4400082d30012))))))) (q (q (q (q (q (q (w 0x204a000c0050042 0x25d4002c0010012 0x141b280368023 0x8e00482ae8043) (w 0x2912012c0cf0021 0xb6104802114a2 0x1ba01fc1990f25 0x189c03a89690636)) (q (w 0x40411f80e10e56 0x1ebc42b8849054a 0x17400880250012 0x441048183005a) (w 0xb40278020805b 0xa60168028809f 0x8fc0ab807500dd 0x2124004882b0022))) (q (q (w 0xb400487af10ae 0x2122014c029009e 0xb600487af084a 0x84012809d0556) (w 0x274155404f8052 0x2a029c021004a 0x2e0148053009e 0x18941e280830289)) (q (w 0x8c08482d5023a 0x2c00487af109e 0xcb40af40298022 0x2441587d1109e) (w 0x4a000c0110002 0x2d2027c1fb0372 0x23dc02781b30362 0xeb2027c159013a)))) (q (q (q (w 0x2d74009822309ee 0x64016401382b2 0x840148487092e 0xa8c3c940198016) (w 0x8f43a8819901aa 0x19b4004882b0046 0x64014c011055a 0xd2200cc00b005e)) (q (w 0x56413784dd090e 0x36c27b80d0805b 0x4c2798027154e 0x9bc027802d090e) (w 0x2401488508027 0x9400580190026 0x4e00487af0042 0xc419683c50289))) (q (q (w 0x1894004884f0046 0x2d2200cc01105aa 0x2aa401e40238436 0x2bc4011810316e6) (w 0x262011c40d0a32 0x40c60c84150172 0xeac5208023168a 0x1ad4011c51902ce)) (q (w 0x8401280130032 0x8c008800b0012 0x8400880250012 0x1ad400040198026) (w 0x600c80210016 0x2d7403381110069 0x2e452e830103ae 0x29141fe841507ba))))) (q (q (q (q (w 0x1f2452082ff0936 0x64000840d02ce 0x44012809d0012 0x243d780130042) (w 0x161b280048003 0x2e3414b40018002 0x440cb80010012 0x4e24380368017)) (q (w 0x189400080090995 0x4c028800903b6 0x243d7800b0022 0x11844244001800a) (w 0x261858000800b 0x2e4288b8b10a9 0x2008c3550001 0xcbc00040138686))) (q (q (w 0x8600482128033 0x2011c35d0001 0xd8400040258072 0xa61a28000804f) (w 0x2016caf30001 0x85c000402f888a 0xe00480028063 0x232000c1550001)) (q (w 0x2402140358012 0x31428d85948013 0x163a01bc0f10186 0xe628d8829155e) (w 0x21ea01ec2e71151 0xb54181864905c6 0x1ba4086404382e2 0x105a027c1f502ca)))) (q (q (q (w 0x146269818b011e 0x14e409838d1091 0x204c2498bc30999 0x133202cc025109a) (w 0x124c02ec1c9041e 0x80442688551026 0x9400882dd11c6 0x5ea02fc01110a2)) (q (w 0x1744094035806a 0xb74471884d10aa 0x7f202ec49310a2 0x15240054035806a) (w 0x204c01a82490a86 0x18943d78531109a 0x69c152870303b6 0x44012820900ba))) (q (q (w 0xec427400b80be 0x238c42688551026 0x94005885105ba 0xe3401f400b8022) (w 0x23e4240884902e2 0xd40388b8d13d2 0x76c312800b0a62 0x204c42687d10f5e)) (q (w 0x5c201dc0250022 0x3dc02b405d891e 0x1434174816d01d6 0xec427853b08ca) (w 0x212c2b881c90ea2 0x1ebc42688130fa2 0x238c2f1800b0022 0x44428802505ba)))))) (q (q (q (q (q (w 0xbbc07c80428077 0x6d414982db181a 0x1234223827504e2 0x1f44159862105ba) (w 0x82021c1c91096 0x197c02182010ada 0x24ec1e2813703c2 0x1ec16688f91092)) (q (w 0x1f4401a8071171a 0x18942988209109a 0x10e3d7881303b6 0x91c14986b90255) (w 0x3dc0b280d7028e 0x8340b6803701ea 0x15540ec850b0a1a 0x213c29d81090392))) (q (q (w 0x21343e8884b10ae 0x283c40982dd11c6 0x10c3d780e10e1a 0x44012803b10a2) (w 0x8644ec400b8016 0x2c104803113e2 0xa4c2d680e28077 0x5b401b80f501ae)) (q (w 0x72428881d905d2 0x1f44425884f0a76 0x1ebc42688551026 0xacc4d882dd11c6) (w 0x442f1803b0087 0x80402c403b804a 0x11602289f1035e 0x83460281f50dd1)))) (q (q (q (w 0x2e5417481e702da 0x4240e485650d1a 0x204c3e8884b109e 0x178c2b787af109a) (w 0x1dfa02bc2dd11c6 0x23243ac405980ba 0x1744022805680bb 0x82401280110076)) (q (w 0x74401a403b8016 0xb7424682d50c4a 0x3940a683ae806b 0x1c40e482dd11c6) (w 0x15e24183a0808b 0xb7c02282870ea1 0xd403a8aed00ae 0xacc31081c90a62))) (q (q (w 0x34c1d04045804a 0x2e34022817116e2 0x8240058031172a 0x440e482b30c42) (w 0x94298803500ea 0x443d78011109a 0xb6a022c0111026 0x6d202bc29305e2)) (q (w 0x2e1c0948b3109ca 0x3d4106820509a6 0x7442668035006e 0xb74471848d03fa) (w 0x18840e480571362 0x238c02a405f8566 0x1f541b5405585ba 0x35c1b78447045a))))) (q (q (q (q (w 0x21b4269829d1662 0x21c02a8871035a 0x15c02f80710102 0x26c431082dd11c6) (w 0x18601281c90566 0x7c410681470dfd 0x1134266803701ea 0x13d415989b103fa)) (q (w 0x18e16e88e30392 0x18c03a8abf0ec1 0xf445884f50a0e 0x15bc0e480610fda) (w 0x18601282dd11c6 0x5fa032c2d70d91 0x95406b82f503e2 0x3d4032805704a6))) (q (q (w 0xa9438e81fd006e 0x26c431082dd091a 0x16a445188970566 0x21c02d886e806f) (w 0x22a4455803700e2 0x119201bc02500c2 0x17c0388b8d121a 0x21c015405f8392)) (q (w 0x1a34031838900e2 0x17c3f6803d1162 0x213416e88e30ade 0xb22015c025006e) (w 0x4740ad854f008e 0x113201bc4cd06de 0xdc06b801b1426 0x164402b8507053a)))) (q (q (q (w 0x7245c38b310d1a 0x1f0c3de87c5132e 0x1e943dc87bb139e 0x188416e88e30056) (w 0x6e01282b31362 0x1cdc0f283fb0229 0xe06580030572 0xc0e5801f03b1)) (q (w 0x18940fe817b0096 0x26c42c8872b05aa 0xa9438e816b0566 0x1c402d83268007) (w 0x209c55788210006 0x1eac01c88290a36 0x6c3e5881d103e 0x9402282b31362))) (q (q (w 0x5c2001c03b0016 0xae07b801f8902 0xacc31081c905c2 0x7cc5b84039804a) (w 0x13d460283b5072a 0x7a01ec1c90d1a 0x2cec5c6401f82d2 0xf42c6801f0712)) (q (w 0x7840a386eb0d42 0x2042e8856f0022 0x14c401a808700f6 0x238c0158039053a) (w 0x94159862105ba 0x16200fc0390352 0x18940fe85c901d6 0x1d402e402b85aa)))))))) (q (q (q (q (q (q (w 0x1a44012802b008b 0xc2be8031003e 0x1eba00fc2090016 0x7e00f80318022) (w 0x74401a84d300c5 0x152023c2dd091a 0x12e01280710392 0xadc36180d7006d)) (q (w 0xc0c16f82e1018e 0x2e1c0ec83b5009e 0x21e443687d509a6 0x21c03d804b10e2) (w 0x15bc0e480470102 0x188416e88e30ba2 0xac01bc0250566 0x1c09181fe8057))) (q (q (w 0x13141218001017a 0xa0c0c585810482 0x11443787590d22 0xac038808700ea) (w 0x132000c025006e 0x113426681f1040a 0x1c402a87ba800f 0xac20487b28057)) (q (w 0x1a341da8b25000e 0x1f144cb81c9170e 0x1e943dc87bb0f7a 0xacc47189b10002) (w 0x15bc012801f05ba 0x2c00185d10076 0x44426400188da 0x111c13a88508007)))) (q (q (q (w 0xed40b240078386 0xae0e48446803f 0x8201bc0a305b9 0x215a010c04901de) (w 0x1a84376803d07be 0xa7400c81470662 0x23642a48039051e 0xac0d382010a86)) (q (w 0x238c152872b0412 0x204159862105ba 0x14c401a807b010e 0x2cea01cc5d1004a) (w 0x945c685831806 0x15bc01c826d0077 0x238c0e480110016 0x14c4001803505ba))) (q (q (w 0x4dc5e94039804a 0x212411380170d1a 0x2cec4f481e50712 0x1cac42a8b8d0b52) (w 0xb74471848d054a 0x20403882b30c42 0x14c442b803500f6 0x15241e280250056)) (q (w 0xac10085430a8e 0x72401d4017804a 0x5c13682dd11c6 0xad400580110072) (w 0xc01a82090002 0xaa200bc0250a62 0x5c3d7403581e2 0x9b401540178022))))) (q (q (q (q (w 0x5c4f88b4d0402 0x2c10480250006 0x70c053401788da 0x94c0fe8205041a) (w 0xae16e848d006e 0x1c45c68051109d 0xb74471856f008e 0x6c2e880110f5e)) (q (w 0x9400180170016 0x4401680428007 0x5c00080030bc6 0x120a000c46d004a) (w 0xc0c075877311f2 0x13640b8817b00e2 0x2e3409281db0c4a 0x1894000812502f6))) (q (q (w 0x1ebc012801103b6 0xe00888130022 0x1f545c3801f03b1 0x54427400b90e2) (w 0x72400540158392 0x1ec0748011002a 0x1040bd80eb00e2 0x23ec09283030182)) (q (w 0x941598a33055a 0x204c00180010062 0x25cc42240018022 0x21c03884d902e2) (w 0x2e52001c2ad11f6 0x640f380130052 0xb84147820102da 0x2e42582ad0cfe)))) (q (q (q (w 0x2c0038b21049d 0xb7c0f082b71096 0x1f4433f803505c2 0xc7a003c2ad0cda) (w 0xfd420c83d30712 0x283c08e8537078a 0x26c24a400b8586 0x23043b988550772)) (q (w 0xa4c10a82ef05e2 0x414352800b0bda 0x20403d807103c2 0x9340b78125010e) (w 0x11ba005c0250386 0xfcc2a6800b0192 0xb5453d8007049a 0x5bc09280250fa2))) (q (q (w 0x1c44b9817110a2 0x1e01280010006 0x213a005c0871089 0x1e012800b000e) (w 0x105c009839b0631 0x1c43a88a53172a 0x2c012856500ea 0x440008025000e)) (q (w 0xf0c07581a2800f 0x19b412981fd004a 0x582009c025055a 0xac24788550b5a) (w 0x19b40e882a50e3a 0x45c07b8171055a 0x3ac3b982b31362 0x6741e1401583fa)))))) (q (q (q (q (q (w 0x940758773002a 0x7f400982d905ae 0x120a009c011109e 0x940ea87730706) (w 0x3ac00980110206 0x1c0fe80f702e2 0x1e23680310002 0x1a009c2c10555)) (q (w 0x1c2ab87c90722 0x250c24140158002 0x15fc149862a802f 0x8e200cc27504e2) (w 0x94c16c8595085e 0x51c36d84d50032 0x212400681dd03ea 0x26c40928773002e))) (q (q (w 0x19b447d80f101ea 0x7f41598041068e 0x14c42758025055a 0xc4008884b0fa2) (w 0x215400a8851108a 0x3600080070022 0x3400ac14902e1 0xc4008800b0062)) (q (w 0xd1c07c400d804a 0x211400a80250022 0x2e3400680310022 0x1262006c011004a) (w 0x1c400988490866 0x4e07b801103fa 0x34000871b000d 0xb5453d8004802f)))) (q (q (q (w 0x40098006800b 0xc400b8171001a 0x215a003c0111026 0x1e40b8400d8022) (w 0xc40fe80eb01ee 0x95411280208027 0x44005401784a6 0x2e01880250026)) (q (w 0x10a42ca82d9002d 0x5c41348a4b09a2 0x3dc07a817b0fa2 0x19b44d880e501e2) (w 0xab415981fd0c4a 0x4e298802505aa 0x4c08182690029 0x44b9800a8027))) (q (q (w 0x14c01f401580e2 0x5c200bc0750ea2 0x5bc4f48015000a 0x4c03880250006) (w 0x78a002c0010016 0x9240b682df03e6 0xf142a58539049a 0x1c420a884f1096)) (q (w 0xa9438182ad0cfe 0x5601282c3141e 0x3e47b800f05c9 0x223c07e84330af5) (w 0x54048800f1796 0x9a4001817102de 0x9400980050206 0x4003800b001a))))) (q (q (q (q (w 0xf0401f40038022 0x3642487510866 0x2702002c0110009 0xe1c1c4845d14da) (w 0x1c456f8441082e 0x7ac0b880f703fa 0x32007c0250206 0x1d40078415078a)) (q (w 0x1c00181fd00e2 0x40c0f5817101ee 0x94000800b000a 0x11b400887af0022) (w 0x92000c0270046 0x241564003889e 0xcc001400581d6 0x8c3d78813108a))) (q (q (w 0x3ac2bc4003804e 0x8c3d787731026 0x2132003c0030746 0x1ebc3b98813000a) (w 0x160008023004a 0x1ebc49c83a70af1 0x121c05588f7005e 0x600080030046)) (q (w 0x943d7801703f9 0x415688fb0046 0x8c24381710156 0x740b84001800a) (w 0x204c0008855000e 0x9c00287730046 0xe24480018022 0x204c3a880f70231)))) (w 0x674001802502e2 0x9c01187af0002 0x22 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h32 h40 h55 h59 h61 h95 h97 h110 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u108 := (R (R u112 (R (R (R Z2482 u104 104) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2485 u104 104) u110 110) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R u98 Z1950 98),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z317,Z4119,Z317,Z317⟩,Z1223,(R u108 Z2252 108),Z3582⟩,⟨Z547,Z1429,(R Z2643 u119 119),Z3823⟩,⟨(R u95 (R u80 Z753 80) 95),(R u98 Z1735 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1070,(R u40 Z2021 40),Z3333⟩,⟨⟨Z345,Z4151,Z345,Z345⟩,Z1259,Z2276,Z3651⟩,⟨(R (R Z590 u16 16) u44 44),(R u95 Z1476 95),Z2682,Z3860⟩,⟨(R u112 (R u80 Z823 80) 112),Z1782,(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,(R u82 Z1120 82),Z2096,Z3462⟩,⟨(R u1 Z414 1),Z1311,Z2349,Z3719⟩,⟨Z648,Z1530,(R (R Z2747 u119 119) u125 125),Z3891⟩,⟨Z917,(R u108 (R u98 Z1840 98) 108),Z2998,Z3978⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1163 95),(R u98 Z2152 98),Z3531⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3787⟩,⟨(R Z693 u16 16),(R u127 (R u95 Z1595 95) 127),Z2789,Z3916⟩,⟨Z964,Z1892,(R (R Z3119 u123 123) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u40 Z1965 40),(R u63 Z3266 63)⟩,⟨⟨Z328,Z4123,Z328,Z328⟩,Z1228,(R u112 (R u108 Z2256 108) 112),Z3594⟩,⟨Z555,Z1446,Z2652,Z3832⟩,⟨(R u95 Z764 95),Z1746,Z2921,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2064,Z3341⟩,⟨⟨Z350,Z4156,Z350,Z350⟩,Z1271,(R Z2300 u61 61),Z3683⟩,⟨Z620,(R u95 Z1485 95),Z2692,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2966,Z3963⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4069 u32 32),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2103,Z3467⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R u63 Z2398 63),Z3733⟩,⟨Z657,Z1539,Z2753,Z3899⟩,⟨Z935,Z1862,Z3010,Z3982⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4103,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u95 Z1172 95),Z2181,Z3540⟩,⟨Z517,(R u95 Z1384 95),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨(R u80 Z700 80),(R u95 Z1600 95),(R Z2802 u114 114),Z3920⟩,⟨(R u18 Z971 18),(R Z1900 u97 97),Z3195,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4034,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1044,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3318⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,Z1236,(R u112 (R u108 Z2261 108) 112),Z3613⟩,⟨Z560,Z1455,Z2656,Z3839⟩,⟨(R u112 (R u80 Z812 80) 112),Z1764,(R (R Z2934 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1100,Z2074,Z3375⟩,⟨⟨(R u40 Z363 40),Z4160,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1282,(R (R Z2324 u110 110) u111 111),Z3690⟩,⟨Z626,Z1500,Z2700,Z3876⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2972,Z3967⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4075 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2114 u97 97),Z3493⟩,⟨(R u65 Z443 65),Z1337,Z2488,Z3741⟩,⟨Z664,Z1546,Z2767,(R Z3903 u32 32)⟩,⟨Z940,Z1872,Z3071,(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,Z1186,(R (R Z2195 u44 44) u59 59),Z3559⟩,⟨Z524,Z1398,Z2610,Z3803⟩,⟨Z739,(R u95 (R u80 Z1640 80) 95),Z2870,Z3924⟩,⟨(R u18 Z983 18),Z1905,(R Z3200 u61 61),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,(R (R Z2010 u111 111) u119 119),Z3325⟩,⟨⟨Z341,Z4143,Z341,Z341⟩,Z1247,(R u112 (R u108 Z2267 108) 112),Z3635⟩,⟨Z564,(R (R Z1471 u31 31) u61 61),Z2678,Z3849⟩,⟨(R u112 (R u80 Z818 80) 112),Z1777,Z2947,Z3955⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,(R u82 Z1109 82),Z2088,Z3434⟩,⟨⟨(R u80 Z387 80),Z4164,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1293 18),Z2335,Z3706⟩,⟨Z632,Z1509,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1827 98) 108),Z2992,Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4079,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1157 95),(R u34 Z2134 34),Z3505⟩,⟨(R u65 Z450 65),Z1355,Z2513,Z3765⟩,⟨Z671,(R u127 (R u95 Z1588 95) 127),Z2782,Z3912⟩,⟨Z953,Z1882,(R (R Z3095 u44 44) u59 59),Z3995⟩⟩,⟨⟨⟨Z310,Z4113,Z310,Z310⟩,Z1212,(R u108 Z2205 108),Z3574⟩,⟨Z532,Z1414,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1666 1) 34),Z2877,Z3929⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1918 34) 40),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4019 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R (R Z1955 u104 104) u110 110),(R u63 Z3235 63)⟩,⟨⟨Z318,Z4120,Z318,Z318⟩,Z1224,(R u108 Z2253 108),Z3589⟩,⟨Z550,Z1433,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨(R u80 Z755 80),(R u98 Z1736 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨Z113,Z4046,Z113,Z113⟩,Z1076,(R u40 Z2027 40),Z3335⟩,⟨⟨Z346,Z4153,Z346,Z346⟩,Z1260,Z2294,Z3661⟩,⟨(R u108 (R u80 Z609 80) 108),Z1478,Z2683,Z3861⟩,⟨(R u80 Z824 80),Z1789,(R (R Z2961 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4065 u32 32),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2097,Z3463⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R Z2351 u48 48),Z3721⟩,⟨Z651,Z1533,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z922,(R u98 Z1841 98),Z3001,Z3979⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1166 95),(R u108 (R u98 Z2157 98) 108),Z3536⟩,⟨(R Z509 u66 66),(R u95 Z1368 95),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R Z694 u16 16),(R u127 (R u95 Z1597 95) 127),Z2793,Z3917⟩,⟨Z965,Z1893,Z3177,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z1969,(R u63 Z3269 63)⟩,⟨⟨Z330,Z4127,Z330,Z330⟩,Z1229,(R u108 Z2257 108),Z3595⟩,⟨Z556,Z1447,Z2653,Z3833⟩,⟨(R u95 Z767 95),Z1752,Z2922,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4050 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),Z2065,Z3343⟩,⟨⟨Z351,Z4157,Z351,Z351⟩,Z1274,(R Z2302 u61 61),Z3684⟩,⟨Z621,(R u95 Z1487 95),(R Z2696 u114 114),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1793 u97 97),Z2968,Z3964⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4071 u32 32),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2106,Z3488⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),(R u63 Z2399 63),Z3735⟩,⟨Z659,Z1541,Z2755,Z3900⟩,⟨Z936,Z1866,(R Z3013 u114 114),Z3983⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4104,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1178 u119 119),Z2183,Z3542⟩,⟨Z518,(R Z1391 u123 123),Z2594,Z3799⟩,⟨(R Z722 u110 110),(R u95 Z1634 95),(R Z2804 u114 114),Z3921⟩,⟨(R u18 Z972 18),(R Z1901 u97 97),Z3196,Z4012⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4035 u32 32),Z88,Z88⟩,Z1048,(R (R Z2006 u104 104) u111 111),Z3319⟩,⟨⟨Z335,Z4131,Z335,Z335⟩,Z1239,(R u112 (R u108 Z2262 108) 112),Z3620⟩,⟨Z561,Z1464,Z2664,Z3840⟩,⟨(R u112 (R u80 Z813 80) 112),Z1765,(R (R Z2935 u59 59) u61 61),(R Z3946 u32 32)⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u82 Z1103 82),Z2076,Z3395⟩,⟨⟨(R u40 Z366 40),Z4161,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1285,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3691⟩,⟨Z628,Z1506,Z2710,Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1800 34) 40),Z2977,Z3969⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4076 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),Z3495⟩,⟨(R u65 Z446 65),Z1341,Z2499,Z3745⟩,⟨Z665,Z1547,Z2768,Z3906⟩,⟨Z941,Z1874,(R (R Z3092 u44 44) u59 59),(R Z3988 u32 32)⟩⟩,⟨⟨⟨Z306,Z4110,Z306,Z306⟩,Z1188,(R Z2196 u59 59),Z3560⟩,⟨Z528,Z1402,(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z742,(R u80 Z1644 80),Z2872,(R Z3925 u32 32)⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),(R Z3201 u61 61),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R u40 Z2014 40),Z3327⟩,⟨⟨Z342,Z4145,Z342,Z342⟩,Z1248,(R u112 (R u108 Z2268 108) 112),Z3639⟩,⟨Z579,(R (R Z1473 u31 31) u61 61),Z2679,Z3854⟩,⟨(R u112 (R u80 Z819 80) 112),Z1778,Z2948,Z3956⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,(R u82 Z1113 82),Z2091,Z3437⟩,⟨⟨(R u80 Z393 80),Z4165,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u18 Z1296 18),Z2336,Z3708⟩,⟨Z633,Z1510,(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2994,Z3975⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1158,(R Z2140 u44 44),Z3506⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2525,Z3773⟩,⟨Z678,(R u127 (R u95 Z1589 95) 127),Z2783,Z3913⟩,⟨Z961,Z1886,(R (R Z3096 u44 44) u59 59),Z3996⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,Z1215,Z2211,Z3575⟩,⟨Z539,(R Z1415 u32 32),Z2624,Z3810⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),Z3930⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z1958,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z319,Z4121,Z319,Z319⟩,Z1226,(R u112 (R u108 Z2254 108) 112),Z3591⟩,⟨Z551,Z1438,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1739 98),(R (R Z2911 u104 104) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R u40 Z2030 40),Z3337⟩,⟨⟨Z347,Z4154,Z347,Z347⟩,Z1265,(R Z2297 u61 61),Z3665⟩,⟨Z618,Z1479,Z2690,Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R (R Z2964 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4067 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2100,Z3464⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),(R u63 Z2394 63),Z3722⟩,⟨Z653,Z1535,(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z926,Z1852,Z3003,Z3980⟩⟩,⟨⟨⟨Z249,Z4099,Z249,Z249⟩,Z1167,(R u98 Z2163 98),Z3538⟩,⟨Z512,(R u95 Z1378 95),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R Z695 u16 16),(R u127 (R u95 Z1598 95) 127),Z2794,Z3918⟩,⟨Z969,Z1894,Z3190,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1039,(R Z1984 u55 55),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z331,Z4128,Z331,Z331⟩,Z1231,(R u108 Z2258 108),Z3596⟩,⟨Z557,Z1452,Z2654,Z3835⟩,⟨(R u112 (R u80 Z807 80) 112),Z1754,Z2932,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2068,Z3349⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1277,Z2320,Z3686⟩,⟨Z622,Z1490,(R Z2697 u114 114),Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2969,Z3965⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4073 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1141,Z2109,Z3489⟩,⟨Z429,(R u82 Z1329 82),(R u63 Z2401 63),Z3737⟩,⟨Z660,Z1542,Z2757,Z3901⟩,⟨Z937,Z1867,(R Z3015 u114 114),Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3543⟩,⟨Z519,Z1394,Z2598,Z3800⟩,⟨Z724,(R u95 (R u80 Z1635 80) 95),(R Z2805 u114 114),Z3922⟩,⟨(R u18 Z974 18),(R Z1903 u97 97),(R Z3198 u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1053,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3321⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,Z1242,(R u108 Z2265 108),Z3632⟩,⟨Z562,(R (R Z1469 u31 31) u61 61),Z2665,Z3842⟩,⟨(R u80 Z815 80),Z1768,(R (R Z2938 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z146,Z4057,Z146,Z146⟩,(R u82 Z1107 82),Z2077,Z3399⟩,⟨⟨(R u40 Z372 40),Z4162,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1288,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3694⟩,⟨Z630,Z1507,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2978,Z3970⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4077 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3496⟩,⟨(R u65 Z447 65),Z1343,Z2511,Z3756⟩,⟨Z667,(R u127 (R u95 Z1583 95) 127),Z2779,Z3907⟩,⟨Z950,Z1880,(R Z3093 u59 59),Z3993⟩⟩,⟨⟨⟨Z308,Z4111,Z308,Z308⟩,Z1189,(R u108 Z2198 108),Z3564⟩,⟨Z529,Z1403,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R (R Z745 u16 16) u31 31),(R u80 Z1646 80),(R u40 Z2873 40),Z3926⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R Z3202 u61 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,(R u40 Z2017 40),Z3328⟩,⟨⟨Z343,Z4147,Z343,Z343⟩,Z1251,(R u108 Z2269 108),Z3641⟩,⟨(R (R Z587 u16 16) u44 44),(R u95 Z1474 95),Z2680,Z3858⟩,⟨(R u112 (R u80 Z821 80) 112),Z1779,Z2958,Z3957⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2093,Z3439⟩,⟨⟨(R Z402 u104 104),Z4166,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1299 18),Z2339,Z3716⟩,⟨Z634,(R Z1522 u32 32),Z2732,Z3885⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2995,Z3976⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1160 95),(R u108 (R u98 Z2145 98) 108),Z3517⟩,⟨Z460,(R (R Z1364 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z690,(R u127 (R u95 Z1592 95) 127),Z2787,Z3914⟩,⟨Z962,Z1887,(R u108 Z3111 108),Z3998⟩⟩,⟨⟨⟨Z315,Z4116,Z315,Z315⟩,Z1217,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z542,(R Z1420 u32 32),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3932⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u40 Z1959 40),(R u63 Z3265 63)⟩,⟨⟨Z320,Z4122,Z320,Z320⟩,Z1227,(R u112 (R u108 Z2255 108) 112),Z3593⟩,⟨Z554,Z1441,Z2647,Z3830⟩,⟨Z761,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2912,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R (R u40 Z2032 40) u48 48),Z3339⟩,⟨⟨Z349,Z4155,Z349,Z349⟩,Z1268,(R Z2299 u61 61),Z3668⟩,⟨Z619,(R u95 Z1484 95),Z2691,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2965,Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4068 u32 32),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2102,Z3465⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R u63 Z2396 63),Z3724⟩,⟨Z654,Z1536,(R (R Z2752 u119 119) u125 125),Z3897⟩,⟨Z934,Z1854,Z3004,Z3981⟩⟩,⟨⟨⟨Z261,Z4101,Z261,Z261⟩,(R u95 Z1169 95),Z2170,Z3539⟩,⟨Z513,(R u95 Z1379 95),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R u80 Z699 80),(R u127 (R u95 Z1599 95) 127),Z2795,Z3919⟩,⟨Z970,Z1898,Z3193,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1997,Z3317⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,Z1235,(R u108 Z2259 108),Z3602⟩,⟨Z558,Z1453,Z2655,Z3837⟩,⟨(R u112 (R u80 Z810 80) 112),Z1763,(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2070,Z3363⟩,⟨⟨(R u40 Z357 40),Z4159,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1280,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3689⟩,⟨Z624,(R Z1498 u125 125),(R Z2699 u114 114),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2971,(R Z3966 u32 32)⟩⟩,⟨⟨⟨Z218,(R Z4074 u32 32),Z218,Z218⟩,(R (R Z1151 u31 31) u55 55),(R Z2112 u97 97),Z3491⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),(R u63 Z2402 63),Z3739⟩,⟨Z663,Z1545,Z2762,Z3902⟩,⟨Z938,Z1868,(R Z3017 u114 114),Z3986⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1185,(R (R Z2193 u44 44) u59 59),Z3553⟩,⟨Z522,Z1397,Z2604,Z3801⟩,⟨Z735,(R u95 Z1637 95),Z2859,Z3923⟩,⟨(R u18 Z981 18),(R Z1904 u97 97),(R Z3199 u61 61),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3323⟩,⟨⟨Z340,Z4141,Z340,Z340⟩,Z1245,(R u112 (R u108 Z2266 108) 112),Z3633⟩,⟨Z563,(R (R Z1470 u31 31) u61 61),Z2673,Z3847⟩,⟨(R u112 (R u80 Z816 80) 112),Z1770,Z2946,Z3951⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,(R u82 Z1108 82),Z2086,Z3405⟩,⟨⟨(R Z374 u16 16),Z4163,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z631,Z1508,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1811 34) 40),Z2991,Z3971⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4078 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,(R u34 Z2125 34),Z3500⟩,⟨(R u65 Z449 65),Z1349,Z2512,Z3763⟩,⟨Z668,(R u127 (R u95 Z1586 95) 127),Z2781,Z3908⟩,⟨Z952,Z1881,(R (R Z3094 u44 44) u59 59),Z3994⟩⟩,⟨⟨⟨Z309,Z4112,Z309,Z309⟩,Z1192,(R u108 Z2200 108),Z3572⟩,⟨Z531,Z1404,(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R Z746 u16 16),(R u34 (R u1 Z1663 1) 34),(R u40 Z2875 40),Z3928⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1916 34) 40),Z3221,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,(R u40 Z2018 40),Z3331⟩,⟨⟨Z344,Z4149,Z344,Z344⟩,Z1256,(R u108 Z2273 108),Z3644⟩,⟨(R (R Z588 u16 16) u44 44),(R u95 Z1475 95),Z2681,Z3859⟩,⟨(R u112 (R u80 Z822 80) 112),Z1780,(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),Z2094,Z3452⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R u18 Z1303 18),Z2348,Z3718⟩,⟨Z638,Z1529,Z2736,Z3886⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1839 98) 108),Z2997,Z3977⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,(R u98 Z2151 98),Z3524⟩,⟨Z471,(R (R Z1366 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3784⟩,⟨(R Z692 u16 16),(R u127 (R u95 Z1594 95) 127),Z2788,Z3915⟩,⟨Z963,Z1888,Z3112,Z4006⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,Z1218,(R u112 (R u108 Z2250 108) 112),Z3579⟩,⟨Z543,Z1424,(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R Z750 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z3934⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
