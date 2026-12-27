import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (lf 155655) (lf 129204361732267) (lf 132505178579089) (lf 3482023)) (node (lf 25840603750407) (lf 132504104607913) (lf 123709622509769) (lf 3490139)) (node (lf 100615985488007) (lf 68723839311917) (lf 7047274535) (lf 1687630)) (node (lf 53330676293663) (lf 12175256455500821782538) (lf 7852679219) (lf 133053792796736))) (node (node (lf 10134610055) (lf 15906218155) (lf 120410953392339) (lf 3522847)) (node (lf 113810124955783) (lf 133602945163411) (lf 68725987057755) (lf 3391851)) (node (lf 50029859659787) (lf 175926223011872) (lf 132506789404873) (lf 123155772080156)) (node (lf 1008911880453079196) (lf 7315529805) (lf 1675403390463148084) (lf 126458467762266))) (node (node (lf 2885902347) (lf 97318524477583) (lf 6241853525) (lf 3309875)) (node (lf 7674638247921714299016) (lf 3691307031) (lf 121510733389981) (lf 3252619)) (node (lf 8043618172539944263826) (lf 118211393167559) (lf 1941613) (lf 138549069316126)) (node (lf 56628003266567) (lf 1504246261309030414) (lf 2007273) (lf 56628003266567))) (node (node (lf 95117487743115) (lf 62126769446953) (lf 5839151127) (lf 3293509)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1585320401323032608) (lf 102264245534736)) (node (lf 1288047087694594062) (lf 5973286921) (lf 1135039063399170220) (lf 105565599039546)) (node (lf 7046766601) (lf 62127843434513) (lf 1711436585663037532) (lf 7046766601)))) (node (node (node (lf 1204363) (lf 1053944579064430763) (lf 132506252353681) (lf 3178761)) (node (lf 96216999387275) (lf 8855301943827497320592) (lf 15101272265) (lf 3375457)) (node (lf 819742003734659206) (lf 103916399665309) (lf 127008828350631) (lf 1884262)) (node (lf 53330676293649) (lf 129206509478091) (lf 16443662563) (lf 123159127523406))) (node (node (lf 13355901063) (lf 12684992653) (lf 120410819158163) (lf 3326245)) (node (lf 7600770206283894702214) (lf 4094074931) (lf 68725718605853) (lf 3244397)) (node (lf 87421711769739) (lf 12953559201) (lf 16175145161) (lf 133051376877596)) (node (lf 434217) (lf 15906480331) (lf 16980549845) (lf 126458870415456))) (node (node (lf 11476770955) (lf 96768768688270) (lf 16443416787) (lf 3506491)) (node (lf 1204243) (lf 100617327796375) (lf 123709890863261) (lf 3375485)) (node (lf 1286173) (lf 118211393151111) (lf 13429734148749316948012) (lf 131953073193006)) (node (lf 127005875314855) (lf 113813078204559) (lf 2072819) (lf 127005875314855))) (node (node (lf 112711552835723) (lf 97318524526737) (lf 119311441649815) (lf 3195211)) (node (lf 14161436819) (lf 12550824091) (lf 123709823844512) (lf 119856431841296)) (node (lf 88521357582479) (lf 15638012103) (lf 1657386792527724592) (lf 126456320278586)) (node (lf 15637749927) (lf 62128917192721) (lf 16980549869) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 8855446076609906966672) (lf 3522833)) (node (lf 113809185431687) (lf 32439284441139) (lf 1558296054712647706) (lf 3514795)) (node (lf 963870386419851398) (lf 139100905906333) (lf 127558852591782) (lf 2064508)) (node (lf 106113677910161) (lf 129206509461643) (lf 16309313747) (lf 133054732320846))) (node (node (lf 92368641532038) (lf 1433647) (lf 133605092909203) (lf 3195179)) (node (lf 82209907429036952849072136) (lf 1548469) (lf 68725987057693) (lf 3408241)) (node (lf 120407060603027) (lf 178126521466952) (lf 59930564976683) (lf 105563719991326)) (node (lf 1482921) (lf 15906611405) (lf 942183) (lf 138553498501216))) (node (node (lf 13624270987) (lf 35737416622125) (lf 16443482325) (lf 3408193)) (node (lf 3422773267) (lf 1499305) (lf 9298167940976811344076) (lf 3506557)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 132507057873069) (lf 113261912113206)) (node (lf 127005875298439) (lf 114363102445710) (lf 1990891) (lf 127005875298439))) (node (node (lf 918820095555379338) (lf 132503030849705) (lf 118761685827734) (lf 3490127)) (node (lf 1237015) (lf 35738222026805) (lf 194621209362531) (lf 131951059927056)) (node (lf 87971601760398) (lf 14027399305) (lf 132506789224625) (lf 138550948364346)) (node (lf 1908905) (lf 123709085573321) (lf 1139544861982818492) (lf 1908905)))) (node (node (node (lf 4765048839) (lf 7315234829) (lf 50033618231379) (lf 3359007)) (node (lf 96217938911371) (lf 102816619602099) (lf 990912328639266970) (lf 3178857)) (node (lf 50031738724379) (lf 1581121) (lf 62129454243881) (lf 105563585773596)) (node (lf 123705863938193) (lf 1053962173398212746) (lf 1099011914909499570) (lf 128657222615126))) (node (node (lf 1812045835) (lf 1360113478899384334) (lf 1089990970819895442) (lf 3457327)) (node (lf 114910844559501) (lf 1499191) (lf 123709890977997) (lf 3539313)) (node (lf 102815008776331) (lf 14228750536) (lf 1630361895557480490) (lf 123155906297886)) (node (lf 30239724216359) (lf 1695823) (lf 843831) (lf 138553901154406))) (node (node (lf 7453250302387237781643) (lf 62126769446959) (lf 1761367) (lf 3547567)) (node (lf 10403094675) (lf 1531963) (lf 1843297) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 1135039063399416012) (lf 126456051843126)) (node (lf 3288670247) (lf 62127843434573) (lf 1925307) (lf 3288670247))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 53332287348809) (lf 3211609)) (node (lf 10256777044238822162438) (lf 68723570860085) (lf 16242262243) (lf 1425454)) (node (lf 35736342749213) (lf 1663051) (lf 132506722107568) (lf 123158187999296)) (node (lf 58827831894059) (lf 123709085573265) (lf 3260675) (lf 58827831894059))))) (node (node (node (node (lf 141838208024582) (lf 102815948431499) (lf 132506252353737) (lf 3514795)) (node (lf 43432789794823) (lf 132503030800529) (lf 15101272279) (lf 3539291)) (node (lf 118208171532423) (lf 68723839311901) (lf 6912794663) (lf 1753174)) (node (lf 35736342732817) (lf 12175328513094859710474) (lf 64329148424243) (lf 138551351017536))) (node (node (lf 11208351879) (lf 12685025453) (lf 133605092925651) (lf 3178789)) (node (lf 113811198697607) (lf 837769598330101906) (lf 53332555816989) (lf 3457387)) (node (lf 50031738740763) (lf 1441187618913386528) (lf 132506789404841) (lf 126454307012636)) (node (lf 1008911880453079184) (lf 7315628109) (lf 16980549875) (lf 128657491050586))) (node (node (lf 5033385995) (lf 96218744414351) (lf 7852466261) (lf 3326259)) (node (lf 7674638256168252850316) (lf 12282388647) (lf 139103322218709) (lf 3342711)) (node (lf 8043618172539944263818) (lf 127007486189767) (lf 68727060930667) (lf 105564793733166)) (node (lf 10847144912192706764806) (lf 1504245711217672206) (lf 2007257) (lf 10847144912192706764806))) (node (node (lf 112709673787531) (lf 62125695639569) (lf 12617969311018801217558) (lf 3342661)) (node (lf 14161207443) (lf 1414162721943142426) (lf 1585320401054597152) (lf 105562780467216)) (node (lf 1288047087694561294) (lf 7047028745) (lf 1974385) (lf 113262180548666)) (node (lf 11879653543) (lf 62128917192781) (lf 1711436585663037500) (lf 11879653543)))) (node (node (node (lf 9799024774) (lf 1053937981860438154) (lf 8855446076609906966728) (lf 3178765)) (node (lf 113809185431691) (lf 8855301943827497287824) (lf 1008925627905638600) (lf 3408225)) (node (lf 963857191810515078) (lf 103916399599773) (lf 127558852821190) (lf 1917034)) (node (lf 88521357631633) (lf 113813212455051) (lf 16443662547) (lf 126457662455886))) (node (node (lf 13356032135) (lf 15906349229) (lf 133604958691475) (lf 3162407)) (node (lf 7600842263877932630150) (lf 7852171315) (lf 68725987057749) (lf 3309933)) (node (lf 102815008792731) (lf 12953460897) (lf 16175145129) (lf 138548935098396)) (node (lf 434221) (lf 14832771277) (lf 16980549813) (lf 128657893703776))) (node (node (lf 13624254603) (lf 96768768655502) (lf 14295916693) (lf 3522875)) (node (lf 1812127763) (lf 100617260679318) (lf 139103322218653) (lf 3391869)) (node (lf 85837127663781805736280076) (lf 127007486173319) (lf 13429788191944845393964) (lf 138550143057966)) (node (lf 100617059360903) (lf 114363102478534) (lf 2072811) (lf 100617059360903))) (node (node (lf 112710479126669) (lf 132503030849709) (lf 118211661586583) (lf 3359055)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 123709823778976) (lf 123154966773776)) (node (lf 720663361889681550) (lf 13490512009) (lf 1657386792259289136) (lf 128655343566906)) (node (lf 1450153) (lf 123709085573325) (lf 16980549853) (lf 1450153)))) (node (node (node (lf 4764852231) (lf 7315234859) (lf 8855446076609906933904) (lf 3277079)) (node (lf 96217938927759) (lf 32439284424723) (lf 1558296054712582170) (lf 3539297)) (node (lf 1269787) (lf 9298023808194401697964) (lf 127008761233574) (lf 86871887822876)) (node (lf 123705863954577) (lf 1053962173398221003) (lf 16309313715) (lf 138552290541646))) (node (node (lf 109962438189190) (lf 26941189349391) (lf 1089990970954121427) (lf 3309867)) (node (lf 88520417992841) (lf 1482901) (lf 68725718556701) (lf 3457393)) (node (lf 120407060603019) (lf 1679561) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 1482925) (lf 14832738445) (lf 942167) (lf 128658296356966))) (node (node (lf 11476885643) (lf 35737416622121) (lf 14832803989) (lf 3473729)) (node (lf 5570256915) (lf 1581237) (lf 9298167940976811344028) (lf 3539325)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 139104396091597) (lf 117659958689846)) (node (lf 819750800968704134) (lf 113813011087502) (lf 1990875) (lf 819750800968704134))) (node (node (lf 1171471) (lf 106114751783057) (lf 118211594469526) (lf 3539279)) (node (lf 30238650327059) (lf 35738222026797) (lf 133606435250403) (lf 138548129792016)) (node (lf 87421510402190) (lf 15638143177) (lf 132506990739664) (lf 113262583201856)) (node (lf 1400875) (lf 132505178595529) (lf 3162371) (lf 1400875)))) (node (node (node (lf 9597689991) (lf 11879686315) (lf 63228026216531) (lf 3408159)) (node (lf 113810124955787) (lf 133602945179827) (lf 1810525) (lf 3309929)) (node (lf 32437673615379) (lf 35738221944865) (lf 62129453998121) (lf 113260167282716)) (node (lf 123708011454621) (lf 1679437) (lf 2007157) (lf 131955757547606))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 1089990970954113170) (lf 3506479)) (node (lf 114910844559497) (lf 30239992635415) (lf 139103322218715) (lf 3309941)) (node (lf 120407194820747) (lf 1630279) (lf 15906726059) (lf 126454441230366)) (node (lf 56628003282983) (lf 44535523139599) (lf 712759) (lf 131957099724906))) (node (node (lf 1155085) (lf 62125695688721) (lf 5973401683) (lf 3178821)) (node (lf 12013707411) (lf 33539064422427) (lf 53332555800657) (lf 86871082516496)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 1135039063399415980) (lf 128655075131446)) (node (lf 2751782921) (lf 62127843434569) (lf 1794235) (lf 2751782921))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 1549287205854937160) (lf 3359067)) (node (lf 100615985488019) (lf 68723570860077) (lf 1892455) (lf 1490998)) (node (lf 53328528793629) (lf 58829979623499) (lf 1085497268139327664) (lf 126456722931776)) (node (lf 10994736881380184383498) (lf 132505178595473) (lf 3293443) (lf 10994736881380184383498))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 123709085524113) (lf 3547567)) (node (lf 43433863667727) (lf 132504104607889) (lf 14564384969) (lf 3244381)) (node (lf 118209782210711) (lf 68723570810909) (lf 128108608643271) (lf 1785946)) (node (lf 53328528777233) (lf 12175328519691929477130) (lf 7718330451) (lf 117661569302606))) (node (node (lf 13355835527) (lf 11879686285) (lf 118211795902611) (lf 3195173)) (node (lf 113811198828687) (lf 1089971177462849682) (lf 68725718605909) (lf 3506539)) (node (lf 85231410240267290920763402) (lf 175926222913568) (lf 15638257865) (lf 128653330300956)) (node (lf 1008911880453062800) (lf 14027432139) (lf 16443662549) (lf 131956025983066))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 14564368595) (lf 3359035)) (node (lf 7674638256168252850312) (lf 12282388631) (lf 123709890928797) (lf 3187075)) (node (lf 8043618171440365453450) (lf 127008023060679) (lf 68727060930637) (lf 113261375242286)) (node (lf 100617059377319) (lf 114912858300615) (lf 1908953) (lf 100617059377319))) (node (node (lf 95118293049483) (lf 62126769446929) (lf 119311441748167) (lf 3342663)) (node (lf 12013756563) (lf 12685107379) (lf 123709890896033) (lf 113259361976336)) (node (lf 88521357615255) (lf 14027399367) (lf 1657386792527921232) (lf 119859250413626)) (node (lf 1384615) (lf 53331750395921) (lf 1711436585662906428) (lf 1384615)))) (node (node (node (lf 2617319431) (lf 1053944578930204810) (lf 8265082710607389065360) (lf 3457297)) (node (lf 87420906365063) (lf 8855301943827363070096) (lf 1794139) (lf 3473761)) (node (lf 963870386419851410) (lf 106115557138589) (lf 127558852821158) (lf 1966192)) (node (lf 106113677910173) (lf 129207314800843) (lf 134706483716307) (lf 128656685744206))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 133605361377491) (lf 3211559)) (node (lf 1187857) (lf 7852236853) (lf 53332555767837) (lf 3285391)) (node (lf 120407194837147) (lf 106115489988768) (lf 1080992019110232232) (lf 100066161770526)) (node (lf 160532187676712) (lf 15906513101) (lf 16443416757) (lf 131956428636256))) (node (node (lf 10403045515) (lf 96218677297294) (lf 14832836821) (lf 3350935)) (node (lf 3422740499) (lf 1499317) (lf 139103053717661) (lf 3416479)) (node (lf 121506840682651) (lf 127008023044231) (lf 139104396091627) (lf 102266795671606)) (node (lf 127005875364007) (lf 936862535504150670) (lf 2072795) (lf 127005875364007))) (node (node (lf 112711552868493) (lf 106114751783081) (lf 118761685926086) (lf 3408207)) (node (lf 98966516703378) (lf 846779546229620890) (lf 123709555343520) (lf 126453501706256)) (node (lf 87971601793174) (lf 14564335817) (lf 132507057856721) (lf 131953878499386)) (node (lf 15637815465) (lf 132505178595533) (lf 16980484317) (lf 15637815465)))) (node (node (node (lf 2617434119) (lf 4094042157) (lf 8855446076609772716176) (lf 3244315)) (node (lf 113810124972175) (lf 63225878437907) (lf 1558295504352788506) (lf 3195235)) (node (lf 32437673631771) (lf 9298023808194401697948) (lf 1908841) (lf 100066027552796)) (node (lf 123708011454623) (lf 1053955576194228362) (lf 16309182643) (lf 119861129461846))) (node (node (lf 109962438246537) (lf 1360113478899417126) (lf 981902380739747986) (lf 3359023)) (node (lf 97317584773263) (lf 2007221) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 102815008776339) (lf 1745097) (lf 1630362445917470762) (lf 117658348077086)) (node (lf 12081004712) (lf 15906480269) (lf 942135) (lf 131956831289446))) (node (node (lf 13624369291) (lf 62125695688745) (lf 16443416725) (lf 3506497)) (node (lf 5570453523) (lf 1581225) (lf 9298167940976811278492) (lf 3383707)) (node (lf 8117414157133615939732) (lf 1646665) (lf 139104396091565) (lf 119858981978166)) (node (lf 1035923583082487942) (lf 1712209) (lf 1990843) (lf 1035923583082487942))) (node (node (lf 43431850270727) (lf 132504104607919) (lf 1777753) (lf 3162451)) (node (lf 30238650327047) (lf 35738222026781) (lf 15705358563) (lf 1277980)) (node (lf 1318945) (lf 14564270217) (lf 132506990739632) (lf 117660629778496)) (node (lf 32438747504683) (lf 114912858284177) (lf 3187075) (lf 32438747504683)))) (node (node (node (lf 11208302727) (lf 12684992683) (lf 63228026183699) (lf 3473695)) (node (lf 113811198697611) (lf 102816619585683) (lf 53332555817045) (lf 3342697)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 1621353597059530792) (lf 117658213859356)) (node (lf 123708011454609) (lf 7315497035) (lf 68727329415253) (lf 138552827412566))) (node (node (lf 2885804043) (lf 97318524510375) (lf 5973385299) (lf 3522863)) (node (lf 114910844690577) (lf 3691405351) (lf 123709890977949) (lf 3342709)) (node (lf 120409073901723) (lf 56630151012359) (lf 130307900137643) (lf 128653464518686)) (node (lf 30239724199943) (lf 1504246261309063238) (lf 1684408939645157430) (lf 138554169589866))) (node (node (lf 9887797121271134789642) (lf 62126769446957) (lf 5973401671) (lf 3195205)) (node (lf 14161191059) (lf 1414163272303001642) (lf 1585320401323098192) (lf 95667175669776)) (node (lf 1302559) (lf 7047094345) (lf 1080994218401956012) (lf 131953610063926)) (node (lf 7046766631) (lf 62128917192783) (lf 1135040162709586106) (lf 7046766631))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 123709622509781) (lf 3391835)) (node (lf 118208171532435) (lf 68723570860061) (lf 7047274595) (lf 1523770)) (node (lf 35736342749201) (lf 58829979639883) (lf 1990771) (lf 128655746220096)) (node (lf 102816082665643) (lf 132506252353741) (lf 3326211) (lf 102816082665643))))) (node (node (node (node (lf 1204359) (lf 129204361715851) (lf 132505178546321) (lf 3383707)) (node (lf 87420906365067) (lf 7084346957107568115856) (lf 15101272277) (lf 3318163)) (node (lf 118209782145159) (lf 106115557187757) (lf 128108608413863) (lf 1835104)) (node (lf 53330676293661) (lf 120410416455883) (lf 7718199347) (lf 119860592590926))) (node (node (lf 11208417415) (lf 15906250925) (lf 133605361361107) (lf 3309861)) (node (lf 6420178585566483398790) (lf 1089973376486105234) (lf 68725718605901) (lf 3539307)) (node (lf 87421711769747) (lf 1441187618913386528) (lf 15638257833) (lf 131951865233436)) (node (lf 368681) (lf 14832738507) (lf 16443662517) (lf 138553095848026))) (node (node (lf 10403029131) (lf 96768768688294) (lf 14832804051) (lf 3391803)) (node (lf 7674638256168252833928) (lf 12282290327) (lf 139103322218701) (lf 3219847)) (node (lf 8043618172539877081226) (lf 127008023109831) (lf 68727060930605) (lf 119858445107246)) (node (lf 127005338443943) (lf 114912858267791) (lf 16376463576) (lf 127005338443943))) (node (node (lf 112710479093899) (lf 106114751783085) (lf 119311441748119) (lf 3162443)) (node (lf 14161240211) (lf 12550824107) (lf 123709823844560) (lf 117657408552976)) (node (lf 88521357615247) (lf 14564270279) (lf 1657386792527921200) (lf 123157785346106)) (node (lf 11342766217) (lf 62128917192777) (lf 1711436585126035516) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 1053944579064422538) (lf 8855378520966094717072) (lf 3490065)) (node (lf 96216999387271) (lf 1466419) (lf 1558296054712647754) (lf 3490145)) (node (lf 963870385950048390) (lf 106115557073053) (lf 1044962122311188646) (lf 1982578)) (node (lf 123705863954589) (lf 120410416439435) (lf 134706483585203) (lf 131955220676686))) (node (node (lf 1188989886728839174) (lf 8707709976289488486540) (lf 120410953375891) (lf 3309863)) (node (lf 82209907429036952849072140) (lf 1482931) (lf 68725987057741) (lf 3375473)) (node (lf 102814874558611) (lf 696393) (lf 1925227) (lf 102265185058846)) (node (lf 1417385) (lf 14027432077) (lf 1135041812513849524) (lf 133055940280416))) (node (node (lf 11476787339) (lf 1450033) (lf 14564368533) (lf 3375425)) (node (lf 5570224147) (lf 1581239) (lf 139103053652125) (lf 3473789)) (node (lf 103914654638221) (lf 963883583378350214) (lf 132507057873101) (lf 105565330604086)) (node (lf 127005338427527) (lf 114363102478478) (lf 2072763) (lf 127005338427527))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 118761685926038) (lf 3457359)) (node (lf 116560313360530) (lf 1548349) (lf 1859683) (lf 128652524994576)) (node (lf 87971601793166) (lf 15638077641) (lf 132507057856689) (lf 133053390143546)) (node (lf 1384585) (lf 114912858316945) (lf 16980484285) (lf 1384585)))) (node (node (node (lf 4764917767) (lf 7315365933) (lf 1728595) (lf 3522845)) (node (lf 113811198713999) (lf 11289920813158069854226) (lf 14832853203) (lf 3309923)) (node (lf 50029859676187) (lf 9298023808194401632412) (lf 62129454243913) (lf 102265050841116)) (node (lf 106113677893777) (lf 1053962173263995018) (lf 133605898215603) (lf 123159664394326))) (node (node (lf 1138699) (lf 1360113478899417102) (lf 1089988771796639890) (lf 3408175)) (node (lf 114909770817679) (lf 12685058197) (lf 123709890978005) (lf 3506545)) (node (lf 120407194820755) (lf 1745101) (lf 1630362445917274154) (lf 119857371365406)) (node (lf 1368103) (lf 8707854109071898132620) (lf 843863) (lf 133056342933606))) (node (node (lf 13624500363) (lf 35737416622097) (lf 9003002018649834406036) (lf 3522881)) (node (lf 10134659219) (lf 105565331554472) (lf 9298154428528259072156) (lf 1179664)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 132507057627309) (lf 123157516910646)) (node (lf 1035927981128999046) (lf 53331750412365) (lf 1925339) (lf 1035927981128999046))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 53332287348821) (lf 3359063)) (node (lf 47832447049751) (lf 68723839311931) (lf 16242229475) (lf 1294366)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 132506990543024) (lf 119859653066816)) (node (lf 32438747488267) (lf 132506252353743) (lf 3227907) (lf 32438747488267)))) (node (node (node (lf 13355786375) (lf 11611234445) (lf 12470512451469814947858) (lf 3490079)) (node (lf 96217938911367) (lf 133603213631667) (lf 53332555817037) (lf 3359083)) (node (lf 32437673615371) (lf 175926223011888) (lf 16175145191) (lf 119857237147676)) (node (lf 864779649745649808) (lf 6241787981) (lf 68727329415221) (lf 123159932829786))) (node (node (lf 5033287691) (lf 97318524510351) (lf 7852433491) (lf 3162419)) (node (lf 6493974569610265067656) (lf 3691405335) (lf 121510733455517) (lf 3211639)) (node (lf 8043492070650799079562) (lf 12027736550504451858438) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 56628540203047) (lf 1504246261309063182) (lf 16443580633) (lf 138554572243056))) (node (node (lf 86321394720907) (lf 62125695672337) (lf 5973401623) (lf 3227973)) (node (lf 10403111059) (lf 1414163272303001626) (lf 1585320401323098144) (lf 100065222246416)) (node (lf 1288047087694594070) (lf 7047159881) (lf 1135037413930401964) (lf 138550679928886)) (node (lf 7046832169) (lf 53331750412305) (lf 68726792364093) (lf 7046832169))) (node (node (lf 43432789794827) (lf 106114751733905) (lf 14564384981) (lf 3473755)) (node (lf 118209782145171) (lf 68723839311925) (lf 7047274567) (lf 1572928)) (node (lf 53328528793617) (lf 58829979607051) (lf 7852679251) (lf 131954281152576)) (node (lf 96218878664843) (lf 123709085556881) (lf 3350935) (lf 96218878664843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0e12d82650e85 0x1d0c36e82590dc5 0x1d0e1b683388dbb 0x1f061e98365079d) (w 0x193c30cc6d50c31 0x193a3e2c15f0f87 0x1f0c19147c78daa 0x1f2e091815e8f93)) (q (w 0x25c3e6c3ef079d 0x195e30286568f9f 0x187c19286030ca9 0x1f4e09187668fa3) (w 0x2a3eac4f30a15 0x1b5431a47d78862 0x1f6e0c084e28fb3 0x1f763d081230ed1))) (q (q (w 0x1a223efc0210015 0x1f8e0b187e18c32 0x1bb2322c6d50c89 0x1b6a3f2c7b507d2) (w 0xb2a3f3c73f07d2 0x1f1c31a47e983ca 0x1fae01083d08c6b 0x1d0a3f6c0510015)) (q (w 0x1fc61e887ef874a 0xce23f9c6d50d5d 0xce23fac3ef07ea 0x181431047f78716) (w 0x197c36086a88ff3 0x183a2a5c3310a96 0x1aa635b860f8d22 0xc923fdc7d90d5d)))) (q (q (q (w 0x1ad430e47fd84b2 0xbd439347ff8c72 0x9340f181d69003 0x48c0b048038492) (w 0xf4a403c181100b 0x7e411b47f18fe2 0x6040be86ea9013 0x20360c981709017)) (q (w 0xa5c31186c50c7d 0x4140b9463f835a 0x204617b831e901f 0x204e2bc83ad0ae9) (w 0x11c200ec01d0065 0xce240ac36506da 0x205e1b2835107da 0xa8a40cc7ff02c1))) (q (q (w 0x1914327481b855e 0x207e2a68572903b 0x14323f7c4450fdd 0x1f0c0b14821839a) (w 0x81400548238646 0x1b2c366868a904b 0x20a61fb84ec904f 0x2a415c0a502dd)) (q (w 0x1a3a416c74b0132 0x20c632a882f8d22 0x1ad4337483389c2 0x20d620184ec8cdf) (w 0x18ec338c6910ce1 0x20e611c83c1106f 0x194241dc7e109c1 0x19ea41ec6cb0d9a))))) (q (q (q (q (w 0x2106344883f8daa 0x191a421c6030c91 0x211e30d88458d9a 0x1b22421c8430d01) (w 0x20cc1914849907e 0x49c094800a9097 0xcc42ff8662909b 0xfc419c484f8c52)) (q (w 0x13a427684c70986 0x214e1a383ca90a3 0x130e26384c30671 0x11b242ac2270659) (w 0x2943c34857885a 0x180431c47478e8e 0x216632982390c73 0x50242dc09b0015))) (q (q (w 0xce20a0c1430012 0x4ec005414387d6 0x1b5433b485d826e 0x15ac30286b88cef) (w 0x2186302863c90bf 0xb2a431c2670659 0x1b343654865839a 0x180e301861e90cf)) (q (w 0x187e09c809b02dd 0x922133c2670369 0x196c1984869814a 0x6b42ff862890d7) (w 0x18a604c816e8bff 0x6b2133c26d04cd 0x1f64344426d8c4a 0x20c419146258472)))) (q (q (q (w 0x21be217846e90db 0x21c609c81350015 0x4e4439c09902e5 0x216e42d877290eb) (w 0x1e0243bc0a502e5 0x1c3a3bac7750b66 0xe3c00548798ba6 0x21f614e800a90f7)) (q (w 0x21ea43fc8590645 0x1b54335487b81c6 0xf04441c6891103 0x221e366867c910b) (w 0x22263dc851f0f7d 0x1d2e3a582750f7d 0x1872445c5a30b8d 0x223e1e0888d8cde))) (q (q (w 0x29a448c27b0659 0x224e1e883cb00a2 0xe9c25c814100b1 0x22560e685108283) (w 0x15c44bc1cd0499 0x2741e883cf06a6 0xbdc17a872a9133 0x1da417a87229137)) (q (w 0x1ca417a876e913b 0x1dbe3e881628e53 0x58a44fc2050491 0x562450c2390ffe) (w 0x11ba451c4cf0622 0x45439148a5884a 0x15e2453c7690e76 0x1052454c36d06e6)))))) (q (q (q (q (q (w 0xf441e9836d074a 0x22b630086b29157 0x1c843d884a90f3d 0x15861d68560915f) (w 0x22c619a83370829 0xf4236ac6d50d3d 0x7e417048b38696 0x95c19248b585fa)) (q (w 0x22e642c8324916f 0xe5a45dc7fb0acd 0xeb42af48bd874a 0x23062bc8575117f) (w 0x1f1c34f48c383e2 0x23160f582868d3f 0xc82463c0a10015 0x232e2f288c9907a))) (q (q (w 0x2a466c12702d9 0x234608188cf81fa 0xb7a469c21b0369 0x6d246ac321103a) (w 0x1b142f948d783d6 0x23660d680030c46 0x8ea46dc0a50df1 0x18d419148dd83f2)) (q (w 0x17cc00148df846e 0xd941a945f38bea 0x238607d800a8beb 0x219c35848e38202) (w 0x239e01483d091cb 0x17d61e985f5079d 0x18da474c21b0419 0x191e32388eb8d9a)))) (q (q (q (w 0x23a612688e90495 0xce2476c81d05c1 0x181432548ef87e6 0x192e17e871e8c0b) (w 0x5c2478c6450d91 0x12c42f048f38142 0x23de1c683d291eb 0x194a335c7f30cd5)) (q (w 0x2a300c6b30c02 0x22ec11b46b3813e 0x1a8e35a86a28fe7 0x22ee10e82230491) (w 0x14da47cc1e30491 0x1b3435048fb83f2 0x1fee3fd823691fb 0x19d2350c8eb0d41))) (q (q (w 0x6d233ac65b0d8a 0x1b1433348eb8aaa 0xcc41c0865b0ccf 0x196e1fb84e68703) (w 0x1bc247fc1950ded 0x9643a4c74904ae 0x1b743a449018462 0x240e2a185e68e93)) (q (w 0x11bc482c36706a1 0x39c005490788e6 0x12041a084709213 0x24362a185689217) (w 0xce2487c34707a5 0x12dc27349118972 0xbf438c491388fa 0x9c0158472922b))))) (q (q (q (q (w 0x24662268338922f 0x246e1d5881508de 0x216a48ec3410795 0xa3242dc7730142) (w 0x1fbc238491f8366 0x11f424083388fdf 0x24861a4847288fb 0xce2491c18f09d5)) (q (w 0xa3c16549258912 0x24a60fc8760924f 0x16ba495c4470671 0x2442496c5c7056a) (w 0x6bc1444911896e 0x13040d242898516 0x14542cd85c68517 0x171c0f8852c925f))) (q (q (w 0x24ce0f5828c9263 0x24d6125824d03fe 0x234249bc2070499 0xfc40a149398722) (w 0x215611588548287 0xf2a49dc0a507a5 0x217c31e493d87ee 0x217e0f281d48c7b)) (q (w 0xac4196493f8596 0x181c36485e69283 0xa4414988d88c0f 0x11bc22384e88527) (w 0x2426484846e9287 0x5ba4a2c4030671 0xc3c0ad4947810e 0xa7e14f82ca9293)))) (q (q (q (w 0x252e27683ab09d1 0x6b24a6c4050671 0xdb4274484f909e 0x64c0b7494f89d6) (w 0x38c0874951810e 0x25561b3834e92a7 0x1352436c86d09bd 0x138a269c4d3066e)) (q (w 0x1a4435b44d587d2 0x2566216846e92af 0x256e02680230015 0x11ba4aec1f10b8d) (w 0x9224afc47306ce 0x41c005496184e6 0x213a4b2c0ff12c7 0x1b3430d42198432))) (q (q (w 0xdbc1b28510909f 0x25a6241846e92cf 0x103a4b5c3030641 0xcd427384e90332) (w 0xec42af496d866e 0x123c303867a92df 0xefc44184dc8c0f 0x150c299497187ba)) (q (w 0x7c1b5803292e7 0x15e24bac1ef06d7 0x213c33e49778a3e 0x48c24987cb0cfb) (w 0x24962438924909f 0x124a4a2c3fd1289 0x25ba4bcc37d022e 0x25ee2bc8573044e))))))) (q (q (q (q (q (q (w 0x2c4bec1ff0369 0x138a4bfc1cf038e 0xf7c4c0c1610fc2 0x4540af498380f2) (w 0x1b5c0bb86f4930b 0x26261a38472930f 0x9324c5c4a10925 0x1341e748f991f2)) (q (w 0x210426f498d80aa 0x1a3a4c8c491131f 0x19e423d468f92ae 0x11ee198865d0d8e) (w 0x19e628b83e70ac9 0x15924abc2d50369 0x148c286499387ba 0x198c19849958392))) (q (q (w 0x265e41e85e68cc7 0x57a2b6c56d0b8d 0x5d40b747e18fc2 0x11b4014846e9333) (w 0xf3c01283ca9337 0x267e17e82de933b 0x1b2e36686cb0bcd 0x1b364cd835108d9)) (q (w 0x26861e5899d06a5 0x139a4d1c4831261 0x210427049a58906 0xec41d684e6934f) (w 0x26ae22489309353 0x14324d6c2d10369 0x14324d7c52703ca 0xcc24d8c5270392)))) (q (q (q (w 0xac1a7465f8cbe 0x144a4d9c50b0a1a 0x147c2e349b58696 0x26e601183d0936f) (w 0xb8a4ddc68909c1 0x7a429649bd8246 0x27060918492937f 0xcc201fc03f0709)) (q (w 0x6544a543858cc2 0x1aee35d85a08cc3 0x6d24e1c4830d99 0x18840b149c58a56) (w 0x1382310c65901e2 0x271e03c83bf1106 0x138a33ac6750661 0x1a443404885910a))) (q (q (w 0x19ee3e3867a8d03 0x6d2348c27b0369 0x272614187c784fa 0x272e275844d09d9) (w 0x11b24e6c0e10015 0x23c42f249cf868e 0x274e28f857293a3 0xf024eac07902c1)) (q (w 0x223c0b049d78676 0x79c00e488f80f2 0x79e18c8748803b 0x24da3a4c06f1145) (w 0x13144b648a38132 0x5062648140926f 0xa49ac0991269 0x17f400145fb8bf6))))) (q (q (q (q (w 0x17de2fb80028bfb 0x6b2001c5f90005 0x189c0d645f98c46 0xcc632e8330835b) (w 0x16f2311c6bf0b79 0x1ad430645bd8d86 0x184632c86108c1b 0x18aa30bc6590c2d)) (q (w 0x1b1c34a46278d8a 0x18c636386308c57 0x9b232cc6c70cd1 0x1b1c198426d8d8e) (w 0x17de36085f68663 0xa32ec6c10cbd 0x1a1c2fd40038d5a 0xe1634383848bf7))) (q (q (w 0x17f2321c64d0c85 0xecc0a045fd8c9a 0x193600288988283 0x19b232fc17f1305) (w 0x4644cf4669910e 0x1a1e162881a8cdb 0xc8234ac0230595 0xec42bb46ad85ea)) (q (w 0x24fa35fc32b0d6b 0x14da360c00701c6 0x18042b442db85b6 0x1b1633e81608d87) (w 0x5ba363c88d02c1 0xe5a44cc0730226 0xf441e5896d80a2 0x15e4113855e9307)))) (q (q (q (w 0xc042ff499f8ae6 0x276e09c800a93b3 0x4642f388490925 0x26da4eec2fd0952) (w 0xc3c19649df8b4a 0xbdc300832293c3 0x2796254897893c7 0xc8a4f3c8ad0ad1)) (q (w 0x38c21a49e9932e 0x35c15b80ee93d7 0x35e0b6815302ae 0x13241ff819909d5) (w 0x1b0e3618322856f 0x512363c6c7077d 0xf8436349ed800e 0x147c4bd49ef80f2))) (q (q (w 0x150412789e893e3 0x27a628f85730af2 0x277a4f9c34d08e5 0xbbc19649f5890e) (w 0x17924fcc24f13ef 0x212424849fb90ce 0x150c1be860693fb 0x27fe16989568c0f)) (q (w 0x15da500c67d0921 0x280e12785e70a82 0xbf408c89fd0bc9 0x281633783c293fb) (w 0xc9e3698657064d 0x144002835307a1 0x28264d08397140f 0x11c2505c2790369)))))) (q (q (q (q (q (w 0x21c0054a0d81e2 0xe1434d4a0f811a 0x15241c286aa9423 0x1aae04681708a93) (w 0x178a4fec4a913f9 0xc1c1964a1390ce 0x150c2b24a1584f6 0x15fc4e8866c942f)) (q (w 0x26ca2bfc4a90b0e 0x105c23745878a3e 0xc94300856a93a3 0x45c25484909433) (w 0x1b0607486c09437 0x56c0ab80d901dd 0x287e0128472943b 0x143220fc675083d))) (q (q (w 0x20bc26e4675836e 0x133426783389443 0xcec20b846c899b 0x38c21c44cf891e) (w 0x142a511c47108da 0x142a512c3450a42 0xdbc2ba4a27868a 0x38c0054a298aee)) (q (w 0x197434284b49457 0xf0401f83bc896b 0x197608389f2807f 0x1432342c5ff0d39) (w 0x11c24f9c51306d2 0x20ec0af4a2d869a 0xdb41b9881e945f 0x28c64a284ea903f)))) (q (q (q (w 0x28ce19a83651445 0x28d619a83451445 0x14861998521133d 0xce2500ca0102bd) (w 0xc8225fc4c1097e 0x28de34984c18cae 0x27a451cc3d509c2 0x28ee0818a2c93d3)) (q (w 0x179a508ca110a39 0x12c417e84e1104e 0x142c01581d2904f 0xabc1534a3d8a1a) (w 0x4040e882a78596 0xd142428470947f 0x290e467846e9483 0x5cc238807313ad))) (q (q (w 0x2916294833893af 0x291e242847f0671 0x289a524c5250a15 0x41c5164a278a4a) (w 0x142c1b389b29497 0x293e228892c949b 0x1d0a528c51f136e 0x24b23a1c44d0756)) (q (w 0x15ca529c3350a52 0xbdc1904a558a9e 0x296617b832294af 0x9c0f282c703a5) (w 0xd1452dc4710a1e 0x297e013810894bb 0x298619a836f1259 0xb2a531c5150a15))))) (q (q (q (q (w 0x24bc2b24a65853a 0x219c34688ad0bc2 0x134005492f8d16 0xc30980f894cf) (w 0x14ac0f585748007 0x16ac0da40f98a9a 0x29a610d82868c27 0x29ae1d283a71349)) (q (w 0x16ba4f1c9e30ad5 0x21b2536c52d0362 0xa640da4a6f85ee 0x29ce420849294e3) (w 0x15ea52ac94514a9 0x27a22bdc55704fa 0xdb42904a7585ee 0x1684197851c94ef))) (q (q (w 0x29e641786a4865f 0x122e19983370915 0x285a53dc0ef02b1 0x13cc5134a7d87ba) (w 0x2a06002810894ff 0x2682541c3470a15 0x11c2542c3cb06ce 0x24c23f5c3490fd6)) (q (w 0x2a543c3350b52 0xe0a544c0910116 0x7521c1c86b0cce 0x15a2333c52b0a3e) (w 0xd045114a8b8d1e 0x13c1e74a8d866a 0x97413085fe951f 0x2a4601181d284bb)))) (q (q (q (w 0x17fc34e86bd065d 0x17fe1c286ba865f 0x17fa35dc3a71231 0xf3a156c2ad0886) (w 0x3fc23749198722 0x178254ac4311527 0x1f32156c5e7055a 0xea42b947cd8712)) (q (w 0xfb428f8853152f 0x2a6e1c483ca9533 0x267a477c3ed11dd 0x2a7619c83f30a52) (w 0x11ba48ec3f31239 0xe244d04a9f8862 0x7ac2bc4aa18666 0x214c4b683d09547))) (q (q (w 0x1540b7496d868e 0x267a553c3d3154b 0xda44cf4a97952e 0xccc2e985d11306) (w 0xe9c4954aa987e6 0x2aae34784e29257 0xf2424c4aad8aca 0x7444da43c988e6)) (q (w 0x7441a58510936b 0x2ac62228438955f 0xd1c23880e3139d 0x39c06f89889567) (w 0x29261a18a48956b 0x15aa55bc1e303a5 0x10c42364ab98d1e 0x3ec0b64abb8682)))))))) (q (q (q (q (q (q (q (w 0x2afe42182e0957b 0xccc1b3881f1305 0x2b062288338903f 0x13b427584890985) (w 0x2b1636289e49587 0x2b1e19c83b10ae5 0x142a564c55513fd 0xfac4924acb8a3e)) (q (w 0x2b3e2e9892c959b 0x2a2e1f48a8b09a9 0x124213fc27f1415 0x14542b54a0b8232) (w 0x28ae0138a2a95a3 0x29ba569c34908e1 0xbd451b4a6f8942 0x12844198a5895ab))) (q (q (w 0xf4c1f7839695af 0x2b6e17e85e695b3 0x243256ec99714b1 0x18d411b4adf8c02) (w 0xc2c18481b495c3 0x2b9617f832095c7 0x2b9e12882530bf1 0x2ba617b88ed14b1)) (q (w 0x2bae08e81210bf5 0x2bb626484c50671 0x94c0d64aef89ce 0x90455b425184a2) (w 0x10c44c442538046 0x298e2778a62956f 0x6d2578c08f0495 0x2b5a579c30d061e)))) (q (q (q (w 0x137257ac18904ae 0x922539c12314e6 0x28c0054af784d6 0x2741e94af9813a) (w 0x2bf6222843495f7 0x2bfe2438a551249 0x27aa580c1c70a19 0x210424749eb888a)) (q (w 0xefa582c4df1607 0xfe427548839106 0x278613c89e0960f 0x56a584c0970495) (w 0x75a06cc15701b2 0x9423841d783d2 0x88c2bb4b0b82e2 0x2c3e08c88b4961b))) (q (q (w 0x299a588c11702c1 0x7bc01a4a6781be 0x2c4e0c28712806b 0xbf445a88f11205) (w 0xd2404883cc91e3 0xd2404883d0879b 0x2c5e0db8238962b 0xf4c3a1804d0931)) (q (w 0x171a58cc38f0796 0x29b44984a4f949e 0x15042b44a6d925a 0x11b451584709637) (w 0x18f631e8238963b 0x1fee48681f90ff5 0x2c7e07e813702e5 0x11c2476c8ed0645))))) (q (q (q (q (w 0x22f41e84b219562 0x6d2591c93b117b 0xcac0d24b258442 0x2ca602988e8964f) (w 0x24ec3f7c7ef07a1 0x241a49dc3491242 0x2b7c52c4b2b885e 0xe5424c4adf84ca)) (q (w 0x294081893a872b 0xd1c02b88029277 0x2a9a596c3d1079e 0x7a40e94aa78136) (w 0xb820e9c50b0a26 0x60c19141e98c8e 0x1114238464785ea 0x1baa597c3491242))) (q (q (w 0x96412b87ad07f6 0x1a8635085369663 0x144a599c0fd02d9 0xd1c0e94b35868e) (w 0x2ce642f82a6966f 0x236259dcb2108e5 0x23c20ddc1c10376 0x96c37041c18962)) (q (w 0x2cf61d5841491b3 0xd1c48787ef1311 0x18d631a82348fdf 0x11c259fc3470a21) (w 0xb5a5a0c37306d2 0xca64ae82b10652 0x11cc23780251209 0x2ce401182a6920b)))) (q (q (q (w 0x83e027820e9687 0x2d1601180250a25 0x2d1e212844d08dd 0x2d260028009021d) (w 0x144a5a5c8e302e5 0xda41e84b4d89f2 0x14325a7c3f3133e 0x6dc11a4b518a3e)) (q (w 0xa4417c82dc96a7 0x2d5626281428523 0xe5a5abc6bb09d5 0xd9c1a94b59874e) (w 0x2d76294857296b7 0x1dea3f9c2590fe5 0x21436d4b5f8b6e 0x1dc3724b6180f6))) (q (q (w 0x1e2a5b0cb610e66 0x2d963a88b638b72 0x2ab25b3c3e10ad5 0x16e43a74aad87ba) (w 0x220c2714b698ef6 0x1c0a5b5c3dd1107 0x2dbe37d8b6d8b76 0x1de4398817f0dc5)) (q (w 0x16dc2dc875296e3 0x16dc38147538e12 0x1c425bac70916e7 0x2de63828b778942) (w 0x1bec5bdc5b90e11 0x1ccc08a871a96fb 0x4543934b7f8ec6 0x1c825c0c76d0e7e)))))) (q (q (q (q (q (w 0x2ab43b38739022a 0x137a5bfcb7f1702 0x16ec3ca4b818962 0x16dc3da4b838eaa) (w 0x1ee42dc875e970b 0x2e261ee83be970f 0x1e6a5c5c5b70f2d 0x2143984b85970a)) (q (w 0x256c1234b8d8ee6 0x1754152495b8492 0x19ac1df42a585da 0x2e461be8b8f921a) (w 0x60c25483271205 0x26435943278606 0x92c0ff86b29727 0xd3a359c26b048e))) (q (q (w 0x13cc2894b9593e6 0x7ac0f28246972f 0x2ca6594824c9733 0xb2a5cdc4470869) (w 0x8044744b9d81ca 0xfa43c74b9f849a 0x128c3954ba187be 0x121401a4ba38942)) (q (w 0x1c5a01ac471005a 0xefa5d2c7670946 0xdf41de4ba79102 0x2eae1be83be9753) (w 0x241a5d6c1271665 0x4d45994baf8862 0x40c04f81729667 0xcec502867e9763)))) (q (q (q (w 0x72c1654a05891e 0x2ed646781729767 0x2acc5dbc5c51505 0x2eee012800a9773) (w 0x5ca5dec2d30369 0x2ac0b94bbf804a 0x2efe0818bbe9783 0x1e9a5e1c37d0e15)) (q (w 0x2e8e5d1871f0962 0x135a59dc5d51675 0x234a5e2c4e91296 0x189c34c4bc783d6) (w 0x93234cc1c30c4f 0x145428642eb85d6 0xccc19a84d69793 0x22be5d188ae9797))) (q (q (w 0x1cf25e6cbcb129d 0x266c0844bcf8a86 0x2240054bd188de 0xffc4a6408f811e) (w 0x2f5613581b497a7 0x13de29f85d109ed 0x361b0800d005d 0xbe20883330825)) (q (w 0x1382208c3370819 0x13c106441387ba 0x7940d78b990496 0x2514290453f83d6) (w 0x147c2ba4521866a 0x2f5e282846c9733 0x17c25ecc94509cd 0x1cda5edc5ab0562))))) (q (q (q (q (w 0xdf42494bdd86fa 0x2f86203833897bf 0x2f125f1c51f0e75 0xd425f2c4e908a2) (w 0x2f9e21c8a23000e 0x19040e181a9052d 0x4406885fb0c5e 0x8d411b82dd05c2)) (q (w 0xc7c32787d90c8a 0xec17040d183f2 0x19063ec8645046e 0x7e418f80d10c9e) (w 0x19060fc864081a3 0x1cda5f4c1f90a69 0xd9c3ea4beb8942 0x149c286436786e6))) (q (q (w 0x1f5602a814686e7 0x2fb61fc8097079d 0xc5618a81b3062d 0x26841a983a71305) (w 0x133418885f0862f 0x2fc60158b1c97df 0x2e7607d8b9d1579 0x139c19a8337081d)) (q (w 0x1ef25f9ca4f125a 0x3fc0054bf586fa 0x2fe6237899b17ef 0x2fee23683690d99) (w 0x2cb25fec04f048d 0x2ff41254b2d813a 0x1cb42dc8be297fb 0xfdc2048b6097c7)))) (q (q (q (w 0x3006438880e97ff 0x1f025a7c333169d 0x227a601c333072e 0x7745084c058132) (w 0x1b6c0c487389423 0x11f4276480b9016 0x30260428750980f 0x212a605c3dd09c5)) (q (w 0x27aa425c2f5030e 0x202c5b849eb88ce 0x360ed800c9017 0x2d720edc4010af5) (w 0x80457b457b87e6 0x2ece0838bb296e3 0x207a519c36d1465 0x1c51f481f86da))) (q (q (w 0x2cb60028b2c947f 0x442461c1af1185 0x2a32086c10d000e 0x176c59d4111890a) (w 0x2b3e2e68ace9677 0x2c8a2bfc2fd0afd 0x9941934b23814a 0x1576110855c864f)) (q (w 0xa9a50fc021143d 0x9c0b84c0d8396 0x27b600289ec981f 0x3046015850703ad) (w 0x304e3c983df0de5 0x15c60ac2210419 0x2ff460a453d8a7a 0xdf44ee4c15848e))))))) (q (q (q (q (q (q (w 0x306620b8906982f 0x26b260dc35108e1 0x219c4814c1d859a 0x49c55e4c1f8d16) (w 0x3ec15082ca9843 0x300e60183529847 0x15c2fa4b239646 0x309e16681b4984b)) (q (w 0x5ba4adc05312b5 0x103c2734c298252 0x30ae19a8337088e 0x1e22342c6850a39) (w 0x2032616c6eb07c2 0x274005480d8126 0x2e565ca8512985f 0x30c600283910be9))) (q (q (w 0x13d2619c0fb02e5 0xdf424a4c358ba2 0x30e62cc870e986f 0x267a29cc37d0a71) (w 0x1e0a1dac573076a 0x840544c3b8942 0x91a61ec24b17fa 0x25c0604c3f8402)) (q (w 0x310e264847c9883 0x8ba622c0290215 0x2c2038c55900e2 0x12a439145598d52) (w 0x16be22485ae8d53 0x29b2623cb450015 0x10b44cd4c4988a2 0x307e60f84129897)))) (q (q (q (w 0x239648188e51219 0xc26184829905d9 0x104a626c12f05d9 0x9743314c4f925e) (w 0x299e0108a6698a3 0x2a5fbcbb317ed 0x16c43d04c539566 0x315e08a871e98ab)) (q (w 0x1da262cc161100a 0x1a844044c5b8b62 0x147c51e46a183f2 0x1e241be879e98bb) (w 0x318628183c098bf 0x315a631c5b10f65 0xdf44274c578246 0x16cc2db87b698cb))) (q (q (w 0x16e43db4c678e06 0x1d623dbc6fb0b6a 0x1eda634c5b10b6a 0x9ec16785750a3e) (w 0x2b2656489ff0b92 0x1b5a635c2b50369 0x16d437d4185830a 0x2fc2637c70f18db)) (q (w 0x48c3894bf1800a 0x45c38b4c718232 0x8dc3ff880498e7 0x8dc41b83be98eb) (w 0x31de03b8c74906f 0x15e263cc1f902fe 0xdb442b4c7b87f6 0x2143f14c7d86ca))))) (q (q (q (q (w 0x2141e14c7f8826 0x320e12c83229903 0x321628081dd0a39 0x1dba643c0850f11) (w 0x1af2644c25700ee 0xaac14b85a10c86 0x240436e877e852f 0x1d6c0df87b28b43)) (q (w 0x1df20dfc2391012 0x2f92321c7bd1022 0x204235ec4e90bd6 0x9cc1964997932e) (w 0x322e55f849297cb 0x48c646c07702c1 0x32460fc8c76991f 0xe12649c0770e69))) (q (q (w 0xbfc4ec43858956 0x9a413781b493b3 0xe162578384992b 0x138a34bc69709e1) (w 0x15961f3856506be 0xe0234bc3850d2d 0x128425784ab07ba 0x20bc481890d0aca)) (q (w 0x194c32a8867115a 0xe062a183230ca2 0x22ca64bc3791381 0x24c0b748b38122) (w 0x152e1d1854a9933 0x138244fc089113d 0x2741244c9b8942 0x327e5a28b94993b)))) (q (q (q (w 0xcfe2fe8665067d 0x23a2332c1e31479 0x72c1254ca18146 0x4a44a34ca38146) (w 0x32961c783ce928f 0x47c2f94ca78116 0xdce0e38372823f 0x32a65cc82211181)) (q (w 0x2d9a655c3f909d9 0x14c42494cad84ca 0x7cc4b04caf8bce 0x27d64fa894492c3) (w 0x13b264dc3e91935 0x3d42f94cb197a6 0x48c2508a2e9967 0x31461f18c50996b))) (q (q (w 0x75a65bc67d12f1 0x50c27341d78046 0x32ee2518a0a9973 0x28c6518848709d1) (w 0x2cf63e08b3d079d 0x191411a82bd05b9 0x193c4084cbd8fb2 0xce265ec2f7197a)) (q (w 0x22a62bb88a90762 0x159a08dc11b023d 0x46c2fc411f8a86 0x3ce0798cb28bf3) (w 0x20d2659c4a10bc9 0x24942764835924a 0x13142648143197f 0x13b426489249983)))))) (q (q (q (q (q (w 0x16a44774cc389d6 0x20403e85fa998b 0x159c1ae851c998f 0x332610a82170ad2) (w 0x13aa2a6c54d0aed 0x22a2665c1930812 0x130c2744ccd889a 0x33461be89c0999f)) (q (w 0x150c32083810a6d 0xc8c32786d503f2 0xa5a1c0c2f704b2 0x155c522429781aa) (w 0x2f82320c5770af2 0x2f863208a458802 0x152416ec1f905b9 0x110c2ff81ab0556))) (q (q (w 0x219c2f385e50742 0x193c328835b0c8a 0xbdc1918ad714de 0x25f412441ab8942) (w 0xe8607887ca8557 0x17fe5fe820d048d 0x13b24bec0150235 0x22a627589cb1152)) (q (w 0x23ea4e5c0851009 0x25144e948fb86fa 0x7e45a9850c99a7 0x33561ff892496a7) (w 0x202266bc08518e9 0x138a0f4c1f903d2 0x1ffc11d47e38fc6 0x92c37c4cd982c6)))) (q (q (q (w 0x3376295857899b7 0x264426f84610fc1 0x116c22f8a008fc3 0x1240ac47e18fc2) (w 0x2806181871a9323 0x337e11582231731 0x1d72670c0a30499 0x1bc23acc7590a3e)) (q (w 0x2e865d086e507ba 0x2baa671c5270a21 0xf7c3c34ce58102 0x339e26f84e30942) (w 0x7f4674c2690491 0x1cb6604872c99d7 0x92a604c08502c5 0x237a676c26f038a))) (q (q (w 0x1872677c25700f6 0x1ec37149e793ce 0x1a3c4c94cf18ee6 0x2ae420949938826) (w 0xdf44c54cf387ba 0x1bcc25086e899eb 0x33e61d5840c99ef 0x1d02514ca290aee)) (q (w 0xc0c3df4beb97d6 0x45c3d24cfb8e4e 0x20c43fe4cfd8e4e 0x32dc5884cff8826) (w 0x1f8609187e0996f 0x1c6a680c3df15e9 0xb82681c7870232 0x192419182338466))))) (q (q (q (q (w 0x3dc3aa4d058caa 0x22b42b34d078f2a 0xc843fe8cfa9a13 0x1400381469a17) (w 0x343e091874c9a1b 0x1f82688c2571921 0x193c1904d138942 0x18540924d158c32)) (q (w 0x1e3a069c0d30bee 0x2302092c78d0a86 0x1e8a2fbc5750456 0x54a30ac7bd0942) (w 0x179268bc3130452 0x19a44e04d198da6 0x34760bd87189a37 0x1c624dec1f91379))) (q (q (w 0x154c4e94d1f8946 0x8ae11585749a43 0xdfe090837f0929 0x582691c0850f19) (w 0x45c4f74d25822a 0x323c3774d2786fa 0x1b92694c76b0e7a 0x2c42695c733191e)) (q (w 0x1b62696c4a31076 0x1e32697c17b02fe 0x1eea698c7631012 0x1bc2699c76d03f2) (w 0x1b8437786f30ff6 0x1dc440287409a6b 0x34bc58986da9a6f 0x1d8c042872e9627)))) (q (q (q (w 0x236646c876c9a5f 0x34e63c7825b0dc9 0x1e8a69dc1770e41 0x1b244814d299a52) (w 0x34fe0c086fe9a7b 0x1c3a6a0c1810ded 0x35163818d438b66 0x351e37b817b0de9)) (q (w 0x138438083df0dad 0x6160c286f49a93 0x352e0b080850e01 0x352c37a81150df9) (w 0x2145884d4b8dee 0x1c32588c72b0f26 0x1bda6a6c70107ba 0x1e826a7c6d702fe))) (q (q (w 0x1ee23cac7950b6e 0x1c226a8c79d0b6e 0x1ec3744d538b6e 0x4943c94d558f0e) (w 0x1e4c09285e69aaf 0x55c22980ee9ab3 0x9ec5d0415182a2 0x34dc3d3445384f2)) (q (w 0x1dc409187a69a6f 0x357608981589ab7 0x5626afc3ab09a1 0x65c4f04d6180ca) (w 0x25d41ba847093c3 0x48c3704d638066 0x58c0af80770dd2 0x4ce09984989acb))))))))) (q (q (q (q (q (q (q (q (w 0x359e3b18d2b0f0d 0x35a63b688050f49 0x1ef25b5c08516d5 0x2ce26b5c77103f2) (w 0x35b636082a70056 0x1f8e04283dd0fc5 0x1e426b7c5b10f69 0x2e9a3c8c78b0b62)) (q (w 0x11c25d3c68907be 0x16c43dc4d71868e 0x34bc09187869ae7 0x35d60b1815f010a) (w 0x1d926bbc3470fe1 0x292c0054ba5974a 0xa0429188c09af3 0x11a44aa4281835e))) (q (q (w 0x174c38249558052 0x1c5c08b87649af7 0x35fe2d8870e9afb 0x21844408c610471) (w 0x2d9c630c6b90d5e 0xac0ea4d8184b6 0x36161f4890c9b07 0x1c7a6c3c5c90e1d)) (q (w 0x273a6c4c9850f96 0x17546bf4d8b8892 0x363e2ea870e9b1b 0x36460e481ed0a19) (w 0x1c226c9c819046d 0x16cc39a4d958b62 0x1ecc2db87988e6b 0x1b641f487269b2f)))) (q (q (q (w 0x366e48187a49b33 0x1c7639185b70e39 0x282a413c543104d 0x2a926cec66d1086) (w 0x4043554aa5810e 0x30844a3800a9b3f 0x4140b84da19b3e 0x26c3f74da3941e)) (q (w 0x9ec115832c9b4b 0x2ac55a800a8457 0x4dc55e427b809a 0x30c1b88032956b) (w 0xc3c4484371817e 0x5b413d81709123 0x26c0b9427b820a 0x2aa62e48aa89b4f))) (q (q (w 0x251a2d0c2310b41 0x111461549478316 0x32260be8c889857 0x3322693c1771a4d) (w 0xdb45304cc9834e 0x265e17b899694c3 0x34b25f0c27d17c1 0xf7c1df417b82f6)) (q (w 0x104619a84109a5b 0x142c19d83c11aad 0x36a62b585690a2a 0x2c8650f80251641) (w 0x36ae37484a30db1 0x82a6d6c9470015 0x150c3d54daf8436 0x1cbc58787369b63))))) (q (q (q (q (w 0x1bba6d9c5d50ba6 0x36d60fc8d3304b6 0x1caa479c10111e5 0x12a438b4db78232) (w 0x261c37b4db98eca 0x36ee1f087fa930f 0x1e826dec11911e1 0x13aa6dfc7230232)) (q (w 0x34ec39c4dc18976 0x30c2589cb130dd6 0x128426f4c31813a 0x27de13989f69a77) (w 0x6d4431c30f10c5 0x371661584389b87 0x33da506c33b1419 0x8fc1e74dc787d2))) (q (q (w 0x108c366423f89ee 0x372e4f081b49b93 0x36ea6e1cdc30df1 0x45416f4dbb84b6) (w 0x12a46de4dcd85fa 0x1cbc39e87130e6e 0x2f4c23e89429b9f 0x373c39f494387fe)) (q (w 0x1bcc69387a69b9f 0x1ef439587410f26 0x11d44e84d278f7e 0x374e1a3893c9ba3) (w 0x12dc25c85210671 0x374c69544b78bae 0x322c301837906fa 0x36cc63884a90c92)))) (q (q (q (w 0x1cf439b81f905fa 0x148639787130e82 0x18fc31680010385 0x85415481d904da) (w 0x20244de82e10476 0x1874422863903f2 0xeda000c1230c36 0x33b40da406980d2)) (q (w 0x104c4208bde83b3 0xaaa10ac1190946 0x2614391426784ce 0x44e5426d8e76) (w 0xdf441b42a9810a 0x18b65c98c288557 0x21ba31fc1c517f9 0x87c1b8486f81fe))) (q (q (w 0x3504398421f8492 0x17c0d04ced9a7e 0x30202fc0c50182 0x2af2062c0c5029e) (w 0x217c5ce414f8316 0xa7407f893e90bf 0xf3c1138560973b 0xe4404e824909ee)) (q (w 0x3a41534561840e 0x24c0d24d2b8596 0x18d631a83229a7f 0x1cc2555caab0ad5) (w 0x10fc1c14d1d9a3a 0x1dda21fc4930922 0x6043894d1f9a3e 0x1cca68ecd1d030e)))))) (q (q (q (q (q (w 0x20e26d9c7730302 0x360441cc4ff0a02 0x374e04c880e9b03 0x306a334c6691751) (w 0x306e21c8335088a 0x5ca547c057151d 0x241a69fc16d1a7e 0x9c431f4c1b9836)) (q (w 0x3756064800a8c7f 0x375e13881c5048d 0xf2a6ecc6c11671 0x6940b84ddb91de) (w 0x15402685f49bbb 0x37860c486d69bbf 0xc82653c3fb194d 0xc540384de38caa))) (q (q (w 0xc560c7817080e3 0x32826f2c3871249 0x10e44904ca18396 0x2c826f3c007165e) (w 0x17142884b21800e 0x37ae02883d09bd3 0x2a326f6c5a51345 0x92437c44818902)) (q (w 0x1c6a6f7c24f151b 0x29842074df185fa 0x2cae07f8b2a9be7 0x21626fac60505c1) (w 0x1be242cc7fd04b2 0x26c48c4df78472 0x37e612c85669233 0x11c42ca85070595)))) (q (q (q (w 0x14c24c4dfb88de 0x108c4e74dfd91d2 0x9ee6d1827a9bff 0xe5600480df0729) (w 0x25b642983a712d9 0x2b7a624cc491261 0x1ec6dd4e0187c2 0x38160c186d69c07)) (q (w 0x139a355c1030d55 0x2ccc0054e079222 0x2a7e07e8a9e9c13 0x2392702ce050de9) (w 0xc0c4814e0b84ca 0x171c2cd88ca9c1b 0x108c40d85989197 0x32b43ae481b8b4a))) (q (q (w 0x2932707c7510dbe 0x38343b84e118a3e 0x383638b876b0eda 0x147c28681e31185) (w 0x226c37e48c398ba 0x277c21189c29c27 0x11442cc4e158906 0x6542744e17888e)) (q (w 0x386e1cb83d29c33 0x11b2585c1031615 0x27e44864e1d86ca 0x38861818e0a9c3f) (w 0x5ca300c601063d 0x38960818e238142 0x1d32713c8cf02e1 0x38a63af875d13c6))))) (q (q (q (q (w 0x2022715c8970df1 0x124470687a31aaa 0x19443ec883f10ce 0x33ec18e4e2d8c9e) (w 0x1dfa67dce2d0ffa 0x1c643be878311e2 0x1be42d08cfb0ec2 0x171c6fd8c11126a)) (q (w 0x5140028351136e 0x11c420b84310b16 0x6540b28bcb08de 0x13b40ba818f0326) (w 0x17542e885c90936 0x3f45a341658226 0x322a5a3cbc5028a 0x1ec1554e2d85ee))) (q (q (w 0x1bcc3c987a71ad6 0x19a45ef42ab8f7a 0x1d943b1876b0cd3 0x38c60fc870a9c5f) (w 0x1d6c38a88f10eb9 0x2f7c3d348f18ebe 0x11b2719c7bd0f26 0xdbc1b285c70b16)) (q (w 0x1414082881a9c6b 0x171c004891b08da 0x2d1c2238e151bda 0x38d457683390d7a) (w 0x17240b284e50756 0x10c45dd41658baa 0x2344237847102e6 0x36dc3d3491b82ca)))) (q (q (q (w 0xe4e1d38392968f 0x1dc438b83270ed9 0xc9e3b2876b0dc2 0x16e43aa8a0b0e29) (w 0x191441f82e11b7e 0xc7644d831d0c9e 0x2eee3a685b90ed1 0x16412781f3063a)) (q (w 0x105c4d483b30aee 0x27c470a86cd09ae 0x2f2c2e883930936 0x246c27281750b92) (w 0xa326dbc5d502ca 0x366c3d14e37844a 0x16e02d814a9b37 0x1c3436b8e010df9))) (q (q (w 0x36dc38587110e02 0x17244a885d10baa 0x52e0b2891b02ea 0x7cc30b805b00b1) (w 0xdf45ef8c8b0d06 0x1dcc3c1811905fa 0x1d843bb87190efa 0x17542e4849b0296)) (q (w 0x246c0b285d10726 0x1bba02dc19502ea 0x22b40fc8d3316ce 0x340c18f865311be) (w 0x52e67d83271136 0x1df43c18dbd0efd 0x52c3b087770e32 0x171c4db85150b42))))))) (q (q (q (q (q (q (w 0x1be420b858b06a2 0x5a404c846f08e2 0x174424d805b00e6 0x2f2c4a880050baa) (w 0x246c0ca81750b92 0x37ec2e3405b82ca 0x11bc238858b06a2 0x246c002805b020a)) (q (w 0x103a02dc5c91796 0x13b44a58bc51c2a 0x25442e48bcb00b6 0x366a02dc1651236) (w 0x221c719814b8922 0x38d4207439390ce 0x132427689450c2f 0x254402d818f098a))) (q (q (w 0x2c7202dc1651236 0x204439841659822 0x1f64301864f18b2 0x2f8a48dc1bf0c76) (w 0x2e3418e81f91a46 0x35ac66b431d9236 0xc743a087930f4e 0x9dc0cf431d9776)) (q (w 0x93c195831d0df2 0x1b344d484170aee 0x25ec70a89f109ae 0x16c2ea85d10936) (w 0x13940ba85c91796 0x940108470863b 0x1e8c4e5878c9237 0x2ba432781f90c32)))) (q (q (q (w 0x96438649a98646 0x373c62b89a919af 0x232c0b288e90df2 0x1a0a0b2c89b02ea) (w 0x2d1c71989a98982 0x5960ba889b02ca 0x1e0c60bc543182d 0x1c643bb877d0ee6)) (q (w 0x2f7c3924cfb8efe 0xb8417e871b0e3e 0x362430d8845110e 0x305c39f4d2398ae) (w 0x1cdc399873d0e26 0x3c40f98d229b6f 0x10c4195846f0492 0x17444748bf10016))) (q (q (w 0x19b26dec1750baa 0x7dc3d187250526 0x20240de81b903ea 0x211462b82391b26) (w 0x316430e86390c36 0x348c15d82e283ef 0x18e40fb8db50476 0x316430d861d108a)) (q (w 0x36f437c8b6111e2 0x17442e48db718ae 0x67469385d502ea 0x17442e4816519f6) (w 0x226c19041658baa 0x31640fbc6190c9e 0x19f469b42939b6e 0x33ec1498b471c66))))) (q (q (q (q (w 0x1cc48d80a9033a 0x5d42e885c902ca 0x126c18e86fd0baa 0x135a0b2c5d500b6) (w 0x19420a0c1f30282 0x124432542bb8726 0x52a325c8870726 0x192432286810d92)) (q (w 0x105c223814105c2 0x126c44d8bd10283 0x315c00485d50b92 0x1be20a5c5d11b6e) (w 0xcac62c8bfd16c2 0x192c2e38c110c36 0x42420b858b08e2 0x5d42e4819d17a2))) (q (q (w 0x36dc62b8009000a 0x1cc0a5432b8ba2 0x126c1958cfb0526 0x1c440ba85d10b92) (w 0x59418e86fd0b92 0xb2a0a5c05b0baa 0x11bc005859517e2 0x67a0b2ca9512c6)) (q (w 0x14ac0da8be1059e 0x17244bd8e15059a 0x2f2c18ec4e50ba2 0xcae02d814b0b92) (w 0x3624078814108dd 0x226c149807303ee 0x315c2ea85c90936 0x33ea0a0c5d11b6e)))) (q (q (q (w 0x17442e48141059e 0xd420a0c17502ca 0x11c437c859510ca 0x1fe40788b1108de) (w 0x38cc1be8683109e 0x1ef43c987a7168e 0x1419581410e82 0x16c2e8849b02ca)) (q (w 0x52c0ba85c91796 0x383416787608283 0x25e441f86c9063a 0x1d943b1876b0e2e) (w 0x126c0a581410e5e 0x2f2c02d85d50ba2 0xf043c641418b92 0x18740fc866f0297))) (q (q (w 0x2ffc2908d651a46 0xf542ea85d10b92 0x5e436c41f78812 0x305c382429382fa) (w 0xc76386870b0e02 0x141440d80e11c2d 0x11bc23685d50b8e 0x111c195c6cd088e)) (q (w 0x5045e286bd1796 0x45c71745218b92 0x192e39787650e2e 0x1ddc3be8ba90ee5) (w 0x193c127827514b2 0x7cc0e682470cde 0x348c37c861d0c32 0x192c37b81f71b12)))))) (q (q (q (q (q (w 0x7de2e885d507aa 0x1e4c5a3888f0de5 0x10244c381f70e82 0x17541ea864b0b92) (w 0x19a439241f78ba2 0x315c18e871b0e3e 0x14840fb87111b6e 0x11bc19d80f10c96)) (q (w 0xf5422386cd08da 0x2f2c0a084ed178a 0x17542e885c90936 0x14a4576414180b6) (w 0x1cc20fbc4e512f6 0x1cf439f86db1c02 0x48c248431d8e66 0x6644f786f28a43))) (q (q (w 0x1e4379464b82ea 0xf545e983bf0d7b 0x19fc337864b09da 0x1efc1be81230926) (w 0x1d043de87930f4e 0x1f2c33e85208927 0x25140fb84ec8c97 0x38043bb41f7898a)) (q (w 0x206e3d186e90f4a 0x1b943b98265132d 0x190a478c1250f1e 0x1df43dd86ef04ca) (w 0x213c30c837d0c9e 0x258e23780f10f96 0x192c2e380f11681 0x17244b184170b16)))) (q (q (q (w 0x2bbc478881b0ba2 0x13940cd8199063a 0x5040fb849b02ea 0xc762e485d100b6) (w 0xc742768bd30c2d 0x5040fb84c9098a 0x7dc24985c90ba2 0x16c2e885c90936)) (q (w 0x25ea0fbc141098a 0x13144a2831d8a52 0xf845c7449395da 0x1d84370826500f2) (w 0x13b2264c19b0332 0x124c3b684c91c6a 0x1dac3b88aed06fa 0x7dc39787650ec6))) (q (q (w 0x17442e4805b0282 0x29645b4405b8baa 0xdf424786830cae 0x1bbc1ef8ad68283) (w 0xd420fbc7ab0efa 0x41440784711236 0x13260a081f68927 0x13963aa85b90f41)) (q (w 0x93c24984c98992 0x111c26883b10aee 0x27c429486cd082e 0x5342e8849b12f6) (w 0x134c0c687010316 0x5360ba85c900b6 0x53430bc4111abd 0x172402d84d30316))))) (q (q (q (q (w 0x1b245018810829b 0x23a240dc2f70c9e 0x2e4c31681711456 0x2a316c1b3050e) (w 0x124c165812917e2 0x15dc31682d7020a 0x111c2ca84d10762 0x14ac2948bfb0862)) (q (w 0x16c26985d513e2 0x17442e4897b029a 0x124c44889fe8927 0x17240a6805b09a6) (w 0x27c43eb8bfa8927 0x17444bd8493128e 0x2c2c2e4805b09a6 0x251c5214493829a))) (q (q (w 0xeac2688411088e 0x134c0a68b0b0926 0x2ea20a6c5c900b6 0xdf4440883f099e) (w 0x133e0ba84e08927 0x1ec43c1818909c1 0x93c155874a8b2b 0x1654448896f1452)) (q (w 0x304c2498689099e 0x158c269849b0de6 0x1e9c3c987bd0f62 0x2c2c54f800a899f) (w 0x133c0c58595928e 0x134c2ea85d1029a 0x2d8a0a6c5c900b6 0x68a267c75113e2)))) (q (q (q (w 0x2f8a316c05b029a 0x27523a5c37d1382 0x1d2c39e86ef0246 0x1a4c34487f9107e) (w 0x1d2e38287071a92 0x2fec22386bf09a1 0x17244bd805b13e2 0x16c30b862d0ba2)) (q (w 0x93c264462d8b92 0x111c26883b10aee 0x133c4f88bfb082e 0x202c30b897b0936) (w 0x1ce40d587308993 0x1dbc3bb41ab8c96 0x1be45b081ab0e6e 0x190413580f1049e))) (q (q (w 0x6d420b844708e2 0x14a41668bfb06a2 0x59400289f10a56 0x15f424d880b0992) (w 0x185c4bd814d0ac6 0x5962e885c900b6 0x1e343c38c790dc9 0x31d20d5c7890e66)) (q (w 0x1d2c0d544c983f2 0x6ae12782750df2 0x6aa2b1cd4f0e0d 0x25bc2bb8563059e) (w 0x126c31681651122 0x185c4bd814d09a6 0x5962e885c900b6 0xdf403c8d1b1a59)))))))) (q (q (q (q (q (q (q (w 0x1ef43c987a70de6 0x126c0b287b10e82 0x53402d85d10b92 0x1d6c2dc87b282cb) (w 0x6ac0a084e48357 0x13441d88577049e 0x27c45fd8417088e 0x25ec02d84cf0936)) (q (w 0xcaa0a0c5d10b92 0x101c268844708a2 0x17240b281410756 0x36cc3c4414180b6) (w 0x1eac0c0877c8657 0x185e0c08776899f 0x221c40d85210eed 0x2140df86370fb2))) (q (q (w 0x93c13b86f917c6 0x111c26883b10aee 0x25ec4f88bfb082e 0x17240b285d10936) (w 0x16c0a681410656 0x18b609186688763 0x133c31686170f3d 0x111c236833b0dee)) (q (w 0xec41ea83ab09a2 0x172424d81410656 0x5060a6805b0ba2 0x2fec0da844717c1) (w 0x25ec4f8852b059a 0x5940a085d10b92 0xec667687068283 0x1bdc382862d0e01)))) (q (q (q (w 0x111c236833b0e16 0x5041ea83ab09a2 0x16c2e885c90936 0x7c40da4141829a) (w 0x65c4a088c10cd3 0x17442e4828513c2 0x134413b86b48d7f 0x138422386f907aa)) (q (w 0x1fe4344846f1396 0x213c341883f01e2 0x1e0c1be81811382 0x1d043de87930f4e) (w 0x59435f81410f62 0x134c2e8849b029a 0x2b7a0a0c5c900b6 0x1de43d686eb185a))) (q (q (w 0x59624989ba829b 0x7da0a6c14d1742 0x1df43dd86ef04ca 0x2e8456f414d829a) (w 0x1e8c37487a50eee 0x2a0a6c14d0f3e 0x5340c589471616 0x624372414d8e02)) (q (w 0x382a0fbc7890ee6 0x1eac37582f7185a 0x1bc235fc7790f5a 0x1d2e17b81891206) (w 0x243409486290db9 0x1b243a5877f0016 0x1dda3a5c1750d5e 0x1d2a3ebc6e90312))))) (q (q (q (q (w 0x1d2e0ba8b0b0926 0x1d2c3be81890ddd 0x7dc35f8ba10fae 0x1d2e2498d3c8d7f) (w 0x5d45858dad0d7d 0x174424d8a9f029a 0x16c2e4814109a6 0xbdc4648d58829b)) (q (w 0x212448146bf8ee6 0x317c39c82f71382 0x1de43d6879f0f56 0x195c52b877e8faf) (w 0xf7439f89c10d06 0x24ba40dc37d02ca 0xf74209884f8a86 0x26a240dc81b0f4a))) (q (q (w 0x27441c9489185ee 0x104c517868b01e2 0x1eec09182f707ba 0x206c39e87a30efa) (w 0x17443eb85c90d7e 0x1cfc1ee874a8727 0x1a123a5c2f70302 0x77c1ac82f909fe)) (q (w 0x29f429b89030422 0x22b435186c9121a 0x150c33f883f0c5a 0x1cc43bf89c107ba) (w 0x1cda0efc37d0e96 0x133c39e42118c2e 0xcac10881df099f 0x126c0a687d70726)))) (q (q (q (w 0x53602d81410ba2 0x60437985950e81 0xf740b281750312 0x1e4c3d387bf0f06) (w 0x126c0a687b10f7a 0x172402d84d30ba2 0x34e43fd414d8282 0x30a45d086f900e6)) (q (w 0x2c09489470c52 0x77e3c4878d0f1e 0x84637c80731b75 0x251c3148c290dd6) (w 0x1eb43d5800b0252 0x13fe6d68ba08727 0x13840b2884f0f49 0x14542c485c68b2b))) (q (q (w 0x96c2b581bf1b52 0x1bbc37c8073020a 0x251c3148c2902da 0x16543dd800b0252) (w 0x1a344308881115a 0x13fc27086930d12 0x63458581df0726 0x6fe2e885c9153e)) (q (w 0x11bc41f84170a41 0x32d427080f10d12 0x185e4f089fe83bf 0x1e1c0ef862d9742) (w 0x1be2342c7890e66 0x272c29b807312c2 0x1fe435186eb100a 0x48c341867f13de)))))) (q (q (q (q (q (w 0x317c39c85431382 0x1d2e3d6879f0f56 0x1be41d982730185 0x20144e584d100e6) (w 0x1a0c23787f9088e 0x65c63289c101e2 0xf541ee8ba10e7e 0x134c24d816506fa)) (q (w 0x1e941ee859482cb 0x77a0b2c49b02ca 0x1cf43d187bb07ba 0x6fc342874b02ca) (w 0x172426985d10936 0x6fe4fc890282cb 0x150c35786c90ad2 0x18a410886e883bf))) (q (q (w 0x2c09489471852 0x1c2c58581df0926 0x2c2c1c984ff0e1a 0x8462e88175153e) (w 0x240c61689f70df1 0x1a8c36481df11f6 0x150c4e0867f107e 0x1e7c3d58c5f0e72)) (q (w 0x124c0ef43938f5a 0x1c140ba870d07ba 0x1c0410883930e16 0x174424d816502ea) (w 0x53438885c909a6 0x1bf42e4805b0282 0x175437e405b8baa 0xefc44c8bde8283)))) (q (q (q (w 0x5361be8881107e 0x16a0b2c83f17bd 0x1be20efc7070906 0xbf4645421183f2) (w 0x124e1be83938232 0x13441d585c512f5 0x16562e8844d09b2 0x1a162e481df00b6)) (q (w 0x1dfc481854305b5 0x195c5ef837d14ae 0x1a2436a883f0d26 0x1a8e26f868b10ce) (w 0x1d2e3bb82f71b35 0x30a3ebc4750d45 0x1be437780930316 0x29bc12c8265049e))) (q (q (w 0x1d2c3eb877d0f76 0x11d426f868b10ce 0x13740a686888faf 0x1fee0ba870d07ba) (w 0xf74368ca210da1 0x1c2a3a5c7a50e96 0x11d43eb874b0ff6 0x126c34287010e22)) (q (w 0xecc1d584d30ba2 0x16c22684d909a2 0x29ba3ebc5c903be 0x1e4c3c387730656) (w 0x334439847fb89b2 0x20fc52c87770efa 0x137c34986890cae 0x93c3fd85d119da))))) (q (q (q (q (w 0x333438885c908ea 0x136426883ab0936 0x17240ef805b089a 0xcac35f47fb8fae) (w 0x295c3be432b8f26 0x137c34986570d46 0xf7436889028d47 0x1afe17b81810e7e)) (q (w 0x1cc4368c3dd14e5 0x133c1be86bf0efe 0x133e26c874b0d46 0x1efc3a0837d0da1) (w 0x133c351c7bd0f4e 0x126c3eb87fb0656 0x16c23a85d10b92 0x1652195c1df09b2))) (q (q (w 0x3f427f44cf8b92 0x2e840b6816f011a 0x20fc5ef814d0226 0x1e9470f8d9a829b) (w 0x1a24385818d029a 0x1a2c433868d115a 0x13fe23a862d09ba 0x13fc3de814d0f4d)) (q (w 0x1c0431684dd0d12 0x174424d818d099e 0x77c26c84d308ea 0x536195805b0b92) (w 0x133e3d28cd10e7d 0x20fc1be82db17bd 0x150c48187050daa 0x219c344883f099e)))) (q (q (q (w 0x126c23a84df0d16 0x9cc0cb80c289ff 0x275437c80730dde 0x1e8c09189cb100a) (w 0x1a4c3fc84ff0e7a 0x30e23a849b09be 0x219c0dfc1bf1219 0x1374346868b115a)) (q (w 0x1c2c0ba870d07ba 0x1a8c23a849b0186 0xcac0a686850e02 0x134c26883ab0766) (w 0x172424d81df09b2 0x16c22684750ba2 0x9ac37c405b8282 0x124a0a0c1b50187))) (q (q (w 0xbdc677414d83f2 0x246c00541df83f2 0x1ec5d384e084e7 0x169c4db432b87be) (w 0x13766f087068767 0x304c37982570555 0x19f45ef42ab85b2 0x193c30c89ca89ff)) (q (w 0xeac35a45958df2 0x48c55f85208c5b 0x1a8e0be86d68d0b 0x14cc53e833b14c5) (w 0x220436a88ad1752 0x150c1ee86c90d9e 0x1a1a299c37d1206 0x994376468781c2))))))) (q (q (q (q (q (q (w 0x240c4248bde8d6b 0x1b3e6fa86d28d7f 0x1be2368cbcf0e7d 0x269c4e0474b810a) (w 0x2ecc37c47d78302 0x206e0bc86f48ff7 0x1e92424cdb10f59 0x1eea427c78707ba)) (q (w 0xdf44b944cf899e 0x1e7c4e587389133 0x6044c789c09193 0x46417a8c8a91e3) (w 0x1e1c65d871a91f7 0x1c840bc873892c3 0x1bfa4b1cd1d0ef2 0x96418f497989ba))) (q (q (w 0x65e0cb8be4863f 0x1c52400c8010efd 0x206c37b498f8b72 0x28043c9481b8dfe) (w 0x269e1f08e20932f 0x320a4ddcc830e19 0x33f456249c1907a 0x271a4e8c7bb0e7e)) (q (w 0x2b9457349c787be 0xec03a80d293df 0x20fc1df848f17be 0xf7c27086891102) (w 0x73c578407586fa 0x13fe27f816081a7 0x11bc23884171409 0x27e60d1815093ef)))) (q (q (q (w 0x2432500c3dd0f75 0x20bc35784130636 0xc6e1ee86a50daa 0x1e4c3c681250a69) (w 0x71e0e38ce28a6b 0x73e1a681cf0a25 0xf0c1e0837d1401 0x1cf444c873e8787)) (q (w 0x21243d846a58e82 0x27064e089029093 0x1b320bfc17f138d 0x36024e3c447089a) (w 0x11444984a0187c2 0x964697823688a3 0x281610389649407 0x1016202819309d9))) (q (q (w 0x288638981830db5 0x15ca514cbdd0e79 0x1dbc3994a438a56 0xa4c5104a638ee6) (w 0x1b344e38be68527 0x310c51a49c780b6 0x2fdc1654a2195da 0xb2c14788d494e7)) (q (w 0x24444e34a7d839a 0xfdc6f28a84938f 0x63c38c4abf8906 0xe4e2548392958b) (w 0x6d2573c37d03f2 0x2d1c3b84af18766 0x145ac4b0b9c66 0x1c5a588c3171342))))) (q (q (q (q (w 0x1d943b1876b196e 0x91c0eb824896b3 0x57c3e58c7283af 0x2f6431684d696c7) (w 0x2da664986e689af 0x314a5c7c07902c5 0x214c1f7808b148e 0x845904ba7921e)) (q (w 0x2f1648d8c529643 0x23525e5c3030bc9 0x28341e04bcf857e 0x26dc15a85ae941b) (w 0x2f8e25d8a3297bb 0x1382510c4bd1441 0xad416b492f925e 0xdf40fc883697cb))) (q (q (w 0x31ce1fe8d2097f7 0x6d44a2855513a5 0x24944db82d10b52 0x295a639c2cd18e6) (w 0x31e64028c758f86 0x322e30c864f14b1 0x45432387c302c1 0x229607f88a49927)) (q (w 0x10f621e845b083d 0x1abc27083a30ad1 0x2b4a65bc3e30d12 0x2141e04ad3820e) (w 0x1a62ab8068999b 0x14b2058c3e90161 0xa74626452d9682 0x14004810a9683)))) (q (q (q (w 0x33462178988989b 0x26da586c5551619 0x89c4bb4ce38b52 0x1b04483422793a6) (w 0x62c0b64ced800e 0x15462a88b9899fb 0x56a68dc6570649 0x26457b40b98172)) (q (w 0x256e004895a9a3b 0x22121bac3750065 0x1a5449f488587ba 0x30be6708c2e8d2b) (w 0x2b12670c8bd07a5 0x2b1625087790952 0x5ca691c1cd0a25 0xfdc11342eb85d6))) (q (q (w 0x34b605e84149a4f 0x31a53cca791131 0x1be2063c2230452 0x19f424a422984e2) (w 0x147c57f89b68cfb 0x2dc65b881b49a73 0x1bac3d58c910e71 0x1404e8c249a7b)) (q (w 0x1242612c209041a 0x274c5504d498226 0x15ee2bd88ef0672 0x2822550c52b1545) (w 0x25dc2bc85530a52 0x2c422a6c54d0aee 0x15bc2e085f10b96 0x17062a685290a3e)))))) (q (q (q (q (q (w 0x1620f4c07303d1 0xe3c4c68a8f013a 0x2a8e12686f89413 0x84e10b821305c1) (w 0x85e0248057076d 0x2c460c98bd309d5 0x333a6a7c8210df1 0x23a2667c193080a)) (q (w 0x2f9c2194d5f9726 0x36062d485c697cf 0x366e1df888d13a9 0x222c4d780f909f1) (w 0x19f440240f98a56 0x338c6694da98246 0x139c1ea83be99a7 0x13fc30e849b0cde))) (q (q (w 0x17c26d8c37d02c2 0x2d4c3c64db38ada 0x173c2e5876309f2 0x1d1445b864f0fb2) (w 0x1b940fb824f04d6 0x15545f08cd31732 0x147c6718773036a 0x26dc2d185ab01f2)) (q (w 0x23bc11381b483ef 0x338c07c85ab03ee 0x2a8430940f9936e 0x7de2b985c70aaa) (w 0x168e0fb852b11d5 0xb5a2d5c9c503ed 0x26341e78a07101e 0x17243db46138136)))) (q (q (q (w 0xe2c2f583b68e8b 0x32322f5c5a90672 0x1cec37688a70c32 0x1c3c19285b10c9e) (w 0x17ac5f785cf130e 0x1be4112827d049e 0x184c2bb85c904d6 0x14ac2d185ab0016)) (q (w 0x1e02295c1f70a52 0x14ac2f5c77b0b62 0x2a4c2e0452b8b92 0x14ac3db85cd0d82) (w 0x2c342e4826b03ee 0x7de2d185770b56 0x17240fb87eb18cd 0x7dc16687b683ef))) (q (q (w 0x211c17041f78b92 0x168e04d8ca48a57 0x1eba0fbc0f903ed 0x20bc27087a90b62) (w 0xc842f545ab8caa 0xf542e485ab0b83 0x7dc1fd83f71016 0x1c82309c2ef01f2)) (q (w 0x1ab63bc87670d5a 0x17ac39485b11139 0x17242e785ab0b82 0xfec1fb880b07aa) (w 0x13342d48db28b57 0x184c2d583f311de 0x1d922d5c0f903ee 0xb5a2e0cd8916c6))))) (q (q (q (q (w 0x33146d982b112ba 0x2bdc49f45eb8936 0x3c4039828f15a6 0x362462c82df18ce) (w 0x184e62b86190c8a 0x1ab635683211a3d 0x184e10e82ef0c25 0x1c4c39c84a30e6d)) (q (w 0x2e94356864f0c26 0x17242e781b50622 0x202c2f582d10b9a 0xac417783fb07ee) (w 0x16ac24d8cc51b66 0x1de22d5c1f701f2 0x37722f5c18509ba 0x92c0da82c717de))) (q (q (w 0x1470d4613814a 0xa9a333c6670056 0x2a356c0070202 0x1b061cb85f5114a) (w 0x4140d28ddf02dd 0x240da8b3917de 0xb4433386ad0d82 0x692333c2cd0b8e)) (q (w 0x2d0c0da885f17de 0x199c04d80a111c2 0xfdc1fd88ef0c26 0x172c2e783ed07e6) (w 0x15b416885c90b9a 0x1d1416685c70ae2 0x3e40fb85ab198a 0x28620fbc70101f3)))) (q (q (q (w 0xd9428543f384b2 0x9942b4456d9366 0x199e1008ce88c27 0x1c0a230c46102bd) (w 0x195c3fe46ad8b66 0x60e0c186730d83 0x5fa394c3fb0aed 0x148c2bc417f86fa)) (q (w 0x1d165d28b588a47 0x1cfc39b82150e79 0x1c4c399872f0e72 0x141628285c68f03) (w 0x2143b782c11171 0x1ede5f285c68f5f 0x9643fe808515c1 0xd8c2208218908f))) (q (q (w 0x15a427080af03c2 0x32dc05884d50c7a 0x18ec417860f07d2 0x96c11c87d90d5e) (w 0x866250841283c3 0x36121b1c3e909c1 0x30bc126460f84ca 0x22de707874e8c7b)) (q (w 0x8e411d8db511b1 0x11dc23c866291b3 0x23ae03c8d9a91c3 0x2bc271860d0d19) (w 0x269424189c6815f 0x257665782e08c1b 0x794059801b0061 0x13b41bb851107a2)))))))))) (q (q (q (q (q (q (w 0x6e24485250686 0x1e3c5d0837d11d5 0x225a018c6f10f76 0x1f1419040b3968a) (w 0x1ef425487248687 0x1e94091876c86ef 0x15c402b82488f8b 0x4145968a83121e)) (q (w 0x96411a45718132 0xdb61b68414930f 0x5822bdc54f0af5 0x26ce03b83e913ce) (w 0x253a205c9370815 0x2f405c4937831e 0x271603b88a08173 0x279e3d88b890f25))) (q (q (w 0x2a4e13287c913a9 0xa646eb8bd5048d 0x27464e887a48533 0x2b86191883d1965) (w 0x159a586c2591219 0x2d4e39f87410da2 0x2d660a18acd150d 0x37e25b1cd7f0e11)) (q (w 0x2e263bc87ad1092 0x8ba5d2c4490871 0x2fac39c422f8406 0x30244468c8097ab) (w 0x2e8461687ac97cb 0x243c1c884f897df 0x96408f4c2d966a 0x47e386870b0e22)))) (q (q (q (w 0x186002806106e1 0xf021b8ccff0f35 0xdf4363445d88ba 0x5fa640c7ab185f) (w 0x5343904c8d8942 0x1e7c3d587b10f12 0x330a0a6c8af0ece 0x3296262819917a6)) (q (w 0x13a427584871299 0x6644a6c2b7194a 0x1cfc04289d0994b 0x27463c787bf0e4e) (w 0x286a657c1931b45 0x20fc30c811708c2 0x1bfa230c64f0dee 0x582230c46112d6))) (q (q (w 0x1be2000c1230002 0x6cc16b4cd384d2 0x27d41134ce9835e 0x347e1f083c093eb) (w 0x361637e85d51a85 0x362612481fd13fd 0x29441580df02e1 0x30c410388969b37)) (q (w 0x81e052810511c6 0x377a618c0051bbd 0x26326d9c053112e 0x1be24adc95b017a) (w 0x7142ff4db5839a 0xe941e845ff836a 0x360c4dc43a587a6 0x207c26141d583aa))))) (q (q (q (q (w 0xfdc4288dc109d6 0x14842c18cb290a3 0x221c43382df0b07 0x2014091861b108a) (w 0x141c4df49b98942 0x10c407f8472937f 0xa414f4cb3868e 0x9dc2bc429f8056)) (q (w 0x27c08081729b07 0x291c07c4db7827a 0x96469940f98772 0x1cc40bb86e29b77) (w 0x1c3a0bbc2930e32 0xcdc52a42938b6a 0x36f656481f694ab 0x2e7200dc3f10035))) (q (q (w 0x49c0a74b9d800e 0x2cae0038b2a829f 0x124a68ec1ff1a39 0x121c6c044938952) (w 0x1860d780609b03 0x358a503ca071341 0x5746ba41ef83de 0x35d619a8dec9ac7)) (q (w 0x217a25bc4bb096d 0x38c1ca44bb800e 0x3a6074846e872b 0x36ca0bcc1791925) (w 0x294591485f809a 0x102e19a840a9647 0x26ca0d7c1af043d 0x2541e7421f84b6)))) (q (q (q (w 0x38407449b387f2 0x3a6002885e81c3 0x102a42fc0ff19d9 0x9a40d7440b866e) (w 0x9a61a38de8835f 0x1d2299c4a10a65 0x1f240b0407582fe 0x302a3e4c07704ae)) (q (w 0x33a445f4c9388ea 0x214a45fcb9912ee 0x1fd458a4ce98e86 0x146bb8b1c962b) (w 0x2cdc59a8b45068e 0x16362c6846c99db 0x1cba6d9c19b09d1 0x2bdc37c46a18d42))) (q (q (w 0x3706022815095ef 0x1d024dfc369137d 0x1ec37846bd8d7a 0x317c09188ea9b9f) (w 0x2d8a62fc3b90f3e 0x16c43d44dd78ba6 0x317e62f86ea9bbb 0x13826efc2cf0dfd)) (q (w 0x1b142484b7996f2 0x55668b81548d8b 0x1ef43d382a90ee1 0x1be268bc7930e82) (w 0x2b5c3744ceb99d6 0x378637086e30de6 0x1cbc3a08ad70e61 0xc43d24de58e6e)))))) (q (q (q (q (q (w 0x30de0918c368063 0x316662c8d7d02c1 0x1e243d58c5f0ecd 0x1441cc4c5f8e72) (w 0x1c00480a89afb 0x114e229832c9bdb 0x279c5facbf50f4d 0x258a4f3c7930f7e)) (q (w 0x1e224b1c17502ae 0x320639c879f1902 0x37863758ba11bc1 0x1cc439f82650db5) (w 0x321c39c4de59bca 0x22041e08700990f 0x37ee25087929beb 0x382e39f80850f1d))) (q (q (w 0x286a706c2cf16f9 0x37ec3c34a1b882e 0x30ee61d87769bf7 0x355a6cfc18b1b3d) (w 0x383e2b5856707ba 0x32aa56ec2f715b9 0x2f341fc89b316ae 0x6c56084e696af)) (q (w 0xfdc52a8d3915fe 0x1d0c5634a558a3e 0x96437c4ac1889a 0x1dfc1ee8772958f) (w 0x1146226845095ff 0x3372655c3dd0ed9 0x153c5214cdd84e2 0x23bc6f5891c9487)))) (q (q (q (w 0x1b3c2f34d398682 0x2f4c204840a8d9f 0xadc603847d07f2 0x102e55f8e06856f) (w 0x37ae2b985ed12f5 0x1662703c05b0bb9 0x13d454a82a10b86 0x294270ac4311966)) (q (w 0x10ca70dc51f1582 0x111c495814310a6 0xb3c37d44339222 0x45c63887169257) (w 0x1dca62bcc570eca 0x1e32638c71b05ea 0xb3c5b74e1f83f2 0x31be1678c6e9c43))) (q (q (w 0x1be2549c17d1525 0x343c3aa4e2f912a 0x180630085689a1f 0x15a2309c3e10c25) (w 0x11d469d4e3384b2 0xf440288c529c6b 0x345271cc7eb10a6 0x174c02d4e3b85ea)) (q (w 0x2ebe0038bae9c7b 0x25da71fc57d14a5 0x15ea720cb99075a 0xaf43ab457b866e) (w 0x18e41678dcd0472 0x186c30e8779108a 0x96c03b8d2502f2 0x1ec43d687210e72))))) (q (q (q (q (w 0x1efa0bcc0ad1626 0x18641f486891702 0x1dc08a8d251302 0x25f430547218dee) (w 0xe402e823902c6 0x2bc4c088610ff2 0x1dc34985470a8a 0x1cac26a825b1516)) (q (w 0x1c843938d990e26 0xe60568b1302f2 0x110c1f2835b0a91 0x2b6c2f284e103ea) (w 0x12c445a82e106c6 0x219c422811505fa 0x349430c86890c36 0xd7c2a5405d80ee))) (q (q (w 0x15ac4048213095a 0xfa412d821f06c6 0x18e4344805d0f7e 0x187430c8845115a) (w 0x1dc08a8d250c36 0x46c304405d8dee 0x584058800d002a 0x1fe4308823902c6)) (q (w 0x3603b825b10c2 0x1c6428e82cf131d 0x32140f0887f0352 0xd7c2ef83850d36) (w 0x1ae41b1856b0ad2 0x96c03b800d0d26 0x1c9c6cc87130e56 0x2c4c0bc803900ba)))) (w 0xd815a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,3173083187703512645638),(6,623994323613861535828511416337),(13,127008694198473),(14,13423141001),(23,1080987069898670224),(24,39881586497198852799296118438804840474),(26,64987068462619518303322247),(31,827043686533867342118183862342),(45,1094496220117393614),(47,4543774792309250200223153719959688),(48,6494033124651959435403),(52,72845898136035275971076235),(56,2810220604971159580451556195410905767842283658),(58,2170458015767001613509831021527057),(71,96217066512527),(89,8523413676186657964167),(92,66498631664601462463430801),(97,132503030833198),(98,62871116281940435107168392),(99,7674696810111240904840),(104,2312459644814704246859858115428399),(105,1040428282691068039),(107,66498742218955219549765772),(108,8117414157133615882380),(112,118761685672083),(116,7896138809287613046923),(121,1751930493697449994),(124,9335137987018622599360),(134,117659959279767),(136,1089990971021189321),(141,1751932692720738310),(143,111230473644551594096205871),(146,8855491110951476633678),(153,8117553796212875042955),(160,1085466478122434606),(161,123709286916303),(165,100953939941847834881998862),(166,5111746643766496111482519551737903),(167,824246153520504977),(168,56826155070416369027793036),(170,5111711971772808855189187672096916),(178,15237492540627860709402),(187,864778000343892001),(189,3579078221848289452046),(191,32342344757422828875407377),(193,12359827471880574705681),(194,85771571437601),(203,869298093920854161),(213,128658296979562),(214,222104838832168),(215,6457139636504540332166),(221,31131758528153741401669642),(223,7708226831593123118503808989888592),(224,309519165923789295375412863002),(227,127006881996969),(231,1040455773166362759),(233,8523413684433464967302),(234,8486439136440018600103),(235,8597218666330316988586),(236,6752319075129433923726),(237,1085495067303846033),(239,309517351501898090115840081937),(243,1080959577744744497),(244,43223045924703183296651290),(247,118207567437958),(251,1139543211372970062),(259,8670902060383414247575),(263,1053944579064422543),(264,95664692748331),(266,279806791223248854758038175773),(267,8707854109071897878667),(268,106390084321065885076414496),(275,132506654998701),(276,132503030800430),(277,1085495066498539680),(279,71333560175304735051579531),(281,94902890714776554564698127),(287,584378731421040985658298343599),(296,1819489987075645487),(297,100067437764751),(302,1842034374364004401),(307,7121253956603356496011),(308,1040450825364299942),(310,708171221535739103332985470998),(313,972895726811078794),(317,571993284664942018605995933830),(319,106114953126033),(320,9298244509318174482601),(324,1080969475564880016),(325,67708000345700844627566736),(328,11585118260682304167978),(329,1982519),(331,4317051569790614159411),(332,72844680538322124993282214),(335,1094484123408851079),(338,56826413423925238221193362),(339,8929061901822569136274),(340,18943669410329915909079727572120764447),(341,41875428490876226608705872226968625199),(342,940872212995096054234085949512),(347,1013428124397052049),(349,53340385092371818682350289003013963802),(365,109411771653769707727052827),(366,11585037196439035723823),(373,6899870504772298784910),(388,6899906541816393212058),(394,1013397337870090382),(395,4746653366473757432139193024839814),(397,7362824205291480153206371719323709),(398,9298244509317503516873),(399,1441214007528095791),(403,5111761502069281994993905250607162),(404,1098997069019267233),(405,29319845682389375690997777),(407,35365286554310748594864168),(408,216059672625224),(415,30830781564451929039388678),(417,2398346963154150572054),(433,12987016787981905428497),(435,1094503917571219657),(437,13356040329),(438,8855446081008154804368),(440,4868308172533060758422320203554848),(441,127008761045161),(442,119308287025286),(443,9298212941231439978587),(447,12765628834200420605963),(448,309519165923789298674753200160),(449,32039633624114613744893962),(457,4612095886679368613917),(458,70730278001249820706267283),(464,10552217703737335218207),(466,113813212414094),(472,123158188507169),(473,1094507216106094773),(474,9298244509318241714317),(481,827016490425324027076103684110),(484,544759813907237043329574289551),(486,7933036814230610911367),(505,4169432579004432769056),(514,1013428676904345745),(517,72846267147485640811733192),(520,1008923428546789520),(521,12987016787981905813536),(527,34457559077345613054541842),(537,73148535495878545237467336),(542,4206258514807447158802),(543,57491484122092335728539755907505143818),(552,1080990369238917320),(553,62266801000137702823960657),(558,12322825909438941618190),(560,58034269075629479643316253),(573,400867651473735752),(574,123709622509772),(576,8929237561452778873033),(581,123159866687693),(585,37782879876059936313393181),(602,37480131907821365445066780),(603,1085494518890602715),(605,8486326528306452881555),(607,121510733349021),(608,238048629981216),(609,139103322218696),(612,264946673646399610962649014286),(614,139103053611165),(615,7018308004812538888719964559761467),(617,1135030266232520860),(618,12987016787981636993041),(619,623994625882480176606483972252),(622,123154966519841),(626,126458468417626),(635,1062978720112394410),(639,264946977058585738679398121486),(642,1099005317906890951),(656,12765561280206010277919),(657,1085494517749383337),(661,1292566082363932698),(662,8855486620552029077654),(665,571966081251154743316013768764),(666,896344759624742151614636867626),(668,13355924648408021327914),(670,130305752514731),(671,128655344132265),(678,76473450403171203775324336),(680,1085496718316142765),(684,111526358554691710335696904),(686,1080994218401956011),(688,76171182131349388753494155),(689,123155906691105),(690,111234162421339913628229664),(694,8560329705974331482318),(696,4888632711090444258377875238084747),(701,1085496717175546061),(703,4612203982417885093917),(705,517286689366230118061172669833153459150879),(707,8892371099301103386824),(710,9039999095636198351046),(714,97022716900882642953830431),(720,1080969473349263407),(721,986402681496264843),(725,76473450394160155155742798),(727,1135041812513841332),(734,1837531326975754294),(736,86446239720617418101612566),(757,1008911880117420065),(761,213856219643910),(762,8486466158039661658246),(763,9298244509318241558704),(764,17833574498879822037737478),(765,222652312666118),(766,224851335921670),(767,70729023460508926341406892),(768,4169450593402942357552),(769,3514655),(770,3547451),(771,309519165923766794971811274812),(774,8486515702034012422344),(775,111225787599529899735916561),(777,13577312604387052888081),(778,9298212975316300472413),(779,12953297041),(780,3383583),(783,932347937941610635),(784,1950141653927059470),(785,1765473732937826358),(786,1589797059895279630),(787,2957607),(788,788217906391629963),(789,3219811),(790,132505983885488),(792,3219755),(794,19647258394225192691089440),(798,932341341542989970),(799,1085468127255666827),(800,1085484072388919469),(801,96723363782131356625494064),(802,3383611),(803,11806208973588706598929),(805,27808651527885493341773846),(806,64685206127272410331078795),(811,3547457),(812,3219787),(813,1085491220020134095),(814,1040449725516931207),(815,3579064710499651502097),(816,1013428677173059743),(817,224306009833544),(818,70126220951324129169359015),(819,1058442131310518414),(820,15637840044),(821,3023183),(822,11585118278274758623261),(823,3481935),(824,3514703),(826,127558852821031),(827,3383639),(828,13577312604388663763017),(829,2842945),(830,1292583126337929242),(832,3514715),(834,27808651527886044909617183),(835,12483715223),(839,3023201),(840,1085473625149415592),(842,8486326530506415587471),(843,37783138180027561815023688),(844,13319008618069786681350),(847,2974017),(848,3772919407976569945140582282412046),(849,79169199546399),(850,7342856270845887489854323978526750),(852,8486204904174586142811),(853,968361891486376071),(854,1753203),(857,8892118868581690892434),(858,8486150854381987700785),(861,121510599155912),(862,9297870661063897899023),(863,309519165923766794971609792538),(864,1950120765420855328),(865,34156139261156903793066016),(866,27808651527870649867649038),(867,24181431311140196295327758),(869,1878069771338743868),(870,8486475169637500305608),(871,37782916774041237999403034),(872,8855491084563197567006),(874,3383659),(878,864786795631353905),(910,126458199769116),(916,1085497266461343889),(918,7600878300365559554063),(922,117658348314654),(929,14832836817),(930,38884462676264130927638662805811617806),(931,8043496567099238236206),(932,9334975834338937225364),(933,95662813470735),(937,15436791990),(940,1049438776252481590),(951,2398292919958622093326),(954,133055269830720),(960,39881586512057762335909090680954421278),(968,133056343687246),(970,126458468679770),(983,23878683261842879380979743),(987,1044953873692147880),(992,113813011112078),(993,2629919),(994,8855419042361449373723),(995,1085466478122434705),(996,19647258389713345988214801),(997,10551947470165694996502),(998,1058459725644046478),(999,932357836364963985),(1000,157784281055264),(1001,8264979067335235330075),(1002,8043694749126906568850),(1003,240188176272882659873069162527),(1004,3383599),(1005,12986944725439260139551),(1006,8486484160886587252763),(1007,83022926962826),(1008,29319845736439718850330655),(1009,279803768576604364068803043350),(1010,8855473062466563088465),(1011,8855148803293056737310),(1012,100617260703894),(1013,972895730972352647),(1014,111610229284998),(1015,1040449725315334286),(1016,977397681265098894),(1017,34156139369243293977493518),(1018,116562259992721),(1019,954876934080757899),(1020,3547423),(1021,968374537145081902),(1022,1441214007527989280),(1023,2482463),(1024,8855301932278463569979),(1025,8486322025257252274310),(1026,10551947470165694996494),(1027,86441775180659589822799886),(1028,11142315338119512449038),(1029,1008911880251637793),(1030,1013406134097330321),(1031,968374535870169230),(1032,1441220604597854256),(1033,132506722082992),(1034,118211527385238),(1035,8892366588004559020166),(1036,1364608281359892494),(1037,105563720744993),(1038,2629947),(1039,9335137988668561154249),(1040,1044962122311065775),(1041,19647258394216945615552526),(1042,842269349062525062),(1043,309519165923789306921090285597),(1044,1085491219751624864),(1045,932341340871843994),(1046,76168193357941247314985006),(1047,3514721),(1048,2892097),(1049,1445708812874547232),(1050,1085491218946269344),(1051,24181431311148993462222862),(1052,31738103154494604124217358),(1053,1292586425543950368),(1054,3121473),(1055,3383643),(1056,2892123),(1057,2842939),(1058,3416379),(1059,34155069282436737415774239),(1060,9298240005718076661856),(1061,29319845686888028321480733),(1062,87421711769734),(1063,8855419053355559501905),(1064,1139543211977072800),(1065,1040449725382910154),(1066,130305081319584),(1067,1094495120471548102),(1068,4169256920475211399182),(1069,7084265876919165763648),(1070,120407194820742),(1071,8486470661088258408595),(1072,3547439),(1073,869290946961080477),(1074,1040432131183337622),(1075,3416445),(1076,932341891634380959),(1077,213310893555784),(1078,29319845722916825407553568),(1079,986407080079843475),(1080,102815008776326),(1081,788217356300238987),(1082,842269348257251467),(1083,932341340804694166),(1084,1794162),(1085,8080624277619236593798),(1086,842273747645841542),(1087,19647258394225192422604814),(1088,3383631),(1089,29319698112943136232964110),(1090,34155733468823776454246414),(1091,3416411),(1092,1135035207524417638),(1093,139104530268376),(1094,2744607),(1095,24181431293125797785845777),(1096,1562817794536857632),(1097,62871780463815627174445190),(1098,1044962120432017583),(1099,1040432130981970062),(1100,109412398870107956041179215),(1101,1134992872366907451),(1102,8486340029205837258813),(1103,842269899086766219),(1104,14508844000472858901004302),(1105,1058442130840871051),(1106,972895731307700371),(1107,8486340030308973068315),(1108,1085491219214500000),(1109,72543814295617704243101838),(1110,3481969),(1111,1135030266030686301),(1112,1080987070167130256),(1113,1040445877024596103),(1115,911196412064140109638250856502),(1116,2398292928205429145614),(1117,103915594293390),(1118,70730204160228680669446282),(1119,76171219020334485294465200),(1120,9298244509318241452204),(1121,76171219020334487576166574),(1122,864788446912544912),(1123,932332543839166602),(1124,5801323809674264364125649811922976),(1125,70125667094088869978013728),(1126,720663362091008147),(1127,968361341193633926),(1128,118208171532426),(1129,98967926169768),(1130,2398346977998832664602),(1131,12081045676),(1132,747788327911460538984306098190),(1133,113810124955694),(1134,11142315338119445266446),(1135,19647258394225192691040270),(1136,1837521980254511180),(1137,100615985488010),(1138,37783101309053563100954672),(1139,936862532081139847),(1140,8633913992245169733770),(1141,24181431311140196295327761),(1142,19647258443765338347929626),(1143,132505379938511),(1144,240188176272918688670088126495),(1145,932345738918355079),(1146,14020088509751603503133),(1147,1058466322848465038),(1148,96218677321870),(1149,27808651491859996669722653),(1150,3416427),(1151,123708011454494),(1152,1080943079768596527),(1153,14020088508102268911676),(1154,8486470663288824971407),(1155,8486470663288824971398),(1156,7969961798984629567622),(1157,1013428127551529110),(1158,13577366650333239574576),(1159,1040449725315760270),(1160,123709890977992),(1161,1013430327111753936),(1162,7084252354570109820987),(1163,118211594215559),(1164,1058460275534192779),(1165,118761685377159),(1166,1085485721589465289),(1167,8855301946026721869968),(1168,968389382498336903),(1169,1013430876397363357),(1170,15101272268),(1171,100616455241779),(1172,7084387452663326171179),(1173,1581110),(1174,1135040162575352020),(1175,534827880072597838668734529568),(1176,1099010265910542536),(1177,1080969475564863632),(1178,72542633514823259876622475),(1179,1013430875927601309),(1180,8670938102376451793047),(1181,968387731083485319),(1182,1085491219147604166),(1183,8486326530506415587462),(1184,106115020226720),(1185,8302003221998886633617),(1186,132506252378321),(1187,87421711687819),(1188,66498041301227763498385548),(1189,123709555318944),(1190,123705796829329),(1191,123709823721632),(1192,1013397337668722827),(1193,963886330949066886),(1194,119310837670039),(1195,12953485484),(1196,1094495120471548054),(1197,7637740264971633303691),(1198,63145348290970494991996903881989120026),(1199,118211594494102),(1200,856720401243413320762238025787),(1201,554663635604325655665584472097),(1202,118209782145162),(1203,127007620407462),(1204,123709488251030),(1205,1441220604597633053),(1206,70730683838633239379574991),(1207,1135037413930541228),(1208,34155733486843123370377230),(1209,13356005721448725102666),(1210,1630345),(1211,132506654998704),(1212,123158188392481),(1213,9298244509318241820880),(1215,8523206506205483950226),(1216,29319698112917294823981070),(1217,8634058125577939419334),(1218,10551803340134145040406),(1219,11142342363015744405542),(1220,1040449725517127830),(1221,12765709902292852490266),(1222,114363102093451),(1224,66497856824778177679360139),(1225,34156139369260889183739936),(1226,1085494518957400233),(1227,9298086840439994327101),(1228,87421510336545),(1229,118761685926023),(1230,114363102478471),(1231,9298244509318241714380),(1232,8486466158589753508040),(1233,9003092098339768557768),(1234,123709823836368),(1235,309519165923766788373600247825),(1236,190769629986848),(1237,8855473102056431706312),(1238,12282396844),(1239,15503999145),(1240,127008761110697),(1241,1013423729169129617),(1242,1040455772629557383),(1243,134156593717464),(1244,2535585955985303143781221217329166),(1245,11806997106822836772896),(1246,94904624852840169098043423),(1247,131957033328807),(1248,309519165923766780676683456544),(1249,8486515702034146640072),(1250,14508844000472858901004305),(1251,69521536658088626178605256),(1252,132503232192657),(1253,86441553765684210439553055),(1254,98416425255046),(1255,1040450275608510671),(1256,41875550224951558840868848560834469920),(1257,132506990731472),(1258,10551893412126692425745),(1259,827009236169709322316370542671),(1260,1842040971433844776),(1261,842260551895761030),(1262,4612172457219889520669),(1263,1094507216106094805),(1264,106114483200145),(1265,309519165813032273038830600224),(1266,104576695564619044209549341),(1267,6774948801943641015287354764525582),(1268,596756919013758955509357445152),(1269,119861331779735),(1270,981886983818403975),(1271,117277610981811894897467424),(1272,9298244509318174712016),(1273,127008761258150),(1274,1094507216106168493),(1275,534855082268526168386226962446),(1276,37222278570141407825091914340938940556),(1277,1878069771875614780),(1278,4612208486017445355549),(1279,1581228),(1280,34155954789203220348674062),(1281,6125797787819870336855373083172906),(1282,8670938089180433309847),(1283,8486466158589753491595),(1284,8080610766818475344011),(1285,12765561280206010277917),(1286,100953275899579284265820174),(1287,87420973490319),(1288,3874275668825586860071),(1289,1878069771875745852),(1290,1085473625619144864),(1291,13577366650333239771216),(1292,4169432579004432777248),(1293,12766097227253968789533),(1294,66498742345067554189582476),(1295,118211594018951),(1296,8929264586899236511901),(1297,8929206035155875692742),(1298,1085494518957662409),(1299,127008761372873),(1300,8634058098081557733406),(1301,116009685147786),(1302,1040450275608019079),(1303,29319845686869884500394006),(1304,132506252443808),(1305,1089990971021205705),(1306,8929264583050610270409),(1307,194068164870176),(1308,7711175922556344959008),(1309,1040450275608092807),(1310,8560329705972183711912),(1311,8929264565456209174663),(1312,127008023060630),(1313,1085496716772876457),(1314,132505379938449),(1315,14564384972),(1316,127008761307337),(1317,1040450275608289415),(1318,8560329705974532849870),(1319,1135040162575392984),(1320,9298249016766092779736),(1321,1135040163179331785),(1322,1085496718316544207),(1323,1441220604597854240),(1324,11806479192865622065184),(1325,70126220951342823417364654),(1326,70126220951342823417389230),(1327,819746952006787218),(1328,138554707157193),(1329,510089330454440609912405016590),(1330,842273746773524627),(1331,10403111055),(1332,7084346957107501006992),(1333,123709488210123),(1334,76171255940843682332836040),(1335,309514329630174497402702397472),(1336,842273747646120104),(1337,7932924208295196278922),(1338,596756919013758955509357436960),(1339,9298244509318174679241),(1340,106692315775975040398090319),(1341,544757697290793402271590924428),(1342,4685689757393953241241532473016346),(1343,1094503917571203273),(1344,819742003734659211),(1345,1044962122311327951),(1346,8486479672687237652682),(1347,1139542662556877013),(1348,113809252556943),(1350,96768432914478),(1351,114363102224523),(1352,819750800968704143),(1353,34155069282443883503108113),(1354,1094493471136735379),(1355,9298244509318241714379),(1356,1085494518219399373),(1357,1058460275534569670),(1358,9298244509316899528908),(1359,1094493471136538771),(1360,16174940329),(1361,93469629595694),(1362,914318695957930123),(1363,932353985255563403),(1364,133606837706953),(1365,34155991763778153507848224),(1366,34156139369260888915304480),(1367,1044962121035997319),(1368,1089990971155439762),(1369,1040450275608486035),(1370,986388934446801043),(1371,8966158069548157419667),(1372,1589832797848731696),(1373,8966090515553747280019),(1374,824246703410593939),(1375,8892366595152055836879),(1376,1085495068377948360),(1377,139103322112160),(1378,58034379909235001332031552),(1379,95665095450673),(1380,16980517057),(1381,132506655146182),(1382,123709622460623),(1383,127558047432916),(1384,1657452763560935472),(1385,972895730905047175),(1386,1589806406549372957),(1387,309514329630138468605683433504),(1388,579421832554398342737652990090),(1389,14020088505352482938909),(1390,37782916774043986778521632),(1391,309519165923712737481087778833),(1392,309520072249192106574746091552),(1393,103916399558813),(1394,1441220604597805088),(1395,37782879876059936313434141),(1396,37781330205425513064038426),(1397,1824007878944710662),(1398,123709890822301),(1399,1013428677374443677),(1400,8966203114341128306856),(1401,106115557032093),(1402,309514329630138468605683425297),(1403,1085462629361762350),(1404,113811198722191),(1405,932356186829086859),(1406,981904030141407378),(1407,8855365002463449587776),(1408,1044962122311000233),(1409,1589821252104241226),(1410,29319845736440270149992480),(1411,1013430876330262673),(1412,932341891634348177),(1413,7018337715373481954060030478090332),(1414,111225787599529898595065903),(1415,94905289007702009469853725),(1416,1013430876665798801),(1418,968390482009923719),(1419,1360178899908419598),(1420,8080651300866537078923),(1421,1657454962584191024),(1422,972895730300936330),(1423,986406526565638286),(1424,1089990971020664967),(1425,4746653365566915461932288912212102),(1426,130304208887976),(1427,1008903634115854480),(1428,8633913992245169840270),(1429,8486488680436113793171),(1430,7933036814229268979851),(1431,968391031765778567),(1432,67707557569739948162424879),(1433,968376734960574611),(1434,1040455773166624934),(1435,69823804979453883109982342),(1436,599232499111764944048062873734),(1437,968382784086392978),(1438,72543814313632103021019278),(1439,1044962121573064870),(1440,6936818045461833425043),(1441,599232499111764944048062873743),(1442,127008760782983),(1443,9298140883638609731611),(1444,117659959222411),(1445,824246153319137418),(1446,1089999768187879590),(1447,9298244509316563935374),(1448,132506655146150),(1449,911200040096166688525549699102),(1450,1013431426220679325),(1451,623989789920897730672067838097),(1452,9335133491666540437711),(1453,1035947225669755014),(1454,132506990543049),(1455,126456722808896),(1456,927828394320977935),(1457,1982694),(1458,126457663111246),(1459,13577312602188029493265),(1460,7895918111459421577231),(1461,279803768576604378913216659487),(1462,1753143),(1463,1753270),(1464,8892389088408227872910),(1465,1753191),(1466,1884374),(1467,138544975421531),(1468,12987642854850899345440),(1469,1884215),(1470,1884342),(1471,326708294806619842374464943902371619274779),(1472,12987070831177165439005),(1473,119861130215514),(1474,131956832125040),(1475,138553901629564),(1476,7464550728467797809687260811755567),(1477,123159664451680),(1478,7600923336362504347663),(1479,10551893412126692392977),(1480,309519165923762285324668370958),(1481,96217938935951),(1482,8523413693231168536710),(1483,1094503917571063974),(1484,132506990731440),(1485,995415378779332754),(1486,8486470650642897944723),(1487,6862977020473640075402),(1488,1080977169931051089),(1489,1135026963334570077),(1490,1103514964244193426),(1491,8523364149786708156550),(1492,12322906976431257542726),(1493,12322906976431257542670),(1494,968361891486474387),(1495,8966153565948462940307),(1496,968370137823658119),(1497,968374537145409671),(1498,7932816108707785031814),(1499,1040455773300908239),(1500,1040455773166624915),(1501,126456320933946),(1502,12953419944),(1503,968383331963191431),(1504,510083890325488161882828259462),(1505,128648968003659),(1506,8523368657784717566090),(1507,12081045675),(1508,127008760971369),(1509,14020088509750529499165),(1510,9298172442926029996188),(1511,19647258443769185967489047),(1512,7969961829223346978962),(1513,123709286916241),(1514,9298167939323516395550),(1515,8597223194671640666322),(1516,1085491220020134100),(1517,139104060407989),(1518,9298249016766092738771),(1519,12765628834750780792858),(1520,132505379643537),(1521,76473487328188397346496713),(1522,23879015370789649801011222),(1523,599232500292505204447992463560),(1524,13355929156955920621615),(1525,9298140884736309698590),(1526,1013423729169260689),(1527,1080987069696835665),(1528,118761685573767),(1529,623994928667400457817918390416),(1530,9298212975317508284491),(1531,7932924208295196156042),(1532,972895731106373770),(1533,264946674421302480245042307086),(1534,96768768655499),(1535,8892344068353730928655),(1536,7932942225441410891910),(1537,4746653365566915461945481910894726),(1538,842269899086880907),(1539,1013428127618662560),(1540,10551893420373096783894),(1541,12987016787981637378080),(1542,73146875099735434166681735),(1543,752189109372567687),(1544,128106460790951),(1545,9298086833846011830353),(1546,8744810635517526139046),(1547,37783101309053013278023709),(1548,8486470661086043488339),(1549,599232500292500697545736077446),(1550,1499308),(1551,309519165923789313519502458912),(1552,824246703410618515),(1553,1094475325906346131),(1554,70730646913613845308473515),(1555,12282331304),(1556,720663362090942603),(1557,8855450582408893153424),(1558,73148535450834849361936523),(1559,264946674421302465400494309390),(1560,1035945575932190859),(1561,824246153319178382),(1562,16309338339),(1563,104576031409769848825667615),(1564,1099002567986659442),(1565,9298140903428007370816),(1566,62266173752288553118916752),(1567,1058442681200779430),(1568,62871780364736984255660168),(1569,1013431426757615773),(1570,963879732268687506),(1571,1040455768535589002),(1572,76171255940843682668413128),(1573,1094495120471548039),(1574,117658348609675),(1575,4381309993554721494374273266606112),(1576,279803768429039432424491483185),(1577,8523368657784717525126),(1578,126458467868762),(1579,8043618172539943247899),(1580,86446239720617418101612558),(1581,126456320385082),(1582,8892371099298955641000),(1583,38884462676264130927647717288361721888),(1584,111527207249060129654824974),(1585,128658296430698),(1586,264946977058585753522872246294),(1587,16242229462),(1588,15436529779),(1589,16443080872),(1590,1491059),(1591,1982657),(1592,7600923335263932358715),(1593,1139543212379873463),(1594,1292601816894627872),(1595,225322920576877649162462814225),(1596,37782289463144990367801358),(1597,1085495067438088337),(1598,1094495120404390089),(1599,279803768724178316658479456278),(1600,38884462676264129894350790795062362126),(1601,11806425149670160719904),(1602,197919140020263),(1603,8265069173412978876431),(1604,292759816382890001),(1605,10588994084000791658528),(1606,37782879903088132489469969),(1607,86441553675605619815735313),(1608,264946673646399610962649014289),(1609,12987485171139580911648),(1610,98967926202513),(1611,12766061180315008196639),(1612,788217906391629969),(1613,106390084321065885076029457),(1614,932341891634380939),(1615,8523413693231168536719),(1616,70729798237272470224715911),(1617,932345739992227975),(1618,15100780689),(1619,1085487920612253835),(1620,76171219020335037667475627),(1621,8855274878243026100282),(1622,13577312602188029632529),(1623,8302003207705168330897),(1624,1013428677642551441),(1625,8966158069548157690003),(1626,309514329630138465305336471574),(1627,15200626076826045120544),(1628,1013430876934668495),(1629,12765583798204147130397),(1630,37781330205429361757511722),(1631,123709018439840),(1632,1013431426086076573),(1633,123709018079389),(1634,1139545412074086607),(1635,1823983689688825871),(1636,13578424996245335941165),(1637,1085491220019667089),(1638,12322785372643577421855),(1639,1139534415279677585),(1640,8523382168583599734931),(1641,97318390079534),(1642,123709622460561),(1643,131945757810735),(1644,14206428078128464511811598),(1645,96768164479022),(1646,132505111224489),(1647,132506654843053),(1648,8634058125027579117706),(1649,1139543212379799765),(1650,14942272553111431372815),(1651,871575681714698272472981307409),(1652,8523391176882903441610),(1653,842268247806033966),(1654,69823804979456633566838958),(1655,23878683284360327426474001),(1656,7600923328665922953231),(1657,34155991763780352463994912),(1658,104576695564622343550132250),(1659,9298140877039728304144),(1660,8265136755452319170704),(1661,5111761502069282085085689812615227),(1662,716158662750683281),(1663,34155733486838174628306976),(1664,309514329630133965006056054801),(1665,8043708243427744768027),(1666,1059696320886729280101571313679),(1667,8043744286519219970071),(1668,1914091971288039472),(1669,96723363809133160428855328),(1670,981886983952621703),(1671,8043618185727237677083),(1672,264946673867810079443064709137),(1673,37782510941182860168790047),(1674,157784281153568),(1675,2810212435535938036314063761064562042285187104),(1676,1945623766286172220),(1677,238048629882912),(1678,1085463729074856075),(1679,12322933991431280402446),(1680,1139543212379734221),(1681,1040455772025577647),(1682,10551803340134145040398),(1683,1085494518890487981),(1684,5801348568476083368658189708288032),(1685,8929174493463661822102),(1686,72543814259587258091184289),(1687,7600896314764337471503),(1688,747786513489713412628992614414),(1689,8855491099955487432747),(1690,41875550224941885146564326238527291406),(1691,708177872841491411418101317646),(1692,8892299034010014261387),(1693,12987070831177367224352),(1694,38884462527692584542482336373040078880),(1695,67706930236360894685855894),(1696,86867928686625),(1697,1982551),(1698,1982678),(1699,86871888371745),(1700,1558330689396105298),(1701,86445796998760756905631776),(1702,131955220553809),(1703,1044962122311065646),(1704,138553901891708),(1705,1884247),(1706,8043708236831480209423),(1707,9298240005716868702286),(1708,940910601039015841510602686524),(1709,9298140900131283918875),(1710,8117414155483744403483),(1711,70729023424472431599960202),(1712,66497856833785376934101131),(1713,708167596529302768272017711126),(1714,708167595791243854139286085654),(1715,5801308950768048777645503533146144),(1716,708174246064032542235635736590),(1717,9298212957725321977899),(1718,599232500034174211926862971030),(1719,131956831314032),(1720,1040450275608486038),(1721,138553901154419),(1722,8966198610192349454549),(1723,8523373161384681005198),(1724,8523368657783106977930),(1725,1990746),(1726,1053962173398212751),(1727,1982567),(1728,139103792013525),(1729,1085495067505189009),(1730,712762),(1731,2072690),(1732,869297544232296590),(1733,9039945046393288827087),(1734,1532007),(1735,1532018),(1736,1040455771018895529),(1737,14508844018487257410519054),(1738,1884275),(1739,128658297241706),(1741,932341340871843987),(1742,37782326473739374294351901),(1743,824246153520488583),(1744,824246703410618513),(1745,7932924198398517723281),(1746,8523364149783822516363),(1747,932332544376094859),(1748,27506087995559712257204238),(1749,8043483056850581823504),(1750,716158662213771398),(1751,1053939631262097546),(1752,4564076983260720467581598351704078),(1753,1013430876934512797),(1754,127005875298350),(1755,8080516178032161185927),(1756,8043618171438351753274),(1757,72544183090809514660061227),(1758,139104395919438),(1759,8486484144393913065499),(1760,465519862336850895075680575627),(1761,7121253952754529050670),(1762,599235522865317664702025842832),(1763,76170370064718250629636177),(1764,73450730016758360065032392),(1765,869293695404581009),(1766,11585118260681968443421),(1767,8855085735304879267855),(1768,118207567044691),(1769,7932924206644854997131),(1770,9262120979),(1771,1884379),(1772,599232500034115663481835536518),(1773,1085484072322023622),(1774,126458870521952),(1775,1499200),(1776,343044507239979073989135416893476788502544),(1777,235299850911776),(1778,343044507118220237439298888728319677956126),(1779,8929206034605582499975),(1780,127008157253798),(1781,1085496168627806416),(1782,927828394523099279),(1783,93468018221102),(1784,7600761188634916790331),(1785,76171255940832136789590160),(1786,1860099901170958350),(1787,1360182748199043086),(1788,13577312604388730609711),(1789,9298140911124588765262),(1790,38884381549102805915778324874065657998),(1791,8966158070098450620623),(1792,309519165923708233881460408337),(1793,37783101309046414865981457),(1794,85771571175457),(1795,76170960707363512923046074),(1796,7932942212797027139718),(1797,8855364983772758269967),(1798,1884353),(1799,7464550728467797728579036809797680),(1800,8892371099301304778958),(1801,1135009371148263485),(1802,8966171580347039801491),(1803,1094498969097773234),(1804,1013430876934512799),(1805,9298249016766092779720),(1806,972895731106586825),(1807,8634004010904221769771),(1808,1753281),(1809,932332544376094855),(1810,968387730009702535),(1811,7932820615056191471750),(1812,41875550106098430973608688668591390752),(1813,1040432130646196270),(1814,309512818472836928721450778650),(1815,1044962120432017454),(1816,128646820257835),(1817,13577312604387119996975),(1818,12987485177736650776608),(1819,8855301943827094438029),(1820,8523368657784785199302),(1821,1292568831142920221),(1822,133605495595214),(1823,1135039611745673331),(1824,132506654974128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa01cc35f08f5 0x1761af83610ab2 0x1a42057c17d0f91 0x204437e40b18502) (w 0x6a60fc8cbc82f3 0x1bd438381870dfd 0x7865768922830f 0x16820fac98d1b4d)) (q (w 0xcfa109c3f907ee 0x4c01d841b083a 0x2eac1de8bdf091e 0x4e1be8881107e) (w 0x30ea01dc6a30dfd 0xec210fc5d30b92 0xd86167817511e6 0xe163bf85a11219))) (q (q (w 0x346a1dec1011c45 0x17546a243e584ae 0xee01d86f6883b 0x7c616581f114e1) (w 0x6d2221c94d1035 0x72c002841d173e 0x2abc5ba44ad8146 0x72c12584ad03da)) (q (w 0x26720f6c2cd0146 0x34f43b343a7874e 0xe9e1d583a6895b 0x2aba28ec41d0df9) (w 0x151e38685458a3e 0x13e22a4c5d31a89 0x152e4da85d30bae 0x144b282691459)))) (q (q (q (w 0x1714557426983a2 0x14542e4811e8ab3 0x2abc1a581d1172e 0x377c3fe8653115a) (w 0x9a41b081ed0df2 0x47e2a2870d0a8a 0x182627383a71305 0x13a40ba8a190a8d)) (q (w 0xa240f38071098a 0xe5c1e980a3041e 0xfe40a183eb0b92 0xb340da860907aa) (w 0xb3c5cb8559023e 0x1454293834b03a2 0x10740028ddf155e 0x350c2a2854b04d2))) (q (q (w 0x2dd4038c2690e06 0x295c3e187ca823f 0x9a60038c0c841f 0xfae08f848315a5) (w 0x15ca20ec02111cd 0x291c1d485458b8a 0x151e08f8ad3133a 0x151c1f68a4715a5)) (q (w 0x1c43844547823e 0x156668d86928a97 0x8c42a381e709c6 0x16dc3818ad308ea) (w 0x28445545738a96 0x2b4c1a4854707d6 0x31642e481548c13 0x126c0ea803500e6))))) (q (q (q (q (w 0x195430c882f09be 0xb4419280ef0c9e 0x79c0388007059a 0x11d459783490a8e) (w 0xfac1678ad30346 0x248421686091a1a 0x18243f385d5020e 0x35fc381857307aa)) (q (w 0x152c11885470b6e 0x41c5978b1482ab 0xf4208fc155023e 0xd24455802d0176) (w 0x92c0f68ad3020e 0x151c1f580a30396 0x295c34f8536805b 0x1d9c3d8884903f2))) (q (q (w 0xe1c55885d50b92 0x1f341e687ab06f2 0x151c00380910fea 0x291c0838b2f1242) (w 0xb437c811f15a6 0x1824256409187d6 0x1c558879f0baa 0xfac08f87ad04b2)) (q (w 0x2b4c01686f90a8e 0x28e04881071242 0x2b4c1a485471155 0x13da05dc09107d6) (w 0x2a6c1c481f3075a 0x1d9c3cf80a318ee 0x1ce46bf85d5085a 0x24437580bb0142)))) (q (q (q (w 0x41c1a48921148e 0x96403887a915a6 0x151c1f5811f0f5a 0x1ea45c5802d0df2) (w 0xb437c83eb023e 0xfac1b08ddf00e2 0x1c6350873c805b 0x1de437184d50efd)) (q (w 0x28e0028ca08123 0x1be205dc2591555 0x9ac123411f9946 0x13b20aac1cb03fa) (w 0x2a3c02c41d59286 0x22c4c6838b00c6 0x7b60b7881a80c7 0x302a1a4c1b1123d))) (q (q (w 0x57a1b0c7fd1062 0xbdc37d8d15179e 0x4a4043816a879b 0x12b604a87ee87d7) (w 0x26c4688ab70015 0x26945f744d58142 0x1724388454787aa 0x1bbc132877c8a97)) (q (w 0x1826169897e8ae7 0xac40c582b302b5 0x6d41da84930e32 0x1be452281f90352) (w 0xa0c142827d04ee 0x16c127847f0a3e 0x16ec38183b9091a 0x2c2142c5b50e1e)))))) (q (q (q (q (q (w 0x2024678860b85a6 0x6a429c86a710c2 0xa1412783b903f2 0x29bc383461189de) (w 0x11d413a86ff09ba 0x93c2dd87030906 0x18e430886f88c73 0x21340d24611850a)) (q (w 0x255413a817302e2 0x142c46182530056 0x147c14286110a1a 0x16ec38184830772) (w 0x172429787110572 0x174438585b50e1e 0x1c3c6bd85b50e1e 0x2a6452342538b6a))) (q (q (w 0x94c7208a46850b 0x16ec38182850e02 0xce42c48a2484a7 0x1634512452f9c82) (w 0xd964cf833906ca 0x222c1d980b10f6d 0x2c60f5851f0ba2 0x94c4ef89b70a5e)) (q (w 0x1c3c15c85bb0e06 0x29fc1b242538b6a 0x277c4db888b0672 0xd9628f8e41148e) (w 0x1ebc38284c90ef9 0x174c37b8701010a 0x1be42da870f0762 0x120c12784f30c16)))) (q (q (q (w 0xd9405885c9050a 0x1c0c2da870f04a6 0x14321d9c2b90b76 0xd9428f83b30cca) (w 0x16ec38185b50e1e 0x11942cc43b38572 0x5fc3b944c98a16 0x190c3bb821f0dc6)) (q (w 0x33da0bfc5d3064a 0x138c26f8c1319ce 0x174c0bf8655105e 0x1de409183cc82ff) (w 0x1bdc0bf879f0f62 0xabc26484f30ba6 0x158c0da85c90b4e 0x9dc138826b04ea))) (q (q (w 0x11d424182850766 0x147c1b2824f0162 0x1c3c15c85bb0e06 0xce2058c2530b6a) (w 0xd9c35d417f874a 0xd1c1e58e3912da 0x1d0c6ff425380b6 0xa1602d825311de)) (q (w 0x2dea1b3c48309d9 0x1a1c2cc40b18162 0x108c2d2846f0767 0xcd423f8dc8879b) (w 0x14be70e86cc8993 0x26222c6c4a10f51 0x33b42c8800b01fa 0x1fc4050809b014a))))) (q (q (q (q (w 0x21542ad460b868e 0x114523802f076e 0x381c6be88d1010e 0x5a424185c90ba6) (w 0x7e429c85348c23 0x1e3403d86ee8a6b 0x37a229acd550a6a 0x1be429a88d9036e)) (q (w 0x1b54349886105b2 0x11d45f784e30d12 0x18e616982668a73 0x13bc0058539038e) (w 0x184407e810308d2 0x17442e482d90ba6 0x11fc30584830162 0x1c0c2da870f16f6))) (q (q (w 0x1820e3c2b90b76 0x64416989ff04fe 0x3f4081800b038e 0x174423f860b0c22) (w 0x1c0c16c80b116f6 0x16d438782b90b76 0x71c2e2850a838f 0x16ec381846916f6)) (q (w 0x4a40938c46838f 0x9fe0c6816d02e2 0x51421880e50b31 0x14e60b68171009a) (w 0x279c1e08df11ab1 0x3940b980730c23 0x11cc2cc833b0546 0x1c3c15c85bb0e06)))) (q (q (q (w 0x22bc05882d90b6a 0x1666439800a8547 0x19960b38b451522 0x27b40a2826703a5) (w 0x144c293866502e6 0x14e421884650a16 0xa8a293c5d304fe 0x1a24345888110ce)) (q (w 0x9fc2e9848309c6 0x11fc30585270b92 0x2dec0e384750ba2 0xae42dd870305b2) (w 0x6445f785b50e1e 0x120c16c827f0a72 0x2c423f860b0ba6 0x16d43878b7b038e))) (q (q (w 0x170c15c85bb0e06 0x2fa40a5427f85a6 0x150460a86f90a6a 0x52e36a888105b2) (w 0x336a151c8af0c21 0x2fbc15180730a6a 0x114a293c191164e 0xa8c1ea8ba1018e)) (q (w 0x219c293817100e6 0x1a2434588810daa 0x31e23a88af09be 0x5b40b881290155) (w 0x31c0c6886313c2 0xcec1a6850912ea 0x17242c8847313fe 0x182c2e884830162))))))) (q (q (q (q (q (q (w 0x9fc2e984ef08fe 0x16d43878b7b038e 0x31e15c85bb0e06 0x71e0c6806f1291) (w 0x33ec26f889b146d 0x172413fc0b1115e 0x16ec381848308ea 0x16d438784f3018e)) (q (w 0x13546bb42a396f6 0x14d41df8d3088a7 0x135637c83790b42 0xc4c10e88bb00b2) (w 0x87616c80ef02b2 0x85c1db824909a9 0x6c40d9855b051a 0x218444086d5043a))) (q (q (w 0x5a427186930d12 0x251c06b802f17de 0x2c03381290b92 0x2c416c810301fa) (w 0x13bc063848308ea 0x174c02d82a309e6 0x2dec23f8453148e 0x16d438785bb0e06)) (q (w 0xedc0a586888363 0xbc5f78d7d09c6 0x21cc4a381730512 0x142400580670252) (w 0x1644239833b069a 0x120c23a80b10b92 0xa8c27984ef018e 0x114c52385d300b6)))) (q (q (q (w 0x16ec3818b7b08fe 0xbe0d885b50e1e 0x1b5429a88090c85 0x1a4c344865710c2) (w 0x2c45f785a109c6 0x85e0c583ea8297 0x1be410b85c90295 0x120c23a812910e6)) (q (w 0xa8c27984ef018e 0x2dec23f84530ba6 0x16d438785bb0e06 0x33f40a542178362) (w 0x13bc063848308ea 0x174c151812709e6 0xbc5bd847f08a6 0x1c3c2dd87030362))) (q (q (w 0x16d438785c90b6a 0x138c6fa86888297 0x23a4039809317de 0xcec284814b0df2) (w 0x85c017843108e6 0x1c3c27984530362 0x2dec05882d90b6a 0x1c0c23f848308ea)) (q (w 0x994379402f8b76 0x52e52b83250f7e 0x1c2c0d8cadf0dad 0x85e058870d0e22) (w 0x1dcc2e98ba90eed 0x49c13f421d8efa 0x120c23a8173163e 0x26242e485d1018e))))) (q (q (q (q (w 0x1c0c2188b7b01fa 0xa8e2da870f0b76 0x1a2444082170439 0xa8c0498bef09c6) (w 0x17442e489890676 0x1c3c21880fd08e6 0x11d45bd80b10b6a 0x31c2dd87030906)) (q (w 0x262c16d8532843b 0x1dcc3bb854306fa 0x85c3bf87830efa 0x138c344883f0daa) (w 0xa8e5bd80b117de 0xa8a16dc0a51aed 0x17442e4827f1b5a 0x73c10e85d305b6))) (q (q (w 0x11d45bd85b50e1e 0x16ec381847f0906 0x2a0e7c02f018e 0x1aac0e98955119a) (w 0x2dec13f818b128e 0x16ec381848308ea 0x73c01780c70572 0x73c67685c90ba2)) (q (w 0xbc5bd85d308fe 0x16ec38185b50e1e 0xe143be41d38572 0x22b42e882170f06) (w 0x74c5f784e30d1a 0x73c37c8ced0b92 0x16d438780c7005e 0x120c23a8b7b0162)))) (q (q (q (w 0xae42dd870308fe 0x62c4a38e26805f 0x17243d840c78126 0x120c0178706839f) (w 0x1baa017c5bb0e06 0x22bc0638bef15be 0x1e7c3d687890c0e 0xd1c1d241d385ee)) (q (w 0x1de419c81d3042f 0x5fa0e7c1cf0f56 0x31c374417f868e 0x14cc56f88270e3e) (w 0x1c0c0178a3b07ba 0x74e17b8b7b0b76 0x30a210ec3dd189d 0x2e8c10f827f831a))) (q (q (w 0x74c0058099043a 0x1c3c0178a9f1476 0x2dec2dd87030b6a 0x22c40bf41d38a86) (w 0x31c629809d165a 0x136451d8ba31bf6 0x1c0c5968700818f 0x2c1ea82b90b76)) (q (w 0x150c0e980c7125e 0xbc54f8a3b0162 0x1c3c5bd85d3144e 0xae42dd87030b6a) (w 0x273c211817e818f 0x7fc283824c83a7 0x169c13381b50f6e 0xdcc237846d0766)))))) (q (q (q (q (q (w 0x18e43bf421d8132 0x123c341865714ae 0x1e3c1be821d082e 0x2c250809903a6) (w 0x28ec05880c70f4a 0xb642e98a27153e 0x1c0c1b985b50e1e 0xbc5bd82b90b76)) (q (w 0x87e1598158818f 0x19c0c6832905ae 0x85439581291852 0x74c2c5805b0f26) (w 0x1e9c005882d043a 0x28ec05880c70f7e 0xdcc2e98231153e 0x289c16c83cd0672))) (q (q (w 0x16ec381802f16f6 0x31e2da870f0572 0x2ff412486090ef9 0x33cc32b824f14ae) (w 0x171c20985150d26 0x8740e9858b0f1a 0x1ef430a800b0132 0x2a7c2e880c70f76)) (q (w 0x174c51380b11476 0x1c0c2da870f05b2 0xbc5bd82b90b76 0x92613286d6818f) (w 0xf540c78cfb1432 0x73c4d2894b1622 0x2640e9805b0c72 0x174c0588a3b0ba2)))) (q (q (q (w 0xb641e6833906e6 0x145420b80c7144e 0x16d4387858b0b8e 0xbc5bd85bb0e06) (w 0xbc51d8a9f0016 0x1c0c2da870f16f6 0x12a415d41cf8b76 0x1c9c400814b0232)) (q (w 0x63c0c9877f121e 0x252c3308a6b0132 0x1efc3d687a50016 0x2a7c2e88417039e) (w 0xce42e980b11476 0x2dec51382d9079a 0x1c3c2dd8703005e 0x2a063c0c70b6a))) (q (q (w 0x28ec54f80c7043a 0x1c3c16c8b7b005e 0xae42dd87030b6a 0x1624282846c818f) (w 0x2dec2e480c70b22 0x1c0c2da870f005e 0x64403040c78b76 0x2f5c1e64061810e)) (q (w 0x81444b41cf8846 0x99e0c78c20843b 0x27b2151c1931931 0x40c0b88173031a) (w 0xb5e3358b668577 0xb6e4a08a150cd1 0xada194cab909c1 0x2eb400541998332))))) (q (q (q (q (w 0xd8a15bc6ab128e 0xaea1d9c25b0c4a 0x20d448842bb8142 0x1a4a1e6ca310972) (w 0x128427083eb87ca 0x135609486288973 0x13be113851f0ad9 0x3382157c2af10c9)) (q (w 0x32a2282c3d300ae 0x73453245098a3e 0x14ce668800a8a4f 0x14d652c867b1315) (w 0x25dc28f83c70a15 0x169e03c8c788a73 0x22540e68b09069d 0xb5c68f40d381a6))) (q (q (w 0x181e66f831285af 0x1c62304cdc102dd 0x1684404460b8232 0x90612086f88c23) (w 0x189637c80a30015 0x1bda123c2470df1 0x66436b46438d46 0x19a647486f88ccb)) (q (w 0x139c5ec84230a5d 0x34e4005466b8cb6 0xcd469c467b9576 0x120c3358d7e8d43) (w 0x23fc37f46a38e12 0x195c3fc896b171e 0x38f452946a782ea 0x1a8e24186a3138e)))) (q (q (q (w 0x19ee19a867b14a5 0x26c0cf85b91255 0x67c13a80a68b73 0x2d42dc800b153e) (w 0xce426b8a6b079e 0x196c57688290e12 0x120c3f5867b0816 0x385a26bc6a307ee)) (q (w 0x175434345b9986a 0x135c22389690b72 0x35fc24186a30cb6 0xd1c71c44d78e12) (w 0xa1233dc3f70b73 0x12dc511428590ae 0x139c2368447050a 0x24441298a50850b))) (q (q (w 0x135c2738285068a 0x176437e42858906 0x1a9c68c82fd096f 0x169c25b46878952) (w 0x36cc0c786ff0dee 0x19ec38086870dea 0xa1420486d709ae 0x120c27481750e22)) (q (w 0x16d416386fa896f 0x3c425b84f916a2 0x29445ee859b12d2 0x1c3c24184d7136e) (w 0x6d468e8bd0896f 0x26bc15a82c7147a 0x11bc28f89b716a2 0xff41ca899b0016)))))))) (q (q (q (q (q (q (q (w 0x100c488846f0cf6 0x12dc382842109f2 0x120c26b8285128a 0x277c25b87050bae) (w 0x120c26b8285128a 0x2d8c1cac5c9050b 0x100e2e6828487fb 0x28d42618ce317b1)) (q (w 0x100c1fe8483050a 0x149c6bc4285872a 0x36dc14f8dc4872b 0x11c4142800b1276) (w 0x203443a848308de 0x35fa1fec6fb020a 0xe5438483fd152a 0x120c37d810510ea))) (q (q (w 0xff62ea8292872b 0xa7c2384395872a 0x28ec3848d7f16fa 0x234424181350016) (w 0x2ac5598b9c853f 0x2dea201c91b0016 0x1bec00380ab1566 0x2b414f81730806)) (q (w 0x9cc241839511a2 0x2344241829f02e6 0x64c3558e08815b 0x13a2056c0ad0dae) (w 0x1bec2da870f1c7a 0x5bc0b6809b020a 0xa7e05681390906 0xf8437f818313ad)))) (q (q (q (w 0x4e40b4809b0e02 0x30041fe86fa8307 0xa7c0c786f50306 0x1409c89510dae) (w 0x120c1ca86f9015a 0x152a056c2850e1a 0x9642e8870b0352 0x31c38781838df2)) (q (w 0x1bfc142870d0b6a 0xa7e37d80ad0dfa 0xa7a201cc7d1221 0x305c388429f9332) (w 0x17442e487010e16 0x1bf4142870d121e 0x60c40186f50e0a 0x14c09485b50e1e))) (q (q (w 0x1bec14f813b00aa 0x1405686fd0dfe 0x1c2a0c1c2850e1a 0xf5436185310b96) (w 0x126c254871109ce 0x23b441f84951416 0x99432382f50c9e 0x5d420b87050dea)) (q (w 0x44c09d81290dae 0x203c657817108de 0x1bf437f8183020a 0xa143868009015a) (w 0x346c33941838906 0x4140b689d702ea 0x12562e98292853f 0x1c2c25bc5d10525))))) (q (q (q (q (w 0x1bec24a870517f6 0x1be40f383e1053e 0x26402686d70e02 0x60c03980870136) (w 0x1bfc142870d0906 0x2aa0c1c0ad0dfa 0x35b40b68bc50326 0x1bec48d847108de)) (q (w 0x2b4241870f0b6a 0xa7e118818311a2 0x275a139ca9f04e5 0x1bd4323864f1102) (w 0x1b5c380818f07c2 0x1be4151887702da 0x1c342418273053e 0x2b437e86ff050a))) (q (q (w 0x5cc139c18311a2 0x1bfc142870d04ca 0x9ca14fc18311a2 0x64c37c816b04b2) (w 0x1c3414f86d7101a 0x60c46886ff050a 0x28ec6258b6282d7 0x11bc073800b028a)) (q (w 0x60c4688171031e 0x9ce0b58483015a 0x9cc14fc91b1211 0x120c0c188d102d6) (w 0x206c51084e882d7 0x60e0b5848302ea 0x3c01e82950005 0x34946e6800385c2)))) (q (q (q (w 0x2fca007c115130a 0x145449685c71b16 0x139c13283d513c6 0x1bd40cc8a210dae) (w 0x193c30c8645001e 0x116438882f70642 0x1bfc142870d0906 0x60c2da816b0dee)) (q (w 0x3e38785b10e12 0x2b3c37c8c910e09 0x15ac28a8d811042 0x9940b586f70906) (w 0xf637f82850e1a 0xf4139cd1b0d71 0x9941ea870b09f2 0x132c36b84e70b96))) (q (q (w 0x1bfc142870d0332 0xb7a01ec4830306 0x19144c28d250006 0x454190864f0c32) (w 0x3c01e86f505ea 0x16c437d87090306 0x1bdc37f84590b6a 0xe37e870f02d6)) (q (w 0x206c37b817d0cc9 0x94a007c6ff02d6 0x149419c89110756 0xbdc24d88cb039e) (w 0x1b5c2d38d7a807b 0x169465c8bd30e02 0x3c0b586f70b8e 0x139c37f86fd0006)))))) (q (q (q (q (q (w 0x2f4c124417d8906 0x5f428a81cf13c6 0x1c4401e84e707aa 0x3c37e86ff0b92) (w 0x120c142870d0006 0x269424d8520807b 0x3c41fc846f082e 0x1c1464787cb0dae)) (q (w 0x3c37e816b0dee 0x174c41f86190906 0x193c192417d8006 0x1bfc12c817d0307) (w 0x5f6142870d001e 0x1bfc3278a570a95 0x73e00780030dfa 0x2743828c97079d))) (q (q (w 0x1fac54a800b0ba6 0x32e40a18b7d0936 0x1bf40b586f71aea 0xf424182850006) (w 0x73c41f817d0df2 0xf545e981b082fb 0x38f42e484e70e22 0x35d40be85d10e16)) (q (w 0x1c3400786fd0dfe 0xc01e8483050a 0x273a007c5d50007 0x1764385403d8866) (w 0xf438086bf02fb 0xa143868483146a 0x2d8c382849b0006 0xd0a01ec00f0e22)))) (q (q (q (w 0x1c241a2847101e2 0x12f4488881b1afe 0x1bfc241800f007a 0x5f201ec16b0dee) (w 0xc8432888671206 0x206c388849b0e1a 0x5ac37f8285097a 0xda4496417d8006)) (q (w 0x1bd457684c51446 0x120c0be8705022e 0x3c01e816b0dee 0x3c5108b62807b) (w 0x1c4401e83030dea 0xf600185cf0dfe 0x24320b5c5cf0005 0x1be20bec26504e6))) (q (q (w 0x2c3618259043a 0x2dc37a88a50606 0x5f436b819917a6 0x292c2ec870b0a86) (w 0x35fc14987090df6 0x13a41ea8175001e 0x1c3400186ff09ce 0xf40b58711050a)) (q (w 0x286c38240038906 0x17546378002801f 0x2de201805a807b 0x5ae03c8a0d171d) (w 0x221c2368857001d 0x2754447861b0676 0x1c4436b86f7022a 0x5d40ce81950dea))))) (q (q (q (q (w 0x2dc2748db30b92 0xf437e80030906 0x103a007c3d50e02 0xf61d58df317c6) (w 0xb3c37d800f0525 0x38f4149400f8006 0x1bec241800f09ce 0x2df2007c003059e)) (q (w 0xc16784830b72 0x38340014115801e 0x273c211829282fb 0x3c08a814302fa) (w 0xc16786fb0906 0x4565cb870e801f 0x21aa0bec4a11c59 0x2db20d8c49d093e))) (q (q (w 0x5d46d086fb056e 0x1c1c18c81871a82 0xc344ab418789ba 0x175c5a641cf861e) (w 0xb3c24a86fa843b 0x94e0c386ff0493 0x1c341ee81bf0a95 0x20fc45686c90162)) (q (w 0x1c043858bdf0cfe 0x31bc706890f0ba2 0x1c1425182cf0df6 0x1bf40898aa50e0e) (w 0x2c043816f0272 0x2f0c4b842738d56 0x2c4387870d0ba2 0x1bec14f84750b6a)))) (q (q (q (w 0x1cc37a84a3059e 0x5c40b680950e02 0x2459980fd0dfa 0x5d437a8d4704e6) (w 0x1c1438381870dfe 0x1e43a8427384a6 0x19cc1e042858dbe 0x13144a28cc28527)) (q (w 0xa7e4828172852b 0xf3a186c00f0e05 0x3dc186431987ee 0x100e2e68704868b) (w 0xb6e19682db0bed 0x2bc2219cbaf0e1d 0x61c37f44c5844e 0x351c30b8562830f))) (q (q (w 0x33ec3b044cb89b2 0x8941118a1c89af 0x152e69186f889bb 0x169e09182f705bd) (w 0x15822e4c26b187d 0x12fc09945d38b9a 0x94c4134133871e 0x174c3d981330e46)) (q (w 0x176c2e687690f72 0x1f041ea87f50842 0x2fb43d485f5079e 0x1ed41c7808b000a) (w 0x175c3d945d3994e 0x176c3b487b50382 0x244a2eac5cd0f72 0x329c2ea87a907f2))))))) (q (q (q (q (q (q (w 0xe3c04580050bea 0x1e3a2e9c5d30df2 0x10b438745d59b9e 0xa6e14d870e885b) (w 0x1c3a2e8c5d10e1d 0x15f427c44f389e6 0x165e2cb870e89f3 0x1c3a2c8c5910e1d)) (q (w 0x162438745938b26 0x10e62be84388b13 0x1c3a211c4230e1d 0x10ac3874427884e) (w 0x10de2be84368857 0x1c3a21dc57d0875 0x163c38744318862 0x162e2c5870e8b1f))) (q (q (w 0x1c3a2eec57d0bb9 0xa8438745a58b4a 0x19962be87748543 0x288a33dc57d1259) (w 0x277c387467f8afa 0x1a8e2be8a508d0f 0x2982353c57d147d 0x15f451946ab8afa)) (q (w 0x1b3654a870e8d77 0x1c3a088c57d0221 0x15f459c47219552 0xa9e2be82a68e87) (w 0x2d0a3bac57d14d9 0x15f452747af8afa 0x1f362be8c668f87 0x12023c8c57d0f21)))) (q (q (q (w 0x35d438744818afa 0x1fc62be8df28fd7 0x2c82400c57d1bb1 0x15f469548098afa) (w 0x20b62be8de69023 0x1c3a418c57d1835 0x2a7c387405b80b6 0x21362be8c48906b)) (q (w 0x2f9a42ac57d17b9 0x15f42d748578afa 0x222e4fa870e8b5f 0x30b244ac57d1561) (w 0x15f45d2489b8afa 0x22d6659870e9157 0x386a45dce150e1d 0x114c38748cb8afa))) (q (q (w 0x9a62be826888a7 0x1c3a0e9c1d30e1d 0xd9438748cd92b2 0x1326264870e86cb) (w 0x1c3a46ccc230e1d 0x2dc387466b8cd6 0xf62be803c816f 0x1c3a10ec57d0439)) (q (w 0x1b746fb44c5898a 0x1d844de877c8afb 0x2cea36ec7770e62 0x40c00382eb0056) (w 0x1c3e615843885d7 0xb6a175c09f05d5 0x29420642db84ea 0x15d41d68d890d56))))) (q (q (q (q (w 0xb6c0c881950af2 0x75a16dc5d904ea 0xb3c28f89ff03fa 0x173c6c782db04ea) (w 0x9d63148e0883af 0x13a427687f1016d 0x65415184830cc2 0x9d61758274816f)) (q (w 0x220400983591751 0x13842a186891326 0x1d543ae875b0ebe 0x16c42da87570ea2) (w 0x176c45785d9059e 0x2dc0c88bef031a 0x9d40ba81d70b9e 0x18e400540139b1e))) (q (q (w 0x29443b80fd05aa 0x276a009c2eb0026 0x4c05bc13505d6 0x2b8c354848e8027) (w 0x1e843dc883f06fa 0x16c463187910c9e 0xbb42e782ef0642 0x2cac14f8243082e)) (q (w 0x29946c785d9038a 0x1bec6ef8527053a 0x2ccc0b9887702ea 0xbac1fe800b01fa) (w 0x240c3ae41c5816e 0x1284328886713d2 0x1d543af87570646 0x5d41fe874f0eb6)))) (q (q (q (w 0x26440185d90c52 0x4c2e782eb040a 0x93c2ed80b71ba6 0x4c05681c5180a) (w 0x15c403a8750815b 0x1c544a383490dbe 0x1d7c3ab83030942 0xb643a7875b0eaa)) (q (w 0x18a40ba88750026 0x200c60285cf0bb6 0x176427c82eb0132 0x2b417782a51b1e) (w 0x81400480b71ba6 0x363c2da8395038a 0x12a417e895c8027 0x4a443940758232))) (q (q (w 0x2de5d88598815b 0x243c005805710d1 0x374c63641c5814a 0x9d6029899083af) (w 0x2c9214fca47136d 0x13e44d882db859a 0x8f428442eb8a76 0x13e42ad82fd96a2)) (q (w 0x14ec11082091b2a 0x30542b7850c8607 0x26dc523856c8647 0xc8c11e851f12ee) (w 0x8246ca84f90aa6 0xc0c2f4853b0442 0x26042da82848647 0x1e045bf839598be)))))) (q (q (q (q (q (w 0x304439881b17de 0x11d41ba846904ea 0x142c2e389ff0566 0x12402980050a82) (w 0x17a42f785cd009e 0x73427c8373164a 0x884104823d1b2a 0xeb418185ed134a)) (q (w 0xdd629d83230aba 0x1d443ac8aad0ead 0x18a40ba83fd8b6a 0x19fc23984750212) (w 0x15044d283751822 0x17b4029800509f6 0x157419b8439075a 0x2418185cd0646))) (q (q (w 0x8841048d95039a 0x2c921bac6ad0a76 0x365427c837305a6 0x11a629d82210412) (w 0x258c1fe847517a1 0xbac4d2846903ae 0x15041ba850d172a 0x146ca84fb09f2)) (q (w 0x884104804900a6 0x10e41d685ed0bde 0x14ec191855d066e 0x75e00483030b9a) (w 0xe52175c22113fd 0x258c3c08bef18ae 0x21cc2a983ad00be 0x120c4aa836b148e)))) (q (q (q (w 0x9d42e38475149a 0x173402780490566 0x2c0428585e90bda 0x8f4175800912fe) (w 0x13e46ca88210a1a 0x14ec11082090bde 0xc0c0eb851500a6 0x365427c88c280bf)) (q (w 0x17c2e7855b040a 0xb6a0ebc2210a76 0x173c2ad81d7132a 0x14ec27c822100be) (w 0xbf4105405f9b2a 0x173c2ad8d9509f2 0x88429d805f041a 0x1c54158821e80bf))) (q (q (w 0x1d7c3ad87510926 0x14c4b781f30162 0x2c94166820d0092 0xeb46c7820919ba) (w 0x8846c3855b0abe 0x363c37e853b00be 0x2c43aa41d780be 0x2c9416681d70eca)) (q (w 0x157c2ad83ad19ba 0x363c43c8d870412 0x17e110853b00be 0xccc1a98a7318d1) (w 0x267412183371bb6 0xf3c10682e71b1e 0xfb4547820b0752 0x88429d805f0abe))))) (q (q (q (q (w 0x3c44328d0683af 0x13e417e81d683e7 0x2a3c106820b1b1e 0x88429d855f07da) (w 0x243c35641d780be 0x14f40278d870413 0x75c2e7820d00be 0x1c8a105c53b0442)) (q (w 0x82c6ca421f8b62 0x8320ebc1d71b0e 0x156c1d685cf151e 0x88402f81d70aba) (w 0x51c0ab405f8a76 0xf9c62840d981b2 0x1c242d88d86828f 0x82e2da8d8683af))) (q (q (w 0x13e40eb85c50a19 0x35a106c5cb1b0e 0xc4a06bc339075e 0x1ec5fd42218446) (w 0x93c2a08adc8447 0x1864440816a847b 0x145428f88b68487 0xb6e509865084eb)) (q (w 0x1dda173c1ff1939 0xfb42bb42eb8c16 0xb3c63642fd8aa6 0x96468486528607) (w 0x33b463443139906 0xd4e1ea8b788647 0x304c4448d830f7d 0x11d4271436b87aa)))) (q (q (q (w 0x9ac63589b686eb 0x384471f427184e2 0x24543c143958b0e 0x195c52b43a99c26) (w 0x41e0838268875b 0x10ea1fec09b0fbd 0x226a21ccd8f0bb6 0x14264988469858e)) (q (w 0x376a29dcb0309c1 0xf4a29ec6a10fee 0x1ff22adc0e31512 0x58c30c855d8c9e) (w 0x25922b7c0730abf 0x190c2b74571813a 0x1be416780f10dfe 0x2cfa2b7cddb0e1a))) (q (q (w 0x15c42b7457595a2 0x318a2b7c6f70ab6 0x16c43b485d703f2 0x3c43b786f68ae3) (w 0x1dfc2ba877a8b0f 0x22b4167893d0b0e 0x22840db81630c3a 0x1bdc57d85b10df2)) (q (w 0x15bc21180f100e6 0x1de40bd87188aeb 0x54c3b7817b8eee 0xb3c1ea85750346) (w 0x112c223804d008a 0x3c42ad856f0842 0x15d61e580730dee 0x161e0ba815302ed))))))))) (q (q (q (q (q (q (q (q (w 0x2cc412b8dab09c1 0x68c1ea815302f6 0x1684344893d0796 0x161c0b185750c32) (w 0x2bec02680450df2 0x1bdc2ad82cf01e2 0x111c225842100e6 0x2b4c071800b0ade)) (q (w 0x36343b0415388ce 0x54e0a983d282f7 0x1b5a225c1230cf9 0x36a40bd455b9912) (w 0x1dec1c780770eee 0x105c2ad800b0dc6 0x202a0bdc379059e 0x11a46c7455b801e))) (q (q (w 0x1ddc03b8da90ec2 0xe3c1bc84170dc6 0xb3c2ad817b18a6 0x2b4c07880e30dee) (w 0x74a234c15308ce 0x27120e9c89b12ce 0x74c0db86d704ae 0x156c0bd8c5308d2)) (q (w 0x2b4c0a983d1059e 0x3c407186f708ce 0x74e22587ca82f7 0x2c02b82c70499) (w 0x1be4071846715a6 0x38c3f6815302f6 0x54e0a9846715a6 0x108c22484670a11)))) (q (q (q (w 0xf443fa83fb07ea 0x2b4c00581530116 0x42a0a9c0e308ce 0x42e0a980e3005a) (w 0x13e44b384270671 0x144c47b841d074a 0x343b041538042 0x11ac622400d8dc6)) (q (w 0x1d82085c0e30216 0x13820bdc3a91c26 0x14ea1d4c6eb19ee 0x10741e983d506f2) (w 0x4321fac0210052 0x2c54084410d8216 0x434211810b01c6 0x2e1c25083f48897))) (q (q (w 0x105c3838d8709ca 0x9c08a844b0ac6 0x42c084810d08d6 0x42c63643f581c6) (w 0x31a21fac5d707ea 0x259c0bf444b966a 0x119c71c8a2b178a 0x42c52f446988d6)) (q (w 0x38c54044e581c6 0x139422545098216 0x42c1fa84f9021a 0x11a40858b7c87eb) (w 0x4341fa84230a12 0x42c007810c8217 0x50c2118b6e8217 0x5a41e8410d98da))))) (q (q (q (q (w 0x254c233846b09da 0x436085810d083a 0x38c27384971735 0xfd6085810d020a) (w 0x111420ec43710f1 0x41407183f515fa 0x109a1fac10b021a 0x41438144378b66)) (q (w 0x2c3c3d2444b8216 0x109c322876d1112 0x16cc32784391b0e 0x286419287bb0e4e) (w 0x24c42e384fb0a2a 0x13a40c781750892 0x11a637c8447088a 0x125e2e885d70875))) (q (q (w 0x5ec3c18ac511c9 0x63c21d87771b0e 0x10e421b877f0efa 0xb3c37c821308d2) (w 0x13a41fb83f107aa 0x84e0a18447088a 0x92c17381cd1849 0x111e22289aa886f)) (q (w 0x2c22381cd1269 0xfdc22584970426 0xfd41f883f90286 0x4341678101020a) (w 0x21a2086c10b01c6 0x10d20a1c0a5086e 0x34b43264213883a 0x50c1098335066e)))) (q (q (q (w 0x81c21c80e902de 0x43407180a50016 0x50e08581050202 0x22b44178b791711) (w 0x1e0a1f8c6530caa 0x1df43bf8761104e 0x14542e343f58ef2 0x1c621f8c18707e2)) (q (w 0xfc44dd83f587ea 0x1be42138d8702f6 0x38c082843907aa 0x61c3fa8449088a) (w 0x42c167810d128e 0x125c22585b30286 0xfc608580e3020a 0x38c1f888b10425))) (q (q (w 0x84e0858105021a 0x84c1f8c8e30215 0x1c441c086fe8427 0x10d419a89aa883b) (w 0x1bf2213c0e313d6 0x361c386870b083a 0x263421d816f02ea 0x26c37c82cf0b46)) (q (w 0x246407181050872 0x10760a1810b0426 0x1ec429b869f14b1 0xde40ba8d871092) (w 0x26341e7843b02de 0x1de412c809b0b46 0x1d9c0fc87ad059e 0x1be407181050872)))))) (q (q (q (q (q (w 0x246420e87ab0286 0x238c086810b0426 0x26dc6a941438216 0x84e47784450892) (w 0x281c37e84db14e9 0xcd42318b790e22 0x10ec21a833b1b0e 0x20bc10985a307a2)) (q (w 0x105c32786550cee 0xc940c484390136 0x1b5a0c4c18904ae 0x26dc503421387f6) (w 0x27ac21a83350892 0x41407182130b46 0x84e08583f10286 0x1be431f8d1d184d))) (q (q (w 0x50c22580f10312 0x38c085810507e2 0x1c1c16786ff0426 0x4543a94143821a) (w 0x38c087843b0052 0xe44515838d0286 0x7146968628822b 0x6265418b3706de)) (q (w 0x716486868f1935 0x50c3a981531179 0xa408580a1004e 0x38c0878b49022a) (w 0x40c43d40278286 0xdbc2e3410f8216 0x5a41d283d10672 0x119c235867f0b16)))) (q (q (q (w 0x2a9c00541158216 0x11ac08180e3022a 0x456013810f0216 0x31a42dc89b70311) (w 0x108c1cb84f900aa 0x43c08a83370892 0x40c0a1810d01c6 0x24e401384670216)) (q (w 0xf4a013c10b004e 0x11ac4a9405587fa 0x152086c1430052 0x42c013810d01c6) (w 0x1561f481c4804f 0x30e2071c09b04fd 0x1c12085c5d109ea 0x66c4a5410d900a))) (q (q (w 0x4562328b5a821f 0x50e4e780271ae1 0x5a654c8153948e 0x50a0c4c4830285) (w 0x4840b041c599d2 0x2f4c4d2407f80fe 0x9fe0c582b68427 0x53c15bcd9f1b59)) (q (w 0xd64021833e86df 0x22144c080cb002e 0xf740428b6b0fc6 0x10e3e88160802f) (w 0x368a046c08d02e5 0x1c1219fc18b175a 0x14ac0af438d8246 0xf463f38de48723))))) (q (q (q (q (w 0xe42137c26f0df1 0x3fc66843918246 0x1c0a78bc087e3 0x53e07d81270012) (w 0x57a1fec7ff18b1 0x5fa20ec16319ca 0x1be20bfc14308fe 0x9ac32040138026)) (q (w 0x19cc22e84e2886b 0x25dc208867a886f 0x3ce07981b08873 0x11b4045847d06d9) (w 0x243a0d8c3d30796 0x219437c436d917a 0xf4e71d8d248797 0x10ee3c78bab0f75))) (q (q (w 0x295a223c1cd11b1 0x11ba225c4a11066 0x22ea22ec82f1c6a 0x2d5427444638ba2) (w 0x131c275446589da 0x6046894467980e 0x11a600481088303 0x7da24bc15d18ad)) (q (w 0x2b2407c41f7859e 0x131e0d984dc81f3 0x2d6214ac2951461 0x2430444db87ee) (w 0x50c44a898889bb 0x1dc44e0876a89cb 0x1df227ac7610eda 0x142639e86ef0f92)))) (q (q (q (w 0x50c29e84451631 0x14ae43c86ad068e 0x282229bc5b310f1 0xce4477880100ce) (w 0x1409980270842 0x19e1c7891d10f2 0x27429dc0af0df1 0x168c1e7873b114e)) (q (w 0x1fe4136453d871e 0x4142f584e10d26 0x11fc258846f01e2 0xfdc47787a90842) (w 0x19c391853d07aa 0x1dec37687b905ee 0x14dc38185b10ed2 0x14ac6538879059e))) (q (q (w 0x1f2439c40678bb6 0x15c2136c7790dd6 0x1cbc4768735121e 0x21e4167838f0e62) (w 0x14ae09d804d0226 0x1b8447682090ae1 0x44c43c838f0f92 0xb3c2d0852b009a)) (q (w 0xb3c0bd80671bbe 0x1bb456f87b88a57 0x316c6b785b118c6 0x28242b083d50dfe) (w 0x21e429586f9112e 0x13402982cf00ce 0x16c42e9452b808e 0x225c3e08339043e))))))) (q (q (q (q (q (q (w 0x44c43c838f0f9e 0x2ba229bc04d00a6 0x15c43b487b904b2 0x16c4381890f1ade) (w 0x134089838f0b66 0x14dc37c806710f2 0x4ec40d8ddf0a56 0xb3c0f6452b859e)) (q (w 0x26c0bb41ed82ea 0x5de16781ed0116 0x16cc2b881890e05 0x7b66ef887911be) (w 0x6dc38183470439 0x21fc46f85b30ae2 0x16840f6800d10f2 0x22c04d809d0df2))) (q (q (w 0x14ac0bb806700e6 0x1992006c2cf02f6 0x7b62d8877b121e 0x1bb439d88a70f91) (w 0x16c4381890f101e 0xb3c0bd81ed0b66 0x876167893283db 0x7fc10e82cd0bfd)) (q (w 0x23e471b8c9c843b 0xb3c1c7821d00b2 0x7b437c40598bae 0x19c43c838f00b2) (w 0x166295800d02ee 0x3443c838f0411 0xe3c00285f482ef 0x1084228849883db)))) (q (q (q (w 0x7b43e083cf0fea 0x34033838f02ee 0x1dd2006c0590a56 0x7340f681150842) (w 0x1f0409980271022 0xe3c002809d15f6 0x166006806710f2 0x4cc19983410361)) (q (w 0x9c4004115871e 0x45643c8005022a 0x7b404d8c4d0f5d 0x45643c8009022a) (w 0x50c2eb84f9176d 0x3402c81150a92 0x17342ed806710f2 0x243c6348878801b))) (q (q (w 0x166006809d071e 0x1d343af8adf0dbd 0x19e3ae875b0e9e 0x31a202cc0590a91) (w 0x13e41914115838a 0x16400684210bae 0x45424c405990f2 0x341c7887900b2)) (q (w 0x345be40598a92 0x344878548801b 0x361c78059009a 0x16612b807b046d) (w 0x45663088390ad5 0x4ce09c812902f5 0x5de28f82710871 0x6c607d84630865))))) (q (q (q (q (w 0x1c651486d100e1 0x1df20f6c8d70495 0x303c00542099252 0x8de2a18992843b) (w 0xc8e250883b1009 0xa7a01cc4410071 0xcce15a829f9c82 0x234c44b80730085)) (q (w 0x148a1c7c1eb049e 0x213c1e044398506 0x48c3b043c38786 0x30a446844518eee) (w 0x612291c17502e2 0x13720c2c4d904e6 0x6d4005830f009a 0x148c5d682d51236))) (q (q (w 0x132c0c282d302ea 0x38e07188c684e7 0x291c07781c713fd 0x16c169827308fe) (w 0x38c26c82530606 0x5d40c28bad0a46 0x3c38340e38996 0x11ca071c0e3030b)) (q (w 0x61a0e3c471112a 0x932071c0e3001e 0x1262125c24b178e 0xf3a098c42f0262) (w 0x11d40a1424d8fea 0x9ce4af833884a7 0x13a402d86bb15d9 0x3332187c47d08ca)))) (q (q (q (w 0x91437c44cb911a 0x13662d2810a848b 0x9c23645238846 0x1be21a0c90b0682) (w 0x325437c452b812e 0x14f613b86f88a6f 0x301a1ffc3ff08f9 0xcec238430f861e)) (q (w 0xbc3a8447d88ea 0x321c64045498ec6 0x22cc1a58ad88ab7 0x366c37c434b800a) (w 0x10bc07e846e8ac7 0x2fc448d88e88adf 0x4a426e4571800a 0x26da26ec18d15e6))) (q (q (w 0x2bac1284575856a 0x7f60fe86f884a3 0x1be22c3c5510369 0x344c6c2415582aa) (w 0x168e3e9879e8b33 0x16e62d18ae90f61 0x174e3d186150fc1 0x1d3438a84a30fc1)) (q (w 0x1c0c2dd8b830eae 0x8ec6dd82388bd3 0x734157824a8477 0x1d9c67a876a8bd7) (w 0x17be0788a7c8bdb 0x83a304cded054d 0x17be09182f70bde 0x20bc682460b8e22)))))) (q (q (q (q (q (w 0x19862f786f88c73 0x2c04e8505112d 0x5ec1a145058146 0x22d42824343892e) (w 0x281444b4505868e 0xe842f546778bd6 0x10c32780730c32 0x17aa1d0c123064a)) (q (w 0xaa436386f900e6 0x48c15c84fb06fa 0x1a3e2f586f88cfb 0x1a7e2f58c4d11d1) (w 0x2ee1f3851b0175 0xdb228dc0030e05 0x25c1a587ef08d2 0x25c0e6869e8697))) (q (q (w 0x73430485ea812f 0xf5c25784e086db 0x11a6235881087af 0x11ae44b805711d1) (w 0x26d400683f10015 0x3d607a816287e3 0x12be0ba8b070075 0x23ea134c2690df1)) (q (w 0x160c2d345eb8946 0x1944322883f10ce 0xc822c1c2f70c9e 0x310c1a042db85b6) (w 0x99450c460995da 0xa6c125469f87d2 0x76214dc1cb1766 0x28c37c41d98cce)))) (q (q (q (w 0x12446e88d3a8147 0x186c30c88870d12 0x9dc39446678942 0x291c0bb88c48d43) (w 0x89c4bb89d30a9e 0x1bcc6ad865e82ef 0x1bf232fc7b10f26 0x14ea354c65714b2)) (q (w 0x1e7c2d185ef05ee 0x14ee1d487db0ece 0x197c29d86a90d25 0x19ec12784750df6) (w 0x1aac20684111c82 0x1c0c2e5817707aa 0x5de28f85b50b66 0x153c0da8a470ae9))) (q (q (w 0x14ee11389d30872 0x181c16880b90b0d 0xad422a86fb0686 0x215423789b701e2) (w 0x1aac52288cb08fe 0x16d42d987030a76 0xce20bbc1770b96 0x8e215aca4719c6)) (q (w 0x68c5b08a1d07fa 0x6d466f826b0df2 0xebc12781e317b6 0x390469085530756) (w 0x57451382b5066e 0x23120f1cb51036e 0x13bc708897704e2 0x1772135c51f0ada))))) (q (q (q (q (w 0x5dc27c826b03c6 0x9dc1668c5c83c7 0x89c4bb8439036a 0x15b423f8ce2856b) (w 0xad628f82b5148a 0x22bc0bd886d0299 0x78c15a85dc8687 0x13120bbc17709f2)) (q (w 0x5ec36541e39542 0x5e40ad8651115e 0x1be20adc2b10566 0x6d450e8cdd0686) (w 0x89c0d1815b0c0e 0x25dc12783b513e2 0x267c19b89d30a82 0x11d428f8d870ba2))) (q (q (w 0x78c23a865f03c6 0xea20adcd8702ba 0x22044178d6702d6 0x1be432786550c32) (w 0xd941278271064a 0x16242b6417982ba 0x361c28f89b702f2 0x5e60bb815b07aa)) (q (w 0x1d943b18c8d0ed5 0x195c1278a590dc2 0x1f6c19c86931c82 0x5e423a8a770cbe) (w 0x56c1ea841118be 0x5dc2e8815d1b0e 0x34bc058872c82b7 0xd0c0ac81130086)))) (q (q (q (w 0x361c1598deb076a 0x11d437c82cd0562 0x78c1278277036a 0x57411389770872) (w 0x56c0bb85d10a3e 0x17a415880b882f3 0x9f41418c1d036a 0x5ec4f4814c8173)) (q (w 0x16643824271915e 0x9c40ac81130ab6 0x34c11686f91a2e 0x2e6446085f70572) (w 0x1c0c6c380b9117e 0x1a1c23f844d089e 0x5e41ea8a45080e 0x147c0bb85d102b6))) (q (q (w 0x347a05cc4fb02ba 0x90c35740d39102 0x56e13a86df0ea2 0x92a018c7c50061) (w 0x56a0bbc2cd039a 0x1cc0bb815b8b6a 0x1b941be81230d8e 0x79c2b986e10dd2)) (q (w 0x16cc3818a190d3e 0x11ba0bbc0310a2a 0x1dbc0db80f108d2 0x1be40f38b6110b2) (w 0x223a0bcc15d1042 0x16d436f87511a1e 0x13e433f833b02f2 0x5dc2e385a90d5a)))))))) (q (q (q (q (q (q (w 0x5742e58c5f0062 0x26020bbc0b917de 0x32b20bccaab0f8a 0x1bac3d68d1b0d72) (w 0x79c5b081790f12 0x5e65f7815d0df2 0x1562116c5c502ed 0x317c41087db03ce)) (q (w 0x16d437d85cb09f2 0x5740bb8475045a 0x1f120bbc0b917de 0x93c1a4838f1432) (w 0x5740e6836d187a 0x1e9425c87be845b 0x1abc1218dfa84ef 0x378413b856b0652))) (q (q (w 0x2e45f786f903ce 0xa0c116815a8507 0x14540bb80b917de 0x1eb417b8a9282b7) (w 0x1e242d186eb0f62 0x56c38142b38ece 0x2e40bb82b30b66 0x93c039876e82b7)) (q (w 0xdb40788c3d0cee 0x1d321a1c15d039a 0x1d7c14287550646 0x13841d18038850b) (w 0x1a4c35c8e330fb6 0xa0c6f08d1b04ee 0xacc38186f903ce 0x208201cc0b917de)))) (q (q (q (w 0xe413bc34309f2 0x1c0c0ad85b5050a 0x2fbc0bb82b30b66 0x8b40bc40398172) (w 0x2fbc23a85b50df6 0x346a0adc0390172 0x56c28a827703ce 0x1f6c2da86930df6)) (q (w 0x16cc381803908ea 0x2e45f781770566 0x11a40448bf88073 0x61405c8d4c82b7) (w 0x13e464f824a82ef 0x5e616685cb039a 0x8320bbc1770d59 0x56c28941e7839a))) (q (q (w 0x172c0e684f90496 0xfcc2e5843a82b7 0x1bf44e5861d0cde 0x8b63808705010a) (w 0x195c3fc87fd1ad1 0x1c040428ccd0ce6 0x171c2d4867f0676 0x56c37c822d0a2a)) (q (w 0x382c4c0415b859a 0x1a4c360815d0f8a 0x156a116c4750fb6 0x1be411685a30b96) (w 0x1ab40ae815b03ce 0x2e401c817718da 0x17bc3a589b88073 0xf743df876d05ee))))) (q (q (q (q (w 0xbdc2c1832082b7 0x5de3b187931bf6 0xc820adc84f02b6 0x1ec417b85ef0b2a) (w 0x79e3b387890f3e 0x1d2a116c2610649 0x1efc130c3230bde 0x1f444e542778f4a)) (q (w 0x1c1430586f904b2 0x1e1a13bc6fd04ee 0x79c0ad827702ee 0xe605c803918da) (w 0x1eea0adccab0ec5 0x17bc37c82a90ba2 0xae427d878f0f7e 0xe042e8878c82ef))) (q (q (w 0xf743c985ef0df2 0x9de427815b02ee 0x33cc37c85151041 0x1dac12e8a0309e6) (w 0x2264572830103f6 0x1fe436a832100fe 0x1a24278865710c2 0x138431586310d26)) (q (w 0x12846c286230b7a 0x5743b887630eda 0x1c4203fc2b909f6 0x1ef212ec0f1196a) (w 0x9742e8867d04c2 0x17bc5638ad684bb 0x98412e879284c3 0xfa03fc07f02ee)))) (q (q (q (w 0xcc41ab835f142e 0x46c0af403f8cb2 0x11e422f808310d6 0x12ac01f8623086e) (w 0x20bc3ed84e107ae 0x195c30c8881115a 0xc8432786530caa 0x1e1c3d387a505ee)) (q (w 0x79c13b807f0eca 0xe46c384fb0572 0x22444c5403f8172 0x31d440383bb00ff) (w 0x46e09183dd0f7e 0x35640bbc83d14ad 0x37ec3c982f70ba2 0x46e427815b0236))) (q (q (w 0x1a6c0d68cc90641 0x3d20f3cae515d6 0x17442f640838106 0x22b4116808303ce) (w 0x1a3432b87f9107e 0x128427086930d12 0x1dc43b1876d0e9a 0x112c388408389f6)) (q (w 0x1c146c3811b0106 0x20e01f80b90072 0xafc52b881d0b4d 0x1e7c3d88757041e) (w 0x361c01f80830ece 0x93c68d40398072 0x33745f081b4807f 0x22842f989ee8107)))))) (q (q (q (q (w 0x1864281833d0c9e 0x31205ccd6317ca 0x241c4828473003e 0x3bc035841702b2) (w 0x27dc23a8a47160a 0x47405c80f10866 0x1d1427f81130242 0xdf404186f91a5e)) (q (w 0x1744166876b1392 0x1da41ea83df0dc2 0x16c3b884a10ec6 0x5746c38b750992) (w 0x58419e8250803f 0x5746978ccd1a36 0x20a05cc7f90ec6 0x1dac64686e1148a))) (q (q (w 0x2e437c85d1059a 0x1a2432b888115ca 0x132400f84e10d26 0x12843b1876916ea) (w 0x1c4200fcd870ee2 0x10d40da40839b0e 0x31616680b999ba 0x1be404284ff0e15)) (q (w 0x17442508123018a 0x105c078845c818b 0xb8434283910c92 0x1e3405c86f903f2) (w 0x128417b8123018a 0x28e438185d1059a 0x344c25087030992 0x365400f808305ee)))) (q (w 0x10ca00fc7050072 0x172c6b9408381fe 0x18642ae8d6e818b 0x28dc20940f59396) (w 0xbdc2508d6f0237 0x4763808c5b018a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,15101255872),(6,14698537099),(7,1843415),(9,118210050646062),(11,18777475346039407842518329999451488287),(13,127008694198473),(14,13423141001),(15,328069424517742039350686511765354449207327),(19,14161666199),(22,13893034119),(23,977368534273679392),(24,39881586497198854348966744069182324767),(26,64987068462619518303322247),(28,4685791281475193810644015610331167),(29,105563720646689),(30,594279229088765124254954029171),(31,238056146214944),(33,2398292919958622126094),(42,309519165923789312967666040849),(44,11142189240628413808657),(45,995415378846400626),(46,279801350429790208583092281358),(47,1941675),(48,7121235941104731431051),(49,936862535705043083),(51,41875550224943700085279670314656514080),(52,72845898136035275971076235),(56,326709956585003488761982289980815722135566),(58,940939013525403961419945697309),(63,309514329630111447007919079450),(65,8486470661088258187378),(70,716157013214765191),(71,96217066512527),(72,871582331471090706600543387680),(75,4746655840237809864089984547668113),(81,8634008573885799260206),(86,788217356501565579),(87,2398346971400487780369),(88,16173719607),(89,8523413676186657964167),(91,7932888169051407433874),(92,1085484072388952239),(93,279803768576577352367650185248),(97,132503030833198),(98,129208052318323),(99,788217349924118560),(104,2312459644814704246859858115428399),(105,15237519555077389557774),(107,544757698065646727009542578330),(108,4462669911486872350414054800588938),(112,118761685672083),(113,1761313),(116,7896138809287613046923),(121,240188478504301524285701414922),(122,39881505112510031084223745777364893727),(124,1139543211305984204),(131,7932937721842857205875),(133,1099004767009914994),(134,10552519427318371049486),(135,1013428677173059741),(136,981902930159935603),(138,34155954793723862473629710),(141,34155733486838174628413472),(142,39881606809319018943355681978079256608),(143,932345739991900206),(146,8855491110951476633678),(152,8117553798961654112403),(153,9298023791699646570557),(160,1085466478122434606),(161,127008090284239),(163,34155733450810477121011761),(165,96723363809126563359186976),(166,5111746643766496111482519551737903),(167,7600882812768327278739),(168,56826155070416369027793036),(169,127008023109836),(170,8892172917275247042606),(173,8855364999164914704442),(178,15237492540627860709402),(180,132506655056079),(181,6775032974612055878588697816588305),(187,1715940181867454496),(188,76473081450270931350315123),(189,1135012671697158205),(190,309514329630111447007919161370),(191,1040449725315743886),(192,37782510941182860571664415),(193,226503757791264),(194,1761376),(195,15033958433),(196,127008694264015),(203,869298093920854161),(204,123709487816849),(212,37782879758955350617096239),(213,128658296979562),(214,222104838832168),(215,6457139636504540332166),(216,8486470648442263855218),(221,31131758528153741401669642),(223,7708226831593123118503808989888592),(224,309519165923789295375412863002),(226,1040453024387555530),(227,8043748798918967836787),(231,12953559197),(233,27506087995559712257204246),(234,8302007728897048887441),(235,2072806),(236,8670793972343089799310),(237,1085495067303846033),(239,309517351501898090115840081937),(240,1013424278790725789),(241,1085494518286516338),(244,43223045924703183296651290),(246,810744151738204302),(247,118207567437958),(248,8597025012095827361942),(249,571994192503022884788084400151),(250,936862532618076299),(251,1139543211372896334),(254,102815948431406),(259,8670902060383414247575),(260,8633941019883402027051),(261,2072631),(262,16980320422),(264,95664692748331),(265,1013430876867559569),(266,279806791223248854758038175773),(267,1040449725315784846),(268,106390084321065885076414496),(270,6161933183980342984842),(271,126454307119132),(272,9298023808194401697969),(273,264946674421302480245042307089),(275,132506654998701),(276,132503030800430),(277,1085495066498539680),(279,71333560175304735051579531),(281,94902890714776554564698127),(283,309519165923820841466545692704),(285,747788327911460495553596801038),(286,71635385522569407101362208),(287,584378731421040985658298343599),(288,97317987409966),(289,1022603762376443580140264611857),(290,792727004046802990),(291,96768433111086),(292,1794241),(293,98967791911054),(294,954876934013198478),(297,127008023109721),(307,1013410532143898771),(308,6863013036624194723886),(309,72846304045474638944796816),(310,4543735167950942730439379034308634),(311,97318121644078),(312,188590803732896361201441486919669678646815191053230112),(313,968390482211733654),(314,911194297366356043617564491830),(317,571993284664942018605995933830),(319,118208171581585),(320,9298244509318174482601),(324,1080969475564880016),(325,67708000345700844627566736),(328,11585118260682304167978),(329,1945599024791339022),(330,132506251952285),(331,4317051569790614159411),(332,72844680538322124993282214),(333,7932924206643713990770),(335,1099010815733457072),(336,100617327632498),(337,1013406134097363089),(338,56826413423925238221193362),(339,6863013045421294633075),(341,41875428490876226608705872226968625199),(342,940872212995096054234085949512),(343,1040432131384664214),(346,9335137995815990706321),(347,824246153520496785),(349,65894390201300223350005895),(363,34155991682703462462791694),(365,4612208495362153349152),(366,11585037196439035723823),(371,932341891634405515),(373,8043645193032022056987),(382,1139543210769096880),(385,1581171),(388,6899906541816393212058),(390,1843286),(391,8302016736099256500381),(393,34156139369243294849949728),(394,1013397337870090382),(395,4746653366473757432139193024839814),(396,1085491219147604110),(397,7362824205291480153206371719323709),(398,9298244509317503516873),(399,1441214007528095791),(403,5111761502069281994993905250607162),(404,34155991763780352531103776),(405,29319845682389375690997777),(407,35365286554310748594864168),(409,1085494518219186352),(415,968374535870193809),(416,1013428677844263113),(418,123698749366295),(420,1080969475833340048),(421,38884604653134077347378233811682967697),(425,12987642854858415677472),(432,34155733468823776118824992),(433,12987016787981905428497),(434,1085494518219145330),(435,123709488234656),(437,623984045936460745683290038353),(438,4685746705961524353233114081919091),(439,100615985537169),(440,4868308172533060758422320203554848),(441,127008761045161),(442,1585386372356243488),(443,9298212941231439978587),(447,12765628834200420605963),(448,309519165923789298674753200160),(449,32039633624114613744893962),(450,7464521003396424265348751452274735),(454,119850727104539),(457,4612095886679368613917),(458,76171219006820939109875827),(464,4685689757391776525440284251914271),(466,113813212414094),(467,121509928083591),(468,871585958248666644077842006032),(470,1950127362490720288),(472,123158188507169),(473,279803768724034196522601160718),(478,932345738851205255),(481,6774919089568719059797132448415758),(484,544759813907237043329574289551),(485,1040432131183132718),(486,132506252435616),(488,41875550185329618828039415127968317470),(489,2398342459554523226126),(498,1950094375933706257),(501,1589806405744066577),(504,8523413695980551921847),(505,4169432579004432769056),(506,41875550224953371713215537228148113440),(511,1013429227600093329),(513,2072666),(514,1013428676904345745),(517,72846267147485640811733192),(520,1008923428546789520),(521,12987016787981905813536),(526,122414291183444772564230166),(527,34457559077345613054541842),(529,118211795902578),(531,8855473103156010442903),(533,117112149532786),(534,120410953375858),(536,118211661160562),(542,4206258514807447158802),(543,57491484122092335728539755907505143818),(545,8301899612269287972897),(547,8523220017003560591474),(552,8043645209524696244251),(553,69823472938063306794721394),(560,58034269075629479643316253),(561,968387731620257906),(562,1013428677307007133),(563,1139534415212970144),(564,64987548226604016281632883),(565,579425761341856577561457639566),(573,400867651473735752),(574,118207567044679),(576,8302016736099458162803),(581,123159866687693),(585,37782879876059936313393181),(586,1794103),(587,981886983817388059),(598,8523364149783822516369),(599,8302025738899659407393),(602,37480131907821365445066780),(603,1925175),(605,8486326528306452881555),(607,121510733349021),(608,238048629981216),(609,139103322218696),(611,8117522252871595458717),(612,1035946126091075698),(613,10588791429714879569951),(614,139103053611165),(615,7018308004812538888719964559761467),(617,1135030266232520860),(618,788217906391654539),(619,5111761502069282085085691826634816),(620,1035945026377891954),(621,1139537164663136463),(622,7121253952754461941899),(626,69823509831548701609443443),(634,41875550224943700084874300167228350496),(635,1062978720112394410),(636,15705333875),(642,4746655841447030926187035054432370),(644,4746559263987459479714847820873754),(653,15101067350),(654,1753146),(656,12765561280206010277919),(657,1035946126090846322),(659,8523238035801190350995),(661,113809185431598),(662,8855486620552029077654),(663,8486475169637500330190),(665,69823546725036849028481158),(666,2535541388329872973888874172645402),(667,98967925956654),(668,8892371099300633378959),(670,132503030603822),(671,128655344132265),(674,132506990616784),(675,8855428065509931876433),(676,65591826610421597983064096),(677,1040455772025577518),(678,76473450403171203775324336),(680,1085496718316142765),(686,1855545173246074912),(687,34154552692529633180172302),(688,76171182131349388753494155),(689,932333094467428398),(690,111234162421339913628229664),(695,986407080079646867),(696,8634049122225565851783),(701,1085496717175546061),(702,91280983714334314741415950),(703,4612203982417885093917),(705,6510963002542203947807878729392159),(708,16443531378),(709,16443400306),(710,8486511148949247336539),(711,134704335839346),(712,15235440754),(713,15235178610),(715,124808731189362),(716,4612122917624860639263),(720,1080969473349263407),(721,8265123232001669980187),(722,16443416690),(725,76473450394160155155742798),(727,1135041810433212531),(732,343041848662213785122819237991125008777247),(736,86446239720617418101612566),(740,1085496714558021798),(744,1925234),(745,5111746641948974820441273131073567),(746,8855364976076176875535),(750,1135035763589070963),(757,29319808766378283138105373),(762,8486466158039661658246),(764,17833574498879822037737478),(765,222652312666118),(766,224851335921670),(767,70729023460508926341406892),(768,4169450593402942357552),(769,3514655),(770,3547451),(771,76171219006802245734318260),(772,1013431426623332509),(774,8486515702034012422344),(775,111225787599529899735916561),(776,747788326361744865268194467854),(777,13577312604387052888081),(778,9298212975316300472413),(779,12953297041),(780,3383583),(783,932347937941610635),(784,1950141653927059470),(785,1765473732937826358),(786,70729798237272468278558766),(787,2957607),(788,788217906391629963),(789,3219811),(790,132505983885488),(794,19647258394225192691089440),(796,874005314993922238866702680079),(798,932341341542989970),(799,1085468127255666827),(800,1085484072388919469),(801,86871082803233),(802,3383611),(803,11806208973588706598929),(805,27808651527885493341773846),(806,64685206127272410331078795),(811,3547457),(813,1085491220020134095),(814,1040449725516931207),(816,4685689742280203780257419433869343),(817,224306009833544),(818,117660630016064),(819,710642567847198789508945674266),(820,8633913987295756763182),(821,72846267147486191104483442),(822,11585118278274758623261),(823,3481935),(824,3514703),(826,127558852821031),(828,13577312604388663763017),(829,1135034663943438451),(831,8043753311868605218931),(832,3514715),(835,1085494518286557298),(839,1040432129304018990),(840,1085473625149415592),(842,8486326530506415587471),(843,37783138180027561815023688),(844,13319008618069786681350),(848,1085497266461335697),(849,9298244507668236140659),(850,7342856270845887489854323978526750),(851,8523233532200489115763),(854,1753203),(857,8892118868581690892434),(858,8486150854381987700785),(861,981902930294153331),(862,9297870661063897899023),(863,309519165923766794971609792538),(865,34156139261156903793066016),(866,27808651527870649867649038),(870,972895729294139506),(871,37782916774041237999403034),(872,8855491084563197567006),(874,3383659),(878,6369256037378551627566080588136495),(903,594279228978066643760893263987),(910,126458199769116),(912,132505044328562),(922,117658348314654),(929,569508639874179046496250413171),(931,8043496567099238236206),(932,9334975834338937225364),(937,15436791990),(951,2398292919958622093326),(954,76171182108823694370996339),(960,39881586512057762335909090680954421278),(968,126457662562382),(970,126458468679770),(983,569508639874179046496250486899),(987,1044953873692147880),(992,113813011112078),(993,1135034664279015539),(994,8855419042361449373723),(995,1085466478122434705),(996,19647258389713345988214801),(997,10551947470165694996502),(998,15436791923),(1002,8043694749126906568850),(1003,240188176272882659873069162527),(1004,3383599),(1006,8486484160886587252763),(1008,29319845736439718850330655),(1010,8855473062466563088465),(1011,8855148803293056737310),(1012,100617260703894),(1013,8855473107004368265330),(1015,1040449725315334286),(1017,34156139369243293977493518),(1018,116562259992721),(1020,3547423),(1021,968374537145081902),(1022,1441214007527989280),(1024,569516195771272647961903939699),(1026,10551947470165694996494),(1028,981902925864427635),(1029,1008911880251637793),(1030,1013406134097330321),(1031,968374535870169230),(1032,7785363769252576936051),(1033,132506722082992),(1034,118211527385238),(1035,8892366588004559020166),(1036,1364608281359892494),(1037,105563720744993),(1039,9335137988668561154249),(1040,1044962122311065775),(1041,19647258394216945615552526),(1042,842269349062525062),(1043,309519165923789306921090285597),(1044,1085491219751624864),(1045,932341340871843994),(1046,8043748803866770071667),(1047,3514721),(1048,569518312461471699435135221875),(1050,972895727683526770),(1051,24181431311148993462222862),(1055,3383643),(1056,2892123),(1057,2842939),(1058,3416379),(1059,34155069282436737415774239),(1060,9298240005718076661856),(1061,29319845686888028321480733),(1062,76171182108826443418501235),(1063,8855419053355559501905),(1064,1139543211977072800),(1065,1040449725382910154),(1066,9298244507667900555379),(1067,569518312498392242719450267763),(1068,4169256920475211399182),(1069,7084265876919165763648),(1070,120407194820742),(1071,8486470661088258408595),(1072,3547439),(1073,869290946961080477),(1075,3416445),(1078,29319845722916825407553568),(1079,986407080079843475),(1080,102815008776326),(1083,932341340804694166),(1084,1794162),(1086,842273747645841542),(1087,19647258394225192422604814),(1088,3383631),(1089,29319698112943136232964110),(1090,34155733468823776454246414),(1091,3416411),(1093,1085494518890209394),(1095,24181431293125797785845777),(1097,62871780463815627174445190),(1098,981904029939548275),(1099,1040432130981970062),(1100,109412398870107956041179215),(1102,8486340029205837258813),(1103,842269899086766219),(1104,14508844000472858901004302),(1105,1058442130840871051),(1106,972895731307700371),(1108,1085491219214500000),(1109,1103501769634365555),(1110,3481969),(1111,1135030266030686301),(1112,1080987070167130256),(1114,8523364149785433104498),(1116,2398292928205429145614),(1117,8634044614227690414194),(1122,864788446912544912),(1123,932332543839166602),(1124,5801323809674264364125649811922976),(1125,9298244507668236009587),(1126,986407080079573106),(1127,968361341193633926),(1128,118208171532426),(1129,98967926169768),(1130,2398346977998832664602),(1132,824250001945419890),(1133,113810124955694),(1134,11142315338119445266446),(1135,19647258394225192691040270),(1136,1837521980254511180),(1137,100615985488010),(1141,24181431311140196295327761),(1142,19647258443765338347929626),(1143,132505379938511),(1144,240188176272918688670088126495),(1145,932345738918355079),(1146,14020088509751603503133),(1150,3416427),(1152,1080943079768596527),(1153,14020088508102268911676),(1154,8486470663288824971407),(1155,8486470663288824971398),(1158,13577366650333239574576),(1160,123709890977992),(1163,118211594215559),(1165,118761685377159),(1170,15101272268),(1171,100616455241779),(1173,1581110),(1176,1099010265910542536),(1179,1013430875927601309),(1183,8486326530506415587462),(1186,132506252378321),(1187,87421711687819),(1190,123705796829329),(1191,123709823721632),(1197,7637740264971633303691),(1200,856720401243413320762238025787),(1204,123709488251030),(1206,70730683838633239379574991),(1209,13356005721448725102666),(1211,132506654998704),(1212,123158188392481),(1213,9298244509318241820880),(1216,29319698112917294823981070),(1219,11142342363015744405542),(1220,1040449725517127830),(1221,12765709902292852490266),(1222,114363102093451),(1226,1085494518957400233),(1227,9298086840439994327101),(1231,9298244509318241714380),(1232,8486466158589753508040),(1233,9003092098339768557768),(1234,123709823836368),(1235,309519165923766788373600247825),(1236,190769629986848),(1238,12282396844),(1240,127008761110697),(1241,1013423729169129617),(1243,134156593717464),(1244,2535585955985303143781221217329166),(1247,131957033328807),(1248,309519165923766780676683456544),(1249,8486515702034146640072),(1251,69521536658088626178605256),(1252,132503232192657),(1254,98416425255046),(1256,41875550224951558840868848560834469920),(1259,827009236169709322316370542671),(1260,1842040971433844776),(1262,4612172457219889520669),(1264,106114483200145),(1266,104576695564619044209549341),(1267,6774948801943641015287354764525582),(1270,981886983818403975),(1272,9298244509318174712016),(1273,127008761258150),(1276,37222278570141407825091914340938940556),(1277,1878069771875614780),(1278,4612208486017445355549),(1279,1581228),(1280,34155954789203220348674062),(1283,8486466158589753491595),(1285,12765561280206010277917),(1286,100953275899579284265820174),(1287,87420973490319),(1288,3874275668825586860071),(1291,13577366650333239771216),(1292,4169432579004432777248),(1294,66498742345067554189582476),(1295,118211594018951),(1299,127008761372873),(1300,8634058098081557733406),(1302,1040450275608019079),(1303,29319845686869884500394006),(1304,132506252443808),(1307,194068164870176),(1309,1040450275608092807),(1312,127008023060630),(1313,1085496716772876457),(1314,132505379938449),(1315,14564384972),(1316,127008761307337),(1317,1040450275608289415),(1322,1085496718316544207),(1323,1441220604597854240),(1324,11806479192865622065184),(1325,70126220951342823417364654),(1326,70126220951342823417389230),(1329,510089330454440609912405016590),(1330,842273746773524627),(1331,10403111055),(1332,7084346957107501006992),(1333,123709488210123),(1335,309514329630174497402702397472),(1336,842273747646120104),(1338,596756919013758955509357436960),(1339,9298244509318174679241),(1340,106692315775975040398090319),(1341,544757697290793402271590924428),(1345,1044962122311327951),(1346,8486479672687237652682),(1347,1139542662556877013),(1350,96768432914478),(1351,114363102224523),(1355,9298244509318241714379),(1356,1085494518219399373),(1357,1058460275534569670),(1358,9298244509316899528908),(1361,93469629595694),(1363,932353985255563403),(1365,34155991763778153507848224),(1366,34156139369260888915304480),(1370,986388934446801043),(1374,824246703410593939),(1375,8892366595152055836879),(1376,1085495068377948360),(1377,139103322112160),(1380,16980517057),(1381,132506655146182),(1382,123709622460623),(1383,127558047432916),(1386,1589806406549372957),(1387,309514329630138468605683433504),(1389,14020088505352482938909),(1390,37782916774043986778521632),(1391,309519165923712737481087778833),(1392,309520072249192106574746091552),(1393,103916399558813),(1395,37782879876059936313434141),(1396,37781330205425513064038426),(1397,1824007878944710662),(1398,123709890822301),(1399,1013428677374443677),(1402,309514329630138468605683425297),(1403,1085462629361762350),(1404,113811198722191),(1407,8855365002463449587776),(1413,7018337715373481954060030478090332),(1414,111225787599529898595065903),(1415,94905289007702009469853725),(1416,1013430876665798801),(1419,1360178899908419598),(1421,1657454962584191024),(1422,972895730300936330),(1425,4746653365566915461932288912212102),(1428,8633913992245169840270),(1429,8486488680436113793171),(1432,67707557569739948162424879),(1433,968376734960574611),(1434,1040455773166624934),(1435,69823804979453883109982342),(1437,968382784086392978),(1438,72543814313632103021019278),(1440,6936818045461833425043),(1443,9298140883638609731611),(1445,824246153319137418),(1447,9298244509316563935374),(1448,132506655146150),(1449,911200040096166688525549699102),(1451,623989789920897730672067838097),(1453,1035947225669755014),(1454,132506990543049),(1455,126456722808896),(1456,927828394320977935),(1458,126457663111246),(1459,13577312602188029493265),(1460,7895918111459421577231),(1462,1753143),(1464,8892389088408227872910),(1465,1753191),(1466,1884374),(1467,138544975421531),(1469,1884215),(1470,1884342),(1472,12987070831177165439005),(1474,131956832125040),(1478,7600923336362504347663),(1480,309519165923762285324668370958),(1481,96217938935951),(1486,8486470650642897944723),(1487,6862977020473640075402),(1489,1135026963334570077),(1491,8523364149786708156550),(1492,12322906976431257542726),(1494,968361891486474387),(1496,968370137823658119),(1498,7932816108707785031814),(1499,1040455773300908239),(1500,1040455773166624915),(1501,126456320933946),(1502,12953419944),(1503,968383331963191431),(1508,127008760971369),(1509,14020088509750529499165),(1510,9298172442926029996188),(1513,123709286916241),(1514,9298167939323516395550),(1516,1085491220020134100),(1519,12765628834750780792858),(1525,9298140884736309698590),(1526,1013423729169260689),(1527,1080987069696835665),(1528,118761685573767),(1530,9298212975317508284491),(1531,7932924208295196156042),(1533,264946674421302480245042307086),(1535,8892344068353730928655),(1537,4746653365566915461945481910894726),(1540,10551893420373096783894),(1541,12987016787981637378080),(1548,8486470661086043488339),(1550,1499308),(1551,309519165923789313519502458912),(1552,824246703410618515),(1555,12282331304),(1559,264946674421302465400494309390),(1560,1035945575932190859),(1561,824246153319178382),(1563,104576031409769848825667615),(1566,62266173752288553118916752),(1568,62871780364736984255660168),(1574,117658348609675),(1578,126458467868762),(1580,86446239720617418101612558),(1581,126456320385082),(1582,8892371099298955641000),(1583,38884462676264130927647717288361721888),(1585,128658296430698),(1586,264946977058585753522872246294),(1588,15436529779),(1590,1491059),(1592,7600923335263932358715),(1593,1139543212379873463),(1597,1085495067438088337),(1599,279803768724178316658479456278),(1601,11806425149670160719904),(1602,197919140020263),(1604,292759816382890001),(1605,10588994084000791658528),(1606,37782879903088132489469969),(1609,12987485171139580911648),(1613,106390084321065885076029457),(1615,8523413693231168536719),(1618,15100780689),(1624,1013428677642551441),(1626,309514329630138465305336471574),(1627,15200626076826045120544),(1628,1013430876934668495),(1629,12765583798204147130397),(1631,123709018439840),(1632,1013431426086076573),(1633,123709018079389),(1634,1139545412074086607),(1635,1823983689688825871),(1637,1085491220019667089),(1638,12322785372643577421855),(1639,1139534415279677585),(1641,97318390079534),(1642,123709622460561),(1643,131945757810735),(1644,14206428078128464511811598),(1645,96768164479022),(1647,132506654843053),(1648,8634058125027579117706),(1653,842268247806033966),(1655,23878683284360327426474001),(1656,7600923328665922953231),(1659,9298140877039728304144),(1660,8265136755452319170704),(1663,34155733486838174628306976),(1664,309514329630133965006056054801),(1665,8043708243427744768027),(1669,96723363809133160428855328),(1672,264946673867810079443064709137),(1673,37782510941182860168790047),(1675,2810212435535938036314063761064562042285187104),(1677,238048629882912),(1678,1085463729074856075),(1679,12322933991431280402446),(1681,1040455772025577647),(1683,1085494518890487981),(1684,5801348568476083368658189708288032),(1689,8855491099955487432747),(1690,41875550224941885146564326238527291406),(1691,708177872841491411418101317646),(1693,12987070831177367224352),(1695,67706930236360894685855894),(1700,1558330689396105298),(1701,86445796998760756905631776),(1703,1044962122311065646),(1704,138553901891708),(1707,9298240005716868702286),(1708,940910601039015841510602686524),(1709,9298140900131283918875),(1710,8117414155483744403483),(1711,70729023424472431599960202),(1712,66497856833785376934101131),(1714,708167595791243854139286085654),(1717,9298212957725321977899),(1719,131956831314032),(1730,712762),(1731,2072690),(1735,1532018),(1736,1040455771018895529),(1737,14508844018487257410519054),(1738,1884275),(1739,128658297241706),(1741,932341340871843987),(1742,37782326473739374294351901),(1743,824246153520488583),(1745,7932924198398517723281),(1746,8523364149783822516363),(1747,932332544376094859),(1750,716158662213771398),(1751,1053939631262097546),(1752,4564076983260720467581598351704078),(1753,1013430876934512797),(1754,127005875298350),(1756,8043618171438351753274),(1758,139104395919438),(1759,8486484144393913065499),(1761,7121253952754529050670),(1763,76170370064718250629636177),(1765,869293695404581009),(1769,7932924206644854997131),(1770,9262120979),(1771,1884379),(1774,126458870521952),(1775,1499200),(1776,343044507239979073989135416893476788502544),(1777,235299850911776),(1782,927828394523099279),(1783,93468018221102),(1788,13577312604388730609711),(1789,9298140911124588765262),(1790,38884381549102805915778324874065657998),(1792,309519165923708233881460408337),(1793,37783101309046414865981457),(1794,85771571175457),(1795,76170960707363512923046074),(1798,1884353),(1799,7464550728467797728579036809797680),(1804,1013430876934512799),(1807,8634004010904221769771),(1808,1753281),(1809,932332544376094855),(1810,968387730009702535),(1812,41875550106098430973608688668591390752),(1813,1040432130646196270),(1815,1044962120432017454),(1816,128646820257835),(1817,13577312604387119996975),(1823,1135039611745673331),(1824,132506654974128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2c61b80f11831 0x19fa090c619107e 0x11ec1aa8351150e 0x4843448c0b08ea) (w 0xdf43eb849d093e 0x11646b78c6307ba 0xdf425087d68243 0x318c09087b907ba)) (q (w 0x1e4462d85b11ade 0x3d43804121820e 0x47462d81210df2 0xe43e6801f0072) (w 0x58a07ac03918aa 0x220434987f9141a 0x3d42e8411d8d12 0x138427e8a788243))) (q (q (w 0x361c3b884a1046e 0x1d8c3b6815b0ed6 0x26a4267415b8ed2 0xbdc250811b02ba) (w 0x46e0ad8d870e22 0x37ec17b81771205 0x361c3c6878f0f26 0xe4090815b0236)) (q (w 0x1c1c38280f5003e 0x7c01c8c68803f 0x1fa08dc5d101eb 0x6ac5b2871106fa) (w 0x1c146c38bbb0246 0x7c01c811b01ea 0x1214351401f8e0e 0x16bc23740399196)))) (q (q (q (w 0x1fe720829f148e 0xf546668673007e 0xb340da82c7044e 0x1be44d88b510b9a) (w 0x13e4285833b1042 0x7c35685d70a3e 0xccc163807e807f 0x1be40fc8635049e)) (q (w 0x1e345a88821036e 0x1e4c17b85d709f2 0xfc356851f0b9a 0x7a01fc6fd003e) (w 0x173400f40f58bae 0x4862428a5c8237 0x12fc209817b146d 0x1884237415b8936))) (q (q (w 0x22141e084750ce6 0x11ac6fe417787ba 0x56c0bb8073112e 0x348c19d84690e1a) (w 0x56e29284f9039a 0x1c320bbc4690a25 0xf741f941ab807e 0x14540ad86f90356)) (q (w 0x3d408d803f003e 0xcec23a8a5a8237 0x19cc3498ccd1816 0x1c341ee82591a36) (w 0x46c27c88210df2 0x3d6356803f01ea 0x383c255859f028d 0x14546ac85e3142e))))) (q (q (q (q (w 0x194c4108867115a 0x150c19086f90ca2 0x17343c982f70702 0x1e3c2eb84f90f1a) (w 0x1bf400f803f01ea 0x1c8a01fc01f10f2 0x121471f40f587a6 0xfe01f8d948237)) (q (w 0xfc00fc879003d 0x2d7411e8578807f 0x51e24d84bf0a52 0xad201fc03f0e0d) (w 0x31b20adc5cb09f2 0xc3a00fc01f007e 0xd142e0819b021e 0x16046ce410f8906))) (q (q (w 0x4220d5c9fd0952 0x426238846d0862 0x144a0e6c88f0dad 0x424236859117e2) (w 0x57416781cd0676 0x36cc24b89a507aa 0x120c02d84e9033a 0x67618185bb0e06)) (q (w 0x1e4c3c680750e35 0x361c2e8819d0f0e 0x2114241805b1b66 0x43c30d8867110e) (w 0x67618185bb0e06 0x1dac3b889e50e2d 0x221c0ce87650ec6 0x43c6c38db30c36)))) (q (q (q (w 0x16ec381848300b6 0xb3c37d83030ba2 0xb3c37d85b510f2 0x125c4578a2e821f) (w 0x347c19d8108833b 0x47430e83a90cde 0x4260ae82cf02c6 0x1e435e8cb50dd1)) (q (w 0x5745f780310212 0x319442741098e0e 0x6d44f088af033a 0x15c4383870b0212) (w 0x1c2c70180308213 0x5745f78c5f0752 0x53463f89d08063 0xc46e5815d115e))) (q (q (w 0x1864337868913ce 0x1be460480850c3a 0x2c408782d30212 0x17e2018c5d105aa) (w 0xb8c16e829105f6 0xaf40de81b913ce 0x187466c88450cde 0x302404281f90c36)) (q (w 0x34ec42741098162 0x1a244f3819d89c6 0x58c30e86190cde 0x1ba40e781968373) (w 0xdaa0cbc7cb0b82 0x1a242718c0b033a 0x6e403c81970c32 0x1c2c08486f90e0e)))))) (q (q (q (q (q (w 0x1744058810f09f6 0x492018c03108ea 0x1a2426f82ad0ba2 0xf9c30d861910ce) (w 0x1f2c65a84a107c6 0x1e1c3c487930f1e 0xc6058810f0062 0x180c33883c31191)) (q (w 0x57404288dd0c76 0x48c33388048213 0x92c382871100e6 0x1c1c2c585c70a0e) (w 0x11c419d81090df2 0x1c2c07882d308de 0x2f7c4208c0a8213 0x1c4438681230942))) (q (q (w 0x42423a87050e0e 0x174416087010e16 0x361c08780b10062 0x16d44958b6d0dfa) (w 0x24ac2da88791256 0x1c1440286fc8063 0x3dc38187ef00e6 0xf9c07940f781e2)) (q (w 0x221c4c086c506fe 0x1c3430d8123082e 0x3dc38289890e16 0x24ac18180f10ba2) (w 0x2a640a184750492 0xd1c0a983a500e6 0x25ca079c0311c42 0x1e943d383e70d2e)))) (q (q (q (w 0x287c6ea841e81ef 0x74c3df841707ce 0x1c2c07b8d3b093a 0x2a6c6c3837900a2) (w 0x138c26f83d510a6 0x186c30c88fd0d12 0xc0c27d80f302c6 0x50c23a84590492)) (q (w 0xe940398a990736 0xc4710834702a6 0x38840a184830e0e 0x14ca018c6fd0062) (w 0x17443ad4051801a 0x3de1c6898081e7 0x2db2084c88b0369 0xc437d810f81c6))) (q (q (w 0xcec2884031859e 0x13ac4a7840e824b 0xc60188e0c82bb 0x87459441978dee) (w 0x29641580a51b36 0x111455388cf08e5 0x50c1a382bb08a6 0x1dc464d876c833b)) (q (w 0x3620dcc7650dc2 0xfbc035808b12da 0x6fa06cc347074a 0x1c4c17780d90fce) (w 0x22b443380750bce 0x1a343458605107e 0x34ec36886930d12 0x1cdc3a08bd50e7e))))) (q (q (q (q (w 0x1c2c018872f0e72 0x21e40ce814308ea 0x17440a981691b0e 0x2dec2dd85b50e06) (w 0x93c02a40d99256 0x73612d8054837b 0xb5428f822b1779 0x1b6c0de832c839f)) (q (w 0x1d0460f861705de 0x1cfc39b8beb0f02 0x6f638580310e66 0x734372827900c1) (w 0x28ec37c81b50016 0x31c16982d5106a 0x1e3c3c987870a92 0x1c0c5bd82cf0ec6))) (q (q (w 0xbc51640618b76 0x1dc40e9c8d10016 0x79e2dd870316f6 0x83e3b281cd0dc1) (w 0x16ec3818b7b03a6 0xb5426e81e71b86 0x1c0c5d6827f05a6 0xcac37c41d38b76)) (q (w 0x1bc4063837d0942 0x74c3b687bf0f4a 0x74e2dd870304fe 0x22b443381bf1615) (w 0x1a24346868b107e 0x6fe5d183dd0826 0x1c9c06382110925 0x6fc3b687bf0f4a)))) (q (q (q (w 0x12540de806103a6 0x12dc38585b501b2 0x2dea030c7070416 0xb3c37d8061039e) (w 0x366088817e80c3 0x6f62a184b115b5 0x50c37c8e030e35 0x1cac36c802f018e)) (q (w 0x6fe2dd87030e2e 0x98c12f8305065d 0x285c48688f51206 0x1a3434588ad10ce) (w 0x150c25883e909c2 0x1e9a0e7c7710dc2 0x209c3c9821510f2 0x73c017814317de))) (q (q (w 0x16ec38184fb037e 0x2dec0cb8191031a 0x12dc385820b00c2 0xbe383870d0b6a) (w 0x1a441b240619592 0x16ec2da870305a6 0x2dec01780610502 0x2f7c3d9402f896e)) (q (w 0x3862030c7a11b7e 0x1e8a0c6c48300b6 0x6fe3de87250cda 0x73e1fb857b197d) (w 0x2afc205831d09cd 0x80437c41d387ee 0x72e0e586f883cf 0x2aa04fc09f0df1))))))) (q (q (q (q (q (q (w 0x8c405340ab8462 0x8061188286814f 0x1be2102c2050df1 0x24c37c40998132) (w 0x27604e86f88127 0xa22044c0890df1 0x7fc37c42118462 0x876118889283ff)) (q (w 0x2312115c64d0df1 0x228c37c422d8462 0x8f61188742846f 0x1eba124c231127d) (w 0x8c459b42518462 0x9765cf86f884b7 0x1be212fcb930df1 0x14fc37c42618d66))) (q (q (w 0x9de5f686f884c7 0x1be213ccaf90df1 0x310437c428390ee 0xa1e40686f8850b) (w 0x3172144cb230df1 0x2fdc37c42918462 0x8fe11f86f8853f 0x2e72154c8630df1)) (q (w 0x8c440042b38462 0xaee11884ba856b 0x1be215ec5610df1 0x6bc37c42bf8c52) (w 0x9ee118827a835f 0x1be2160cdd30df1 0x34fc37c42d38c7e 0xc0e1b986f885c7)))) (q (q (q (w 0x1be2182c23114d1 0x8c434a430f96e2 0xc8e118885e863b 0x1be2196cd1d0df1) (w 0x2cc37c432f9056 0xcc61188dae8167 0x1be2199c95b0df1 0x17fc37c40e981d2)) (q (w 0xa6614c86f8867b 0x1be2103c2070df1 0x18f437c4343913e 0x23e04786f8868b) (w 0x1be2063c0c70df1 0x135437c43559abe 0xa8e15186f886af 0x1be21afcbb10df1))) (q (q (w 0x172437c436b8a4e 0xdfe118857c86e7 0x1be21c6c8250df1 0x7cc37c40b7816e) (w 0xb9e17386f883e7 0x1be2056c0ad0df1 0x8c40a7438f9652 0xe4622386f8829f)) (q (w 0x1be20f6c1ed0df1 0xabc37c424b8496 0x4861188120855f 0x1be2118c36d0df1) (w 0x5e437c41d983b2 0xdb623586f882f3 0x1be21cdcc3d0df1 0x29437c434b8696))))) (q (q (q (q (w 0xea628286f8814b 0x1be2083c1070df1 0x25c37c43ab8d42 0x2e605c86f8812f) (w 0x1be214dc29b0df1 0x38c38143a18742 0xbe087802e876b 0x1bea087c07b0229)) (q (w 0x2db2017c2cf005e 0x65424a85b5033a 0x4560178b7b032e 0x380c16a82a91779) (w 0x2774389894d0db6 0x1cf424a87371452 0x6563a086d10e7e 0x21e439b8a2913b9))) (q (q (w 0x6540cd87130b6a 0x1cbc39987410da2 0x82c25b81150062 0x6345b64031805e) (w 0xbc01881150b6a 0x222c5de4031892a 0x2dec56482810b6a 0x24ac01784b70062)) (q (w 0xc625486be805f 0x1d5408ac57f0355 0x65601786fe831b 0xce20cbc02f030d) (w 0x66e0888a47150e 0x12ba001c02f0005 0x330a0cec1751982 0x6ae0c78465159a)))) (q (q (q (w 0x206a140c02f0761 0x2d5c702419d833a 0xe2411f85768553 0x295a11fc54f07da) (w 0x73a1ddc6450c9e 0x3620e7c17501c6 0x130c27343c380e6 0x4de09b828287a7)) (q (w 0xf4601783d10e71 0x2a1ebc4a114e9 0xbc0ce43df86ae 0x4960db812487df) (w 0x119a1fec48d0805 0xffe0c98ccf07fe 0xe12203c09312f1 0xe163bf86e307d2))) (q (q (w 0x1ec1f08531077d 0x1c4202cc0590c26 0xde4478440f8416 0xfa46e388530dd2) (w 0x11d403980f707aa 0x50c43c83a50696 0xbc00f8153068e 0x65410585b5096e)) (q (w 0xae42dd870316f6 0x31c37b86fd018e 0x7e383870d0dfa 0x96420781a90e15) (w 0x12dc00f81950dfa 0x23aa00fc1970e1a 0x1d043c986f317ea 0xc32063c7411ab6)))))) (q (q (q (q (q (w 0x16437940f78b76 0x3dc00f41a98f7a 0x14340f28290803f 0x2c437e40f78a3e) (w 0x63c14a401f803e 0x79606186408163 0x82e204853d1151 0x23bc21483c50931)) (q (w 0x9741a481ec8523 0x49c00581cb023e 0x236c0b8802f0316 0x1bea08fc0ad0506) (w 0x81c34741ed803e 0x29640f38dee84bb 0x26e42c181b500e6 0x1e8417b84a1059a))) (q (q (w 0x1da43bd87b90e76 0x172c168802f0b62 0xc366ee8c690bae 0x47c16681d90349) (w 0x7b4103817103b3 0xc36017830d11b6 0x68c3fa8cd30509 0xcdc266806f143a)) (q (w 0xbc088819b0066 0x173416682d1005a 0x2b541b1406f8622 0x3d403981af0dda) (w 0x1bc0d087230946 0x1dec3d4873b036a 0x35bc3e685b10ed2 0xb401782cd0806)))) (q (q (q (w 0x1bb2037c1ed05a2 0xf3c12683d515be 0x21bc23f8a47070e 0x1774016800d0016) (w 0xbc3bd87690f72 0x1bb43f28ade8343 0x1ee43d481a10a56 0x1f342d887690ef6)) (q (w 0xbc0378c631ade 0xa12037c1ed061a 0x69466987f500da 0x5c408f83370066) (w 0xbc082819b0222 0x236c16681b5005a 0xce35685cd05a2 0x3447181370015))) (q (q (w 0x47c08a86f4826f 0x4143b487b90f42 0xcc09b87cd0b62 0xce0f6802d00de) (w 0x154370406f8ba2 0xcf20cdc24f0a6e 0x66c3b241a185ce 0x1dac3b687710ece)) (q (w 0x22bc425872a8337 0x126c0d18156835f 0xde43ea804b0fae 0x68c50e424d805e) (w 0x2cf44588415075e 0x6bc12687c1079e 0x1e0c3d386f307d2 0x1543bb41af805e))))) (q (q (q (q (w 0x1ba2126c77d0dc6 0x10fa142c7a30c1e 0x2b74481839d06b6 0x14d45378ad715c2) (w 0x22b414284a10246 0x1944329883f10ce 0x93452c82f70c9e 0xdc1dc802f035e)) (q (w 0x14c456e41af87a2 0x1f14250853515d2 0x1dfc3dd87a50f7e 0x6141e8802f035e) (w 0x93c11085370336 0xbc45d800b0342 0xb443c82cd1b0e 0x2dd40f6803300de))) (q (q (w 0x2c45d8b74830b 0xb40c2809d00de 0x158a037c03303da 0xaf4005820703b2) (w 0xb46c388db005e 0x47c19981a4830b 0x414407800b02e2 0xb446d802f08c6)) (q (w 0x16942688a7a823f 0x9c164810b034a 0xa0c11085371546 0x68402b804b0716) (w 0xa240048c31057e 0x614166811f0bea 0x7b40168d87026e 0xbc019806f11b6)))) (q (q (q (w 0xce2c18a58804f 0x12e27c8b350d59 0x9c0f68db50b96 0x336c16688d280df) (w 0x47e6da82d11c56 0x91c12783a10e09 0x377c6da81b503ce 0xb3437e85d707a2)) (q (w 0x7b4168811f0a56 0x19a2037c06f004e 0x2cd40c2c68f189a 0x12a0cdcdb509f2) (w 0x9c0f68db500de 0x236c08f81ec8097 0x54a025c0270096 0xea40c2406f842e))) (q (q (w 0x7b46da85d110f2 0x52a0d7c04b004e 0x3c40b186190c9e 0xf4413c82a10796) (w 0x36140d780730a56 0x21e41d487031bbe 0x7b40258d870ba2 0x8840ac41af804e)) (q (w 0xd2459e81a501de 0x2a3c02480bd1162 0x336c334836d065e 0x236c1c8838f1546) (w 0x36d46c385d1035e 0xbc013804b03da 0x1261038170804f 0xbc025c3b1080e)))))))) (q (q (q (q (q (q (q (w 0x7c01386fb02ea 0x29461882be817b 0xec40d7c0e302ea 0x2f6013802f017a) (w 0x202a0ecc1750095 0x1bec0ec80e3012e 0xcba04bc02f003e 0x25c2038207871e)) (q (w 0x1bec05e8db503b2 0x7c017802702ea 0x4444528774804f 0x236c02440bd8906) (w 0x3fc21789688093 0x44426d83d283b3 0x9363e682178906 0x33820ecc1d90f99))) (q (q (w 0x3c5ba42839806 0x43437b4285804e 0x1bf40a5864f0c32 0x175c08f80730a56) (w 0xa140f685cb1bbe 0x52c46d825c8297 0x13b20a5c1ed050a 0xf1c2e28aef033e)) (q (w 0x66c2a58d4f0a56 0x7b40a5802f09f2 0x66e14280270036 0xe820c2cdb50309) (w 0x1efc3d386f304ca 0x7cc411425d9bbe 0x2c37482a104ca 0x97433082f70f4a)))) (q (q (q (w 0x14ac04e86f71bbe 0x361c6c2818500e6 0x624381819b10f2 0x52c0518285004e) (w 0x98c146419b83da 0x336c1b681ff04ee 0x66c46d8aa30cd2 0xbc0f68db50296)) (q (w 0x6720a5c285004e 0x5d4013802f0092 0x12600f814b0df6 0x9e0a583ef004d) (w 0x12401388db040d 0x52c0ba86fb1b6a 0xce2013c01f050a 0x12608d8a47114a))) (q (q (w 0x9e20a5c2cd061d 0x66e0f680270092 0x48c20d8b770d89 0x66c38186f70e0a) (w 0x1cc2eb823f0b96 0x9c0f682d10296 0x67a0cdc7070dfa 0x32fc71f81f395de)) (q (w 0x14ac0cd83f7124a 0x172c11f82d10296 0x66e0f68027005e 0x15c103caf7184d) (w 0x173405185f50506 0x79461340a3804e 0x3e423f823f87da 0x1f32051c0270146))))) (q (q (q (q (w 0x151212ec02701f2 0x974131c55307da 0xee4013802f0b56 0x9de02487cc84bb) (w 0x9742ee800d0c49 0x8fa0cdc1ed0336 0xb440cd8277066e 0x66e0f6802704ba)) (q (w 0x52c2ee80a31b79 0x236c01682d1026e 0x7b401383b90336 0x6d406181a08147) (w 0x2a09bc02705a6 0x13620a5c2831176 0x23bc05c419b8856 0x2e616682a10336))) (q (q (w 0xb3409b814b04f2 0x28c01685d110f2 0x1542051c1ed004e 0x2d440da84f90186) (w 0x92c1e382268187 0x147c1668c1d1c5e 0x9c0f680a31b6a 0x5d40e7804a8147)) (q (w 0x6bc0ce83b08097 0x1bec013802f0096 0x30a025c01f0146 0xb440258db5059a) (w 0x12e00f86fb004e 0x67404b80b90015 0x17441668137014a 0x5d437d804b005a)))) (q (q (q (w 0x7c01780270146 0x2346cf89ec804f 0x39411e404b8202 0x236082880f0492) (w 0x25e07d82a10491 0x1842051c02f0411 0x1fba052c073012a 0x41445d8da5118e)) (q (w 0x3455a800a8173 0x4de2d983b48187 0xbc0a5c5b10ef5 0x67615a846e8337) (w 0x1e843dc84a10065 0x175c6b785b104b2 0x16c439d4033804e 0x6840198ddc8343))) (q (q (w 0xce37e819b0b96 0x22c68d86930371 0xbc3b0876d04b2 0xcc2e8408b804e) (w 0x22c5d380a68067 0x1c0c0a980d90712 0xb401387670b66 0x175c2e5803303da)) (q (w 0xbbc0ab817a8117 0x13427280f11046 0xebc05381a30012 0xe2454d8ba7038a) (w 0x3641a3807302a6 0xbc12c85b30e06 0xcc0f6802d004e 0x3660ca85d70b96)))))) (q (q (q (q (q (w 0x6044dc83c30e05 0x1eb43df87a505ee 0x175c2e5803301b2 0x29ba06cc08b032a) (w 0x1d0412c873504a6 0x36439f87390e6e 0x172c2eb81950116 0xce2e88033004e)) (q (w 0x1c62045c5d7049a 0x1bb206cc6e3194a 0xbdc4d287c907f2 0x12043dc87dd109a) (w 0x316c3e685b10906 0x9c2eb808b0336 0x22e2e881a10066 0x1ab203bc07701b1))) (q (q (w 0xcc04580d98312 0xbc1d880338ba2 0x242019c03307de 0x9540d6408b905e) (w 0x6ec46e8235198e 0x148442186dc8123 0x1ddc3b080cf019a 0x211436e40cd805e)) (q (w 0x57c325861b01aa 0x1ddc2288761019a 0xdec21e40cd805e 0x12444c584df0cf2) (w 0x1f64443882f0d5e 0x33404886370c76 0x128436782fb05f2 0xdc0eb87830a86)))) (q (q (q (w 0x16dc38188bb0016 0x28c3bc84510eee 0x1d843bf877b0efa 0x375c013802d005e) (w 0x2460f680331b2a 0x219c066c2ad09bd 0x1ac41f383e3105e 0x3562b383290d6e)) (q (w 0x20fc20e80cf0921 0x2045758cc70c32 0x1b2465b80cc819f 0x33c11d40cd8d12) (w 0x145c0d680cd0fb2 0xbfc06a85010a32 0x150c25084f50602 0x1d9412c8d870ee2))) (q (q (w 0x1dac3b687690ece 0x10fa066c027005e 0x2b841f383e3107e 0x2b5c01b81230c9e) (w 0x18543d18a5905ee 0x33e3d587bd0016 0x16e401383810e21 0x2dd445d80cf03f2)) (q (w 0x9c1dc825903ae 0x375c04880cd005a 0x1c340f680331b2a 0xe046c387408123) (w 0x1cc439f87390e7a 0xbc6ca80910e5e 0x562048c0270066 0xbbc053849b00d6))))) (q (q (q (q (w 0x54c00480dd09be 0x262462c85a30642 0x44c078805109ca 0x20bc327816102c6) (w 0x8ec31d87d90c06 0x5fc23a81b700e6 0x29243818143166a 0x9c01684f90b66)) (q (w 0x7b40198091032a 0x356a035cd8700a3 0x2ba438840a78702 0x33c0fc85b9014e) (w 0x9c12c802d0772 0x14437e806b10f2 0x3360f68033032a 0x198a067c5d30f55))) (q (q (w 0x127c24e88e10176 0xbcc3f085fd035a 0x20403e8cc705e2 0x2ba46c988ed0f4e) (w 0x33c0fc85b9014e 0x33406488b50e06 0x96437e806b10f2 0x244013803303da)) (q (w 0x1463868051032a 0xf542a0896d0be1 0x18d455587f305de 0x145423a85bf00e6) (w 0x50c03783f1036e 0x13e439a8b351506 0x7e43a08d8704b2 0x1cfc39c873d0702)))) (q (q (q (w 0x244028872f0e62 0x9c01981ed005e 0x34a4652872480a3 0x1ae0288033004e) (w 0x36402883fd0499 0x764005407d80a2 0x1440f6802d001a 0x16c452c87b88103)) (q (w 0x3592048c6190c9e 0x11241fc896901e2 0x21343ba8931134a 0x1f3401384830902) (w 0x2040cd82590122 0x1f4028802718b6 0x1f602880d90e1a 0x5ec367408190f2))) (q (q (w 0x1fac65c849b0c12 0x11442a18b750906 0x1dfc3be80a30f06 0x361c013802f0ec2) (w 0x204019805100fa 0x19444fd8d6a8123 0x125c27a8c8311da 0x126c304859b02f6)) (q (w 0x1fac1a08cb91262 0x9c12c802f0906 0x14403e8d8716ea 0x29e04880810066) (w 0x1c9c364859b1795 0x66432289310936 0x1bc417083411972 0x344417b84830fd6))))))) (q (q (q (q (q (q (w 0x1f143d287bf170a 0x29c3b68d330f76 0x361c01380810122 0x206019805100fa) (w 0x14404081890a39 0x423080768123 0xbc3be87830eee 0xcc6c38027003e)) (q (w 0x21e40c4870309f6 0x244028807d0102 0x5ec65286f280ef 0x35ac3de88ed1a22) (w 0x9c0178d5b0f4e 0x1e8c230806a814f 0x6243818033005e 0x14403e808110f2))) (q (q (w 0x2964327861901a2 0x361c00f80a705ee 0x20443c84fb0066 0x964048805100fa) (w 0x1c9a035c02700ee 0x2ba42308901194a 0x34cc3e287a50f7e 0x21e4048807700d6)) (q (w 0x361c04081890e06 0x9c019802f00fa 0x62439a406b80a2 0x14603580510342) (w 0x14040e186271909 0x18d40ee835d0022 0xbdc18986c311be 0x1446c387410da2)))) (q (q (q (w 0x1cfc39e825903f2 0xbc035872f0e62 0x460138033003e 0x1b3c250831f0ef1) (w 0xb84322864f0a86 0xa04008403383f2 0x2962008c01107de 0x26e42c183bb0466)) (q (w 0x1f743d487a10942 0x3140cd82f70b62 0x14601385d718b6 0x3e2035c073079d) (w 0xbc2d587cd04c6 0x4c203bc0110772 0xf3c03980f5028e 0x2c02483ed070e))) (q (q (w 0x1f343b487b90ef6 0xb4017800d0b62 0x1f603b801103da 0x7e417b83bb05c1) (w 0x318c3b487b90fba 0x1dc03e819b0b62 0x17c2028c02700a2 0x15541138cdf198a)) (q (w 0x13e44d88077836a 0x173440f8ac10b96 0x147c1dc85ab059a 0x1440b486ac80fb) (w 0x2062e880518022 0x148c21182c508dd 0x134a048ca9d148e 0x1904034822113f2))))) (q (q (q (q (w 0x26341e78045183a 0xcdc1f680630716 0x2dd445d800b0122 0x21e4166802d005e) (w 0x4404080511b0e 0x18c284406983da 0x16643b240818016 0xf3a053c7670ee2)) (q (w 0x3161fd80bb952e 0x1f84688807319ee 0x1e0c3d887a70002 0x33c013801f005e) (w 0x344c3bb40c9814e 0x21e438240cd8ef2 0x1ac46f40d580a2 0x39041f6824f152e))) (q (q (w 0x48c136406b8a3e 0x267c06a83fb07ae 0x32406682f700d6 0x361c05380cf03f2) (w 0x5a438185d110f2 0x14403484fb0a3e 0x1bdc0088027005e 0x102c0fb8e3e80a3)) (q (w 0x1a61fb83b9157e 0xc64035c0b50401 0x1f454b84f91b22 0x147c6938a5512ee) (w 0x29e1fb83cd00d2 0x2d6c1d280b50439 0x214410b854d124a 0x2d61fb83b90b56)))) (q (q (q (w 0x46c08a8aef0e45 0x1f343d087b90906 0xb405a8c5b0b62 0x4402880a707ee) (w 0x29e017802703da 0x364418c806b1461 0x1f454b897b09f2 0x147c6938a5512ee)) (q (w 0x9c0f6802f014e 0x1ae008805107ee 0x125c03180af0dc1 0xd04577800b02f6) (w 0x2dd424188bb0122 0x7b4016802f0ec2 0x1442e881d307ee 0x44013806b1b0e))) (q (q (w 0x93c0f4808080c7 0x18b40bd84970632 0x2441a08aef14d6 0x2dd424188bb134a) (w 0x361c2e881d300c6 0x9c0f6802d005e 0x1ac008805107ee 0x18c6938c1c80c7)) (q (w 0x1bdc008805103da 0x441f782810023 0x11d434984e28023 0x2540708d1b0fca) (w 0x414046823d0492 0x1f343d4877b04b2 0x9c01785b11ade 0x146634802d0022)))))) (q (q (q (q (q (w 0x1742031c36f0e31 0x361c3af406b80a2 0x1d5c3ae875b0702 0x7c017874f0e9a) (w 0x1f60358051004e 0x1e0c0de80630709 0xbc3b0877f0efa 0x1c62031c011004e)) (q (w 0x369c1b781130382 0x118c082800b0dc6 0x16dc3bb8703039a 0x1de43bd878310f2) (w 0xbc3b0877f0efa 0x361c0168011004e 0x206028806b00fa 0x1d9409984a109e9))) (q (q (w 0x26c0068703101e 0x1d9c3b8800b0b6e 0x44013802f0ed2 0x1ac03e8d87005a) (w 0x193c68540a780a2 0x4cc14782df0c8a 0x203c12481130252 0x4404d8081020a)) (q (w 0x1446c380a70016 0xbc013807d005a 0xbdc2c689c0815f 0x365c6a887950b6e) (w 0x340578703170a 0xb401380a70016 0x144035807d1b0e 0x1f401680970102)))) (q (q (q (w 0x146008802700a2 0xdfc45c808b0c75 0x1684408870d036e 0x12b44c4847500e6) (w 0x1c0c0a1810500de 0x144013802f0b66 0x1ae2e881ed0022 0x16cc381810509c9)) (q (w 0x7b40288d870b9a 0xbac019407d8022 0x734371836f02f6 0x1df43bc87830eee) (w 0x3401787610efe 0xb403e800b0022 0xce013806b03da 0x251c040c17b09e9))) (q (q (w 0x1dac3b2820f0942 0x44013802f0ee2 0xe0c247408b801a 0xf9c1f1845b08ee) (w 0x1e8c30a8ad714de 0x2964327883f0702 0xee412c808b0e22 0x1c0c0068037004e)) (q (w 0x32ec22d8b80806f 0x130439386830d26 0x34417b8901128e 0x1e943df87bb05ee) (w 0x9c00f80370eda 0x1c0c2d9800d0022 0x22e1ae8a10806f 0x1b0c18984a7094a))))) (q (q (q (q (w 0x7e417b863515ba 0x1eac3cf87b104b2 0xdc3b387ad1092 0x26c006806f0066) (w 0x13ec008807d0016 0xb4013806b00a2 0x2ee4356403383da 0x1ac0288d8709f2)) (q (w 0x1b2403140378066 0x5ec17040638d5e 0x2946198113024e 0x28c03187d90c8a) (w 0x9c01787610efa 0x13e45dc40638022 0x38c44c3407d8172 0x6dc3fe864f0fb2))) (q (q (w 0x18c37e85b311b2 0x1c0c01b870d004e 0x1ac0f6803300fa 0x342031c01100a2) (w 0x9642d980a585ee 0x1d9c3bc87ab0f62 0xdc03e870300c6 0x1ac0f680330e1a)) (q (w 0x7c017805109f6 0x13da019c011004e 0xfb45218577060a 0x25402483890a9e) (w 0x5a4082808d047a 0x172c0168027005e 0x174435680110ba2 0x8b201bc1ed0066)))) (q (q (q (w 0x39417e81a50e92 0x9cc04a82bb01b6 0x23411e8249056a 0x9c017810508fe) (w 0x361c1dc8dbd005a 0x7b46c387cd0022 0x2b0403b40518066 0x14428f89b1059a)) (q (w 0x361c2e6881f09f2 0x7b401983b91b7a 0xa2c1e44051806e 0xad404a8abd0092) (w 0x414046885d0016 0x440168027005e 0x7b42ee87cd001a 0x18e01b80510066))) (q (q (w 0x25429c82270401 0x2c4658c330522 0x26c45658a4910ba 0x13e42ee800d00c6) (w 0x7b40168027005e 0x14401b80110066 0x2441f681f4801b 0xb408284630016)) (q (w 0xfec57a86ec80c7 0x1da40058a0707aa 0x2d7c2db87951aa2 0x1c8443c802d005e) (w 0x340318703004e 0xcc0f6803700a2 0x4401380970022 0x1ae00681ed005a))))))))) (q (q (q (q (q (q (q (q (w 0x2c3c38c81291ac1 0xb442268605036a 0xd4c343844f0d26 0x21e43bb878311de) (w 0x1df4005885b0176 0xb401383b90ec2 0x14401786070a3e 0xdc0068011059a)) (q (w 0x1de019806b03da 0xfec1a983eb0de5 0x2341d68692811b 0x2c04d80bb06a6) (w 0xb401380770dfa 0x3443c8051006e 0x1ac28f81ed0022 0x2c3c38c40778066))) (q (q (w 0x1d843be87830eee 0x1814093817b0642 0x113c34980eb0cae 0x23bc1a9842b0d0e) (w 0xa8416881b5044e 0xb34035807701f6 0xbc028800d10f2 0x7b40088033004e)) (q (w 0x18c381400d806e 0x1ea42d885b71b0e 0xdc00881ed0066 0x2cc44bb4051801a) (w 0x2943d8406b849e 0x1c0c03585b31b0e 0x1eac02884fb02d2 0xdc00687670ef2)))) (q (q (q (w 0x9c00f802f0066 0x120c082819c801b 0x9c634802d0f9a 0x1744019c00d0022) (w 0x9242c789a2806f 0x120c082834112d2 0x12cc5084051805a 0x18d4391835d073e)) (q (w 0x96418986c315ba 0x150c17b81f90356 0x16dc6a887690ef6 0x1443818d97170a) (w 0xcc01b81ed1b0e 0x340088027005e 0x2a5c2e2865a806f 0x1c8403189a1062e))) (q (q (w 0xb46c385d110f2 0xdc1fb803303da 0x364019c00d0022 0x12a43674037801a) (w 0x150c38c817b05d6 0x1df405187770356 0xbc3b0877f0f06 0x202028c011004e)) (q (w 0xbc3b881ab1b72 0x21e42e88d87004e 0x18e0068011006e 0x129c252808b0c69) (w 0x240c58681f90626 0x1cac38f87250a86 0x2d1c476406b84b2 0x21e402880271ad6))))) (q (q (q (q (w 0x361c0bd80630ba2 0x1de017800d006e 0x282c2f28419052d 0x2063d181bf06ee) (w 0x22b4035807701a2 0x194c322883f10ce 0x964190864f0ca2 0x1c0c27d8027003e)) (q (w 0x174443c80510312 0x361c0d5817b00c6 0x3401980370022 0x26cc4804077805e) (w 0x4641c98ae906f2 0x1efc3d287271a66 0x14401381ab00ee 0x446c385d110f2))) (q (q (w 0x18e031800d006e 0x78c5608ccb0459 0x147c6938977006e 0xcc00d806307ee) (w 0x44013802f001a 0x5d40d582a8801b 0x172c2eb8ddf0037 0x4dc0064027830e)) (q (w 0x361c43c80508067 0x1bec0c380270066 0xbc008800d003e 0x23cc061801a804f) (w 0xcc6c3802702ea 0x4400f86fb030e 0xc5a00dc00d005e 0x20a4518848913e2)))) (q (q (q (w 0x73c1fb8851079a 0x1bec47981870036 0x44006817501c6 0x1bda006c01f005e) (w 0xbc0f6800d007e 0x4941e04011832a 0x1494090401b8472 0x11446178776804f)) (q (w 0xce017800d0ee6 0xa7a00bc0171559 0x41c0bb846f139a 0xfc6ef40379b6a) (w 0xfe0f6800d005e 0x19ea028c00d0e01 0x4142388351066a 0x28dc60540638b96))) (q (q (w 0x1ee417b806308ea 0x14b43c885b10ed2 0x172c1688195001a 0x7b40088105020e) (w 0x1e4c56b874680c7 0x91c442824f0ec6 0x11cc0f384750676 0x1cc0da85d708de)) (q (w 0x36d408f82af1022 0xb440ca800d00c6 0x7b400881050b96 0x24c08f879080c7) (w 0x3403183dd17de 0x18e35681ed0022 0x220419f86b50305 0x1de10a8ba9043e)))))) (q (q (q (q (q (w 0x1cc03b847d1105 0x20c41be80e7101e 0x1de08289070f42 0x414595885d016d) (w 0x318c03b87688117 0x24c5f787910b62 0x22c41880e7101e 0x340318195120e)) (q (w 0x7b40088105020e 0x5dc2e2846e80ef 0x41403b8db51a9e 0x18c27c81ed0022) (w 0x22c41840638d5a 0x41c08282a71b6a 0x18c3864077801a 0x33c441b40638e0e))) (q (q (w 0xdf438c836f0b42 0x28c2e68777042a 0x1dcc3b085cb0efa 0x22e017800d15fe) (w 0xa9c2d08cf1162d 0x1a4c0a7836f10c2 0x128408a84130e32 0xbc00687730ec2)) (q (w 0x380c1b786e2811b 0x1ddc2eb877d07ea 0x2bfc0458783011a 0x18c01787610ee6) (w 0x7b40088105001a 0x302c44e86388117 0x1f6423a812d0472 0x6dc23881c70226)))) (q (q (q (w 0xa9c015880f0306 0x8f412887910ed2 0x16c4082800d0646 0x177c25a408d84b2) (w 0x1740a484410746 0x21fc27184e10ad2 0x6dc5f78d35034a 0x123401782a7141e)) (q (w 0x1ae434985d702da 0x203c2e680731a36 0x234353810510ba 0x3404582590022) (w 0x21fa02ec06303da 0x1740a7817b0cea 0x175c27c8e0f0a2a 0x1cc68d86b90b9a))) (q (q (w 0x964017885d101e 0x34045808d0d4e 0x1760f6801100c6 0x2460068e1f0ec5) (w 0x104c5d484a30e49 0x261c094809107ba 0x1f64440882f101e 0x2164327865500e6)) (q (w 0x6dc19d84030ffa 0x414153800b038e 0x23b204bc5cb0d4e 0x1d8c681809118e2) (w 0xd82048c00d005e 0x414073846f08ea 0x1a4c64989d68147 0xf740518d1b0ce6))))) (q (q (q (q (w 0x172c04b814f0122 0x25e12c8105001a 0x1d8a051cd1b0525 0x11bc209841712c2) (w 0x195423a883f105e 0x5ec641886d0c9e 0x964006802f115e 0xecc0518dfa814b)) (q (w 0x4a419d880f00e6 0x71c5f78de1036e 0x53c19f82a70016 0x1a9c02e8097014a) (w 0x4140458259011a 0x7b40068063005e 0x17638686ad0022 0x18e50785a11a35))) (q (q (w 0x1e3c5f785d50145 0x17602e87068117 0x10b448389050535 0x25e04f829a811b) (w 0x2c20b8d490581 0x25c051c105120e 0x12842098689107e 0x343b187710eca)) (q (w 0x104c3c340978362 0x378c340882f0146 0xb040568133115e 0x414006802f0016) (w 0xa3c17b88d48147 0xd7c3fd87110226 0x2346c380970146 0x4140ca800d0362)))) (q (q (q (w 0x236008805d03da 0x2341c8825f0d1d 0x4402e81ed020a 0xf2c2c98c9e811b) (w 0x2dd204bcdb50d1e 0x7fc60e408d811a 0x28e1aa80991c56 0x2346da83910ba2)) (q (w 0x4602e801103da 0x361c38883810e15 0x440ca86fd0ba2 0x46383870d00ba) (w 0x4202ec25901a1 0x35a046c7cd0006 0x57449b84eb066e 0x2960c784bd025a))) (q (q (w 0x21e2053c10104d1 0x16c10940af811a 0x1e401940b58fd6 0x1cc43b986e30efa) (w 0x2e42019c00d005e 0x1b843b5826500f2 0x3439787630eca 0x1b9456f878c80f3)) (q (w 0x1bbc4d48c36816f 0x2e617b86db0dd2 0x296439e82430c9d 0x2dc05c826515be) (w 0x14bc20b803300f2 0x361c4d28547018e 0x34241805b016a 0x2bc04680110ba2))))))) (q (q (q (q (q (q (w 0x2e63868b730067 0x2e43da803316e9 0x2c08083148067 0x63c133835704be) (w 0x2ee70086d68173 0x912033c54700cd 0x14c5e680bf003a 0x2641518193008e)) (q (w 0x3419384d6803b 0xd7c0054099805e 0x1c7403a8d50817f 0x26405f87951b2e) (w 0x1944322883f10ce 0x51415183210c9e 0x2e46c384d702f6 0xbc0068033015e))) (q (q (w 0x4404681ed0ba2 0x1c0c05a86e080eb 0x1dc46dc85b7134e 0x1d8c3b4876b0e2e) (w 0xbc00684d70eda 0x7629b801c8133 0x2694238881506a1 0x2d6241805b020a)) (q (w 0x16dc3c580bb1709 0x2d43818d971aa2 0x135c1668005003a 0x346c38099005e) (w 0x7b42e880330172 0x76008808d015e 0xa1c2db80bb0f15 0x1c343818d971aa2)))) (q (q (q (w 0x7403a808301f6 0x2e46c384d70132 0x2bc019800d005e 0x4404681ed0ba2) (w 0x20c401582a6803b 0x340828323038e 0x1742e887b280eb 0x16dc3bd8769113a)) (q (w 0x368c38187cd170a 0xbc0c98ca50576 0x7b4019801d003e 0x33c4500408d8022) (w 0x1dfc3b9877b0dc6 0x26601785a1001a 0x1da437083e1021d 0x27b2057c00d0ec6))) (q (q (w 0x2d45df84e9031e 0x414466847100b6 0x16c42db87030906 0x1d43e640b5801a) (w 0x2fec3d985d100eb 0x2bc03d80a50f42 0xf8400e802f0b42 0x2d43c5808d0dda)) (q (w 0x3400881ed0066 0x32140ee8698814b 0x347c5b383590032 0x193c3298881115a) (w 0x29444e8c8310fe 0x26401785a1003e 0x1e2c04686ed00f6 0x440f68033016a))))) (q (q (q (q (w 0x2d43da801d001a 0x6601981ed0022 0x5e401b80890495 0x361c10684f9059a) (w 0xbc652817b0b96 0x640088db5001a 0x1b8402c876a803b 0xde49382de8067)) (q (w 0x193c43f8645036e 0xbd4323811900f6 0x16639286ef0f46 0x1b6438f83e10445) (w 0x24402c805d05ea 0x143a02cc259003e 0x19742e282cb0b2e 0x9ec48d80250046))) (q (q (w 0x1640a7818f062a 0x440068879020a 0x1d7a011c01909f6 0x175c2e58755022a) (w 0x6d40f3824680b3 0x36d416682d10a6e 0x1b6a044c1ed0032 0x298c19d864f01a6)) (q (w 0x93c23683250ede 0x37b4078839b0e1e 0xbc2eb80890462 0x92c0398ddf001a) (w 0x16cc3818483059a 0x640f68db50022 0x298c16b86da8113 0x23c1cd824f0ede)))) (q (q (q (w 0xcec4b480f101fe 0x353c2a581770a2a 0x92c039808909f2 0xbc2d98703059a) (w 0x377c6da8011001a 0x115a044c01903da 0x3b45e984230b4a 0x16c36682cd134a)) (q (w 0x236652800d0906 0x34dc39b84610e25 0x614078807302c6 0x18640468703012e) (w 0x329400e83210c9e 0x17446ef800d005e 0x640448d8710f2 0x1ba200ec01103da))) (q (q (w 0x2366ef816b0cc2 0x1b5404686a50e6d 0xc8432786191102 0x13c403c82f7016e) (w 0x188c2a3862b018e 0x7c22c848300b6 0x17446ef84fb001a 0x640448d8710f2)) (q (w 0x1e600e801103da 0x6140108c4d0151 0x174400e8079012e 0x6400681ed0112) (w 0xd9c01e84e8803b 0x16cc28d40218906 0x352a01ec011005e 0x654641864f0c32)))))) (q (q (q (q (q (w 0x340178d8702f6 0x5ea03cc01d007a 0x21e2044c02f1b0e 0x43be408d807a) (w 0x1d843988b8d0eee 0x6006801f005e 0x1e60088ca500f1 0x96437e8c8b0219)) (q (w 0x1cca047c00d16c2 0x361c68b808f00e2 0x2340008259003e 0x6427d803d0ba2) (w 0x3400e807916c2 0xa8c03340018e1a 0x2c513813b1222 0x15bc2e684f900ee))) (q (q (w 0x3400f802f0bae 0x1c0c00884831476 0x7600080190b66 0x1c4438a818d0e99) (w 0xa1c65283ff020a 0xf62d98703003e 0x22b418182750f6d 0x191c02c865309f2)) (q (w 0x1d3436f871504ca 0x3400f802f0e9e 0x36d4408896880b3 0x840c78059020a) (w 0x64006801d007a 0x16cc38184830002 0x2444274401d8022 0x6a01ec193080a)))) (q (q (q (w 0x1f6444088ad04ea 0x1ec323864f0ca6 0x1d4436f871507c2 0x7c017874f0e9a) (w 0x26fc5674059801a 0x25a423882a70842 0x840c78059020a 0xbc2b7803d0b42)) (q (w 0x16cc3818483001a 0x7400c80010022 0x1d3c12c8e2880cf 0xf543e181050a2a) (w 0xffc1b384e903aa 0x400f802f0326 0x442d987030906 0x2ac5a54071803a))) (q (q (w 0x25a4387800901ce 0x840c78059020a 0x7403380710b42 0x16cc38184831476) (w 0x4400c800d005e 0xc438a401d8002 0x38ac3a8875501e6 0x514029871102f6)) (q (w 0x21e46c3811301be 0xbc14382a30126 0x2c42018c00d003e 0xf424384891222) (w 0x171c28a8a18807b 0x135c2d283d504b2 0xbc6c38cb109da 0x32940188193001a))))) (q (q (q (q (w 0x74000803d0ba2 0x1ef2029c0190022 0x22b4035805d0102 0x194c322883f10ce) (w 0x135c641864f0ca2 0x22424d84c309ea 0x121c24487031622 0xf42e880530906)) (q (w 0x7c0178ca50062 0x4400c84fb001a 0x21e2018c01d0002 0x380c3c14053803a) (w 0x1d843b986e30efa 0x1d8a02cc00d005e 0x1d7a019c00d0066 0x1d343a880f30176))) (q (q (w 0x3400f802f0e9e 0x36d41c880a280cf 0x19e2e88d8700ce 0x355c0d482f70bc9) (w 0x219c45680331c66 0x166c3fe86510ca6 0x14943ec88810b8e 0xf5424d8aed0aba)) (q (w 0x340c78cc309d2 0x19c2e88d8700b2 0x4400c8001003a 0x20438140718062) (w 0x6a402e802300d6 0x20fc43388ad0066 0x194c3ec86451102 0x244641864f0ca2)))) (q (q (q (w 0x361c02c807102f6 0xbc2d084fb003e 0x14c2e8806703da 0x40188019003a) (w 0x1e4c17b805c8047 0x3400f87630f1a 0x74401b803280b3 0x191444088ad0202)) (q (w 0x193c329800b0fb2 0xb3450e87fd05de 0xebc06b81130252 0x53c0c78aed03c2) (w 0x1aa01bc1ed001a 0xcc0d4805d0102 0x220441f8867115a 0x194432987d90c8a))) (q (q (w 0xdc0bd8c830c9e 0x1c0c0ca8d8700b2 0x120c2438489124a 0x14c2e880670046) (w 0x7c017801d0062 0x400c84fb0022 0xbc1d880018e1a 0x238c11b838e8023)) (q (w 0xa1c1518db50126 0x7609b80008033 0x5d401784430021 0xbc01d40118002) (w 0x32c2008c0110002 0x42a011c5a50b86 0x512018c427058a 0x5b40b8804d0576)))))))) (q (q (q (q (w 0x740118031050e 0x7c37d803d01c6 0x5d40088197129a 0x335456140238002) (w 0x3443854031999e 0x174426b86fd04b2 0x64018817b026e 0x2534386802309f6)) (q (w 0x5d4006802f007a 0x440cb801f0df6 0x742e840198002 0xbdc2a186008047) (w 0x65437e87110e16 0x168466183d51b0e 0x5d4386801d0172 0x437d8011032e))) (q (q (w 0x8c0178019003e 0x4470286fe8023 0x6000802f0032 0xfa008c20b0075) (w 0xe37b8b750006 0x21e46c38e070cd5 0x120c000800d0ba2 0x13e41b981b48033)) (q (w 0x353c1668db505a2 0x428f801f0df6 0x1946ae888e803b 0x67c00586070676) (w 0xb340da846d0dc6 0xf5420488a508aa 0x2f644db82d110aa 0x120c5258a31134a)))) (q (q (q (w 0xfc0f68c730072 0xbc00687730002 0x7e01786650006 0x32240b184cb0dc9) (w 0x25a423680f10676 0x21541ea840917fe 0x3401c8483134a 0xfc0f68c73003a)) (q (w 0x1ab400f80010006 0x222c60e81ec803f 0x4001803f003e 0xa541d840038dee) (w 0xbc00181751036 0x30841ef40038002 0x8e1058e04803f 0xc0f680a7003d))) (q (w 0x11c42e28812803f 0x79440b8815081a 0x20440da8b4b0482 0x241c1668127084a) (w 0x340828077015a 0x7b405382d1003a 0x7c0c580010162 0x7e00e87cd0006))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966266),(1,1523870),(6,1695930),(7,1843415),(8,72846082531393677063208993),(9,118210050646062),(11,18777536193268218797529601841205346335),(12,1035951623783268466),(13,6775072593529606585026371066912782),(14,127006076198958),(15,102265118416942),(16,72543851180098100101513331),(17,72846082387276283722973217),(19,1040455773166575663),(22,13893034119),(23,1581242),(26,64987068462619518303322247),(33,2398292919958622126094),(36,76171218934751248363184243),(37,8043618186284040855687),(40,1523790),(42,309519165923789312967666040849),(45,995415378846400626),(47,1941675),(48,7018293148323141635529339782684731),(49,8782877627634336339822916449722400),(52,72846267147485640744427635),(55,127008023109774),(58,69521278246027461586214959),(59,64986625817327890875703342),(62,70730683811605592153514131),(63,623994626103827574898491048051),(65,8486470661088258187378),(69,39881383643373515808757936123632017440),(78,113809051181102),(79,87420772081710),(83,6863013041571997048878),(85,7600707155339020124207),(86,716158662482157614),(88,132506251944093),(89,8523413676186322133038),(90,8486515686089415712871),(94,41875550215050154589748722952798625907),(95,7932816108708053467182),(98,76171219020335036056608910),(113,1761313),(116,7896138809286270738478),(123,1085494518957391919),(132,8892371098749065560178),(136,981902930159935603),(141,1135039611678564467),(142,874050957662197947152369704974),(155,942113),(160,1085466478122434606),(161,127008090284239),(165,126456723038272),(166,5111746643766496111482519551737903),(167,7600882804521855770671),(168,56826155070416369027793036),(170,8892172917275247042606),(173,9335137995814648029299),(178,15237492540627860709402),(180,132506655056079),(189,1135012671697158205),(190,309514329630111447007919161370),(195,15033958433),(202,1523776),(203,15033909281),(216,8486470648442263855218),(227,8043748798918967836787),(229,100616522227758),(237,1085495067303846033),(239,309517351501898090115840081937),(242,1085484072388894766),(246,1523894),(247,118207567437958),(248,8597025012095827361942),(249,557138307347426673832609693840),(254,102815948431406),(256,7084346956007787855919),(258,102815813951534),(259,8892154895729576493102),(264,1080969475564634159),(268,106390084321065885076414496),(275,132506654998701),(276,132503030800430),(277,64685206127272410330783790),(279,71333560175304735051579531),(286,569508639874070957905364803631),(291,96768433111086),(292,8486326530504804843567),(293,98967187734574),(296,569508639874070957905968783407),(301,69823804979453883109654575),(304,8892109857533675585582),(309,72846304045474638944796816),(311,97318121644078),(312,188590803732896361201441486919669678646815191053230112),(317,571993284664878967660584419375),(319,118208171581585),(321,579425459663930110096941596806),(332,72844680538322124657705006),(338,56826413423925238221193362),(339,6863013045421294633075),(341,41875428490876226608705872226968625199),(345,8486470650642897723439),(347,824246153520496785),(361,1085468126852767790),(365,4612208495362153349152),(366,11585037196439035723823),(369,67706930164301651246235694),(388,6899906541816393212058),(395,4746653366473757432139193024839814),(397,7362824205291480153206371719323709),(398,8486326530504804917295),(405,29319845682389375690997777),(406,1085462628623540270),(408,1053939631060500527),(417,842269897073451054),(418,932338592495321134),(434,1085494518219145330),(435,123709488234656),(437,8523238035799512604718),(440,4868308172533060758422320203554848),(442,1585386372356243488),(454,842267148361449518),(455,8633913987296629211182),(456,8523220008206661992494),(458,76171219006820939109875827),(467,121509928083591),(469,1085497266461089838),(472,123158188507169),(477,1418702606461001760),(478,932345738851205255),(498,1950094375933706257),(504,8523413695980551921847),(505,4169432579004432769056),(520,1008923428546789520),(521,12987016787981905813536),(581,123159866687693),(611,8117522252871595458717),(612,1035946126091075698),(626,69823509831548701609443443),(636,15705333875),(661,113809185431598),(663,8486475169637500330190),(668,8892371099300633378959),(670,132503030603822),(677,1040455772025577518),(687,34154552692529633180172302),(690,111234162421339913628229664),(708,16443531378),(720,1080969473349263407),(744,1925234),(757,29319808766378283138105373),(762,8486466158039661658246),(765,222652312666118),(771,76171219006802245734318260),(774,8486515702034012422344),(783,932347937941610635),(790,132505983885488),(801,86871082803233),(811,3547457),(813,1085491220020134095),(818,117660630016064),(831,8043753311868605218931),(851,8523233532200489115763),(854,1753203),(861,981902930294153331),(903,594279228978066643760893263987),(910,126458199769116),(922,117658348314654),(937,15436791990),(951,2398292919958622093326),(954,76171182108823694370996339),(968,126457662562382),(970,126458468679770),(993,1135034664279015539),(995,1085466478122434705),(998,15436791923),(1004,3383599),(1012,100617260703894),(1021,968374537145081902),(1022,1441214007527989280),(1028,981902925864427635),(1029,1008911880251637793),(1031,968374535870169230),(1036,1364608281359892494),(1037,105563720744993),(1046,8043748803866770071667),(1048,569518312461471699435135221875),(1055,3383643),(1059,34155069282436737415774239),(1060,9298240005718076661856),(1062,76171182108826443418501235),(1066,9298244507667900555379),(1067,569518312498392242719450267763),(1068,4169256920475211399182),(1080,102815008776326),(1084,1794162),(1086,842273747645841542),(1088,3383631),(1093,1085494518890209394),(1098,981904029939548275),(1100,109412398870107956041179215),(1104,14508844000472858901004302),(1106,972895731307700371),(1109,1103501769634365555),(1110,3481969),(1111,1135030266030686301),(1116,2398292928205429145614),(1137,100615985488010),(1155,8486470663288824971398),(1163,118211594215559),(1186,132506252378321),(1204,123709488251030),(1226,1085494518957400233),(1227,9298086840439994327101),(1232,8486466158589753508040),(1233,9003092098339768557768),(1234,123709823836368),(1236,190769629986848),(1238,12282396844),(1243,134156593717464),(1249,8486515702034146640072),(1251,69521536658088626178605256),(1252,132503232192657),(1259,827009236169709322316370542671),(1260,1842040971433844776),(1273,127008761258150),(1279,1581228),(1283,8486466158589753491595),(1287,87420973490319),(1288,3874275668825586860071),(1292,4169432579004432777248),(1304,132506252443808),(1309,1040450275608092807),(1312,127008023060630),(1314,132505379938449),(1330,842273746773524627),(1331,10403111055),(1336,842273747646120104),(1339,9298244509318174679241),(1341,544757697290793402271590924428),(1346,8486479672687237652682),(1350,96768432914478),(1355,9298244509318241714379),(1361,93469629595694),(1393,103916399558813),(1395,37782879876059936313434141),(1399,1013428677374443677),(1407,8855365002463449587776),(1414,111225787599529898595065903),(1415,94905289007702009469853725),(1421,1657454962584191024),(1422,972895730300936330),(1433,968376734960574611),(1434,1040455773166624934),(1437,968382784086392978),(1440,6936818045461833425043),(1445,824246153319137418),(1447,9298244509316563935374),(1448,132506655146150),(1449,911200040096166688525549699102),(1456,927828394320977935),(1460,7895918111459421577231),(1466,1884374),(1470,1884342),(1498,7932816108707785031814),(1499,1040455773300908239),(1502,12953419944),(1503,968383331963191431),(1508,127008760971369),(1527,1080987069696835665),(1530,9298212975317508284491),(1550,1499308),(1551,309519165923789313519502458912),(1555,12282331304),(1585,128658296430698),(1588,15436529779),(1590,1491059),(1593,1139543212379873463),(1597,1085495067438088337),(1602,197919140020263),(1606,37782879903088132489469969),(1615,8523413693231168536719),(1618,15100780689),(1641,97318390079534),(1643,131945757810735),(1645,96768164479022),(1647,132506654843053),(1648,8634058125027579117706),(1653,842268247806033966),(1655,23878683284360327426474001),(1660,8265136755452319170704),(1663,34155733486838174628306976),(1664,309514329630133965006056054801),(1677,238048629882912),(1703,1044962122311065646),(1704,138553901891708),(1707,9298240005716868702286),(1717,9298212957725321977899),(1719,131956831314032),(1731,2072690),(1735,1532018),(1738,1884275),(1739,128658297241706),(1747,932332544376094859),(1750,716158662213771398),(1752,4564076983260720467581598351704078),(1754,127005875298350),(1759,8486484144393913065499),(1774,126458870521952),(1775,1499200),(1788,13577312604388730609711),(1799,7464550728467797728579036809797680),(1809,932332544376094855),(1810,968387730009702535),(1817,13577312604387119996975),(1823,1135039611745673331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x337c2088cf914f5 0xb3402281b5044e 0x4a452081c902e6 0x414005823d054e) (w 0x340a7800104fe 0x7b400080b10d5a 0x1d2018c01f0006 0x4041288173025a)) (q (w 0x7b40a780310d4e 0x7e001800d003e 0x1dc48380e705c5 0x29c006802f020a) (w 0xc00f81ed0f9a 0x6d44a281e48063 0x1dc24182cd114a 0xc0f682d10002))) (q (q (w 0x7600e80310f9a 0x2aa018c0e30f99 0x69413d81710012 0xce082800d005e) (w 0x31cc4b4848310a9 0x1fc16887c6806f 0x414166800d02b6 0x7b400085b30e06)) (q (w 0xca01cc0031b2a 0x1c0c0828039006e 0xc0f686a70b66 0x365400e801f0002) (w 0xcaa00fcd87003b 0x1dc4370837d0942 0x1eaa019c7650ed6 0x1e243d886eb03be)))) (q (q (q (w 0x2fd46b585ea806f 0x21e201cc72b0f4e 0x72c1c7403b803a 0x174400580bf013e) (w 0xf600e81ed0006 0x2b401e83910105 0x7b400e800d020a 0x98460e403f8006)) (q (w 0x36b2029c3911b6a 0x16600181ed0096 0xc0f6801d00a5 0x16dc38480538002) (w 0xca01fc03f0e06 0x1d9c3b18d8700b2 0xec0cb801d0ba2 0xc006803f029e))) (q (q (w 0xc74407405d83da 0x5f416e8113051e 0x1bbc374837d0776 0x19617b810519de) (w 0x7e43d18d010ddd 0xaac028806580ca 0x6540cb801d0ba2 0xec006801f00ba)) (q (w 0xfc0f6800304fe 0x742e8827f006e 0x7c02e8195032e 0xde001800d007e) (w 0x1e2c67782b70dd9 0x35442db81f905ee 0x174401b87031b2e 0x1740ca8197003a))))) (q (q (q (q (w 0x3401f814f003e 0xd201bc1ed0006 0x4a4005834d03a2 0x3bc263815902ce) (w 0x80411282270822 0x41402d836503d6 0xb3400f802f0c0e 0xdc02c8001003a)) (q (w 0xc006803f029e 0x89a01ac03b03da 0x29dc60e848b081a 0xd41358589136e) (w 0x53c00f803700b2 0x1744006802f007e 0x400e81ed0006 0xb4c0da40358076))) (q (q (w 0x6c401e4037865a 0xf60f6801d0006 0x1e2c3b489a900c1 0x3401e87030b6e) (w 0x5ec4578195032e 0xdc0178035003e 0x742e8803b059a 0x14c000800303da)) (q (w 0x11c0f780c0806f 0x2724522800b101e 0xcc01ec04b141e 0x53416681970ec6) (w 0x174401a803b003e 0x740d8800d0992 0xdc0f68003020a 0xeec58740338002)))) (q (q (q (w 0x1c6c3c987870f1a 0xe401e8064807f 0x13240d88033007e 0xb340ca8197020a) (w 0x7c0068037029a 0xc2e880350076 0xce000801d03da 0x16dc3c58ae70ed1)) (q (w 0x1e546cb8d510e3a 0x174400680330e06 0xec01a801f003a 0xe43c94033806e) (w 0x53401982710ee2 0xec01a801f006e 0x340178197032a 0xce000801d0ba2))) (q (q (w 0x1e2c6df84a902c9 0x1e546cb871d0c9e 0x2c40bd8321016a 0x6400685d1005e) (w 0x1bf40198d870e22 0x740f68879032a 0x8a00cc0030002 0x2c40ca801902ea)) (q (w 0x42400180010066 0x740f682cd05a2 0x1c8a00cc0330002 0x1e2c3d087b315ce) (w 0x3438886fd016a 0x7400c81ed0ba2 0xcc058803b003e 0x26b2001c0010006)))))) (q (q (q (q (q (w 0xcc16680031116 0x6000801d03da 0x173c000400385b2 0x662ec8000801b) (w 0x200ec2e90001 0x4e4000401f827a 0xbe09580008047 0x2019c1350001)) (q (w 0xbb40004035825e 0xe00181fa806f 0x201cc5db0001 0x7f4000403b9b1e) (w 0xfe1028000807b 0x2023c3070001 0xb94000404b853a 0x14e101800080a3))) (q (q (w 0x202cc30b0001 0x2cec000405b90e2 0x186152800080bb 0x2032ca650001) (w 0x29c400040679666 0x1c6184800080d7 0x203acceb0001 0xacc000407795c6)) (q (w 0x1ee5a0800080f3 0x2040c2990001 0xd0c0004083845e 0x2360f880008113) (w 0x2047c1550001 0xe34000409186d6 0x4e00980008127 0x204bc61f0001)))) (q (q (q (w 0x225448b400190fa 0x202466d802b163a 0x8a40354099800e 0x23c00287fb0132) (w 0x3a41588036811f 0x6d4141806b007e 0xb4168852b00ea 0x1d62958074807f)) (q (w 0x1d4376826500a9 0x1ee43bd82cd036a 0xb3c2d88c630f42 0x1c34006801905a2) (w 0x38c01f880a80ab 0x17c546403f859e 0x17e29e852b0756 0x6d419b83ed03c9))) (q (q (w 0x81a03ac2cd0092 0x2c049809d05a2 0xb4401e8c268127 0x1d40168092807b) (w 0x3416880550f9a 0xe45be8019007e 0x1614247403f9bba 0xc6c3448899107e)) (q (w 0xdf42508c1f0826 0x318c3d087b90ef6 0x1c3400685b10f22 0x6401f8039059e) (w 0x18b41db405596fa 0x6d4200855700da 0xe6400582cd0092 0x3234376853d0112))))) (q (q (q (q (w 0x23c39d87a10f72 0x1f342d8879118c6 0xb4401c8055001a 0x377401f8b7d0032) (w 0x2dd2018c03b0062 0xc6018803f8026 0x4202ac70f08dd 0x11c030401182ea)) (q (w 0x1aec42b852e808f 0x18422489a280c3 0x18624186bb0a5e 0xcd43e183690cfd) (w 0x120c030860d134a 0x26841d3839680c3 0xfdc71f865b062e 0xc4007875280db))) (q (q (w 0xb1c1e3824a80eb 0x26942d6896908da 0x268c42687751156 0xec24180bd0222) (w 0xe40188b75001a 0x7cc1b3409380ea 0xfdc16784830222 0xec018806900be)) (q (w 0x171454b405f80ea 0x341fb806d150a 0x1d401d803100d2 0x2745a7822a80d3) (w 0xfdc006805f00d2 0x6403a80310126 0x9bc669806a80bf 0x91c0e5800080d3)))) (q (q (q (w 0x1f32034c0690112 0x18601c800d00c2 0x1ae02f80310076 0x67a036c03d00e9) (w 0x1834518840900ee 0xb3c241811b138e 0x34168803b00be 0x1b401b80750062)) (q (w 0x22601d87cd00d6 0x1b404482c30101 0x172040c07500d6 0x270c1a880e7058e) (w 0x1cc55140898236 0x1cec3d080891b62 0x318c3c88483011e 0xe402f87cd0b62))) (q (q (w 0x4401d806d001a 0x64040811300d6 0xfc03a82cf0062 0xc603786ac8023) (w 0x68a01fcc6d0075 0x8940a8834f00aa 0x2340348051068a 0x2cc16780910596)) (q (w 0xe42e289f30a96 0x91c00c84f91a9e 0x36d4166803d0076 0xda028c03f0022) (w 0xb4402882c500ee 0x2fba028c03f007a 0x67c1a78a190042 0x2441658069068a))))))) (q (q (q (q (q (q (w 0x22b45a9876f01e2 0x14440d83250ca6 0x152c6a789f30a2a 0xec00c84f90166) (w 0x1cc6ef82cf001a 0x92c01e8247049e 0x1c340088db5059a 0x202439a4021807e)) (q (w 0x14603980430016 0x1441d88ca50c85 0xb3c01d8039006a 0xf4123824f1bbe) (w 0x92c010804d0226 0x4401f8db5059a 0x24401c813e806b 0x84026803514ce))) (q (q (w 0xfc6da82cd0496 0xf412381410022 0xfc6da82d1059a 0x4c35640118022) (w 0x6a008c03b0022 0x193c28a87d91102 0x4e12c87fd07e6 0x18cc0e181a70005)) (q (w 0x10c02085fb0c5e 0xe12c884710b2 0x22e200dcddf18d9 0x8607f8065036e) (w 0xa01ac0850abd 0x10c45c80cb002a 0x1dda001c259010a 0x11d408e82190072)))) (q (q (q (w 0x1de457f8543002e 0x13ec16787830efa 0x4a00ac459010a 0xb6a009c08507ba) (w 0x7742ce869d13b2 0xf6442c8a11190a 0x1ae47198df907b6 0x4c42487b11a36)) (q (w 0x21427d801504b2 0x12ac2f040138d5a 0x21641f18a110b3a 0x1b4c7078e330aca) (w 0x5668d86930d72 0x4463680130e01 0x52009c00d0032 0x16c43dc87a90a86))) (q (q (w 0x1e4412c808518c6 0x31b416780130296 0x1c3400680190022 0x45c577872a8027) (w 0x1e9c1df8db107aa 0x346c339803917ea 0x5600880850f7a 0x2692001c0030069)) (q (w 0x37e41ea85150f86 0xc2a18017961a 0x120c00a8d1b0d72 0xae4013801104b2) (w 0xe00884fb09f2 0x1a742ce89d90bc5 0xf6464281dd1422 0x2c3442c8df907b6))))) (q (q (q (q (w 0xc3cc879d0a86 0x16cc68d86b90da6 0x13ec042801b04b2 0x31b400c8013001a) (w 0x120c00b40038022 0x1b946528996802b 0x1ae432b83e50642 0x355c2d98785002a)) (q (w 0xc3c987730f1a 0x6400882cf001a 0x4c0308c6d0026 0x2062001c6f70e1a) (w 0x2d8401b82390226 0x1fc127827d0436 0x6d466f82c70586 0xb441ca81b7059a))) (q (q (w 0x6427c800d16a2 0x3654008800318da 0x2edc0a140038dee 0xb3c332877b0027) (w 0x3c445040158b62 0x2cd401081b709ca 0x37e200bc01107e2 0x21642a181b71792)) (q (w 0x1ae400b879d0f32 0x16cc00882591a36 0x5e00684f9002a 0x16cc00b80130f35) (w 0x1cc018401389f2 0xb0c01b40138026 0xc00c8012802f 0x31ec373401398da)))) (q (q (q (w 0x2da200dc24f04ae 0x6c45c8073018a 0x147c5a88169036e 0x16cc008800d0026) (w 0xc00c84f9002a 0x4dc37b8d9518da 0x4e1a681c68007 0xc00880ab1769)) (q (w 0x6e66b8d1a802b 0xcec0418b1b0115 0x1c40da805d00b2 0x16845f786b9034a) (w 0x13c022801b0422 0x377c13d800b010e 0x1c0c1688105101e 0x21646ef401b8b66))) (q (q (w 0x1945a581b700e6 0x6c004870d01f6 0x28ec27c8c9e8037 0x9428885c50032) (w 0x6c00281d11696 0x6e63680030022 0x19cc349837513ad 0x1e4082880f00c6)) (q (w 0x35bc3bd87a907ba 0x16c400d87910f9a 0x6e63680030022 0x19943cb83710f09) (w 0x238c00580110026 0x1ea2010c5b30006 0x1e446b7877b19fe 0xcc45785b10042)))))) (q (q (q (q (q (w 0x6c011801f005e 0xc008800d18da 0x6401c8ce08037 0x9e081882c8043) (w 0x2c03c801900f9 0xb400881051b4e 0x31b400d80030d5a 0x6c636802d00b6)) (q (w 0x4200dc1870006 0x6427c8c6901ee 0x2efc0e3402d8036 0xbe01c80070206) (w 0x13c0d28077002d 0x2c50782d116a2 0x4140b6880f1062 0x147c0ed81b4802f))) (q (q (w 0xb3402480ab0fd2 0x5c004804b00f2 0x203c082801b0022 0xe400684f90006) (w 0x1f3200bc02d0032 0x34018c4f9072a 0x5e00b801b0032 0x5cc01281c70061)) (q (w 0x3400b80070202 0xc01680190072 0x96c63440078036 0x13e40038011002f) (w 0x82012c6ad0032 0x140508e230052 0x160038003004a 0x2d42010c8e30005)))) (q (q (q (w 0x1640d24025858e 0xb441fd8037036a 0x17d45038057059a 0x341628025169e) (w 0x41401080970136 0x6427c801b0006 0x1ea006c005000e 0x14e40d2833100ee)) (q (w 0x254124800b132a 0x369c0b9816d0002 0x4400c84f9001a 0x1c002801b0006) (w 0xc0038005077a 0xcc00f80128003 0x7416540058206 0x2c00f81c70056))) (q (q (w 0xc08280330046 0x31a2000c02d0002 0x43564005800a 0x644507816e8003) (w 0x2e02989fe800f 0x2ef416781b3008d 0x1c00a82d50016 0x2aa003c0010006)) (q (w 0x3f403381730322 0xc00880070012 0xa003c6ad0002 0x1e3568007005e) (w 0x12004c00300b6 0xc0038001059e 0x5a002c6ad0012 0x44712801909f2))))) (q (w 0x1400082cf0006 0x7c013805a8003 0x1ab400280030002 0x1d86ad001e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h59 h61 h76 h92 h95 h111 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1053,Z2053,Z3335⟩,⟨Z317,Z1226,Z2254,Z3739⟩,⟨Z555,Z1515,(R u59 Z2603 59),(R (R Z3928 u12 12) u76 76)⟩,⟨Z787,(R Z1874 u33 33),(R u59 Z2916 59),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),Z2091,Z3467⟩,⟨Z344,Z1277,Z2332,Z3803⟩,⟨Z633,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2679,Z3952⟩,⟨(R Z826 u76 76),(R u34 Z1917 34),(R (R Z2989 u50 50) u60 60),Z4127⟩⟩,⟨⟨(R u1 Z211 1),Z1161,(R u34 Z2128 34),Z3560⟩,⟨Z402,(R u59 Z1361 59),Z2364,Z3854⟩,⟨Z667,Z1777,Z2753,Z3980⟩,⟨Z936,(R (R Z1983 u47 47) u55 55),(R u124 (R u92 Z3112 92) 124),Z936⟩⟩,⟨⟨Z276,Z1200,(R u59 Z2186 59),Z3639⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3902⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1814 34),(R Z2805 u114 114),Z4050⟩,⟨(R u18 Z986 18),Z2021,(R (R Z3198 u61 61) u64 64),(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1071 u81 81),Z2057,Z3351⟩,⟨Z329,Z1232,(R u124 Z2266 124),Z3758⟩,⟨(R Z559 u76 76),Z1532,Z2636,(R (R Z3934 u12 12) u76 76)⟩,⟨Z797,Z1881,(R u125 Z2943 125),Z4105⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),Z2097,Z3496⟩,⟨Z348,(R u18 Z1293 18),Z2339,Z3813⟩,⟨Z646,(R u92 Z1644 92),(R u124 Z2690 124),Z3958⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),(R u124 Z3003 124),Z4135⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3595⟩,⟨Z406,Z1381,Z2370,Z3873⟩,⟨Z671,Z1790,(R Z2776 u50 50),Z4030⟩,⟨Z952,Z1997,(R u127 (R u125 Z3151 125) 127),Z952⟩⟩,⟨⟨Z283,Z1211,Z2205,Z3663⟩,⟨(R u65 Z452 65),(R u125 Z1492 125),(R (R Z2484 u111 111) u128 128),Z3908⟩,⟨Z755,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z4059⟩,⟨(R u82 Z1000 82),Z2031,(R u125 Z3208 125),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),Z2061,Z3399⟩,⟨Z333,Z1236,(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨(R Z563 u76 76),Z1546,(R (R Z2645 u119 119) u123 123),(R (R Z3939 u12 12) u76 76)⟩,⟨Z811,Z1894,(R u125 Z2955 125),Z4111⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1129,Z2106,Z3519⟩,⟨Z378,(R u92 (R u82 Z1325 82) 92),Z2345,Z3827⟩,⟨Z651,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2710,Z3966⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 (R u59 Z3029 59) 63),Z4140⟩⟩,⟨⟨(R u65 Z233 65),Z1184,(R u98 Z2160 98),Z3615⟩,⟨(R u1 Z423 1),(R u124 (R u92 Z1429 92) 124),Z2376,Z3878⟩,⟨Z718,(R Z1795 u97 97),Z2783,Z4038⟩,⟨Z963,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3161 125) 127),Z963⟩⟩,⟨⟨(R Z295 u66 66),Z1215,(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨Z512,Z1501,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3914⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),Z2904,Z4064⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2042,(R Z3229 u128 128),(R u92 (R u82 Z1011 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1095 18),Z2065,Z3460⟩,⟨Z340,Z1262,(R Z2324 u111 111),Z3793⟩,⟨Z628,Z1606,Z2654,Z3946⟩,⟨Z818,(R Z1904 u97 97),(R Z2962 u123 123),Z4119⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),Z3540⟩,⟨Z395,Z1341,Z2357,Z3832⟩,⟨Z658,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3972⟩,⟨Z922,Z1958,(R u63 (R u59 Z3036 59) 63),Z4157⟩⟩,⟨⟨Z244,Z1191,Z2170,Z3620⟩,⟨(R u65 Z437 65),Z1447,Z2435,Z3896⟩,⟨Z722,(R u34 Z1802 34),(R Z2800 u114 114),Z4044⟩,⟨(R u18 Z971 18),Z2014,(R u127 (R u125 Z3165 125) 127),(R u18 Z971 18)⟩⟩,⟨⟨Z309,Z1222,Z2228,Z3726⟩,⟨(R Z536 u12 12),Z1507,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3922 u12 12) u76 76)⟩,⟨Z780,Z1852,(R (R Z2910 u119 119) u128 128),Z4070⟩,⟨Z1038,Z2046,Z3323,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1057,Z2054,Z3337⟩,⟨Z318,Z1227,(R u124 Z2255 124),Z3741⟩,⟨Z556,Z1516,(R u59 Z2614 59),(R (R Z3929 u12 12) u76 76)⟩,⟨Z791,(R Z1875 u33 33),Z2922,Z4078⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1113 82),Z2093,Z3488⟩,⟨Z345,(R Z1282 u81 81),Z2333,Z3806⟩,⟨Z634,(R (R Z1630 u31 31) u64 64),Z2680,Z3955⟩,⟨(R Z828 u76 76),(R u34 Z1922 34),(R u124 Z2992 124),Z4128⟩⟩,⟨⟨(R u1 Z212 1),Z1167,(R u34 Z2131 34),Z3561⟩,⟨Z403,(R u92 Z1369 92),Z2367,Z3857⟩,⟨Z668,Z1778,Z2755,Z4019⟩,⟨(R Z941 u17 17),(R (R Z1984 u47 47) u55 55),(R u124 (R u92 Z3113 92) 124),(R Z941 u17 17)⟩⟩,⟨⟨Z277,Z1201,(R Z2192 u47 47),Z3641⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3903⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1815 34),Z2859,Z4053⟩,⟨(R u82 Z997 82),Z2025,(R (R Z3199 u61 61) u64 64),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1072 u81 81),Z2058,Z3372⟩,⟨Z330,Z1233,(R Z2271 u76 76),Z3759⟩,⟨(R Z560 u76 76),Z1534,(R (R Z2641 u119 119) u123 123),(R (R Z3935 u12 12) u76 76)⟩,⟨Z805,Z1882,(R u125 Z2944 125),Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2100,Z3498⟩,⟨Z349,(R u18 Z1297 18),Z2341,Z3816⟩,⟨Z647,(R u92 Z1649 92),(R u124 Z2691 124),Z3960⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),(R u124 Z3004 124),Z4136⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3596⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2371,Z3874⟩,⟨Z695,Z1791,(R Z2778 u50 50),Z4033⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3152 125) 127),Z960⟩⟩,⟨⟨Z288,Z1212,Z2211,Z3680⟩,⟨Z455,(R u125 Z1493 125),(R (R Z2485 u111 111) u128 128),Z3909⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64),Z4060⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2039,(R u125 Z3209 125),(R u92 (R u82 Z1007 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1083 18),Z2062,Z3427⟩,⟨Z334,Z1247,(R (R Z2300 u47 47) u61 61),Z3764⟩,⟨Z618,Z1548,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z812,(R Z1899 u97 97),(R u125 Z2956 125),Z4113⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1132,(R Z2111 u97 97),Z3524⟩,⟨Z384,(R u92 (R u82 Z1328 82) 92),Z2348,Z3829⟩,⟨Z653,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R u63 (R u59 Z3030 59) 63),Z4153⟩⟩,⟨⟨(R u65 Z237 65),Z1187,(R u98 Z2161 98),Z3617⟩,⟨(R u1 Z424 1),(R u124 (R u92 Z1433 92) 124),Z2378,Z3879⟩,⟨Z719,(R Z1796 u97 97),Z2793,Z4039⟩,⟨(R Z964 u81 81),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3162 125) 127),(R Z964 u81 81)⟩⟩,⟨⟨Z300,Z1216,(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z524,Z1502,Z2525,Z3917⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z4067⟩,⟨Z1023,Z2043,Z3317,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1103 82),Z2076,Z3462⟩,⟨Z341,Z1265,Z2329,Z3799⟩,⟨Z630,Z1620,Z2666,Z3949⟩,⟨Z819,Z1905,Z2965,Z4120⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),(R Z2116 u97 97),Z3542⟩,⟨Z398,Z1355,Z2358,Z3848⟩,⟨Z659,Z1746,(R u125 Z2735 125),Z3975⟩,⟨Z924,Z1962,(R u63 (R u59 Z3037 59) 63),Z4158⟩⟩,⟨⟨Z247,Z1192,(R u59 Z2173 59),Z3632⟩,⟨(R u65 Z440 65),Z1455,Z2446,Z3897⟩,⟨Z723,(R u34 Z1810 34),(R Z2801 u114 114),Z4045⟩,⟨(R u18 Z973 18),Z2017,(R u127 (R u125 Z3166 125) 127),(R u18 Z973 18)⟩⟩,⟨⟨Z310,Z1223,(R (R Z2247 u12 12) u60 60),Z3733⟩,⟨Z550,Z1509,Z2594,(R (R Z3923 u12 12) u76 76)⟩,⟨Z781,Z1860,(R Z2911 u128 128),Z4073⟩,⟨(R Z1048 u17 17),Z2047,Z3325,(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,Z2055,Z3339⟩,⟨Z320,Z1228,(R u124 Z2257 124),Z3745⟩,⟨Z557,Z1519,Z2623,(R (R Z3930 u12 12) u76 76)⟩,⟨Z792,(R Z1877 u33 33),(R u59 Z2926 59),Z4103⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),Z2094,Z3489⟩,⟨Z346,(R Z1285 u81 81),Z2335,Z3808⟩,⟨Z639,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u124 Z2681 124),Z3956⟩,⟨(R Z829 u76 76),(R u98 Z1932 98),(R u124 Z2994 124),Z4129⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),(R u98 Z2145 98),Z3589⟩,⟨Z404,(R u92 Z1370 92),Z2368,Z3866⟩,⟨Z669,Z1780,Z2767,Z4022⟩,⟨Z948,Z1985,(R u124 (R u92 Z3117 92) 124),Z948⟩⟩,⟨⟨Z281,Z1202,Z2198,Z3651⟩,⟨(R u65 Z449 65),(R u125 Z1480 125),Z2476,Z3906⟩,⟨Z751,(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z4055⟩,⟨(R u92 (R u82 Z998 82) 92),Z2026,(R (R Z3200 u61 61) u64 64),(R u92 (R u82 Z998 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1074 u81 81),Z2059,Z3395⟩,⟨Z331,Z1234,Z2276,Z3761⟩,⟨(R Z561 u76 76),Z1538,(R (R Z2642 u119 119) u123 123),(R (R Z3936 u12 12) u76 76)⟩,⟨Z806,Z1892,Z2946,Z4109⟩⟩,⟨⟨Z139,(R u82 Z1121 82),Z2102,Z3500⟩,⟨Z353,(R u18 Z1306 18),Z2342,Z3823⟩,⟨Z648,(R (R Z1656 u95 95) u128 128),(R Z2696 u114 114),Z3964⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),(R u124 Z3007 124),Z4137⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3613⟩,⟨(R u1 Z420 1),(R u124 (R u92 Z1424 92) 124),Z2374,Z3875⟩,⟨Z701,Z1792,Z2781,Z4034⟩,⟨Z961,(R Z2006 u111 111),(R u127 (R u125 Z3153 125) 127),Z961⟩⟩,⟨⟨Z289,Z1213,(R (R Z2217 u111 111) u123 123),Z3682⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1494 u95 95),(R (R Z2486 u111 111) u128 128),Z3912⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1836 98),Z2897,Z4061⟩,⟨(R u82 Z1009 82),Z2040,(R u125 Z3211 125),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1087 18),Z2063,Z3445⟩,⟨Z335,Z1254,(R (R Z2302 u47 47) u61 61),Z3767⟩,⟨Z621,Z1549,Z2647,Z3944⟩,⟨Z813,(R Z1901 u97 97),(R u125 Z2957 125),Z4114⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1151 u31 31) u55 55),(R Z2112 u97 97),Z3536⟩,⟨Z387,(R u92 (R u82 Z1329 82) 92),Z2354,Z3830⟩,⟨Z656,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3970⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1950 98),(R u63 (R u59 Z3031 59) 63),Z4154⟩⟩,⟨⟨(R u65 Z238 65),Z1189,(R u98 Z2163 98),Z3618⟩,⟨(R u1 Z426 1),(R u124 (R u92 Z1438 92) 124),Z2379,Z3881⟩,⟨Z720,Z1799,Z2794,Z4040⟩,⟨(R Z966 u81 81),Z2011,(R u127 (R u125 Z3163 125) 127),(R Z966 u81 81)⟩⟩,⟨⟨Z307,Z1217,Z2223,Z3697⟩,⟨Z529,Z1503,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3918 u12 12) u76 76)⟩,⟨Z777,(R u98 Z1840 98),(R (R Z2907 u119 119) u128 128),Z4068⟩,⟨Z1025,Z2044,Z3318,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1107 82),Z2083,Z3464⟩,⟨Z342,Z1273,Z2330,Z3800⟩,⟨Z631,(R (R Z1627 u28 28) u31 31),(R (R Z2671 u50 50) u60 60),Z3950⟩,⟨Z823,(R u34 Z1911 34),Z2971,Z4123⟩⟩,⟨⟨(R u1 Z206 1),Z1156,(R u34 Z2119 34),Z3543⟩,⟨Z399,(R u59 Z1356 59),Z2359,Z3849⟩,⟨Z660,Z1765,Z2736,Z3976⟩,⟨Z934,(R (R Z1979 u47 47) u55 55),(R (R u59 Z3042 59) u60 60),Z4161⟩⟩,⟨⟨(R Z272 u2 2),Z1197,(R u59 Z2178 59),Z3633⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3900⟩,⟨Z724,(R u34 Z1811 34),(R Z2802 u114 114),Z4046⟩,⟨(R u18 Z974 18),Z2019,(R u125 Z3175 125),(R u18 Z974 18)⟩⟩,⟨⟨Z314,Z1224,Z2250,Z3735⟩,⟨Z551,Z1510,(R u59 Z2596 59),(R (R Z3924 u12 12) u76 76)⟩,⟨Z785,Z1866,Z2912,Z4074⟩,⟨Z1051,Z2051,Z3327,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1065,Z2056,Z3341⟩,⟨Z328,Z1229,(R u124 Z2261 124),Z3756⟩,⟨Z558,Z1528,Z2630,(R (R Z3931 u12 12) u76 76)⟩,⟨Z793,Z1880,(R u59 Z2928 59),Z4104⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),Z2096,Z3495⟩,⟨Z347,(R Z1286 u81 81),Z2337,Z3809⟩,⟨Z645,(R (R Z1632 u28 28) u64 64),(R u124 Z2682 124),Z3957⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),(R u124 Z2995 124),Z4132⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3591⟩,⟨Z405,(R u92 Z1375 92),Z2369,Z3868⟩,⟨Z670,Z1789,Z2768,Z4024⟩,⟨Z950,Z1991,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z950⟩⟩,⟨⟨Z282,Z1210,Z2200,Z3661⟩,⟨(R u65 Z450 65),(R u125 Z1491 125),(R (R Z2482 u111 111) u128 128),Z3907⟩,⟨Z752,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z4056⟩,⟨(R u82 Z999 82),Z2028,(R (R Z3201 u61 61) u64 64),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1075 u81 81),Z2060,Z3397⟩,⟨Z332,Z1235,(R (R Z2297 u47 47) u61 61),Z3762⟩,⟨(R Z562 u76 76),Z1540,(R Z2644 u123 123),(R (R Z3937 u12 12) u76 76)⟩,⟨Z807,Z1893,Z2948,Z4110⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1126,Z2103,Z3505⟩,⟨Z377,(R u92 (R u82 Z1316 82) 92),Z2343,Z3826⟩,⟨Z650,(R u34 Z1720 34),Z2700,Z3965⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R Z3016 u114 114),Z4138⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R u98 Z2158 98),Z3614⟩,⟨(R u1 Z421 1),(R u124 (R u92 Z1427 92) 124),Z2375,Z3877⟩,⟨Z711,(R Z1794 u97 97),Z2782,Z4035⟩,⟨Z962,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127),Z962⟩⟩,⟨⟨Z293,Z1214,(R (R Z2219 u111 111) u123 123),Z3684⟩,⟨(R (R Z509 u66 66) u76 76),Z1500,Z2488,Z3913⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1837 98),Z2898,Z4062⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2041,(R u125 Z3212 125),(R u92 (R u82 Z1010 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1094 18),Z2064,Z3458⟩,⟨Z336,(R Z1259 u17 17),(R u125 Z2308 125),Z3773⟩,⟨Z622,Z1550,Z2653,Z3945⟩,⟨Z817,(R Z1903 u97 97),Z2958,Z4115⟩⟩,⟨⟨Z194,(R (R Z1153 u31 31) u55 55),(R Z2114 u97 97),Z3538⟩,⟨Z388,(R u82 Z1331 82),Z2356,Z3831⟩,⟨Z657,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3971⟩,⟨Z917,Z1955,(R u63 (R u59 Z3035 59) 63),Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1190,Z2166,Z3619⟩,⟨(R u65 Z434 65),(R u92 (R Z1441 u76 76) 92),Z2380,(R (R Z3895 u12 12) u76 76)⟩,⟨Z721,(R u34 Z1801 34),Z2795,Z4041⟩,⟨(R Z967 u81 81),Z2013,(R u127 (R u125 Z3164 125) 127),(R Z967 u81 81)⟩⟩,⟨⟨Z308,Z1218,Z2224,Z3716⟩,⟨Z531,Z1504,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3919 u12 12) u76 76)⟩,⟨Z779,Z1850,(R (R Z2909 u119 119) u128 128),Z4069⟩,⟨Z1037,Z2045,Z3321,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1108 82),(R Z2088 u33 33),Z3465⟩,⟨Z343,Z1274,Z2331,Z3801⟩,⟨Z632,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u124 Z2678 124),Z3951⟩,⟨(R Z824 u76 76),(R u34 Z1916 34),Z2972,Z4124⟩⟩,⟨⟨(R u1 Z207 1),Z1158,(R u34 Z2125 34),Z3553⟩,⟨Z400,(R u59 Z1357 59),Z2362,Z3852⟩,⟨Z666,(R Z1770 u33 33),(R Z2749 u119 119),Z3977⟩,⟨Z935,(R (R Z1982 u47 47) u55 55),(R u124 Z3111 124),Z4164⟩⟩,⟨⟨Z275,Z1198,(R u59 Z2180 59),Z3635⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3901⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),(R Z2804 u114 114),Z4049⟩,⟨(R u18 Z983 18),Z2020,Z3197,(R u18 Z983 18)⟩⟩,⟨⟨Z315,Z1225,(R u124 Z2252 124),Z3738⟩,⟨Z554,Z1513,(R u59 Z2602 59),(R (R Z3925 u12 12) u76 76)⟩,⟨Z786,Z1872,(R u59 Z2915 59),Z4075⟩,⟨Z1052,Z2052,Z3328,Z1052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
