import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2547897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342574) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910169) (lf 129207314800843) (lf 16443662549)) (node (node (lf 87420906365063) (lf 14630559834) (lf 87420906365063) (lf 87420906365063)) (lf 837764100167843978) (lf 1089988771796639890) (lf 3440927)) (node (lf 118207768879251) (lf 31339772796951) (lf 122610379350227) (lf 3178857)) (node (lf 102815008776331) (lf 11658617006051033448476) (lf 1108012517094375590) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 133053121708086) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 14832771277) (lf 16577650871)) (node (node (lf 114910844559501) (lf 917605) (lf 114910844559501) (lf 114910844559501)) (lf 3154468879) (lf 16443482325) (lf 3309875)) (node (lf 7896026205551489900690) (lf 35737953558569) (lf 14832853205) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 129758144512170) (lf 100066161770526))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 88859811084653856798556166) (lf 8191291231262545068174) (lf 16376496348)) (node (lf 12013707411) (lf 63225610002451) (lf 9076798002144061472918) (lf 3522881)) (node (lf 101715631349897) (lf 101717107875993) (lf 53332555800609) (lf 9664225296)) (node (lf 88521357615247) (lf 127007083520135) (lf 843855) (lf 12215148598))) (node (node (node (lf 86321394720907) (lf 117661569302606) (lf 86321394720907) (lf 86321394720907)) (lf 12416524455) (lf 114912656949392) (lf 3514795)) (node (lf 954862087250813074) (lf 3557187605) (lf 119311441666201) (lf 3490135)) (node (lf 32437673615371) (lf 1531963) (lf 1941733) (lf 10200924184)) (node (lf 53328528793617) (lf 14564270279) (lf 134706483585203) (lf 917539)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 106113677893777) (lf 1053962173263995018) (lf 136905641074869)) (node (node (lf 113810124955783) (lf 136354072559706) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 7852433491) (lf 3178789)) (node (lf 100615582834823) (lf 1396146124410372118) (lf 120410684874907) (lf 3482023)) (node (lf 120409073868939) (lf 1441187618913386528) (lf 108807456308923179341512744) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 117660227125306) (lf 11208351879) (lf 11208351879)) (lf 1384611) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 7674638247921714299016) (lf 16644874360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1761367) (lf 3424567)) (node (lf 1253401) (lf 35737953542169) (lf 14832853149) (lf 3219847)) (node (lf 720662262378037388) (lf 1745101) (lf 15906726093) (lf 117658348077086))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 999912930287337614) (lf 16376496348)) (node (lf 12013756563) (lf 102816619602099) (lf 48934106603545) (lf 3260741)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 1585320401054597152) (lf 9664462864)) (node (lf 999887088878043286) (lf 127008023044231) (lf 7584161841) (lf 12886237248))) (node (node (node (lf 918828891648401546) (lf 126457662455886) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 63228026216531) (lf 3244303)) (node (lf 30238650343447) (lf 7852204085) (lf 1117012018962530504) (lf 3440987)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 7047274535) (lf 113259898847256)) (node (lf 53328528777241) (lf 15638077641) (lf 1108019665061036242) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 864779649745617040) (lf 6241787981) (lf 16712130791)) (node (node (lf 44533509398537) (lf 15704342624) (lf 44533509398537) (lf 44533509398537)) (lf 11611234445) (lf 7852433429) (lf 3326245)) (node (lf 118208171532435) (lf 135801968418983) (lf 990912328639266970) (lf 3506547)) (node (lf 8043618172539944263818) (lf 12953518240) (lf 1049465172316979368) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 5436465167) (lf 136905641238713)) (node (node (lf 1812111379) (lf 15704391786) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 1540278906820018198) (lf 3391803)) (node (lf 101715094462613) (lf 66524816023577) (lf 14967070935) (lf 85771570872336)) (node (lf 990878240020267148) (lf 1630279) (lf 1067481769849749676) (lf 126454441230366))) (node (node (node (lf 13624254603) (lf 133053792796736) (lf 13624254603) (lf 13624254603)) (lf 3825541159) (lf 62127843434513) (lf 3187075)) (node (lf 1220629) (lf 102816619585683) (lf 48934106505241) (lf 3211591)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 1053968771944571042) (lf 128652524994576)) (node (lf 1318945) (lf 1646665) (lf 1666395641519816786) (lf 14362632278))) (node (node (node (lf 43432789811215) (lf 119861129461846) (lf 43432789811215) (lf 43432789811215)) (lf 15637749897) (lf 118211795902611) (lf 3375385)) (node (lf 47830836371475) (lf 12416622771) (lf 1117012018828214424) (lf 3375457)) (node (lf 120407194837147) (lf 12550815898) (lf 135805324288199) (lf 15369175064)) (node (lf 35736342700049) (lf 1663051) (lf 1108019114164240562) (lf 548910)))) (node (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 14027432139) (lf 16577880279)) (node (node (lf 79724190736521) (lf 15435874405) (lf 79724190736521) (lf 79724190736521)) (lf 3288719403) (lf 14295916693) (lf 3457327)) (node (lf 118209782210711) (lf 1107986675685179542) (lf 53332555817037) (lf 3342709)) (node (lf 51129237069845) (lf 614467) (lf 130307900334251) (lf 136349911810076))) (node (node (node (lf 9740205152083657170950) (lf 133053390143546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1026919682631073954) (lf 122609573945543) (lf 1121531563521802424)) (node (node (lf 5570256915) (lf 16643981424) (lf 5570256915) (lf 5570256915)) (lf 105564995944616) (lf 135804116164759) (lf 3350935)) (node (lf 119309428007063) (lf 136901614297269) (lf 14967038111) (lf 9664053264)) (node (lf 1288047087694594062) (lf 127007486189767) (lf 925743) (lf 136350046027806))) (node (node (node (lf 11476885643) (lf 786499) (lf 11476885643) (lf 11476885643)) (lf 3825541129) (lf 53331750363153) (lf 3326211)) (node (lf 117108525670547) (lf 6863008549520194945170) (lf 66526963769369) (lf 3375437)) (node (lf 50029725442059) (lf 9150449853405433594008) (lf 860261) (lf 85772107743256)) (node (lf 18144022437905) (lf 5436416009) (lf 135806129692899) (lf 1876131))) (node (node (node (lf 43433863667727) (lf 14362214486) (lf 43433863667727) (lf 43433863667727)) (lf 90068884478223274941366282) (lf 133605361377491) (lf 3244315)) (node (lf 47832447049751) (lf 16443187381) (lf 1558296054712647754) (lf 3539297)) (node (lf 120407060603019) (lf 35738222026797) (lf 1108013067185963174) (lf 136349643374616)) (node (lf 88521357631641) (lf 120410416455883) (lf 13724918087123332661300) (lf 786478))))) (node (node (node (node (node (lf 1138823) (lf 917550) (lf 1138823) (lf 1138823)) (lf 106113677910161) (lf 120410416439435) (lf 16443662517)) (node (node (lf 113809185431687) (lf 126458467762266) (lf 113809185431687) (lf 113809185431687)) (lf 1053936882281627786) (lf 1089990970819895442) (lf 3473695)) (node (lf 87421443301511) (lf 1396146674501828646) (lf 121510733439179) (lf 3211625)) (node (lf 120407194820747) (lf 1581121) (lf 1908841) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 1859747) (lf 15906513101) (lf 9150697582724241866934)) (node (node (lf 114910844690577) (lf 1876080) (lf 114910844690577) (lf 114910844690577)) (lf 3154436111) (lf 14832803989) (lf 3326259)) (node (lf 7896026202252887867526) (lf 35737953558553) (lf 121510733455517) (lf 3506553)) (node (lf 121506840682651) (lf 1679561) (lf 129758144315562) (lf 102265185058846))) (node (node (node (lf 900812294115631238) (lf 119859653066816) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 936862535504150670) (lf 1999084)) (node (lf 10403111059) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 3547567)) (node (lf 119309428072601) (lf 136901614297257) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 122606352326811) (lf 127008023109831) (lf 843823) (lf 12482723875))) (node (node (node (lf 112710479093899) (lf 119860592590926) (lf 112710479093899) (lf 112710479093899)) (lf 11342766217) (lf 1728595) (lf 3547567)) (node (lf 954862087519248530) (lf 7852171315) (lf 136903762043033) (lf 3539287)) (node (lf 50029859659787) (lf 33539064487979) (lf 2007269) (lf 100065759117336)) (node (lf 53330676293663) (lf 15638012103) (lf 135805995344083) (lf 1335408)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 106113677861009) (lf 1679437) (lf 16443416757)) (node (node (lf 711647915559436422) (lf 827488) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288702989) (lf 5704933397) (lf 3195173)) (node (lf 118207768879239) (lf 101717107957911) (lf 999920078253867210) (lf 3359091)) (node (lf 6862900449933387776138) (lf 1441187618644951072) (lf 136904835915977) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 7674638256168252850316) (lf 128658296356966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 1540279456911474758) (lf 3506487)) (node (lf 48932092911641) (lf 66524816023605) (lf 14832803997) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1876173) (lf 15906726061) (lf 119857371365406))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 819747502366670982) (lf 1712209) (lf 2023647)) (node (lf 14161240211) (lf 100617462112403) (lf 53332287348809) (lf 3293509)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 1859683) (lf 9664503824)) (node (lf 999887088878043278) (lf 1035945575865450695) (lf 7583965233) (lf 13825064995))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 50033618214931) (lf 3457297)) (node (lf 47830836387863) (lf 4094074901) (lf 977398781112287384) (lf 3490139)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 6913024071) (lf 117657945423896)) (node (lf 35736342732817) (lf 15638143177) (lf 1108019665061036210) (lf 12214255662)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 864779649611399312) (lf 5436448781) (lf 16712130775)) (node (node (lf 82208726765350394861289480) (lf 917600) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906218155) (lf 14564368595) (lf 3162407)) (node (lf 118209782145171) (lf 1107986675685277862) (lf 999919527894007962) (lf 3539315)) (node (lf 8043618171440365453450) (lf 12953452704) (lf 1117020815994978472) (lf 128653330300956))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482925) (lf 5302214727) (lf 136904835801273)) (node (node (lf 3422724115) (lf 133056611369066) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 119311441748119) (lf 3506491)) (node (lf 119307280507029) (lf 66524279021593) (lf 14967070927) (lf 86871082516496)) (node (lf 990879889489035404) (lf 47834057990151) (lf 925803) (lf 128653464518686))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 62128917192781) (lf 3227907)) (node (lf 10182981059645553156114) (lf 133603213631667) (lf 66526426882073) (lf 3342663)) (node (lf 1269787) (lf 136901614182553) (lf 1089997568963535010) (lf 9664593936)) (node (lf 18144022470681) (lf 5436416071) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 43433863553039) (lf 14362083414) (lf 43433863553039) (lf 43433863553039)) (lf 1400875) (lf 133605361361107) (lf 3424537)) (node (lf 47832446984211) (lf 12148170901) (lf 1794139) (lf 3440993)) (node (lf 102814874558611) (lf 12550750362) (lf 135805190037703) (lf 126454038577176)) (node (lf 53328528744465) (lf 50033081294923) (lf 2007157) (lf 13825065006)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 811043) (lf 14832738507) (lf 16577880247)) (node (node (lf 97317584773263) (lf 15436914790) (lf 97317584773263) (lf 97317584773263)) (lf 3288719399) (lf 14832836821) (lf 3522863)) (node (lf 118209782145159) (lf 1107986125593821334) (lf 53332555816989) (lf 3252619)) (node (lf 51131384569883) (lf 680003) (lf 130307900137643) (lf 10603487262))) (node (node (node (lf 84122371432583) (lf 136351925076026) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 113813078204559) (lf 1121531562716496056)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 97318323159184) (lf 135804116066455) (lf 3375425)) (node (lf 101715094446217) (lf 106115288719529) (lf 14966972575) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 113812943986823) (lf 876647) (lf 376867))) (node (node (node (lf 13624369291) (lf 917571) (lf 13624369291) (lf 13624369291)) (lf 7046897705) (lf 62128917192721) (lf 3350935)) (node (lf 99516339658901) (lf 8929043885775664726162) (lf 136903762043093) (lf 3359063)) (node (lf 50031738724379) (lf 9150418326558640242840) (lf 958565) (lf 86871619387416)) (node (lf 35736342749209) (lf 5973286921) (lf 135806129692883) (lf 15435874339))) (node (node (node (lf 81605370723237347941498886) (lf 133055269191766) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 102815948431499) (lf 120410953375891) (lf 3391773)) (node (lf 47832446984199) (lf 16443154581) (lf 1558296054712647706) (lf 3162467)) (node (lf 120409073885339) (lf 35738222026781) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 88521357631633) (lf 129206509478091) (lf 16712114419) (lf 827438))))) (node (node (node (node (node (lf 1204359) (lf 16241279022) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 129206509461643) (lf 16712114389)) (node (node (lf 113810124972175) (lf 128657491050586) (lf 113810124972175) (lf 113810124972175)) (lf 1417261) (lf 1089990970954113170) (lf 3490079)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 121510733439131) (lf 3309929)) (node (lf 120409073901723) (lf 35738222010417) (lf 66528037642343) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 105565599039546) (lf 11208302727) (lf 11208302727)) (lf 827437) (lf 14027432077) (lf 2039929)) (node (node (lf 6493974569610265067656) (lf 16242221170) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11142049619144025096206) (lf 16443416725) (lf 3359031)) (node (lf 7896026205551489900678) (lf 66524816023607) (lf 14832853197) (lf 3539321)) (node (lf 121506572230805) (lf 1745097) (lf 129207784521898) (lf 105563719991326))) (node (node (node (lf 900812294652502150) (lf 12885688384) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 999913480378728590) (lf 1999068)) (node (lf 12013723795) (lf 92487031301390908245950482) (lf 1777753) (lf 3178821)) (node (lf 119309428007049) (lf 136901614297241) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 87421577519247) (lf 118211393151111) (lf 647215) (lf 12483584058))) (node (node (node (lf 95118293082253) (lf 13825212494) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 50033618231379) (lf 3178761)) (node (lf 1237015) (lf 4094107701) (lf 136903762026649) (lf 3359067)) (node (lf 50031738740763) (lf 33539064487963) (lf 1892455) (lf 102264782405656)) (node (lf 18143888220177) (lf 13490512009) (lf 135805995344051) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 725166411895472272) (lf 5436448843) (lf 9150688575524852891828)) (node (node (lf 927820697673220230) (lf 1876064) (lf 927820697673220230) (lf 927820697673220230)) (lf 4094009357) (lf 5973385237) (lf 3260709)) (node (lf 118209782161559) (lf 101717107859607) (lf 999920078253867162) (lf 3391859)) (node (lf 8043492070650799079562) (lf 106115221553312) (lf 136904835915945) (lf 10469769244))) (node (node (node (lf 11208417415) (lf 12483035194) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 5436465227) (lf 1693419987324829752)) (node (node (lf 7674638256168252850312) (lf 15435956326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 1540279456911474710) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 14832738461) (lf 3383707)) (node (lf 990879889489084564) (lf 1876181) (lf 130307900154029) (lf 10603986974))) (node (node (node (lf 9597722763) (lf 128655746220096) (lf 9597722763) (lf 9597722763)) (lf 1035920284480454790) (lf 62128917192783) (lf 2015454)) (node (lf 14161436819) (lf 102816485367955) (lf 66526963769431) (lf 3342661)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 106993846205060452603936802) (lf 15369109520)) (node (lf 999887088878010510) (lf 963883583378350214) (lf 1990771) (lf 13825761358))) (node (node (node (lf 17043571204107) (lf 13825343566) (lf 17043571204107) (lf 17043571204107)) (lf 12416524425) (lf 120410953392339) (lf 3178773)) (node (lf 47832447000599) (lf 7852236853) (lf 1117012018962530456) (lf 3539291)) (node (lf 87421711769739) (lf 102816351084699) (lf 6913024039) (lf 119856968712216)) (node (lf 53328528777233) (lf 15638012041) (lf 1108019665060905138) (lf 12482723886)))) (node (node (node (node (lf 2617319431) (lf 12214599734) (lf 2617319431) (lf 2617319431)) (lf 319523) (lf 6241755149) (lf 16712130743)) (node (node (lf 82209907429036952849072140) (lf 16241279072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686285) (lf 14832804051) (lf 3309863)) (node (lf 100615985488007) (lf 1107986675685277846) (lf 1810525) (lf 3277173)) (node (lf 8043618172539877081226) (lf 106115221553312) (lf 1925227) (lf 10469900316))) (node (node (node (lf 40133852274697) (lf 128655343566906) (lf 40133852274697) (lf 40133852274697)) (lf 1876141) (lf 5302214671) (lf 1121531563521933528)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 119311441649815) (lf 3522875)) (node (lf 119307817394327) (lf 106115288719541) (lf 14967070879) (lf 9663963152)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 925799) (lf 10604118046))) (node (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (lf 3288670217) (lf 53331750395921) (lf 3285391)) (node (lf 86321931657363) (lf 133602945163411) (lf 66526963769429) (lf 3162443)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 1089999767986790562) (lf 133050571571216)) (node (lf 35736342749213) (lf 5973352521) (lf 1666395641519685682) (lf 786467))) (node (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 32438747488267) (lf 120410819158163) (lf 3490073)) (node (lf 30238650327047) (lf 16443154611) (lf 51133398278171) (lf 3490145)) (node (lf 120407060603027) (lf 102816283967642) (lf 127008828350631) (lf 10201464856)) (node (lf 53330676293657) (lf 50033081278475) (lf 66528306159701) (lf 14362001454)))) (node (node (node (node (lf 4764917767) (lf 128655075131446) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 15906480331) (lf 16577781975)) (node (node (lf 114910844559503) (lf 15704342629) (lf 114910844559503) (lf 114910844559503)) (lf 3288719375) (lf 16443449557) (lf 3162419)) (node (lf 6715326495144419672198) (lf 1515577) (lf 53332555767837) (lf 3375481)) (node (lf 51131384569877) (lf 811075) (lf 129207851638955) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 12885450816) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 122609439662223) (lf 1121530463204868280)) (node (lf 10134659219) (lf 1466419) (lf 9076798002144061571270) (lf 3440961)) (node (lf 119307280490633) (lf 106115288719513) (lf 1004422578034032798) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 127008023060679) (lf 876623) (lf 1335342))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 7046766601) (lf 114912858316945) (lf 3449251)) (node (lf 117108525703317) (lf 8929061900174174208146) (lf 119311441764505) (lf 3408215)) (node (lf 32437673615379) (lf 9150449853405433495704) (lf 1876195) (lf 10200834072)) (node (lf 53328528793625) (lf 7047028745) (lf 135806129692851) (lf 15436374118))) (node (node (node (lf 87420906365067) (lf 136353804124246) (lf 87420906365067) (lf 87420906365067)) (lf 129205167038635) (lf 133605361344659) (lf 3359007)) (node (lf 87421443301523) (lf 1098979476296319124) (lf 1558296054712582170) (lf 3309923)) (node (lf 102815008776339) (lf 35738221977629) (lf 9076843046387410583718) (lf 10940022812)) (node (lf 106113677910173) (lf 113813212455051) (lf 136905641320661) (lf 1876014))))) (node (node (node (node (node (lf 1335431) (lf 16643981358) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 129207314768011) (lf 16712114357)) (node (node (lf 113810124955787) (lf 14630649946) (lf 113810124955787) (lf 113810124955787)) (lf 4094009387) (lf 6241820755) (lf 3522847)) (node (lf 118208171548823) (lf 1396146674501730326) (lf 121510733373595) (lf 3285391)) (node (lf 120409073868947) (lf 1441187618913452064) (lf 66528037642313) (lf 113260167282716))) (node (node (node (lf 10134610055) (lf 113262180548666) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370633250) (lf 15906611405) (lf 66528305946681)) (node (node (lf 7674566190327676371080) (lf 16643981413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3408183)) (node (lf 7896026205551422750854) (lf 66524279136281) (lf 121510733389981) (lf 3187075)) (node (lf 121506572181645) (lf 1876169) (lf 1941613) (lf 113260301500446))) (node (node (node (lf 1812062219) (lf 12885729344) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 999913480378695822) (lf 1933532)) (node (lf 14161207443) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3195205)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 7584161873) (lf 12885426211))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 63227757764691) (lf 3211529)) (node (lf 17044108140563) (lf 3825639445) (lf 136903761928345) (lf 3391835)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 7047274567) (lf 105563317338136)) (node (lf 35736342732825) (lf 14564335817) (lf 133605898215603) (lf 16643981347)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 864779649745649808) (lf 6241755211) (lf 16712130803)) (node (node (lf 927828394254614662) (lf 15435874400) (lf 927828394254614662) (lf 927828394254614662)) (lf 11879686315) (lf 6241820693) (lf 3309861)) (node (lf 100615985488019) (lf 100617327796375) (lf 999920078253801626) (lf 3424627)) (node (lf 8043618172539944263826) (lf 12953518256) (lf 136904835670185) (lf 15369207836))) (node (node (node (lf 13355901063) (lf 12483076154) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 5436465223) (lf 136905641238745)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 1540279456911376406) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 995415378645057692) (lf 83572547584016)) (node (lf 990879889489084556) (lf 125358554317000) (lf 15906480301) (lf 15369224222))) (node (node (node (lf 10403029131) (lf 12885819456) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 53331750412305) (lf 3162371)) (node (lf 7748434236364146507923) (lf 133603213615283) (lf 53332287348761) (lf 3162439)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 133606435250403) (lf 126453501706256)) (node (lf 999886538786652302) (lf 1035945575462789254) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 25840603766799) (lf 136353267253326) (lf 25840603766799) (lf 25840603766799)) (lf 15637881001) (lf 133605092925651) (lf 3277077)) (node (lf 30238650327059) (lf 7852171285) (lf 1117012018962432152) (lf 3318163)) (node (lf 102815008792731) (lf 12550815914) (lf 6912794663) (lf 10201333784)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 12885426222)))) (node (node (node (node (lf 4764803079) (lf 12214640694) (lf 4764803079) (lf 4764803079)) (lf 352291) (lf 100344827939109294114947084) (lf 16577880295)) (node (node (lf 82209907429036952849072136) (lf 16643981408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906250925) (lf 16443416787) (lf 3326251)) (node (lf 118208171532423) (lf 9076626847213796245654) (lf 53332555817045) (lf 3309941)) (node (lf 1286173) (lf 581699) (lf 130307900334283) (lf 133051376877596))) (node (node (node (lf 9740205152083120300038) (lf 12483166266) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876149) (lf 5302181903) (lf 1121531563521933496)) (node (node (lf 3422773267) (lf 16241279088) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 118211661586583) (lf 3309885)) (node (lf 119307280507017) (lf 101717107974297) (lf 14967038159) (lf 10939924496)) (node (lf 1288047087694594070) (lf 118211393167559) (lf 925775) (lf 133051511095326))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 62128917192777) (lf 3293443)) (node (lf 117108257235091) (lf 133603213598867) (lf 66526963769417) (lf 3342667)) (node (lf 50029859676187) (lf 9150449853405433594024) (lf 827491) (lf 136349106503696)) (node (lf 53328528793629) (lf 7047094345) (lf 1666395090623021106) (lf 1335392))) (node (node (node (lf 25840603750407) (lf 15369683030) (lf 25840603750407) (lf 25840603750407)) (lf 58827831894059) (lf 133604958691475) (lf 3522841)) (node (lf 47830836371463) (lf 12416622741) (lf 51133398212635) (lf 3514795)) (node (lf 102814874558603) (lf 35738222026805) (lf 1108013067185963206) (lf 133051108442136)) (node (lf 53330676293649) (lf 99740291179273090748661770) (lf 13724904574675183108148) (lf 14630469678)))) (node (node (node (node (lf 4765048839) (lf 12214730806) (lf 4765048839) (lf 4765048839)) (lf 1400995) (lf 13758980237) (lf 16577781943)) (node (node (lf 97316510998665) (lf 15705350250) (lf 97316510998665) (lf 97316510998665)) (lf 3154468903) (lf 14564368533) (lf 3277107)) (node (lf 7895918115861830975622) (lf 35737953558581) (lf 53332555702301) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 630857) (lf 129758144512202) (lf 10603577374))) (node (node (node (lf 92919001391241) (lf 113262583201856) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 999913480378728646) (lf 16443613405)) (node (lf 10403094675) (lf 63225878470707) (lf 9076798002144061571222) (lf 3506497)) (node (lf 119309428007061) (lf 136902151184567) (lf 53332555800657) (lf 105562780467216)) (node (lf 88521357615255) (lf 118210990497927) (lf 876591) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 11879653543) (lf 114912858284177) (lf 3482023)) (node (lf 954848893111279762) (lf 4094074931) (lf 136903762043081) (lf 3424599)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 1908965) (lf 10939990040)) (node (lf 35736342749201) (lf 14027399367) (lf 134706483716275) (lf 15704809578))) (node (node (node (lf 113809185431691) (lf 14630518874) (lf 113809185431691) (lf 113809185431691)) (lf 129205167022219) (lf 981902380739747986) (lf 3408159)) (node (lf 100615582834835) (lf 1499191) (lf 1558295504352788506) (lf 3342691)) (node (lf 120407194820755) (lf 35738221912093) (lf 1108013067185733798) (lf 10469359644)) (node (lf 88521357598865) (lf 129207314784459) (lf 136905641320629) (lf 15435874350))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabe15782b30fdd 0xabc39c82ad0e7d 0x16d42db8868855f 0x22fe2dc87fe917b) (w 0x1112460c3e7075d 0x22b2461c44907be 0x170c40148bf917e 0x22fe45f88c58b6a)) (q (w 0x1aec33ec72d0cf9 0x223c2c28896918f 0x232639686ba8b0b 0x22e444984d90ee9) (w 0x23360b281b69197 0x22243dc883b03c6 0x234602a808a919f 0x1112469c0c306e1))) (q (q (w 0x198c36048d588ba 0x1afa46bc38b0d83 0x2366342838b0cc2 0x1c7a46dc15306e1) (w 0x237e35e88dd8e42 0xeba470c54f0aed 0x19f438e48e389c2 0x239e39086f291cb)) (q (w 0x18ac2a4871f8e3e 0x23ae0f1854891d3 0x1c72476c67d0de1 0x1cb435748ef8e5a) (w 0x22b422d874e8d5f 0x1ed422d873291e3 0x1b2c377868e91e7 0x23de1d088f5844e)))) (q (q (q (w 0x142a477c8ef0d49 0xc7418a48f98802 0x23f6132859291f7 0x111a47fc4790a15) (w 0x10644604901804e 0xeba482c4471207 0x18aa483c45d08be 0x198c34349098e3e)) (q (w 0x242e169836e8d0f 0x1e52486c2ad0715 0x2446443890f8a36 0x244e1c585cb0a91) (w 0x245634c87090d05 0x233248bc3b10891 0xdec3ca491981f2 0x247607f83149237))) (q (q (w 0x73248fc0e50629 0x42c26049218206 0x16cc2dd88ac9247 0x249e0b281b8924b) (w 0x2414224492983c6 0x22b4122881e920b 0x78c0ef87489257 0x88416b800e925b)) (q (w 0x1a76393869c925f 0x1302498c3250605 0x6ea499c3df07ce 0xb6249ac1dd01d2) (w 0xa4c321493785e2 0x24ee35786ba9273 0x17b2481c4931205 0x231c0dd493d8bf6))))) (q (q (q (q (w 0xd1c11c493f8712 0x250e30e864c9283 0x7224a2c1070399 0x251e3cf87f5020e) (w 0x51a4a4c7d1001d 0x1bdc37a494b8682 0x151c4a6c6bf0deb 0x197632e86a8929f)) (q (w 0x23b42a346a9860e 0x1b9639686e492a3 0x198435949538de2 0x1ac639586b092ab) (w 0x255437549578cfe 0x1f263e4800e92ab 0x3a3ebc7d7001d 0xf0c21f47c58f8a))) (q (q (w 0x191c14b839292b3 0x25061a6894092b7 0x257629283f90a1d 0xe22471c4dd11c5) (w 0x197c34c495f929a 0x644004818e8cbf 0xebc3ec800e831f 0x1a6639686a48323)) (q (w 0x1f6618386a58d76 0x1aaa4b0c6210629 0x1a1418389638cc2 0x259e39086de92cb) (w 0x25ae25789698d02 0x1c744b6c72d0db5 0x25c632e868092df 0x3a4b9c0c3024d)))) (q (q (q (w 0x198c34d47c18f82 0x25d629283ae8d37 0x205440884cd1045 0x25e64b686f092ef) (w 0x1b6a330c6610d09 0xc9444b46859192 0x72a36dc815108a 0x195434f48c9810e)) (q (w 0x8e232ac68d058e 0xe823e8c8770fa2 0x8841b748778d8a 0x158c321497b843e) (w 0x25ec4a0897d8ac2 0x1ed42db87a69283 0x89c32d869092f7 0xe8417388f48cb7))) (q (q (w 0x1a4630d864c85cf 0x72247ac4030a1d 0x26060be897f81fa 0xdba4c1c5fb0c71) (w 0xdba4c2c38f051e 0xc6a4c3c37100b2 0x17aa4c4c21d0442 0x153c2d0498b8bf6)) (q (w 0x26360bf81c88b43 0x1b744c7c72b0dcd 0x22a4c9c4fb1323 0x111c21f899580ae) (w 0x26664b581ba932f 0x1eca4cdc4030a15 0x1e424cec7b50b66 0x20e23c8c83306f6)))))) (q (q (q (q (q (w 0x20fa3cbc79706f6 0x6ea419c7ef0b8a 0x1ef4007483991b2 0x18844c4800e933f) (w 0x128c0d280e29313 0x1f3400741a5817e 0xbce17980e28f9b 0x26863c6815710fd)) (q (w 0x268e2ae85630bd1 0x269626e8471097d 0x22c2126c21d0499 0x18da4d3c5bb0b6a) (w 0xc524d4c55f0ac6 0x11824d5c0ff05a2 0x111c22483e70832 0x22c42df8802935b))) (q (q (w 0x16e42d98800935f 0x133440349af935e 0x16fc44849b18fea 0x11824dac7f91367) (w 0x111a4dbc3a50752 0x8c41ac49b9878e 0x8cc1ad435986ba 0xaac1c5435d845e)) (q (w 0x1c3e390870e9377 0x722385c72d0e15 0x26f6083872d83f2 0x1c344dfc72b0d4d) (w 0x270e13783ee9383 0x271608b8111001d 0xdc24e3c44b088d 0x1c9c32749c985e2)))) (q (q (q (w 0x89c00086891397 0x17d62fa862a939b 0x1c324e7c4d90c55 0x127c071470d8e56) (w 0x19443278000893f 0x19461ef83ce8c9f 0x192c0b881fd0395 0x274e017844693a3)) (q (w 0x18b24eac17f0fad 0x11124ebc30711de 0x1de2328c4490ca2 0xda24ecc323064a) (w 0xc943f749db9276 0xafc1b549dd8fd6 0x198e33186b493bf 0x154a35ac327139d))) (q (q (w 0x7324e7c2230aba 0x16c2d249e18112 0x8043b749e380b2 0x225c17f86db064e) (w 0x279e200844893cb 0x27a602a80570b49 0x14ba4f5c3250715 0x17cc32249ed8942)) (q (w 0x205430a889693df 0x1844307855293e3 0x186c30f855293e7 0x25d629089748aa7) (w 0x127430649f58a16 0x27e617a864493ef 0xd9a4fdc51513dd 0x125c24049fd857e))))) (q (q (q (q (w 0x28060c2837493ff 0x267a36ac7270da9 0x2244904a038112 0x160c31649218c96) (w 0x281e2c1857a940b 0x1d4a504c6050c89 0x28364018a0b8556 0xabc5064a0f855a)) (q (w 0x28461938852941b 0x284e044802d039d 0x112250ac4790a25 0xc42614a178786) (w 0x126c1d74a19805a 0x240e48184c09437 0x1b9a50ec3c50985 0x8bc1af49bf937e))) (q (q (w 0x28860448448943f 0x1642511c4d30c55 0x289631a863904de 0xc6c18a82610499) (w 0x1d7e3af800e944f 0xe8400089cb0d89 0x8a6114800e8d8b 0xe4c1c8826706b5)) (q (w 0x28a603e81ca9397 0x1542515c2d30635 0x257c2a245518aba 0x28b622d854892bf) (w 0x12fa517c05b0891 0x248a518c4790c32 0x12842f4492391c6 0x260e30789829467)))) (q (q (q (w 0x18e251ac401087d 0x1cea51bc63504de 0x89a51cc7eb00de 0x23b42a246558caa) (w 0x145451ec1b71477 0x14c450a850b02a6 0x3ac0db4a3f88f2 0x290e16985f09483)) (q (w 0x1b12522c72b0cfd 0x15fa1f9c3f307ea 0x6ea1fac3e907be 0x1832523c30512e2) (w 0xdc2524c2f50bc2 0x25e42a44a4b830a 0xe42527c4af149b 0x29143734a51840e))) (q (q (w 0x11ac23286c48dcf 0x294e3088636948b 0x152252ac2f506dd 0x29660dc8a5791da) (w 0x6da52dc071089e 0x133c4b54a5d82aa 0x130a52fca4101d6 0x1112530c5370786)) (q (w 0x1512531c05b00a6 0x1b5a532c4fb12a6 0x41fb86590d72 0x29a62d4859e94cf) (w 0x200a535c1710395 0x258c3704a6d8b6e 0x1fb2537c30512c7 0x25c41824a7186e2))))))) (q (q (q (q (q (q (w 0x151253ac1b714e7 0x6ea36fc6df11ce 0x29de25688e792d2 0x6da52bca57036d) (w 0x29e607c896b92d6 0x7a43cf816d0efd 0x18042f44a7b83ba 0xcf41c84a7d8a9e)) (q (w 0x2a060ee876094ff 0x90c541c3410631 0x2a1e28a8644950b 0x51a366c6cd0741) (w 0x183c3264a898076 0x2a360e881c89517 0x1ab2370c6f70dc1 0xbc25f46ad8d86))) (q (q (w 0x112c21f4a8f897a 0xac21f4a918762 0x840a44a93888a 0x29f2010c103039a) (w 0x1e7a53ec8bf0c2e 0x6e254ac739010a 0x110a54bc54711da 0x93254cc537079e)) (q (w 0x2a6e1898315005a 0x29f454ec5a9075d 0x7843cf4a9f8ffa 0x3e40db4aa18e72) (w 0x2a961c987ee9547 0x1c5a553c1d103c6 0xe842fb86cb0dde 0x1bcc4b384ac9553)))) (q (q (q (w 0x15e4130863a9557 0x9142bc4aad8b1a 0x12543224aaf8b1a 0x2ace3fe8a9c9563) (w 0x160255ac3c70b01 0x2ac247ec57711fa 0x2a7e54f8ab3092e 0x22fa558c029088d)) (q (w 0x17ec3204ab38c2e 0x2a06540879e956f 0x1ef400789c50202 0x1b2e36583a08f7b) (w 0x2a524e2c71f0c51 0x190a54ac1e303ee 0x1bdc3754ab98bf6 0x2aee0c485128dd7))) (q (q (w 0x1faa55ec0f90609 0xf0c25e4abf81f2 0xebc20d86469583 0x153c2cf87fd14fa) (w 0xc4a53ec8bf153e 0xbca561c315005a 0x88c2a840c18182 0xb7611082dc85e7)) (q (w 0x1832125c21d0495 0x88c2aa45518ac6 0xb6e11082da8aab 0xa0a140c21f0501) (w 0x88416c4283843e 0x16c62b085b085b3 0x164a2c8c55f0b21 0x14cc4ae45938abe))))) (q (q (q (q (w 0x24de11089368c1b 0x25624aec5311429 0xe0c50649598a6e 0x280e0438a02941b) (w 0x27ca4fbc56313ed 0x88c2a949f38446 0x285630d8a428aa7 0x2982521c5631491)) (q (w 0x186c5154a498c3a 0x85e10b82789457 0x17da13cc5590b11 0xe641fb45898ab6) (w 0x17de2ad85f887ef 0xb12163c219058d 0x86416142c58432 0x90610a82408587))) (q (q (w 0x15321dac3970769 0x4044d2421b8436 0x17e6299899a8a9b 0x284a4cdc5371439) (w 0x42454249a58a76 0x287630a8aae9427 0x2ab247cc53311f1 0xe645334a618c22)) (q (w 0xe661cc83f294cf 0x21f9c39b1489 0x196400046578cae 0x632980008cb3) (w 0x89a329c689044d 0x1a3411346898d16 0x89e34782268d17 0xe82346c6c70741)))) (q (q (q (w 0x1b6420b43a18d92 0x19ee395867a882f 0x19aa339c7210ce5 0x1bdc33a466b8e12) (w 0x19de36186768ceb 0x1b3a347c7270df5 0x1c9c34946c38e4e 0x1a2639486888d27)) (q (w 0x2346c7290d19 0x1c1c34540018e36 0xe8638383a08d17 0x1b2a32bc6ef0cad) (w 0x1ae434b46c78dde 0x1a8e35c86a28d2f 0x3a32cc6b90cb1 0x8b4007421d843a))) (q (q (w 0x88e111800e845b 0x3a10fc21f001d 0x8ac00742218442 0x1ae63ce800e8457) (w 0x3a364c7dd001d 0x1f8c00746cb8fca 0x1b663be800e8d9f 0x3a377c7e9001d)) (q (w 0x1cdc00746f78fbe 0x1e0038238801f 0x8e2005c00b0471 0xe7410d400d801a) (w 0x15742aa421b8aae 0xe7624b8a428473 0x297a2aac1e114b5 0xec421f455783ba)))))) (q (q (q (q (q (w 0x2c00382208df7 0x1c261bd83868e0f 0xdc238dc0590505 0x195c35047218196) (w 0x18ac4b784ac8d43 0x1ca646e862c8e4f 0x28ca395c1571545 0x125c2f84737892a)) (q (w 0x6e43cf477d8bd6 0x1f76063847e8f3b 0x1bfa3efc0cd08fd 0x237c31646ff8cb2) (w 0x1c4cf47e38716 0x64a3f2c00b001a 0x43c18a47e9800a 0xaf447d48df85aa))) (q (q (w 0x28ce07c883891f7 0x290e089811b133d 0x13ea393c0ed0e4d 0x12940d64a458dce) (w 0x54c0ab86450efe 0x297e24b864494b7 0x1e7a542c2bf14e9 0x3b42564aad836e)) (q (w 0x247e15e891e955f 0x1faa393c3270e4d 0x2b1639388bf0c3e 0x134c07581d914ed) (w 0x1c744f7862a958f 0x187c3264ac992da 0x1bfe37f821a9597 0x732566c057133d)))) (q (q (q (w 0x16c4cf4acf8102 0x2a3c285850d0186 0x2b462368a8f897e 0x14245318a93133d) (w 0x60c0bf899e94c7 0x2b5623487f495a7 0x38256bc1531545 0x2b660d981af017e)) (q (w 0x1d8256dc02b0985 0x78c0ee87ef14fe 0x2b7620d859e94ff 0x1f9256fc5150c8d) (w 0x7bc4af47e58ffa 0x2b86217854292bf 0xeba12dc25b04f1 0x13e2571c52b0a5a))) (q (q (w 0x153c231859f07e2 0x9145414ae594fa 0x12f406384829507 0x74453f4ae78982) (w 0x2ba61a387e494ff 0x41c2604aeb869a 0x2bbe2a7859e95db 0xba631682e90b11)) (q (w 0x1864300846f0bd1 0xba617486288b13 0x1e7a578c6030bd5 0x29440fe876101d6) (w 0x96c3154af38722 0x31c4cf425b8c52 0x143c0e480570102 0x1fba57ac1cb0a1a))))) (q (q (q (q (w 0x2bde0e881ef0722 0xc043f5861f0629 0xc7407285d5057a 0x107e20f80a68603) (w 0x2bdc3f78aeb0ec1 0x2a0257bc1ef03d2 0x1ef63de81170216 0x14c423c8619151d)) (q (w 0xc0618084ac9503 0x2a3e1c3894d0a89 0xc5257cc94114a1 0xbd42a84afb8682) (w 0x2bfe07e899e95fb 0xdc2580c6950481 0x185c3264b038a0e 0x16041f18578960b))) (q (q (w 0x2aae5558544960f 0x1302584c37b12bd 0x6da1e4c61d0792 0x5dc1b94b0b92a2) (w 0x32c2404b0d84fe 0x3343904b0f8a1e 0x2c4630b88e08e43 0x2b9a589c27d06e5)) (q (w 0xef61d2861d077a 0xc4a1ccc3b30731 0x38a1d9c61b05a6 0x2f60a78151017a) (w 0xeba58ac6110c99 0x1ce2291c5270a46 0x1ef43b0807d03e6 0x1e7c0e489470396)))) (q (q (q (w 0xe3a293c1d10fea 0x7ec57a4947867e 0x92a57ac53502e2 0x2c5e2bc85770062) (w 0xc6c18c82f105b9 0x2c6e26285489633 0x2bdc0f7895b0fdd 0x137c26d83ae95ef)) (q (w 0x2c762c5857689b7 0x2c7e27384e5075d 0x230624d84211181 0x1432587cb0f0a15) (w 0xffc5344b2182ea 0x29a62d5864687ff 0xb6a591c6070c89 0xdbc592c3730192))) (q (q (w 0x7740758a4e964f 0x2cae16483709653 0x17443f2854b14c1 0x18ea530c5f30c0e) (w 0x2cb6308858d0686 0x1f92597c03f029d 0x16bc3234b318c0e 0x39408c8aac9667)) (q (w 0x2cd628a8a68955b 0x152259bc47d0be1 0x10742854b39929a 0x149455b4b3b884e) (w 0x11e429884db1676 0x108621083ae8a4b 0x17b259dc2d306e1 0x29259ec5ff059e)))))))) (q (q (q (q (q (q (q (w 0x1f7c2f54b3f80ca 0xfc437d47df8bd2 0x2140fd81ca8df7 0x56c3cf877f1683) (w 0x13e25a1c15302ca 0x25b437284ab0df6 0x164613585908df7 0x7325a2c3c30aed)) (q (w 0x1ce453d80850f7a 0x7740f9879f0a4e 0x2140e5452783a2 0x1dfc39c81710f7b) (w 0x7740f481f30f3e 0x12a42934a7b83a2 0x1ac501879c8a4f 0x2d2630888be968f))) (q (q (w 0xfec1d74b4b8c9a 0x1b4c1cf83b4969b 0x2d605a865914ce 0x13e427d801d0092) (w 0x1e721cfc4ad0956 0x118c289815315a6 0x2a4c1d8806b0956 0xa023cec43f088a)) (q (w 0x240426042818526 0x18145124901878a 0x2d3e2958a0895a7 0x267a569c3a515a5) (w 0xfda5a8c08300fe 0x17da36ac8770daa 0x2d4e2e885d705c6 0x190a5aac605075d)))) (q (q (q (w 0x86c5a94b578b56 0xe8436387150dfa 0x12b400e80b48dfb 0x2aba024c0490956) (w 0x28241d740b5899e 0x20062dd88008e2b 0x25644808acd088d 0x54c5a349018786)) (q (w 0x2b36291850e955f 0x1dfc3cf852915e9 0x7dc0f781e30e72 0x2d6e07e8a0296b3) (w 0x12b4255801d0769 0x240406384c0803b 0x191a480cac10786 0xe7a5aec3af0b52))) (q (q (w 0x2d4448b439f88d2 0x118c06589b70956 0x25d447c850f16ba 0xe2a5afc4010ffa) (w 0x2aba5b0c62d0b92 0x100447c850f08f6 0x143c0658a6296c7 0x25d4531c40111f2)) (q (w 0x1fdc200843f0772 0x12ac5a3891696cb 0x143c23181530196 0x292248bc40111f2) (w 0x267c125846d0226 0xfe42018029075e 0x24044ac844707d6 0x240613283c30ffa))))) (q (q (q (q (w 0x1512067c0d7019d 0x1a3436840d78e3e 0x1c7e1d2852e8da3 0x2d1e326861d117d) (w 0x1f925b3c20b0721 0xd341a38b6996ae 0x15125b6cb6716d7 0x1c8c3fb86f514f6)) (q (w 0x1fcc56286b508d2 0x54c0dc4b6f94da 0x8042898b718f3e 0x11241c8846300d6) (w 0x1e745af83b90602 0xc06200831d100a 0xc045b9c1d10721 0x18ac3fb831d13ba))) (q (q (w 0x1b9438588dd073e 0x1bc4379868712da 0x1fcc3dd87f10df2 0x1d842da859514da) (w 0x22fc30f87eb16de 0x2d1c3fa89b11006 0x20145a588070c9a 0xe7c5b243018ff2)) (q (w 0x18a438e896d0dca 0xc042a1844b0b8e 0x1fcc3dd87f10ffa 0x16d445f859514da) (w 0x2d1c4d888030fea 0x1fe44028b4b100e 0x2d962e783048603 0x1ab40768327016a)))) (q (q (q (w 0x2dbe378896d0df2 0x1e7c5bac0f90375 0x11241c8806b0402 0x10043ce8b5f0772) (w 0xc744ee8b730f3b 0x2d7e30f87eb100e 0xe2c3f78b6b0f39 0x19123ceca6d0fe6)) (q (w 0x1ce40f6877f0a52 0x2d643f74b6b96da 0x18b42e4879d16d6 0x1fdc5b7876116be) (w 0x25b437288dd073e 0x1bc437986c10d0e 0x1fcc3dd87f10df2 0x1fd4402880714da))) (q (q (w 0x1fe45a58b471362 0x1fac40185b50b2a 0x17cc32688bf0c3e 0x1c7423486fa8b93) (w 0xc9c53d862d0fee 0x24840b68afe8df7 0x1dfc3cf81cd0396 0x1fbc0f781e3152a)) (q (w 0x1ce437d876116da 0x744225845b0b8e 0x17cc2e485450a86 0x22fc30f87eb0602) (w 0x201c53687f31006 0x26c43fa864d100a 0xc063fc8b4b168e 0x172618e8b6713b9)))))) (q (q (q (q (q (w 0x191237dcaeb16cd 0xc044d7479d92ea 0x2bae17c85508603 0xe42572ca9f15c9) (w 0x106c50d4aff8412 0x1e7c2938a3e9697 0x290c08c87610806 0x39453687f3021a)) (q (w 0x23841dc8ae48a4f 0xad44a048e18b06 0x2afa51fc3910726 0x3940e6879f14fe) (w 0x1a1c4664a4383a2 0x2afe202844494ff 0x2352572cb51133e 0xfec21f48d587f6))) (q (q (w 0x235e46b86f896b3 0x2d7e224805b0395 0x1fac19385c90ec1 0xc04559864c8b93) (w 0x25b4372839e8603 0x1b521cfc5450de2 0x13e427d840d02c6 0xadc15a8ae88dab)) (q (w 0x1d840e88aa70722 0x1fbc0f0873903ba 0x16d41cf4aa783c6 0x29842c5863495d3) (w 0xdcc5a7827d075e 0x1bf43f6877f0816 0x16d40a9816502ae 0x1b9438584fb117e)))) (q (q (q (w 0x200c3f887fb0ffa 0x1bf2530c5950c4a 0x1b54374870f0b6a 0x2984378854708a6) (w 0x2ba426284cb098e 0x1eec3f887fb0b2a 0x1894401846914da 0x1b544d88ae88dab)) (q (w 0x1fc440189af0b2a 0x1b563fa8a6d0f76 0x2012530c6c70e2d 0x1e7c29b864b0daa) (w 0x1fcc29987f70a76 0x12427c46d594da 0x153c2f4846314ca 0x25b42ca88bf0b6a))) (q (q (w 0x1262a286f10dca 0x29b43dd87f10bf6 0x23843144ae99006 0x1fc402488bf0be6) (w 0x200c53687f30f76 0x1bcc46e86f10dca 0x1fd457488070a8a 0x14dc29986d50fee)) (q (w 0x1263258a6d0fe6 0x18e451b834b16d1 0x26c426785fb0ec2 0x1fd43258049098a) (w 0x1b5453687f30a6e 0x1264d787f90602 0x1b560a9816514e1 0x14ec3cf8aa70091))))) (q (q (q (q (w 0x1fe453687f30602 0xc0626685488093 0x245a3ddc3b1138d 0x1be4378868712da) (w 0x298c22587f90a92 0x1fcc29980490a2a 0x92455a48e194da 0x271e23e8b20922f)) (q (w 0x29c612483c70afd 0x193255ac4930905 0x1fcc30e8ae98a6e 0xb4436a4b2194da) (w 0x249c49a87ed0fd6 0x31c56046d58372 0xf0c30e85370982 0x2c8659087f48fdb))) (q (q (w 0x29225b3c25f0afd 0x6b25b4c0cb0186 0x1b543b080d5040a 0x1b5603580850f3e) (w 0x2a1a590cb21117d 0x165c323462f8c5e 0x1454317857716d7 0x98c2bf462f8c22)) (q (w 0x181c2c583ef0fca 0x18bc5a78645075e 0x14543fe8611166a 0x23f21f7c51b0efe) (w 0x18a2317c57707d6 0x2a1c4b685f30e3a 0x15dc3618583003a 0x191c1e8859710ee)))) (q (q (q (w 0x1fc43fd87fd16ba 0x11a428b85190a2a 0x165e4038565100a 0x165c1d28b6b11f9) (w 0x1fe402485150ffa 0x165e53687f71642 0x2dc1618b430e71 0x175c516832b064a)) (q (w 0x1c34379891309fe 0x1b744b386c1131e 0x1b0c10d801d0dc6 0x1b3443b86a30d1e) (w 0x29b43f987f10ff6 0xfbc2cb42c388d2 0x29b43f9843f07f6 0x1a8e3fc80490fee))) (q (q (w 0x1522489ca870091 0x271622b8587138a 0x29441a682f90fc9 0x1d844e282c30fde) (w 0x2cd448985f3158a 0xfec1f788070d46 0x145c28c843f07e2 0x1fe4024851b0efe)) (q (w 0x1fdc4028b2108d2 0x159453687f30b2a 0x16a438a42c39006 0xf4428a87fd15be) (w 0x1fc43fd86250dfa 0x1fe402485170a32 0x1b521f7c5650b2a 0x1ac5a8808516e2))))))) (q (q (q (q (q (q (w 0x21dc361801c8d47 0x277430f85968dab 0x26dc3518af30892 0x1dfc28a87fd16ba) (w 0xf4425687f30a36 0x1b542c3862d063a 0x146428b856512da 0x1fec3f88a6d0092)) (q (w 0x1c2c1f788071006 0x11a437c86870de2 0x237440287f71642 0xb0c22585490de6) (w 0x27bc31442c38ff2 0x152422b85c70dfa 0x25b438686f30e3a 0xec425586dd12ce))) (q (q (w 0x14543f887fb0586 0x1fe402485170a32 0x1fdc4028b2108d2 0xb0e40185650b2a) (w 0x1b541f7c6e10e21 0x17cc2ea45878dfa 0xc5415e8a870b2f 0x3e43b087eb068a)) (q (w 0x1c2c25680e501d6 0x115c2a486f112da 0x1fc43fd86250b0e 0x165423485170a32) (w 0x27ec4e245878aca 0x1fec378896d0daa 0x159428b85190fe2 0x1c344f785d08d47)))) (q (q (q (w 0x1b5434786dd0436 0x1a8c2a4845710ee 0x14ec3cf8587100e 0x1fec40182c30c96) (w 0x145453687f30fe2 0x1fe402485170a32 0x1fdc4028b2108d2 0x26bc45f85650b2a)) (q (w 0x16341a9863a8587 0x2cc454345878c22 0x1242c389af166a 0x26c42678761117e) (w 0x2c8425482c3098a 0x2c6c1e442c38ff2 0x267c33e80270de2 0x143c224805316c6))) (q (q (w 0x23e4200844b08f6 0x12428a87f914c6 0x29b43f983c30a66 0x54c556824a8dfb) (w 0x14cc2868a491432 0x2abc22447158c3a 0x11ec1d783f90c1a 0x14cc3fe871508da)) (q (w 0x14c224446d8786 0xb41fc860d133e 0x2b443f684c1075e 0x19f43788549098a) (w 0x99422583e908da 0x8e45a285811202 0x1ff430e83c30dfa 0x14cc02485150ff2))))) (q (q (q (q (w 0x11b653687f30586 0x23845878a091361 0x12428a87f90802 0xb0c53687f30a66) (w 0x2c72161c46d0fea 0x14cc326446d8772 0x22fc16189ae8dfb 0x1c5621183ae8587)) (q (w 0xbd42bb82650fc9 0x17c42f483b9160e 0x2a7a480c54f14fa 0x244e2a78ab708da) (w 0x1c7417485c70a91 0x259c4b687170de6 0x152422b86d50d8e 0x244c23188070d46))) (q (q (w 0x1fc43fd85651202 0x145c28c85cd0a2a 0x1241618803166a 0x22fc53687f30ff2) (w 0x1fdc32685370fea 0xb0c5598a6d0fe6 0x1a8e300864488af 0x2a1a22bc457135d)) (q (w 0x2ba44d846d58bf6 0x115c02482c30daa 0x1fee53687f30ff2 0x1fec30c860f1361) (w 0x115e16187f908ae 0x295a3fdc3a90b61 0x1e7c22389018896 0x3944cf8117004e)))) (q (q (q (w 0x54c1e18a4916d2 0x6dc47286b49227 0x394293879f0fd6 0xedc4cf84c3022e) (w 0x17c427885f30192 0x244c17985890bd2 0xfe40a988e30ec2 0x17e428688f9100e)) (q (w 0x11e426285250a16 0x1fe43fe86191502 0x14cc16180490a2a 0x13c653687f308ae) (w 0x29b43f986fd08ad 0x2002292c2c30c2e 0x115c27887f511c2 0x191222bc5250ffe))) (q (q (w 0x115c4d885258bf6 0x14543fc82c309e2 0x2d6c0e442c38092 0x1e7c326817113a2) (w 0x7440fb81e10fde 0x115e2998a7b0ec2 0x13c65a88a031541 0x290c293c4690959)) (q (w 0x2b5427f45898fea 0x111422383f10786 0xf1c57289ae8bf3 0x1fe416184f1088e) (w 0x1e7a278ca6d0fe6 0x17e40a98a5b1682 0x11a425586dd131e 0xf0c1dc87f5075e)))))) (q (q (q (q (q (w 0x111422383fb0762 0x27da2fcc1d10ffa 0x5240a38b1f068e 0x6b40d980c30132) (w 0x19143b085a901aa 0x1fbc3cf81dd0c8e 0x26bc2fc8a95010a 0x29b43f987fd09e2)) (q (w 0xb0c2a081d10a2a 0x1243fb851b0efe 0xaea04cc8050ff2 0x256c5288393069a) (w 0x7cc0fb87610fde 0x74428a80990e72 0x1fdc28d877f0586 0x1e7a04cc7f90092))) (q (q (w 0x2a92278c53b154e 0x162204eca95013a 0x2bb22c4c64d0c3a 0x27ec31545f991c6) (w 0x25b4403871d0b92 0x19342c48b150c3e 0xb0c02484f10a82 0x27453687f30ff2)) (q (w 0xb0c0e88a6d0fe6 0x13c404c88050ff2 0x1fcc3fc82c30fee 0x1844575409d94da) (w 0x1fbc326864514a2 0x26dc0f981f70ec2 0x145404c809d0e72 0x1fdc28d877f09e2)))) (q (q (q (w 0x1fcc3fc82c30092 0x256c37d409994da 0x150623484aa813b 0x2c1204cc099117d) (w 0x1fcc3fc82c309e2 0x26604c88bf14da 0x1e7c0f1809d0fdd 0x2bda04ec1d115ea)) (q (w 0x2743b044f183a2 0x29b43f9853314f6 0xb0c04c84f10efe 0x2763fc80490a2a) (w 0x1dfc04e84570e71 0x29b43f9809909e2 0xb0c02485150ff2 0x3ac2348a768093))) (q (q (w 0x27608781c88133 0x43e27c89910961 0x291a161c6070c71 0x180c322445781d2) (w 0x16261a7863a89e3 0x190a2e4c2970c85 0x185432646fb85f2 0x1fce08281cc8e73)) (q (w 0x13ea3fec0850399 0x185431d47ff82b6 0xb4063821c9003 0x23861e284c0900f) (w 0xa2c209848d05cd 0x67e0d0819f04a6 0x208a0d0c5b90fd5 0x153c2d242538662))))) (q (q (q (q (w 0xb9e24989048517 0x1962209c27f06e9 0x194a246c15d02c2 0x195a153c2a70552) (w 0x2c22154c15f02c6 0xca41c346598a36 0x614289432986ee 0x3400587c091cb)) (q (w 0x5ec1b949139032 0x20742df87ea9323 0x6860d0881e903b 0x244a4cfc51b14c9) (w 0x17143f54913800e 0x26c629987eb901e 0x127624e84930bd1 0x264a4e2c6170a9e))) (q (q (w 0x142a4e8c54108d2 0x26624eec50f0196 0x14542a2499981d6 0x1f7624987dc93ef) (w 0x282617985ef0c45 0x13ba50cc2cf06dd 0xba2276c4ed074a 0x206448942e994c2)) (q (w 0x20661a6839489df 0xd1c1c84913856e 0x296e15a83929487 0x6ca16bc2d706e1) (w 0x48a530c1af017e 0xdba531c02f0976 0x13ba53dc3730192 0x6e2277c347069a)))) (q (q (q (w 0xee41d74a7d82ae 0x125c2a8460d8c1a 0x7b43bd45db8bb6 0xf1404184409503) (w 0x2a1e4ba850c8883 0x130254ac2f505b5 0x275a54fc4bd100e 0x15dc2c085830476)) (q (w 0x31401382209543 0x12fc1f08a86954b 0x276c1c44aa78986 0x1f663ec838a93b7) (w 0x882556c1170fad 0x12542104aaf818a 0xf7c210c5130a1e 0x17a417a82d8956f))) (q (q (w 0x240c2234ac58be2 0x2636088898c9207 0x2d7a3ecc3230fb1 0x9941254ad1810e) (w 0x1db22bbc5770b02 0x124c2604ad583ea 0x275256fc3c51336 0xa042cf49d58306)) (q (w 0x4440e442818b4a 0x1dac088875e95cb 0x2bb61e1858095d7 0x2ade2248ab70889) (w 0x15da579c1830395 0xb7418a4af58786 0x2c64126823104c2 0x2c26213852e95ef))))))))) (q (q (q (q (q (q (q (q (w 0x175258dc6450c86 0xab43ec4b1d857e 0xc0e15f83028fb3 0x15742af8b451135) (w 0x285c4818a489643 0x10ec14049038786 0x5c4294850e8877 0x120424a850e9663)) (q (w 0x240914abb9576 0x12542404b438006 0x148452f8a86969f 0x2244dc4a87874a) (w 0x2d762d4864296b7 0x1f7c32685010c89 0x17ec2f48b5d09b6 0x2ae25aec60f093a))) (q (q (w 0x1c1a5aecb5d0ac2 0x18d4178855f16ae 0x3345ae8639146e 0x183c2fd85eb0bd2) (w 0x1cc03c873296bb 0x1e9c037874280e7 0xf2c019407380e6 0xf2e07c84ac80f3)) (q (w 0x1cfa5afc067015d 0x2d8e42287a503c2 0x209c3d381550f0d 0x2db607c8a4696d7) (w 0x229400580070d95 0x2c00387c48d97 0x27823e2c00d1062 0x125424149e18a76)))) (q (q (q (w 0x2c35c4b6f8a0a 0x1ebc00687af000e 0x190c250855096e3 0x73a5bcc64716ef) (w 0x18aa5bdc0fd02fa 0x6043e440d781ae 0x3342894b7d82fa 0x2e061e3803296ff)) (q (w 0x15e25c1c54f0b01 0x2ddc5344b858a9e 0x125423f4b778b56 0x15842978640970f) (w 0xeae2b183ab075a 0x21b2320c2f106dd 0x1f5a227c44f08b6 0x2e26416818102fa))) (q (q (w 0x1dfe3bf81e90ec1 0x2b925c5c16b15c9 0x2622572c53902fa 0x262608c807d0102) (w 0x2e36557808d039d 0xdca5c7c27b06e5 0x2e460c081cb00aa 0x2a960e58aa506e1)) (q (w 0x2a9236fc6df0a4d 0x127c0a34aa59722 0x127e081803d029e 0x51a5c9c4270b61) (w 0x185c5044b9584d2 0xe561a783949413 0x2e4e3218b930c89 0x14145c34b9785f2))))) (q (q (q (q (w 0x2e662f585ef0c32 0x143a5cdc5bf0091 0xdc25cec40702f2 0x295617a8a5500b2) (w 0x82c5cfc0410291 0x2e8e2e287a69743 0xe3a5d2c6070c85 0xd0c4004ba7869e)) (q (w 0x9bc1f585929753 0xf8458846338c66 0x16e43da4bab87d6 0x1c9a3cfc79f175b) (w 0x16c0ca472789a6 0x2ec62008444975f 0x1dba5d9c3e90b25 0x225a5dac4cd09a6))) (q (q (w 0x2ed65da8779099e 0x21f443984d90ed5 0x31416e4bb7976a 0x1a25dcc3190626) (w 0x6cc323804f0852 0xd245b84429835a 0xfbc2eb4bbb869e 0x18d21f7c4690a4e)) (q (w 0x158c1d6855f09d6 0x1a5c36b4bbd874e 0x1ccc0fb87ac8d2f 0x18241d746d7925a) (w 0x24b606d81508c13 0x27ca5dfcb1f0696 0x15742a949f38aba 0x1f7625987dc8aa7)))) (q (q (q (w 0x2d125b7c0cb16dd 0x17145364b458c3a 0x11b6308846c94db 0x13ba50bc537142d) (w 0x1b5c5b144ef867a 0x2cc629a8b308daf 0x244a5b1c2071485 0x14ec5ad49138416)) (q (w 0x262e307898a96b7 0x2d02560c5371581 0x14d45354b418a76 0x263629c898c94d7) (w 0x1c1a220c5370881 0x14dc56f4707801a 0x2b4629d8ad095bf 0x2b4a5bbc23316ed))) (q (q (w 0x133c5944ad3875a 0x17e629c85f89653 0x2a1a481c5371205 0x8c424f4a87875a) (w 0x8de11b8bbe893f 0x49255bc533156d 0x2b02090c121000a 0x186c46f41258c3a)) (q (w 0x28d62998a3491bf 0x2bd2560c61d15d9 0x1424f4aed8c3a 0x4334807a893f) (w 0x19a62ee8afc80f7 0x2b6a3e2c8310f89 0x14e44a14831804e 0x2bd629d864c95b7)))))) (q (q (q (q (q (w 0x2ada3f4c0030fd1 0xd741c74afd8802 0x2efe29a864c86bb 0x1e125e0c5fb0c6d) (w 0x2c1c2c94bc383d2 0x5b40e54bc58af2 0x41608281c8978f 0x21925e4c1fd0721)) (q (w 0x1bba228c74908a2 0x22a4003800b001a 0xc20286508ddf 0x22a62018ab68ca3) (w 0x2f2e43f852710e5 0x30c0c64bcd912a 0x1c6e38d8370979f 0x47a5e8c29306dd))) (q (q (w 0x341114bd3805e 0x2f562ae80070016 0x6325ebc2c90e0d 0x2f6653d837300b6) (w 0xdc25edc0eb0a4d 0x144a5bfc18716fe 0x186c2f64bdd8a66 0xecc016831497bf)) (q (w 0x2f5c18a4be185a6 0x2e5a5f1c02d0486 0xf8450d4b978466 0x2dda261c4bf0986) (w 0x149a50dc27d1216 0x1fec2a84be589a6 0x281a3fdcb9316f2 0x141c5ec4a078762)))) (q (q (q (w 0xa4013831897cf 0xfa41f3863a97d3 0x2586089896087d3 0xc5418c824517ad) (w 0x18645744beb8c3e 0x134c07689d697db 0xafc18249d7864e 0xce41a18bd497df)) (q (w 0x12a408b8aea8687 0x2c006875e95d7 0x1d7e3b880070ee2 0x9641ed84c711ed) (w 0x23ac2a38415051a 0x25404b83890716 0x19f433586bb0de2 0x1c37b40958d06))) (q (q (w 0x25e44f800d0016 0x9660068007043d 0xf6e2e185bf1155 0x249c20ac1550f15) (w 0x16fc3f2489f8372 0x183c5e04097812e 0x10560b284148fcb 0x1daa5e0c5c30d91)) (q (w 0x1f5a3b5c0f901d2 0x2fc6005800d000e 0x2fce0f681e90e5d 0x6cc0d6804f00d1) (w 0x56c0b2877a97eb 0x2fe60ab878297ef 0x1dac3b180eb1021 0x7640ee87488ed7))))) (q (q (q (q (w 0x2046005800e83b3 0x1b225f8c88d17e1 0x226c005800d000e 0x208c11f88ae9137) (w 0x14c423c8aa697f7 0x2a9e07c830688f3 0xe1a5fec27d1215 0xc625ffc32303b6)) (q (w 0x16342c44be397c6 0x30062dc87f88b13 0x234c10e4c039126 0xc4c18a802d14aa) (w 0x234e17a864b05f2 0xc1a52ac5b91125 0x1ac432e8369053e 0x2192602c67f0d02))) (q (q (w 0x302629d8c078b8a 0x1bc41c4c0b8f5a 0x11a458e4c0d8556 0x158c2af8634963b) (w 0x283c157884e8ac7 0x17142df886a855f 0x29c13482b890d7 0xb4c5ef42b98156)) (q (w 0x287e1198a1e941f 0x6ba5d8c5331761 0x1bc0dc4bdf8a2a 0x2a940e44c0f82ca) (w 0x42418c4aa582de 0x17345dc4c118492 0x30560b78b409827 0x26e24bfc16b12fd)))) (q (q (q (w 0x1a4c1204c178106 0x306620089dc8d27 0x201a60dc16d1451 0x10045494c1d8806) (w 0x307e1fd85a29527 0x30862f8877d08fd 0xe2a611c0f50c9d 0x1ffa4a7c45b129e)) (q (w 0x12242fb47ff8a36 0x17de17c86448913 0x249a40cc2011031 0x3bc6114c258d0e) (w 0x309e1a483909847 0x21e2614c68f0435 0x30b63fa8c2b8b72 0x86c2e984890bad))) (q (q (w 0x194c32d868f0e32 0x2d72244c321063e 0x1d432b45d38a9e 0x33416c471980ee) (w 0x30c63b587a8985f 0x2e662f780cb1731 0x16944f48059156d 0xa3c14b85a293d3)) (q (w 0x233448f83669867 0xe2435d867d0d5e 0xfac2c8491f82ca 0x2b8a2c8c9830fca) (w 0x260c3f2852507d6 0x162c2738800986b 0xb5459b4c37868a 0x30e603281b2966f))))))) (q (q (q (q (q (q (w 0x22ae49289a71155 0x27aa350c6a1058d 0x1bc51949258556 0x17524d3c2ab064a) (w 0x8ec15249eb88d2 0x3941b9831904e6 0x1a1c0dc81bb02a6 0x221a34dc64b0d36)) (q (w 0x28ce325886d0dfa 0x1c005821d0635 0x30ee3258bd7001a 0x2a8c2a2819b070d) (w 0x1a6433086f50d76 0x19e40b4419b8d56 0xa4c1b940018002 0x175434d871282d3))) (q (q (w 0xe5c1cd84b08cf3 0x86405b86a0987b 0x1cc2998746816f 0x161c45f46a180de) (w 0x131c22a86cc8b0f 0xac41c54c3f8996 0x29cc5514c418642 0x1b441da4a7381f2)) (q (w 0x310e037893e8da3 0x18ea2d6c5ad0b45 0x2dd2622c3af0b1e 0x1c3c2cb4c479476) (w 0x13ec26286e90c72 0x192c0ab846914ca 0x310e1558c428b2f 0x301a624c1090fad)))) (q (q (q (w 0x16cc4434c4b8a66 0x133451d872a989b 0x1cc2627c8b90f2a 0x31463958b7500de) (w 0x204c2a288ed14f9 0x314e4bb87811472 0x113c3a1844d0ea5 0x1e542cb88b6889f)) (q (w 0x17142e188688b2f 0x28f60ab8a3c98ab 0x151422d84cd1171 0x11543624c578a8e) (w 0x316e0d1837098b3 0x18dc24d83eb09d5 0x163445f4c5d8c72 0x28ce2dc8a3298bf))) (q (q (w 0x94c3b14c618b8a 0x28443b3425393b2 0x3b43ad476393b2 0xe2a4ecc4a90ed6) (w 0x192c5614a11853a 0x318e63080489587 0xb6a12cc00b04b1 0x5cc0d18b230a4a)) (q (w 0x319e13e89ae98cb 0x31a663385870e0d 0x24e413e85fb1165 0x181c1a586389167) (w 0x1ed2636c64b18d7 0x1b04486881f14e6 0x2a422585470df2 0xc740a08707052e))))) (q (q (q (q (w 0x1fc0278a370a2a 0x17ec29289831572 0x25f416d820f031a 0x192c0a980c918ca) (w 0xaf429d853303a2 0x31b463440a998da 0x6c42d480688283 0xa4c00480d50506)) (q (w 0x31a6292864705b6 0x5064be814106e5 0x3140a64c6f898a 0x260c30282db0182) (w 0x192c01f8353146e 0x319c38340c198da 0x25f4639c37318e3 0x31de325856298eb))) (q (q (w 0x29ca637cc6518dd 0x1e944058983063a 0x54c06480a905b6 0x31bc10780c118ea) (w 0xaf429d804903a2 0x2c6a637c4c518da 0x27443db8c758bf6 0x29e43bd87ab0a36)) (q (w 0x117422183b10342 0x2f64272807f163e 0x2a40c6897d041e 0x54c1b680c918ca) (w 0x2a629d853303a2 0x31a24e8c5fb0fbd 0x2b8c5914c6595c6 0x504632c4e718ca)))) (q (q (q (w 0x506102897d06e6 0x30663680c10e0d 0x2c265918b091749 0x2e964be8c670181) (w 0x191c28a85b90b2d 0x2458f82830b52 0x2c2415e804905b6 0x13940a18c7518ce)) (q (w 0x7444be8373174a 0x31dc06045978a66 0x2c7c2d48c1e8183 0x1f943ef858d05e6) (w 0x139429985370bf6 0x318a584c64b1352 0x2a40a0820f0b2e 0x50629d804918de))) (q (q (w 0xc7431d858f18e1 0x151437c86c11376 0x31b4634851515c6 0x31941b980490c96) (w 0x74410283730e66 0x299a2cbc53b0f5e 0x13e407980fb02b2 0x11a436f85bf14ca)) (q (w 0x2c7c63a840b0f6e 0x1241b98ba509ca 0x1b943d7879b0f42 0x1dec28d85450de2) (w 0x5042cb820f0f56 0x14cc21581d10152 0x2a6637853b0092 0x149c2a286d510a1)))))) (q (q (q (q (q (w 0x1a0433e89670de2 0x81439f806f16ea 0x28ea0a0c0f903a2 0x1e14205c72b0a36) (w 0x1e9440588430282 0x14cc63780a903a2 0x12452a853b0092 0xd4c3258c448153)) (q (w 0xa0c12c85a9163e 0x191c32282930c0a 0xdbc4c3897d1646 0xd4c0a6414198b6) (w 0x319c12c4353807e 0x63406180bf06a6 0x14cc1b8836f130e 0xd4e63b8c6d0a76))) (q (q (w 0x2d342cf4597898a 0x1e6e49c836e8dab 0x2034409839f1041 0x1be43438aa30f7e) (w 0x14544e785450aca 0x16542d486470daa 0x14cc2158c670506 0x25a4293482192fa)) (q (w 0x205444a80f91546 0x2c7c63a882110fe 0xdbc1a984e709ca 0xdc44c3815312fa) (w 0x12429d8bad0a66 0x50429d820f0b2e 0x26ba054c1d10152 0x116c443414194d2)))) (q (q (q (w 0x7440a085150a8e 0x317c5eb41418e8e 0x1a6c37c8141041f 0x210c3a386a10556) (w 0x14ec024853303a2 0x506400864b1352 0x22dc03784690cf1 0x74415785b90ea6)) (q (w 0x17cc16982bd0092 0x213a1a9c64b0c72 0xd4c0a046798b72 0x2eb40a0c345040a) (w 0x295429d8049098a 0x26ba1a9c0a90092 0x208637c8545166a 0x1a6c428c06f0ea5))) (q (q (w 0xabc41081d10b72 0x22fa51dc04903a2 0x50409a8a3b17d6 0x81432583451352) (w 0x2a41a9804914aa 0x50629d8049175a 0x2b0c1b78987043d 0x192c1a289ab0282)) (q (w 0x2f642d141418152 0x14ec299827d0b56 0x1b5251dc9af06a7 0x28ec1074a67953a) (w 0xd1426288011352 0x273c533420f8c96 0x26a4596858f135e 0x18e4302880105a6))))) (q (q (q (q (w 0x2f5a596c64b068a 0xd144d48b2d1476 0x16a458f4b2d8c96 0x2fac4e789af0daa) (w 0x139427382d31352 0x28ec3258345165a 0x2a40a08b2d026a 0x2b0c4c3821c8283)) (q (w 0xd144d581410626 0x14dc616864b0152 0x50629b8c2c8153 0x1a840cd82050f15) (w 0xc9407c8b6d060a 0x22244098843099a 0x2db20cdc1d10f56 0xc9445c46a180de))) (q (q (w 0xaac03788390dab 0x2b0e07c85b90ea6 0x2b0c596c5b9103d 0x2e9602481d1169b) (w 0x119422a84590da1 0x12bc2a4823d047e 0x259c3788309095a 0x2dd4340867d0cba)) (q (w 0x202c266806f01f2 0x211c41e88530e7e 0x12421581d1174a 0x27ec2a246d1857a) (w 0x237437a89fb8c56 0x24945d2c6bd0d7e 0x1ee439984cd064a 0x1b443d287a117b3)))) (q (q (q (w 0xaf40cd81d1040a 0x14cc29d80490152 0xe2c19287988da3 0x1a6433086bb0e56) (w 0xa7415183090d56 0x1b545b64c1f81f2 0x307e15e85b9183e 0xcbc195837f044d)) (q (w 0x307c596432b8712 0x3116266840a983f 0x307c42987851016 0x1b0448687b4983f) (w 0xc9428d85450df2 0x1e843dc877b099a 0x66c3688c1f0f4a 0x14ec024853303a2))) (q (q (w 0x26ea0cdc2bd0152 0xaac360869b063a 0x1b462dc88b88d37 0x1b0c346839b0039) (w 0x96c2ac87010e06 0x116432285f30c52 0x23ac28a85190a2e 0x1b8c37c87250a8a)) (q (w 0x170c3a9806f0d36 0x1b4412dc4cd0b72 0x2eb4346c04918c6 0x1240e882050cf2) (w 0x1c0e20285a28e03 0x1f8442d851b073d 0x22e42668795116e 0x16e42e185bf183f)))))))) (q (q (q (q (q (q (q (w 0x74463182d30856 0x2a40cd87010092 0x2a820cdc53b0856 0x3e42668325078e) (w 0x22fc40f88b90d9e 0x192c2dc8679175a 0xa4c14185990a76 0xdc41b7898702e6)) (q (w 0x1c060248c5b0c8e 0x316e2dc8533110d 0x1e5440f851b189d 0x1242dc8c4f8f6a) (w 0x317e0248c5b0a76 0xc7c366837f0cb5 0x243422983890642 0x1c0462f42ad855a))) (q (q (w 0x114e0cd80a903a2 0x1c061a083371875 0x2eb2381c27f0e05 0x81433c86d104b6) (w 0x17c212dc04903a2 0x261c0c680cb0b32 0x14cc325837106de 0x1b440244c3b8a76)) (q (w 0x2f540728afa98cb 0x17b42f881b711a6 0x299437c84630d0e 0x1e4c28d81570a8a) (w 0x2eb460f8c3b0c96 0x10ac2dc85c30b7e 0x234e5e880490a76 0x1c0632587010629)))) (q (q (q (w 0x234a51ec51b1479 0x3fc36c48d3899a 0x2bee3c787010212 0x11a438089a31149) (w 0x28f453280e508c6 0xd4c57d851b02ae 0x1c0e32589af0e06 0x191c2f9851501ad)) (q (w 0x133438148a58c86 0x74463288d3175a 0x318c12d80490a76 0x14ec215819b08a6) (w 0xa6c1c540a98152 0x19f432e86bb154e 0x8143c6872b0d02 0x1b6c07c8c0d0e92))) (q (q (w 0x66e42281d1102a 0x2a602480a914a9 0x58c26a84d718b1 0x1bd40dc85450a8e) (w 0x1afc07a80ef0cfa 0x1bc4928c0d0d76 0x1240548c2a81df 0x14dc61540a98a6e)) (q (w 0x8cc1498b2481eb 0x114e38d836e84b7 0x1c0e2e285b910d9 0x2a6054871b8092) (w 0x144402e859b0505 0xdc4323839d02d2 0x2644294817b0c8a 0xe7610e831282f7))))) (q (q (q (q (w 0x2f8a288c0070016 0x192c1a289a90212 0xb4c0b48b788e57 0x5a64be83710e0e) (w 0x234e3ca8157110d 0x962077c32501dd 0x1474366492584fa 0x311c0d0451d8a3e)) (q (w 0xde4244451f898a 0x277a4c8c70d0913 0x174c33f87550d62 0x1d3c3a888cd02ca) (w 0x1bc15080f90e7a 0x1d462df85c31472 0x1d5645f85d3135d 0xe241c582bf0911))) (q (q (w 0x22dc40f87e11142 0xa7c1b54489855e 0x3e415f89a38612 0x1aec3aa848893bf) (w 0x249c33f867d0e1a 0x16fc6308751106e 0x189402485b90b86 0x2eb405481d1185a)) (q (w 0xe22244c53b0092 0x1ac435d83690532 0x1e5a14cc67f0cfa 0x1e444ef87930ba6) (w 0xa64358865d06f6 0x170c48c867f0d02 0x318440f81650b7e 0x30b402485b9106e)))) (q (q (q (w 0x14ec2448205175a 0x1226054804903a2 0x1c0a3a8c5c5104d 0x318a244c0490912) (w 0xc94606479789e6 0x20ec4d3873c93bf 0x1d1a4d3c8090f46 0x2f624efc88913be)) (q (w 0x23da561c53b1586 0xcbc28c851708b2 0x1514475837706f2 0x1aec37883891376) (w 0x25dc1558c0f0cfa 0x204c3d0873b1046 0x2b0c40b87bf101a 0x21fa406c53b0a66))) (q (q (w 0x269c40687ad0336 0x1240e885330a76 0x1c0c0548c2d0912 0xdec602419b8092) (w 0x1e3443f89a11232 0x3e462f86db105a 0x6e236dc5330092 0xdec406c299053a)) (q (w 0x1e0440981650cb2 0x1b6c40a880912ee 0x1b6e2998c2d0092 0x146c2668325151d) (w 0x1e843d187ab06f6 0x1b6c3bd87b90f5a 0x297236dcc2d0a66 0xdec3c38b6b0532)))))) (q (q (q (q (q (w 0x3e43a885c50f0e 0x1d442e2880e8ea3 0x7fc36d8ba3185a 0x744244819b040a) (w 0x1220cdc0a90092 0x66e0cd84898cf2 0x12436dc5b9106d 0x22da4d0c0a90ea3)) (q (w 0x197c152836313d6 0x8ec33f86830e1a 0x17cc5dc8927123e 0x18e44c18c6d18c2) (w 0xd8e2dc83450c96 0x151438385151645 0x19f434386f11042 0xbfc630892b124e))) (q (q (w 0x170c2dc864b1352 0x131409a8319062a 0x1d4c155806f06c6 0xd1402481d10b72) (w 0x26a461a41358c96 0x4d461643638c96 0x4d64d0819b0152 0x247a32fc2990371)) (q (w 0x31840b2891b101a 0x2036024864b0b72 0xd140e88135040a 0x2eb209ac9a10336) (w 0x4d4495c7030a76 0x23da09acc030092 0x26ec2a2832f0a2e 0x1aec378845908aa)))) (q (q (q (w 0x1bc493867d012a 0x1f84450885b099a 0xde41bb88b90ea6 0x1242dc864b123e) (w 0x19f46078752923f 0x247c18e838b0d76 0x318450680490b72 0x4d44d0819b03a2)) (q (w 0x19620cdc049185a 0x247e45c8795099a 0xda2493c515073d 0x3182357c6af0542) (w 0x247e02485b9123e 0x31840b2891b0531 0x81448f829d113e 0x26840e885b90336))) (q (q (w 0x12461681350a66 0x276a0cdc71b1806 0x18a2150c29d0542 0x1e7a2adc55b0ab2) (w 0x1962314c19b0a76 0x1e1c43187430556 0x13340fc853503fe 0x171443787a7104e)) (q (w 0x2a461680490c52 0x66c605819b026a 0x1c0a054c4890092 0x2a409ac0490a6e) (w 0x66e1bd82988153 0x197418482bd06e1 0x16e442846298d02 0x14fc27d46598092))))) (q (q (q (q (w 0x174c45b84690a4e 0x228442d80f9012a 0x21e445f89af0fc2 0x259c33f898f0b72) (w 0x6e402482ab0d02 0x26ec172881f03c6 0x19f435d80490b72 0x16e43a981e30372)) (q (w 0x14fe32c8c630092 0x1aec29f8a0b0711 0x16e40f181b90cfa 0xe229fc6590092) (w 0xa3404a809308b2 0x1adc3328381044a 0x8f461e82a90c9e 0x18a44b3866b042a))) (q (q (w 0x3e45ba86810d06 0x57c0b1815306c2 0x26ec1728c410556 0xe60248c2b03c6) (w 0x1aec33e8b751855 0x1240f181290072 0x24fc07c8c2a8073 0x12415581e30072)) (q (w 0x196429f81a10ea6 0x318c02485b9032e 0x2c3460886ce8073 0x192c4d588bf135e) (w 0x1242dc83450127 0x204a01cc03902bf 0x204c4ef887101f2 0x78c5a6422583c6)))) (q (q (q (w 0x1a3211ec5b910f2 0xe411e8c2b03c6 0x38c0a540398092 0xfb402180050046) (w 0x18ec31c8605017a 0x8e325858718da 0x13140d0840b0f29 0x1e0433e8a7c8087)) (q (w 0x30344dd80f90d76 0x8a05ec06f03c6 0x318c05e831d0086 0x1240f180a90b72) (w 0x1b1c26385448087 0x89c22a84590a3a 0xdfc19080950cb6 0xe402140e386fa))) (q (q (w 0x1aec15687528087 0x19f458584cb098e 0x31440ab851b0816 0x1d2c39d873101f2) (w 0x10c3a387410e6a 0x14cc01c81e30092 0x1bc407140438282 0x3e433e8c43181a)) (q (w 0x1e1c4078b750556 0x1f2c43380730e86 0x78c0da886110aa 0x1e0428d8c5280e7) (w 0x102c32d8c3e81c7 0x1f9c3cc837f012a 0xc7c621885f114e 0x3e462883250642))))))) (q (q (q (q (q (q (w 0x1bc15581e3017a 0x1e2428d80ee812b 0x215c43a87cf10fa 0x1cc204ac1e3012a) (w 0x2543a28757188a 0x14cc021822501c6 0xe40f1804900e6 0x131448785448087)) (q (w 0x78c02485b90046 0x1a6c37c8c63068a 0x8e0f1804900de 0x2852039c5b90f29) (w 0x22ec45788b50a9e 0x15142318469099a 0x1cc0ab851b09f6 0x1be437685c30b7e))) (q (q (w 0x318c0f1806f0d36 0xcac4dd40738092 0x135422a86bb0d8e 0x15142a3867d09ae) (w 0x21f43c4851b14fa 0x215c43a87cf10e2 0x1a6c37c802300e6 0x78c02482ab00de)) (q (w 0x16e43a940238a66 0x10c38180490046 0x8e02480a90072 0xc241cd8469016d) (w 0x6841e580f91546 0x10341f94039898a 0xc2427d84fd0432 0x18a44c7865d02a6)))) (q (q (q (w 0xdc2021c67f0d02 0x249444e407398e6 0x2a8c16d804306de 0x3e4039815302e6) (w 0x16e40f18983103e 0xa8c03a80770b7e 0x207a021c97d0092 0xe2c35d8699154e)) (q (w 0x161c6368043063a 0x15142a384c50996 0xa8c14e85b903c6 0x2b5c40f40438092) (w 0x16e42c38c6d00e6 0xe2c172803912fa 0x1a1c356896d0712 0x10c37c86f10d82))) (q (q (w 0x1d403b836103c6 0xe602482a3053a 0x10e1b78bd104b1 0x25f4021825b0e0d) (w 0x26bc2738a9c80ef 0x191430280770b0e 0x25f459185250c8e 0x197455340778a2a)) (q (w 0x2dd441c86810536 0x2f60f180f9012b 0x38e2dc831d103e 0x11a41b788b30d95) (w 0x54c0b984fb05b6 0x263c636898300e6 0x38c40f8b750cfe 0xe428f8c770b0e))))) (q (q (q (q (w 0x16e42df8c6100ee 0x2a9a01cc1e30092 0xe461540738d4a 0x3042cb40398092) (w 0x1e542058a3b098a 0x318c0f180490b72 0x30ac0d080230072 0x1cc1c540398092)) (q (w 0xa7415186d503c6 0x1b42039c0490b72 0x1cc05e8077864a 0xe40248b2d0092) (w 0x1a0414d86a88073 0x12401c8c2a80e7 0x1b3a01cc0490e06 0x306325807f17d2))) (q (q (w 0xb4c5f082231841 0x39458540e38c96 0xd4c15c8beb0896 0x13c077c8bf135e) (w 0x14cc0da80a9031a 0x1242dc80c11352 0x3061a2864b1356 0x9fc51e820f06e9)) (q (w 0x1cac5f586cf01ca 0x26ac45f89af06a6 0x1e5432583451352 0xdc20a0c0490b72) (w 0x3040a0420f97ae 0x318c3ca81570a36 0x57c0f180490b72 0xf6a060c0230072)))) (q (q (q (w 0x1c18d824917fa 0x88c1a083370212 0x5cc61080e30aba 0x38e169864b02ee) (w 0x42404182491701 0x2ddc4d741418076 0xcdc452804317ae 0x38c049831d0682)) (q (w 0x10e266897d0b72 0x2cac0b483410125 0x16e407a88b90086 0x10e0f180490a66) (w 0x24e00180050319 0x3ba071cbd7130d 0x16e40a981e31222 0x634027807f0092))) (q (q (w 0x38a077c1b50a66 0x63407783411476 0x1c02071c533036a 0x38c16880ff1476) (w 0x30402185330756 0x8e05480230072 0x3d459d8c1f18c1 0x1242dc85c30b7e)) (q (w 0x304011804303c6 0x2042011c71b0072 0x8a01cc007001a 0x140ca402394da) (w 0x153c4d740438006 0x2c0ca40c1917e 0x182431c40e3801a 0x192c11b8b1f0082)))))) (q (q (q (q (q (w 0xa644c88a728083 0x22dc48c82bf0cfe 0x1d5440f88a10fc2 0x170c2dc862503c6) (w 0x20dc63081650b7e 0x8c02485b9185a 0x104296864481df 0x6aa020c34b0c0e)) (q (w 0x2c7c0a840f580ce 0x340d5803f00ce 0x32448e415f81aa 0x1c1c54d41698c96) (w 0xd144d48c370b1e 0x36c0a342198c96 0x2a6c187814e844b 0x18141d78c3707da))) (q (q (w 0x26a458f88010c72 0x2cca11bc64b068a 0x8dc5dc423d8a5a 0x8cc117823d06c6) (w 0x2d5211bc3450c96 0x31b440086390432 0x192c1a289a9163e 0x260c1328bb88433)) (q (w 0x240211ec64b1002 0x91418a8a9901ca 0x13145848bb905ba 0x192c4d480e3047a) (w 0x1645d7804302a6 0xd140b4819500a6 0x10a2021c1b50a66 0x1c10e40e381b6)))) (q (q (q (w 0x260c11e8bb90016 0x14420b4c64b1352 0x1f9211ec64b0e0e 0xc5418c82dd04ca) (w 0x8a403181ab0266 0x26a40b4823d1426 0x5a6296864b068a 0x3418c8263028d)) (q (w 0x10c0b480d501fe 0x8641d1852d01c6 0xd144d481e3046e 0x57c0b440e38c96) (w 0x8641d1852d0086 0x192c1a289a90082 0x1c0c0f180e3046e 0x3bc01180490152))) (q (q (w 0x10e110839c8083 0x78c024880d0db5 0x8c02080ef068a 0x1dc50880bc8083) (w 0x78c48c867d0d76 0x1b6c2dc8c5b103e 0x1243818049185a 0x2a60f1865e80ef)) (q (w 0xf4c197851911ed 0x12bc1c58545090e 0x1bc41bc8377095a 0x19f414c89670d76) (w 0x78c4668a570d02 0x1f844508165099a 0xe2a05ec5b910b6 0x245415240e3974a))))) (q (q (w 0x193c38c82751252 0xc6432982270476 0xddc071831d065e 0x38e0f1864b06f2) (w 0xe2405486af0d75 0x3c407140ef83c6 0x216c05e80e501ee 0x13342dc88a10fc2)) (w 0x124630816501de 0x1242dc883718ca 0x8c616804100ee 0xef)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,846849518089030855946956030024),(16,67103352702715123545047175),(17,552185942137020966819791904799),(28,8412526040113757683728),(32,616561545074634131271546576927),(33,9076626847211648532614),(36,46),(57,10588683330128273858582),(59,552185942136867813643988107295),(60,4665484109443757495728421985124487),(61,1582191371073917348503010435743750),(73,981871590655615111),(74,1764730584649793254458840997609486),(75,128654941454504),(76,284753715345052483775252078606),(78,8191178615430451511443),(84,240180014879807538118283968526),(90,12618009843415447429145),(91,282270278373146871828672757766),(96,1990883),(103,64383048328715367900954771),(107,36574286124867380446691360),(122,66498483964537087903039633),(130,8191178615430451511449),(135,27808651550416138681237526),(144,963870386419859607),(146,1040450275608510671),(154,1827031),(160,8523328107792261324935),(189,136354140217501),(199,981886983952629915),(200,7822338331537795268742),(205,86742825899817444212711450),(207,212523165492200682788326650029407069528578917757329434),(208,1490998),(210,121508115734677),(236,79167052046361),(263,8412557571358731862170),(267,10994736874783114616842),(269,194620672491619),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(274,55617266144289887205113992),(276,92918531571846),(277,95117554827398),(278,99515601338502),(284,16242262243),(286,564568062317802997755004911762),(288,10847144907794660253702),(293,100066833784966),(294,126455112851590),(297,1116992773347090489),(300,1026919682631098536),(316,13282160193960348811304),(320,1058470170803519626),(321,128654404575370),(325,1094503917571096746),(332,86742825904327641916506138),(336,19647258443764787920977935),(339,117269494144196338226946082),(343,105562780344367),(353,1121531561642492085),(354,11289920813158069854226),(355,11289920815357093109778),(363,133603213394067),(364,837769598330101906),(365,1089971177462849682),(371,68916963049799721508454542),(372,62476170255734852596722090179832643650),(377,15705358563),(384,12987052816778589241376),(385,11437499272096421175334),(404,11806208973589042167833),(417,1121521114201645228),(428,1116998273120780440),(430,9150454355355390812312),(458,1121502421899878560),(460,16617195862012337906097615703833329682),(463,1282437145588709876344517400990511179273355296),(464,14794739153262386675778),(473,1094477526137757862),(474,12027736546106405347334),(478,73148535482366097423524041),(484,8523395679932774531207),(485,12617969311018801094687),(493,15705358383),(500,1121531561172869304),(503,34760233285634986286137366),(506,1108012515953549478),(507,12175328513094859710474),(511,129207784661197),(517,240187873930778806523334483997),(521,1058448728715903115),(522,981870484633411611),(523,124523344331401877609070604),(527,62871706699349633019265160),(528,68916963058805820916039834),(541,71032730763035317487394954),(544,7933036814230610911367),(551,113259362132049),(552,927820695659610193),(553,128655411265708),(555,16926990841650492131713038),(566,1121523315976560841),(572,74357904050860643079897238),(580,1572928),(582,123615100291544634567647238),(590,1108019114164297941),(591,55616823422433217888854151),(609,609135416291474911569611686038),(621,1121521666105204940),(630,136354006220952),(631,869296444452053046),(632,16309256373),(655,537320986753730234229943689230),(657,1026942225773822109),(658,16712098012),(659,12618090910408166268950),(672,12618090910408166268998),(678,9076798001594171072659),(680,1117027414004367540),(681,16577749175),(682,3579064710499651502097),(683,3579060201952221806617),(685,206716307021912),(689,136905708314840),(699,9076838540037124964486),(706,1117019159009239136),(707,136903694557337),(708,9187586561223779950761),(712,1121529913314574513),(713,136355079848104),(720,1094504467595583658),(726,1058458625931321514),(728,130307833036972),(740,16376012973),(745,136905507037415),(749,1117028513717313716),(762,13872496542212319518776),(763,14765465781),(764,74357350589983389159514265),(774,69823878784447326914666650),(791,74962477654648147347710150),(793,15638143161),(800,102816753819818),(807,14351864145614343323654),(808,71032878404550149320851595),(810,2312442300355490579888528234397714),(811,14942159955973048975366),(813,15089887040847405711394),(814,3449143),(816,3514655),(817,3547451),(820,1117028513717321907),(825,3449113),(826,3514649),(827,3547417),(828,12885426223),(829,3416349),(830,3383583),(834,2810177),(835,3547423),(836,14499591230488700059682),(837,14794739135668052885538),(839,3187043),(840,16309272759),(841,14352026281799475060742),(843,2711851),(844,3383607),(846,3186995),(848,215418493826497826570983694353),(849,16309256405),(854,3547447),(856,3416379),(858,13872496542762679066649),(860,711649014735487006),(864,3547457),(865,3187015),(866,2028448957264014187361744988487686),(867,14942313105852063088706),(868,1035908187906162790),(870,15052993570294320398402),(871,80273610948720),(872,16643981359),(874,1116954284601581623),(875,105563720646689),(876,702641815480746012),(879,284755528881373903497283764246),(880,3514711),(882,3383643),(883,2842911),(885,3514715),(887,1116991675178483832),(890,3514721),(891,1053922586415644778),(893,15839207605),(894,16510574799),(895,262474119589653374185372729350),(897,1687599),(899,1026919683100868776),(900,11806208973589243494429),(901,3383667),(902,3416435),(903,3449203),(906,1067478470241165512),(909,206),(911,995415378108162204),(912,14161502355),(915,4464634531228745654297),(916,1896081970556502072),(918,8191070527389791625366),(923,1108019114164330709),(924,16711925943),(936,1523770),(943,810742502202212376),(945,1116998270905163831),(949,963870386016215063),(958,1108019114164265138),(959,702645111263445025),(968,8486340029205837258813),(971,1827035),(973,134152969404589),(974,134155721203912),(975,1294366),(989,999912926259847239),(990,8191286701821508403345),(992,819735405792378934),(994,837768498281513018),(996,864771402066083904),(998,927821796849270862),(1000,963869287847886934),(1003,80273610948704),(1004,279794095952418218034696757270),(1006,119861331779735),(1007,74357941011906633402073300),(1009,36573843362462369216593952),(1010,136905507012792),(1012,981886983818403975),(1013,13825916982),(1014,1040450275608486035),(1017,8191178615430451503246),(1021,1117025764199792812),(1022,8191286701821508370577),(1023,12765583798204147130397),(1027,116009685147786),(1036,869291496448450713),(1038,15704965174),(1040,1945650153290137632),(1048,9076798001593969664135),(1049,13825998912),(1052,19647110820264355939139598),(1064,648579922146877455),(1077,15705161775),(1083,14315123807345938333762),(1101,1035926881885814886),(1108,8412701699739739078795),(1109,1917158),(1118,15436726385),(1119,230),(1120,125359158403281),(1121,999912930287362190),(1122,103),(1123,2629919),(1124,8191286701821508403339),(1125,136349643309145),(1126,10551947470165694996502),(1127,5801383230797183359292692140400662),(1128,770202407363797126),(1129,981870488190181403),(1130,8670969627573977489550),(1131,1589806406348177440),(1132,1292568830941724704),(1133,12550815771),(1134,3449209),(1135,1094475876803010707),(1136,74357129233564152190124167),(1137,1026940026482163865),(1138,8191340772507713495199),(1139,1544752266454679566),(1140,36574286124865180886564896),(1141,12986944725439260139551),(1142,2892063),(1143,3088695),(1144,1035907085978312785),(1145,711647912471961630),(1146,8191345281055478464651),(1147,2028448957264014187371642338213922),(1148,1058466873409683663),(1149,1107986123713880115),(1150,74962477654648147347570886),(1151,8966117539901095993546),(1153,74357461329000674490499214),(1154,68916963049800271264268430),(1155,1026937277300465809),(1156,1589837196700614712),(1157,133603213631658),(1158,11806425149669892284448),(1160,981870488190722141),(1161,106114214731921),(1163,9076838540037728952455),(1165,702623118883528763),(1168,9113623905506985975943),(1169,609135416291447883923727786119),(1171,2464388891940757478950471738584567898133774368),(1172,86441775180659589822799886),(1173,14965661726),(1174,65288783476248604570755208),(1175,1094477525801844870),(1176,11437526296992653131814),(1177,9076798001593903030422),(1178,10551974489564368805902),(1179,837771247731761298),(1180,16375980203),(1181,2629947),(1182,1121531563454644402),(1184,869297544836251801),(1185,15503966423),(1186,8191322730618527359118),(1187,136902151168176),(1188,963850593868234838),(1189,55314591967526261657600136),(1190,2892097),(1191,279803768724115271212572344337),(1192,1292586425543950368),(1193,2892123),(1194,2842939),(1195,2580767),(1196,1040449725382910154),(1197,120959232483488),(1198,1094495120404332698),(1199,29319845722916825407553565),(1200,968375087236792467),(1201,2810167),(1202,1292563883072208918),(1203,3449175),(1204,2810143),(1205,26599578080260235488083990),(1206,3383639),(1207,3088727),(1208,2547999),(1209,7896026205551691227270),(1210,125359158419656),(1211,1117010367546597430),(1212,2892119),(1213,13825720350),(1214,229),(1215,8191075032089131950227),(1216,8191196629828960985235),(1217,136905506881720),(1218,869297544769192109),(1220,7932924197847889485967),(1221,136905506963634),(1222,986406526632845459),(1223,3416411),(1225,1544785255830536218),(1226,914317595439652998),(1227,67103057766500567490887814),(1228,26599578080260235488075790),(1229,9076766473647597731975),(1230,15704768542),(1231,29319808829438021958082586),(1233,777520038599202472565867233302),(1234,932336942758183047),(1236,136905708314808),(1238,8191331763658922524814),(1239,234),(1240,122610244829238),(1241,15704260655),(1242,1917024),(1243,14295900304),(1244,8523395675534191083655),(1245,11806208971939372072977),(1246,8191322730068637335705),(1247,2842935),(1248,3039543),(1249,65289669010057027776749704),(1250,1094503917571219669),(1251,8966117539901095518355),(1252,102816753819802),(1253,9150454355355659141272),(1254,2028404384168011861222355525255174),(1255,16242229475),(1256,75264709163593900121309396),(1257,8191291231259122057351),(1258,986375739971518560),(1259,4464580488031405129753),(1260,6715326495140123959319),(1262,999920078253801619),(1264,932333094467453063),(1265,129207784136843),(1266,9150310227517561577527),(1267,8670969634171181908110),(1268,71032804635591001771688075),(1269,13651113095329869389874),(1270,1103503419372044444),(1271,1802357),(1272,135797739880502),(1273,16712130787),(1274,8412715217139449544904),(1275,1585388571379564576),(1276,14765433011),(1277,113652014096591921078534176),(1278,11585073225236054728730),(1279,1103514963975757970),(1280,986391134678106271),(1281,932332543839166510),(1282,1693481561116835896),(1283,1040455769877454919),(1284,5030649197838462411066895628681394),(1286,9664208945),(1287,1099011913835569335),(1288,11806208971939372072975),(1290,1094498968359362743),(1291,1040449725315760270),(1292,133603213615274),(1293,1117021912755003565),(1294,1121523315976364201),(1295,1116998273120706712),(1296,8191286724913869873287),(1297,13872496542762007986201),(1298,75264709168099699443040456),(1299,9076834012796655157382),(1300,8191075032088930558091),(1301,1094477526070509718),(1302,12987016787981636993041),(1303,8191286722711960797323),(1304,8966117539351138853014),(1305,122601586933807),(1306,1058466322915647686),(1307,1121531563521802409),(1308,819734300642762767),(1310,29319808829410534100279318),(1311,869297543158374545),(1312,10551929440923711389721),(1313,106115020095641),(1314,1292583676697788442),(1315,16926990841650492131688462),(1316,1040449725517127830),(1317,120409074057375),(1318,1544788004408262688),(1319,29319698144468883111936022),(1320,106115221397657),(1321,1121530463204991160),(1322,786479),(1323,29319698112917294823981078),(1324,29319698112917294823981070),(1325,106114483224721),(1326,10551803340134145040406),(1327,14765695187),(1328,990879889489027212),(1329,9113587888804125139090),(1330,29319845736440270149648410),(1331,8670996659617572446408),(1332,15772385453),(1333,986376289995956366),(1334,79),(1335,1544765462205054998),(1336,9076843046386135392391),(1337,26296202859679909463449626),(1338,16926990841650492131721238),(1339,26599578134303431016497166),(1340,26599578080272879938953242),(1341,12550750355),(1342,10551947455322220896270),(1343,15975290227836303171606),(1344,5829873742162616893457),(1345,9076838516395678572694),(1346,284744042757759830836367278102),(1347,122060489269402),(1348,55616491349509745386070151),(1349,16712098014),(1350,999886538786652193),(1352,999912930286379079),(1353,8670969634171249090695),(1354,1103514961828012178),(1355,29319845686869884500393998),(1359,74357129233564151586283658),(1360,4990044759108075033841701747089430),(1361,10551929453568162258970),(1362,999901932352168093),(1363,11437373169657520111647),(1364,289712427268365160154757873716),(1365,29319845722928921511723030),(1366,7932816107058786025568),(1367,98416425255046),(1368,8191291231262276378759),(1369,2023667),(1370,1089990971155439762),(1371,8412701699742960402574),(1372,16712098028),(1373,4908892835657731691631724427624587),(1374,11437373169657520209951),(1375,8670969628123867496587),(1376,1040455773166624934),(1378,74357904041848494076903570),(1379,36573216146123571549315086),(1380,1544855626588028984),(1381,15503966391),(1382,68916963058801972490772634),(1383,8191075032088662122631),(1384,932353985255563403),(1385,1121531562582278357),(1386,8043465016613079097377),(1388,66498742309027761852973196),(1389,15503909023),(1390,1062978719844114637),(1391,9076766475296865173639),(1392,12986944727638820380743),(1393,125359158263965),(1394,968376734960574611),(1395,609139647531830052522932469958),(1396,16510542031),(1397,7932816107608877383704),(1398,8523413693780991590534),(1399,1094504467595583690),(1400,1108019114164002994),(1401,8191340745017036750987),(1402,16510476447),(1403,609139647826833824367904964742),(1404,869297543963713689),(1406,8670996655768945770638),(1407,106115221397649),(1408,14905428604010761609222),(1409,995415927796752562),(1410,16309346526),(1411,1108012517094400166),(1413,29319845686869884500394006),(1414,129205166907531),(1415,73148203431966121018425546),(1416,1094503917638443206),(1417,129205167038618),(1418,16711999710),(1419,9076843046387410452648),(1420,74357866968201516813566098),(1421,134155050057884),(1422,111829918476942290041921591),(1423,1121521666105114777),(1424,1108011416844623974),(1425,16711909557),(1427,1089973926376145066),(1428,3579060207452397232153),(1430,12214255663),(1431,65288783422205408773849233),(1432,120410080534685),(1434,15772000349),(1435,9076892583234062704787),(1436,1445708812606111776),(1437,133603213631642),(1438,9187586567820447015093),(1439,53199119357155448965939336),(1440,932332544577454225),(1441,963870386017198219),(1442,1044962122311327951),(1443,1818839),(1444,2040055),(1445,1026942225639629000),(1447,1089992620221554834),(1448,932325396946477102),(1449,112443752355270242096283730),(1451,16376488109),(1452,8670969628123868012742),(1453,1040445877024710791),(1454,136905507037410),(1455,62871706577752443885592712),(1456,931027628072796158036596424736),(1457,106115020071065),(1458,93696068076206599713513494),(1459,9076843046385531363497),(1460,1040449725315375251),(1462,26296202859679909463449614),(1463,133055739748507),(1464,810742502202261534),(1465,12953518113),(1466,10551929453568162258958),(1467,136355684114605),(1468,136355684122804),(1469,8191196629278802469006),(1470,7084391984856363483200),(1471,999919527357014163),(1473,9076892588182670459046),(1474,9076892588182737838246),(1475,995415378779332754),(1476,716157561896435770),(1477,8191322730618527391891),(1478,549707643727069530858540056710),(1479,102815948292235),(1480,999901932352168075),(1481,16376479916),(1482,55617118610871343442477204),(1483,15704989877),(1484,9003105606939358675099),(1485,107),(1486,8670969634721742692491),(1487,65289410570967669760229521),(1488,65289410719586457463455889),(1491,136902151110825),(1492,1121523865061089449),(1493,1094503917571219657),(1494,10603585566),(1496,1058466322915647630),(1497,136355079921832),(1498,136349643120727),(1499,136353804386393),(1501,9187347845151808798750),(1502,1121531562515153048),(1503,16510574751),(1504,1035908187906162735),(1505,7084252339176946802713),(1506,9150693073077031731366),(1507,8191075032089131860107),(1508,106115221414045),(1509,103371201321300480420937750),(1510,103372086783084842814472214),(1511,8043492070650799120522),(1513,7896102766745155199122),(1514,124806650757288),(1517,103367400738063698075312153),(1518,986403781008244890),(1519,720662262377971805),(1520,9076892561791237152903),(1522,103367622207080622914215958),(1523,66800641754068787391594651),(1526,16309215439),(1527,11437499272096421175318),(1528,98967590600800),(1529,684626314707345437),(1530,66498447125093785481150608),(1531,711654509138894875),(1532,6862891406993494630427),(1533,9150620988537844391975),(1535,11806208974138932191257),(1536,925792),(1537,96),(1539,13825212463),(1540,122606217592879),(1545,74355800923858063028699251),(1546,932347937874485393),(1547,8523395675534191108231),(1548,8670969634721743102099),(1549,8191075032089131884683),(1550,8080624277619236724887),(1552,74357904041852894002430098),(1553,117570471175457090184601610),(1554,15975290227836303171598),(1555,136902151151776),(1556,213862125977699),(1557,14362001455),(1558,1753174),(1559,950361788171845811),(1560,7896026205551489368087),(1561,129206173704365),(1564,8117346603139205333137),(1569,19647258389713345988182033),(1572,6752197464743610499168),(1573,122610244124719),(1574,14630608986),(1575,5030488239638239906944322068209696),(1578,15436726319),(1579,106394622148047674540294161),(1582,75264709168094750700929176),(1584,14966013999),(1585,1826906),(1587,12550774955),(1589,1121531561642467481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2547897,get4 s2547897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2547897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc436884cd13f5 0x1a0433e838511ba 0x31840b289290152 0x16e441b8077053a) (w 0x10461681e30092 0x2cba011c1350046 0x312c02440418682 0x8e0118c0280ef)) (q (w 0x15e2054c061014d 0x2f6325826f04c2 0x38e0f781f70e61 0x122077c53b0e05) (w 0x8e01180f19256 0x3fe19284cd0c59 0x14ec0afc86b0091 0x866077804882d3))) (q (q (w 0x89e407832510dd 0x2c003800d0db1 0x139406e814a846f 0x1c00686ce84b7) (w 0x7bc3c342638016 0xafc23485d684eb 0x228442d88f6851b 0x30bc2f542a58fc2)) (q (w 0x1fe2154c64b0bd2 0x53a155c7ad1812 0x170444742ad86ae 0x170c3f742b990ca) (w 0x16fc42642dd9096 0x1c4c34381bc85cb 0x8e0118488863f 0x28f2190c1d70f09)))) (q (q (q (w 0x192c541432b83ae 0xd060bb87c8865f 0x92a1a5c28f04b1 0x92e3258bc5000e) (w 0xd4e28d895114f9 0xd8e0eb81e10e61 0x30821bec02d0291 0x3411e437f8e0e)) (q (w 0x8c411982ba847b 0xd8c54087328703 0x1b242da86ce86c7 0x1ac432e89a2870b) (w 0x102a1cec67f0d02 0x16e436743ab83ae 0x92e5ea824a87e7 0xa3c14b85a116f1))) (q (q (w 0x16e445f88a30496 0x81c528839306a2 0x26bc011804916c6 0x190c1fd89ec8497) (w 0xaec14b8c330c8e 0x14cc1c8838f0416 0x1ed40eb8c4e8817 0x16e452a8c610f2a)) (q (w 0x14ec125840b06a2 0x14dc61680230092 0xd4a125c9af0e36 0x147a206c45b00de) (w 0x161c3a9891100de 0x14cc29b8bad1856 0x244c1a68a5106c6 0x10a602485b90a76))))) (q (q (q (q (w 0x29441b18c4f18c1 0x16e429d8913069a 0x1c6c12584290092 0x14dc2dc88790046) (w 0x12452a80490e36 0x294420589ae8497 0x8c125833d0e36 0x21e420687448817)) (q (w 0x1fd43c487a910e2 0x13342c388b8881b 0xcbc0728a3d098a 0x22fc63087b50f2a) (w 0x102c48983630b72 0x8c125833d14a2 0x1034024871b0a76 0x14dc205891306c6))) (q (q (w 0x294438d853b0a66 0x300c011824b067a 0x181c62e86448047 0x213a197c64b0497) (w 0x1d9a19ec77503ea 0x1d6a1b1c1e303ba 0x1492205c1e303ea 0x103632585fb18ba)) (q (w 0xdfe0068bd506fd 0x77439782b50ebd 0x75c3ac442983c2 0x7a43bd445b83ba) (w 0x28f222dc45b0eb6 0x1dd443c879501d6 0x133c2dc802318c2 0x8c3cf8c2b0eea)))) (q (q (q (w 0x8c22d85b90a6e 0x15fc0628bd2898f 0x9ac45f83190626 0x309441b44d584be) (w 0x1d4c50d882100de 0x16e44d78c610576 0x139e37889f689cb 0x1392288c97d0479)) (q (w 0xe441c7820909aa 0x13960118bb70c96 0x20da131c8a304c5 0x98c50d882114fe) (w 0x26bc630877501d6 0xcec43c85b90046 0x8c5db84e5066a 0x131e26385b90a6e))) (q (q (w 0x144445b892714d1 0x1f8442d84cf09aa 0x22c4197840d18c2 0xcfc6158775128e) (w 0x170c29b842b0c96 0x1e7a197c5b90b7e 0xcbe011832f098e 0xcd419d84290f69)) (q (w 0xcbc0e883910726 0xcbe01186790b72 0xcd6383825906dd 0x1c0a161c3390585) (w 0x1d3401c432f865e 0x1d640f987308073 0x3bc197433997e6 0xa2c1498aee81df)))))) (q (q (q (q (q (w 0xcee15a8262865f 0xcfe15b82090729 0xe560f081f30eb5 0xe5439981dd0e5d) (w 0x1dd40f48794872b 0x6bc25180e0881b 0x187c37e44298352 0x1356383898a898f)) (q (w 0x2332272c06f0131 0x22fa288c52712d2 0x3bc28ec64d0c3e 0x18bc260451f8706) (w 0x161e1048a5a8a7f 0x1bc3a381650e79 0x88a2c7c1bb036e 0x14fa2cbc1130236))) (q (q (w 0x256229fc3c31642 0x2ecc09283bd183a 0x2c845a2862f11fa 0x16865e285650786) (w 0x130229fc5650a7d 0x17245c945eb8786 0x182614b82ba8b93 0x1dd2312c0310499)) (q (w 0x23343c546298b72 0x87c2d2462f94ba 0x8de3c782368ca7 0x19663ba84cf10f1) (w 0x2bca32fc16d1191 0x454567466580fa 0x262408c81cc8cd7 0x162630885888cf3)))) (q (q (q (w 0x2762341c10715d5 0x5dc5c7468d85fe 0xcee15b833a8d37 0x279a352c61d1205) (w 0x7ec60d46a98a66 0x199629a86648d5f 0x19e223cc61908f1 0x77c62146798a72)) (q (w 0x14fe29b853e8d6f 0x1682365cbe706e5 0x156c17445a18a6e 0x1b6e29c894485d3) (w 0x2f82380c1fd14d5 0x183c59e47198c36 0xd4e0eb83528e57 0x168229fc61d0a7d))) (q (q (w 0x150442b45a18c3a 0x1cc21cbc39710ba 0x962398c7470a36 0x56c4cf42598526) (w 0x1cd614782828e67 0x27823a0c6af0fad 0x147c52a4745822a 0x224c2db88648a3f)) (q (w 0x88616882208e97 0x1d5641484cd1059 0x22f445685c110d9 0x74e0e9878c8b83) (w 0x2b0429f82650b41 0x16d44474265968a 0x13345f8453f9126 0x224a2d0c7d10dde))))) (q (q (q (q (w 0x1bbe45c8879099a 0x28b23c4c2d112c1 0x159c394478f83c2 0x1e923d4c6810e53) (w 0x1cfa205c3630816 0x7d43b247cf83e6 0x5e45664765904a 0x1fd628d86de8fa3)) (q (w 0x83a400c085039d 0xd02107c37304f6 0x1e940eb878502e6 0xb4410f427b96fa) (w 0x1b621a0c37306e2 0x2aaa406c17d02de 0x144c28784630a2a 0x208603f8abe9023))) (q (q (w 0x51a414c7cf0ecd 0xa0242ac0d5040a 0xc843d248578802 0x30b431084be8643) (w 0x6a242ec4c5099a 0x23745b0485f840a 0x218637c86f30d82 0x15242e585c70fc5)) (q (w 0x186c59b45cb90c2 0x7bc0f1877a8fc7 0x78c3d343218642 0x14a42864861907e) (w 0x212c0f187b090d7 0x1ae60f186b890e3 0x21d6190827b02e6 0x41235cc6b90f91)))) (q (q (q (w 0x170c3fb410583f2 0xf940a6489d9106 0xdec1b4489f87c2 0x32406585f086d3) (w 0x7dc0fa872e8be3 0x22962e188709147 0x9ec0c081ef1019 0xc840bb887484f7)) (q (w 0x21d64528048901b 0x1cfa36cc1ef0db1 0x38e071878503da 0x1cfe3d781e31091) (w 0x1acc1c388fb06cd 0x108451a47af8d7e 0xf1c4e748a58802 0xc20086a90502))) (q (q (w 0x22ce14186409163 0x1456f84831335 0x15fc3198316917b 0xc5e3108ac10bce) (w 0x179e00481891575 0x2c3a319c18311e9 0x2afa20ec3a9083a 0x88c56048c9810e)) (q (w 0x1fb61e187ed153e 0x30c22f3c4030bcd 0x45c567468d8d1a 0x23de08189e091eb) (w 0x2d6c10e82291789 0x1b3a10ecb5b0446 0x2c9a47dc17d0302 0x28242f648fd8c1e))))))) (q (q (q (q (q (q (w 0x240e016857a9203 0x13023b1c7631015 0x13ea015c02b004e 0x2334373890f82ca) (w 0x1dbc0ec87ac922b 0x218443241d9872a 0x22440f1884c90c3 0x20fc0fb87429233)) (q (w 0x24643d9491d90ca 0x246656a88428f67 0x2a8248fc3491791 0x7c43a44925864e) (w 0x2132451c8a30ede 0x2fc2493c83f0b7a 0x158c5124929984e 0x24ae1df89228ac7))) (q (q (w 0x21143c681d50f59 0x16f444843218642 0x25940db45bd90ca 0x3540808148927f) (w 0x1c7e1d1871e928b 0x11363d3844d0f69 0x1e9e43185b7110d 0x20a645188291089)) (q (w 0x24b2431c02306a9 0x20fa16cc2d9126e 0x246c427427584ea 0x24b6129838a9237) (w 0x2b8a49bc49b1635 0x5cc10f494792fa 0x25464858b3b00b2 0x5bc4b0c5391379)))) (q (q (q (w 0x12542508a0e92cb 0x9d613a8864930f 0x26263ca81ef1125 0x13522c8c2670b21) (w 0x10b454b44d597aa 0x10c42a34435886a 0x1b9434386f10372 0x10d621a84fd0dda)) (q (w 0x1e824c5c6e1095d 0x6e2346c76b0d1a 0x25a4258495792ae 0x266e309864c9323) (w 0x267e0db88cd17f1 0x1fb24d0c06f0375 0x196a4d1c5370056 0x1fc223432d865a))) (q (q (w 0x14dc08d88e0934f 0x5560aa81b891c3 0x26ae0018009023d 0x2e624380b90d89) (w 0x121e24780b10d89 0x26ea247c47b1491 0x14dc2f546c59672 0x4b405881b68bd7)) (q (w 0x16e440240b181ce 0x23040a840e7916e 0x36c0d448058356 0x52446080ae937b) (w 0x28605081b293b3 0x168a0c0c1810825 0x1fc05444138846 0x1840b681aa8153))))) (q (q (q (q (w 0x276e10081c88847 0x2c524efc4d90a89 0x254c27e49e78a76 0x27b6293884292a7) (w 0x16024fbc70b0bad 0x27dc37849fb8c3e 0x24f6307893c93ef 0x1f22077c0ef1089)) (q (w 0x6f2504c1170222 0x258c2574a0b9322 0x286e23484fe9427 0x2c9a373c6e709fd) (w 0xafc41b4a258c82 0x28f64b484ac9477 0x2402535c60f0bd1 0x154e2f785ed0aa6))) (q (q (w 0x27422f7c2530ec5 0x16ec44847638c1e 0x25f419a45bb911e 0x18bc4cf882a866b) (w 0x1408a8b188c5f 0xb0e30a82c29123 0x12b2113c227107d 0x85a480c4d301d6)) (q (w 0x12c20783f70d2e 0xd9c48784ff050e 0x1c4433186eb06d6 0x12e0b285d70e26) (w 0x85e0af854f0b81 0x236c143c1db1481 0x10045ee43f78d0e 0xf4084894a881f)))) (q (q (q (w 0xf8401184ea807b 0x260c58f8c5c8cc7 0xb6e06682da8d2f 0xa3c14b8ab91449) (w 0x13f628d84fc91b7 0x190a28dc6fb16f1 0x14ec223460b8c16 0x32c23f494b810a)) (q (w 0x2c724cfc4950a0a 0x3e41e58bef0c4e 0x1c3c4b386ed0d5a 0x2c12313c4690dd2) (w 0x99c1a546ed8a66 0x15221a5c3930722 0x25e4293470f899e 0x151a4bcc4cf0a92))) (q (q (w 0x56c27e495392a6 0xa2417589cc89fb 0x2c409682550026 0x27360dd812f0716) (w 0x115622a845910ed 0x27460b981770d9d 0xe1a53ecb970ff5 0x78c44949cd939a)) (q (w 0x44c08d86ce94ff 0x221c0b288369503 0xd8e1b188449507 0x15ea547c27f06e5) (w 0x185c5c243c18782 0x2a664b18bee952f 0x2a760768a9b895e 0xbcc321859906dd)))))) (q (q (q (q (q (w 0x176630b85d90bca 0x11822f2c0ed12f1 0x10dc2574a9f87ce 0x2aee4c881b69557) (w 0x107a4f4c40113d1 0x8145cf441f8832 0x2b0e20088c2957f 0xd2a2f5c61d0bd5)) (q (w 0xdcc0fe8bc91392 0x5cc0d44acf82de 0x2b5e4b680b495ab 0x2682050c0a30141) (w 0x15fc45f41df83be 0x1854017830f07d6 0x162c45f49a18442 0xc2c30a89a10c76))) (q (q (w 0xd8e0ed83629343 0x102e205876f0f5a 0x6323cec6050f39 0x29a4589897515c6) (w 0x21cc1f7887e831b 0x6345ea4895912a 0x27ec2bf858d0472 0x18544d489a1117e)) (q (w 0xc2c16482d105a6 0x8840178115061e 0x26864f688408617 0x47a209c4190825) (w 0x224a26dc4db163e 0x16e402449ed8cb2 0x22fc4f3870293f7 0x2232401c9fb1006)))) (q (q (q (w 0x1144449473f8e7e 0x101411c444f889e 0x47a228cac1142e 0xc4f3c0230a6e) (w 0xc2c401871b0c9a 0x1d3a168c61505a2 0xc2e42587b10d6e 0x18544d483451779)) (q (w 0x1d3e3bf87f88d6f 0x1f7a3bfcbed0e35 0x192c39b85e90a02 0x17a636f88868a03) (w 0x1ec641b85b7104d 0x1223efc5b51125 0x3b4257451f8a3e 0x1b2a4d4c4cf1007))) (q (q (w 0xdbc1b989f90346 0x112420c844693f3 0x17262fd85c88833 0x2ac2534c2030ff9) (w 0xc62126c24d0c4a 0x118c25542d185a2 0x2ac61198b268c4b 0x15123cec3a50f39)) (q (w 0xb441894aeb899a 0x2240e742d18c2a 0x9662b0825895df 0xc822b0c9a7132d) (w 0x21ac19049978a52 0x24364868048934f 0x238247fc53111fd 0x17ec53548e18c42))))) (q (q (q (q (w 0xd8e094836294d7 0x18ca280c77f0a01 0x7ec21146338a66 0x25fe0fc897e8847) (w 0x1e72472c53511c9 0x14ec57743ad875a 0x1076213841c8f3b 0x24aa213c5330bcd)) (q (w 0x18744d145e78746 0x23f630a88fc9257 0xc623f6c5370fd9 0xc2b049a38c2a) (w 0x2e61cd80b88ac3 0x63218bc3171491 0x14ec464418d846a 0xe6e1d385e6846b))) (q (q (w 0x1fb21d3c53b13cd 0x14cc45245e78c3a 0xc5e1e183168fdb 0x22961a68347000d) (w 0x232629a81710e59 0x15e5988057038d 0x17b24f3cac90959 0x19145cc899f0bb2)) (q (w 0x133406b4ac986e2 0x230c38a844495df 0x10a602684288e2b 0x13fc27c815317bd) (w 0x1d963b2882c95f7 0x74e22d81d30edd 0x277e3d689df0f71 0x6540c7804f0365)))) (q (q (q (w 0x63e0298194809f 0x8f2584c02303b1 0xc8211ec51f06be 0x213a589c1d1035e) (w 0x22e236ac81f0daa 0x161c5844b198b6e 0x215608088549613 0x6b24a2c8e31289)) (q (w 0x2d3c289404f809e 0x9642d24b218a1e 0x100c3e842598b3e 0x1aac1d8898a8fa3) (w 0x159c2b789d69317 0xc244b184b093af 0x21140f5874892c7 0x1ee2071c0e30f1a))) (q (q (w 0x67a0f5c75b0662 0x116c3d6419f87aa 0x2b5606a8ad487ab 0x1c9a4aac95513f9) (w 0x183c2b14b2588d2 0x18642a886429657 0x53c17b8148965f 0x55c5fb87829663)) (q (w 0x24020abc4151056 0x29140db441592d2 0x28de2fd8a3692d3 0x1e1e3c3837b107d) (w 0x27be38689ef1639 0x210a522c51f1395 0x15fa58ec76d0646 0x91612283b304de)))))))) (q (q (q (q (q (q (q (w 0x7563da81d50f29 0x19b20dec9710379 0xd406983b50d86 0x4b4097848b05c2) (w 0x2b1c34080bb0ce6 0x4ba01ac4d30376 0xd434080170ce6 0x134c07484570376)) (q (w 0xa444854017864e 0x2ee58c886e806b 0x259c257842f11d5 0xa4633e86f10d02) (w 0xe1c2a3819f0a89 0x19ec35d86f10712 0x67e1bd867f0cfa 0xdc41b982cf0695))) (q (q (w 0x1a645b284ac85c3 0x153c2f843b392da 0x122e29586a2876b 0x1eb22bfc1e70f19) (w 0x213a2f8c81514e6 0x1364392862d0b8e 0x1a8e1ec84868cf7 0x4b4183801900ea)) (q (w 0x1ab449a81b7025e 0x104433d86870cee 0x20f442385490a8a 0x3a41b184d90f8e) (w 0x24d4151830680eb 0x1d437c86870d5a 0x214c3b380e90092 0x2e0a03ac5ef1016)))) (q (q (q (w 0x16445d343638c2e 0x17ec5648a190e0e 0x17ec30786968b23 0x11a4313890e8cf7) (w 0x27145d583ae8c4f 0xdf601d837c8d2f 0x1c1e0408103038d 0x147c3c6c0ef0091)) (q (w 0x7443a2840a907b 0x147c07748eb8a3e 0x2b2c28f82dc81df 0x245a485c04901de) (w 0x131c45f490f8c3e 0x9b4164835e898f 0xcc18d83190076 0x124c0a4426d8a3e))) (q (q (w 0x21ec14387768593 0x1d1436b43198f6e 0x1ed21afc51f03a2 0x2f3a249c75300de) (w 0x11fc4cf84990366 0xb4c01a8a2b06e2 0x18c411c8343141e 0x924538890f05a2)) (q (w 0x147c01182111156 0x192c2638003000a 0x8f201ac51d0a76 0x1c641228a1f1166) (w 0x29c4487855f0472 0x192c001851f078e 0x1241ed823d8046 0x1ed201ac0350a3a))))) (q (q (q (q (w 0x1dd443c88b70132 0x12463085b90926 0xd7c29d8023176e 0x9241e383630a3a) (w 0x11a4519455f806a 0xc6461682bd0bae 0x19f4385836f02a6 0x9f41c586bb06e6)) (q (w 0xb441a1831d141a 0xd8c487854b0abe 0x14ec4858249078e 0x8c215804906be) (w 0xd645f851d006a 0x22243bc8bdb0f71 0x1ed218cc87d1176 0x25e4443451d94fe))) (q (q (w 0x225445b877510f2 0x91418982bd0b72 0x2ecc4758bb704de 0x29c402484c70896) (w 0x394487854b0282 0x187c041824904da 0x91601a88bf078e 0x2f9415e83f70dc5)) (q (w 0x21e444387b507de 0x16e445b88b90eea 0x26e411e8bb706c6 0x152c0728115048a) (w 0xf1c0a0890f04da 0x12445f861f0492 0xd404184c71216 0xb4c0c68238806b)))) (q (q (q (w 0xd0c565879b0a76 0x243c2c582d10c62 0x1445f824914e2 0xd601a86150006) (w 0x5061a281091345 0xfa431c84a5075d 0x106435b8b1f029a 0xd140848615049a)) (q (w 0x90c12480290046 0xc60a080250062 0x1ed454182870ee9 0x63630a86fc8283) (w 0x165c1e483171179 0x243c12480030a6e 0x916060890e847b 0x50423480eb1479))) (q (q (w 0x22dc44387b50eea 0x242c01889fb13da 0x30b412282491122 0x18540c6823d006a) (w 0x63601389d28063 0x1102018c031117d 0x14dc4918907083e 0x1cfc01d8083078a)) (q (w 0x14dc0e8851f0cd6 0x8f6084862115be 0x282112c3370449 0x241c06e81490936) (w 0x28659f8065014e 0xcc06e83bb09d1 0x1c121803d0082 0xc8439f82250142)))))) (q (q (q (q (q (w 0x20c01d823d0e8a 0xc428f81d106be 0x1264164403d8212 0xf601e88ea8083) (w 0x2cea050c5331525 0x186c50a8c210196 0x30c207422585a6 0x147c190423d818e)) (q (w 0x9161d889a88487 0x9362bc826f1789 0x9b61f682710b25 0x9c60b6807d038d) (w 0x276a164c0850d49 0x7cc00742d1820e 0xc4e08881170d06 0x185c1da89e30325))) (q (q (w 0x14e45c541938a9e 0x73c0fe87e8862f 0xcde29c8117039a 0x2efa1a1c1fd062d) (w 0xe041c7435f8c2e 0xf16613834a8777 0x215a1e4c2f70351 0x136436243e993d2)) (q (w 0x172a1f6c1f50662 0xc9c183441f89b2 0x129626988028883 0x131e1a286150629) (w 0x1bc425787bb0a91 0x157e340867d12ce 0x72a2cbc26b16cd 0x18a43b044298852)))) (q (q (q (w 0xd8e1b180e68c53 0x18c628b851910ed 0x241c1d783b71295 0x1ade5ae80e68cd7) (w 0xcfc2c38c270ebd 0x267c2f086448d8b 0x147c6338ab08bc3 0xa3c2fd835c8e33)) (q (w 0x272a147c51f1272 0x147c1c8839311b6 0x18241ae473f8466 0x8bc28f86470a4a) (w 0x13a4010892e86bb 0xdbc321871f0c02 0xd4414b81a5030a 0xe4c5c882e10696))) (q (q (w 0x804567895b0722 0x8c38c823312fa 0x208c53987b88043 0x225a0d2c5f115de) (w 0x13a63dc875703c2 0x1cec31588ef1579 0x6f2300c1e1099a 0x1d2455e80f900de)) (q (w 0x150a0dec601102a 0x1eb447984cd1212 0x17cc0d284e9037a 0x14541b78643057a) (w 0xc741a8829702a6 0xb8452d895b0696 0x25f461683910726 0x147c02487190466))))) (q (q (q (q (w 0x28e40dc41a58042 0x23cc3928a730d0e 0x17c426688e90c56 0x145457789b4837b) (w 0xdbc13e82930c8e 0x8461681bd057a 0xc740d2820b03a2 0x1a843d641bd8a3e)) (q (w 0x145457788150e92 0xdc414982bd0c8e 0x30b40de815306e6 0x82c0e880210092) (w 0x6f628f831d034a 0x6f42f98b57135d 0x2a9c5828bfa837b 0x1bc0dd86810cba))) (q (q (w 0x208c3dc875701f2 0x30b418e8351037a 0x147c02480230e32 0x69410581d10042) (w 0x190c2ee864c8043 0x844c2838f052e 0x1932010c7190046 0x68c2ee820d0386)) (q (w 0xad414b835d0c86 0xdbc1b9873f071e 0x69638c8021051e 0xd6c2f080c114d5) (w 0x6941b9822f0466 0x1c64010828f06de 0x16642c840218a3e 0x2ae45c985d316ba)))) (q (q (q (w 0x696010897d0bf6 0x190c62e85991449 0x69411c89f30a3e 0x165c3318588837b) (w 0x181c2508335174e 0x273c4f98b15037a 0x22fa0dec1a50042 0x18ec27583e10b2e)) (q (w 0x2e9c13582670942 0x2d243038021066a 0x9ac52988be84fb 0x9f419a8ba704ce) (w 0x2d2462e428f8042 0xa3e13e828f05e2 0x37e25180bf01bd 0x832149c34905f9))) (q (q (w 0xa4c19a8ba7056e 0xdbc1e281a301be 0x25f413e828f06e2 0x126c31e41a38042) (w 0x2c6c5d3826704d6 0x292c06f8293066a 0x37e4be8acf06e2 0x166c31e88e5126d)) (q (w 0xb6c5d3826704d6 0x2b3c28f8335164e 0x9f65c9864312fa 0xe3c1c882030c11) (w 0x37c13e823105e2 0x14d45c640df8c86 0x2b742974231881e 0x1400482830462))))))) (q (q (q (q (q (q (w 0x128454a82db06da 0x299c03c821e8463 0x7040df871f162a 0x292c0c0817d0386) (w 0x80c118837108a6 0xd2c5d3825f04d2 0x18fc2508335164e 0x68c56780df0c0e)) (q (w 0x844be851f037a 0x18442bc4079834a 0x6062cc88bf01bf 0x147c593864708a6) (w 0x2e9c12f826b034a 0x8403c8b23066a 0x240c082828347 0x9ac12f81a3152a))) (q (q (w 0x2c8c19a8b27174e 0x69403c86450c8e 0xeea03cc0210a3e 0x60628f8b27144a) (w 0x147c1c983811395 0x180c1678ac88347 0x166c38f8646837b 0x111c224841908c2)) (q (w 0xdc4229836f0382 0x14ec101897d159e 0x1dd4076881e837f 0x1bc00b89988383) (w 0x1fec17a8b92802f 0x147c0d041c388a6 0x9f629d8a688463 0xa0e0c28b7f1641)))) (q (q (q (w 0x177c182898b0af9 0x2e4c53e82bd0bba 0x2eb2147c31d08a6 0xaf41b881531546) (w 0x1b8c34386ad060a 0x16642bd83b1095e 0xa3c54b8a250a36 0xe3c18e826104de)) (q (w 0x98628f8049056e 0x25b43ad86f113bd 0x277a147c4af14f2 0x24fc355875b0dea) (w 0x10fc3814293860e 0xa5e2bd864b1766 0xec4149823b049a 0x166c2cc8515051e))) (q (q (w 0x190437d81530c8a 0x74418e89c905f2 0x27e2126c3350406 0x110c381428f8b36) (w 0x234a149c96b0762 0x1c0a149c2930b72 0x2edc61682931762 0xcd40de81c30092)) (q (w 0x14ba149c02100f2 0x182c20d82f51606 0xa3e14786470c86 0xe3c051809b0525) (w 0x70c1478049049a 0x1a341308335037a 0x22fc11881d1176e 0x8428f8c2d00f2))))) (q (q (q (q (w 0x1bc2147c2090406 0x113447485490766 0xc9c3fa87ab1762 0x1d6c3dc87ad0ef6) (w 0xe3c04d80a3051e 0x12410481c3049a 0x98419a81bd01ce 0x7441018bb70d1a)) (q (w 0x30b403c88bf0462 0x26204dc0210a3e 0x5c3a340a390a2 0x139444440178146) (w 0x239a00bc0170eae 0x1db4397852700de 0x5e2e280168147 0x17cc1d984e70c89))) (q (q (w 0x28b439885448413 0x1dbc0768bcc849b 0x1514126891084c3 0xa3e37086f504c2) (w 0x16e40df83c711f5 0x6fe1b880490e06 0x224c0e089110bd1 0xad62dc87f68527)) (q (w 0x1d743ac81590dfd 0x29942eb80fb01e6 0x11a42938397016a 0x39c5db8c2d056a) (w 0x1db435a8888816b 0x19142f985d508d2 0x1bc44b680b50a2a 0x165445f8565049a)))) (q (q (q (w 0x1c4439180210386 0xa4c118809b051e 0x74403c8bb701ce 0xa4c600851f185a) (w 0x1e7c56781bf057a 0x147c010897d185a 0x1e45db81d1117e 0x19a432140b581ce)) (q (w 0xa0c543864d0b36 0x8340c28a4b0a6a 0x70c0c080b502f6 0x2d604d80790042) (w 0xe3c12f826b152d 0x2f6582854f017a 0x2d40de8335135e 0xcd205ac8bf0042))) (q (q (w 0x2f601081bd017a 0x39c05185b9002d 0x159461689af017a 0x1e45db81d1117e) (w 0x8c4024851f0ed6 0x2d40da820d032e 0x6d4106817b0136 0x5e03c809b016a)) (q (w 0x160c2a2862d112d 0x8ec2bd88dd0de2 0x24fc1d886810cfa 0x26e0e98a791546) (w 0x1dec0f4820901ad 0x26c3ad87b90f5a 0x30b40bd8a4b0d1a 0xbc418e8231117e)))))) (q (q (q (q (q (w 0x16640a981bd01ce 0x272402c83930e6a 0x191428a86fb0c82 0x147c4e58bb705f2) (w 0x28e00b839100f2 0x2040e68a631205 0x164c58b821f0c96 0x25f4567817d0e3e)) (q (w 0x166432281a304ce 0x272402c83930e6a 0x272c37d864105f2 0x2f1205ac3910a3e) (w 0x77460140bd852e 0xc7449f80f38c52 0xf0457140fb8722 0x2f1405e8571043e))) (q (q (w 0x26c0b980fb0476 0x28c05a868d175a 0x22fc4be8c2d176e 0x99c18e80490462) (w 0x1cd42cd859902a6 0x19044e480590726 0xbe432285150df6 0xe4403c851f1396)) (q (w 0x97c15d4017802e 0x25041c8820b071e 0x111203cc0170042 0x166c46883cd08c2) (w 0x70c593857b0b52 0x1934559864d0c46 0x154434b8c548137 0x2c6c0a6889f0892)))) (q (q (q (w 0x29ec0c380bf0b36 0x16c44f1808b0452 0x25f404d83a3074a 0x19345a489730092) (w 0xaec134826b0702 0x142c31f863c8137 0x1cd42408b1f0b36 0x69447e83ad083a)) (q (w 0x9ac1c0802312fa 0xe3c1c8820b0576 0x28e01080171282 0x25d44fa89ff0c89) (w 0x25f428f86230782 0x1400b80230c9a 0x176c31f850a816b 0xdb42cd80b51592))) (q (q (w 0x28c15d826b0702 0x26c00180050126 0xe3c105820100f2 0x8c326851f15f2) (w 0x5c01089410722 0x17743658644816b 0x2d41b78b270b4a 0x19341008af90a3e)) (q (w 0x82c1c783810046 0x5c01089410722 0x2e4c2ee81c2816b 0x24c05180b508a6) (w 0x147c04d8003000a 0x804105838f15f2 0xe44011864d00f2 0x1e600b80211282))))) (q (q (q (q (w 0x24e06485dd1529 0x141c20d871f075d 0x128404984530b3e 0x147c03c86470c86) (w 0x8c3268af912fa 0x2de203cc0170042 0xe44105838f0702 0x24e00b80211282)) (q (w 0x27cc04985990301 0x193403c85d90472 0x25041c880230416 0x244203cc0170042) (w 0x184462b82db081e 0x1c0c4d786f1160a 0x6ec2e1867d115a 0x207c3a9849301f2))) (q (q (w 0xdc4024851f13f6 0xe045d68a550c9a 0x80401180790092 0xe3c1c881d10416) (w 0x8400b8af91282 0x1a643384017985a 0x1e658280e68043 0x39a049c5cd16f1)) (q (w 0xc7c146409b8b92 0x39a051c0f902ca 0x1dfc07340b5927a 0x164c1378150817b) (w 0x2aac5ba40fb84da 0x1be4378868712da 0x14cc419414d81f2 0x5463c283ab1086)))) (q (q (q (w 0x54426780230ecd 0x1dfc42288411016 0x19ea0a8c7a50f1a 0x191432185af10c6) (w 0x1dfc0d2855d17aa 0x5ee076862882b3 0x1b140ee8bbb0721 0x74422d81d91612)) (q (w 0x1a400480e08303 0x1a656c842517ea 0x2fd2070c29515b1 0x69617b81b3084a) (w 0x6ec21b8431149d 0x6f607584cf0522 0x39a0dfc61b01cd 0x183c07341c38c32))) (q (q (w 0x8262ff80e683d3 0x39a105c5ed01cd 0x17342a8420d8a9e 0x97e49780e6849b) (w 0x39a11cc5cd0471 0x1734241426b8bc6 0x9be2fd80e684db 0x39a141c46f01cd)) (q (w 0x11dc073428f88e6 0xa562e684808523 0x39a14bc5cd0909 0x185c07342b588fa) (w 0xaee16980e6856f 0x39a167c5fd01cd 0x257407342d385aa 0xb6e2e689fe85ab))))))))) (q (q (q (q (q (q (q (q (w 0x39a170c5cd139d 0x173457342f18d22 0xbde58880e685eb 0x39a17cc8df01cd) (w 0x1df4073431f8e6e 0xd2e2e683bc866b 0x39a1adc5cd161d 0x271c073435d893a)) (q (w 0xdbe2e68af686db 0x39a1c0c5cd16dd 0x17345bb42d785ae 0xe5e55c80e6871f) (w 0x39a1d1caf101cd 0x1f9407343ad941e 0xef639580e68777 0x39a1e0cac501cd))) (q (q (w 0x149407343c588f2 0xf864c180e6879b 0x39a20dc5d301cd 0x304073428b8516) (w 0xaa615480e68183 0x992197c32f01cd 0x1f8c07342658b9a 0x10962e688bc883b)) (q (w 0x109a21bc5cd1161 0x23fc07344278b9a 0x11364a880e6888b 0x39a229c98701cd) (w 0x1d8c073437f86fe 0x11be2a980e688b7 0x39a239ca9701cd 0x2fb407344778dda)))) (q (q (q (w 0x11f628080e688f3 0x2ad2240ca8b01cd 0x173422844838b9a 0x12162e68b2088a3) (w 0x39a249c4d501cd 0x28dc073449d89e2 0x128e59580e68943 0x39a245c48b01cd)) (q (w 0xed407344d58cf6 0x139634b80e6876b 0xc620c9c19301cd 0xd7c07343198b9a) (w 0x139e51880e686bf 0x982112c22501cd 0x54407342618b9a 0x5660ac80e682a3))) (q (q (w 0x20da073c21701cd 0xc4432642179236 0x7d43e743118046 0x2140b580e289d3) (w 0x14ec0e881cd0392 0x1aec34c8bee89e3 0x21fc26688888a03 0x146e62688848a0f)) (q (w 0x6565308195035d 0x1d02292c1f50c51 0x11a420a452f91ea 0x5c40544159482) (w 0x4f609e80a68a9f 0x22d2277c4ef0721 0x2e6c41a45519736 0x14c629884bc8aa7))))) (q (q (q (q (w 0x9d22aeca6d1239 0x5b40e442758b8a 0x1d541d587a28ae3 0x30b43c1882b105a) (w 0xd1c1a6800a8757 0x74e0da81d28af3 0xafc293831d14dd 0x20dc44389ed1792)) (q (w 0x27ec2bdc0170f6a 0x30b428f81a101da 0x3cc29486290afb 0x212c2c580de8b07) (w 0xfbc1d7854b0ada 0x17bc095823b1092 0x2fbc1848323163a 0x2f2a06fc2bf05fe))) (q (q (w 0x2192095c9a103ea 0x15ac219888f08da 0xa3425884f90a96 0x223443f83af08d2) (w 0x1c3409584cf176e 0x1aac35386e10dd6 0x37e616817b01be 0x59c5a0839910c9)) (q (w 0x12c427d84f902a6 0x222c3ea86e10dd6 0x1c6c483894a82cf 0x9640af417b911a) (w 0x174439c854b0a76 0x18d45d483f10be6 0x5ec1d883e3021e 0x11a445181670e22)))) (q (q (q (w 0x21144f882c3075e 0x2edc264888d10fe 0x131426784d109a6 0x30b431480df0342) (w 0x145429585290a5a 0x1d2a087c5830816 0x13ec0a981679682 0x21fc42284691146)) (q (w 0x5ee36e898f0816 0x54c2168b41107d 0x150c23484fb09f2 0x5ec0fa84e91232) (w 0x1b744b6898f0de2 0x30b4314810f0256 0x160c20585150a52 0x20fc2db833c821f))) (q (q (w 0x13c413887c88257 0x13a4095803d0a76 0xf620581d103ea 0x228c3a5853b0ff9) (w 0x43c072803d108a 0x7443b280df0342 0x14ac294852d0c52 0xf62c1840b0a2a)) (q (w 0x5bc451852502cd 0x37e01e85830816 0x2114552853b0255 0x160c205803d01be) (w 0x23d43e4403d83a2 0x37e29c83170d5e 0x102c314884509d2 0x122087c03d03a2)))))) (q (q (q (q (q (w 0x1abc47a812b87e6 0x1f5a0b3c3430a72 0xcdc0e6817b8626 0x68a12cc53903a2) (w 0x20c40bd41a38c26 0x2b3c12c81a30986 0xd0c13685390a5a 0xf40b385290a56)) (q (w 0x7cc3a6417b83a2 0x10a20d1c88d0ee2 0x5b45e3804d0792 0x2f240b381a302f6) (w 0xf40e885390686 0x2ab2079c0f30f3e 0x19ac3a541678222 0x43c45181f5111a))) (q (q (w 0xf4079840b0c52 0x15fa01ec52b0a5a 0x2f0c42240f383ea 0x1d3a079c62901e6) (w 0xf4206810f8b72 0x5b4087889282db 0xe3c4d9403d807a 0xd441a38bf10ff2)) (q (w 0xf40e88391069a 0xe40f68236821f 0x5b65b980e28073 0xd1c01c838f135d) (w 0x43c0b6834d06a2 0x149a01cc03d01c6 0x1f02087c4691326 0x92a0b6c17502f2)))) (q (q (q (w 0x3b45f7417b8692 0x15020d1c815105a 0x1b944b386f115c2 0x2704146424b8dd2) (w 0x1b643e442598606 0x1f5c0fb87c884e3 0x92c27d400f801e 0x1ccc3ca424b88d2)) (q (w 0x25543ff42c3906e 0x20dc3ca881f042e 0x1b7c28a89e68627 0x68e35681a2866f) (w 0x1b8437a854504c1 0xd2619283868687 0xe4619284cd0b95 0xada1ccc5c31405))) (q (q (w 0x226c56086fd090a 0x8b411482230732 0x14cc04388070456 0xe6628180c7004e) (w 0x1fc1e4c6b90fad 0x109c14b43e38dae 0x25bc31643ef85e2 0xc342284429895a)) (q (w 0x107a219c5630c72 0x11220f5c7b903d6 0x179c5e0441f8a6e 0x31c20f807f16a2) (w 0x26ba20fc4b311c2 0x238446888bf0516 0xbd2264c41f0966 0x12cc29b84c90dfa))))) (q (q (q (q (w 0xd4c4da42f58972 0xd4e5cd88850f26 0x107c29b8461087d 0x112417a83a9074a) (w 0x59437342f58a6e 0x1d1c39e858f083f 0xf6c20286c888c3 0x101417244c98b86)) (q (w 0x31c28f84c90bce 0xb9617a84b311c2 0xd4a228c4510179 0x2e6c442821115f6) (w 0x77c037867f131e 0xdd4230406f8896 0xb94228830f00de 0x101402e805100b6))) (q (q (w 0x118c26485e70806 0x111c28f86d707e2 0x12cc470810d05ea 0x14dc07280c70f3e) (w 0x1be20f88cc80bb 0x23844ca805d0091 0x2a0202ec2f50966 0x22fa086c0490b72)) (q (w 0x17403f830d08a2 0x10cc132410d821a 0x125c25c84b31156 0x241c22f82830472) (w 0x17403f8537088e 0x10c4be82f5080a 0x12cc47084b9021a 0x1aa4455405d818e)))) (q (q (q (w 0x20d40b28a56821b 0x2e6c4da8bb7110a 0xd8c20484430896 0xc423f82970752) (w 0x187c2c08223006a 0xfd414783ae8063 0x1aa40c684190472 0x25f401385810a66)) (q (w 0x9c084803103bf 0x22fc30f85810446 0x1743cf80c701ca 0x31242054031900e) (w 0x31c485803103c6 0x1082018c79f0a3e 0xf8c36b844308be 0x14cc201824302f2))) (q (q (w 0x4264be80030a3e 0x1b5c0308a2f0355 0xc840e8800307c6 0x11fc24c80230a3e) (w 0x26aa084c109170e 0x84602e80310046 0x20ac3c5827706d1 0x263c27f8843110a)) (q (w 0x18bc0ab867f0d62 0x14402d80490362 0x118c07283f1080a 0x1e7c4d581090a3e) (w 0xfbc23f8499170e 0x31c02e80310422 0x212c3c8830a80a3 0x1fc468828b0b86))))))) (q (q (q (q (q (q (w 0x16e02480030892 0x213441a819b0f25 0x18bc0ab805b1736 0xfbc02880490916) (w 0x39423f82970422 0xc44d581090a3e 0x146063879f00ba 0xfa402984850181)) (q (w 0x100c1f789af0d52 0x17401880510a66 0x239a018c97d018e 0x118c55b84b100d6) (w 0x141461684030762 0x2a436b405192fa 0x90c3e883df07ca 0x14cc28f805103a2))) (q (q (w 0xc8455d405192fa 0x144287815302f2 0x14cc1d8851f08c6 0x1e7c0728c2d0806) (w 0xbc2028c031096e 0x78c427405b8046 0x16e14b805a80bb 0x16a054ca0d0711)) (q (w 0x31c017811f00a2 0xdfa028c031096e 0x12dc1148297037e 0xbc028822d0456) (w 0x16e4be80c70062 0x2bf4084cb9b0ded 0x29dc4b5806b02a6 0x8ac4a482290b42)))) (q (q (q (w 0x242c3eb81e3045a 0xd14021415792fa 0xec423181570c2a 0xbc08f805100b6) (w 0x3943cf8031096e 0xbc0864031818e 0xc40638127004e 0xadc16d86448087)) (q (w 0x1124281804303be 0x9c0178533005a 0x10e01880c7024e 0x22fa028c8cf10a5) (w 0xea4204802d06c6 0xbc224800308fe 0xa5c0188127004e 0x48401180c70086))) (q (q (w 0x12e457440318062 0x1e92018c0310087 0x1bc404405b80ea 0x4c4528406f9026) (w 0x22a423f40758352 0x2bd4018410d92fa 0x18cc14b411f837e 0x12540638119023e)) (q (w 0x47e4be8031120e 0x26dc23f81830219 0xc408c80c7023e 0x45406383f2821b) (w 0x43208ac0490062 0x4360188115010e 0x4340188235135d 0x169c049410d822a))))) (q (q (q (q (w 0x6740488417058e 0x34c01b805f06f6 0x19bc34f86670d9a 0x1a2c344865b05fa) (w 0x34424882bd0166 0x95c14482ed07ba 0xd24097812d060a 0x1b0433b86ad125a)) (q (w 0x10a4371896d0be6 0xd6444b84ad0e4e 0x1f5423180e5176a 0x2114191888b10b2) (w 0x48c00888150ede 0x1912008c0c70952 0x2e1a01bc2970a06 0xb6c01b405f8a06))) (q (q (w 0x44063805f079a 0x4608683f10952 0x59c2028adb0b75 0x460188011185a) (w 0x634256844b1499 0x3946168123176e 0xc429d80c708c6 0x13240244037821a)) (q (w 0x12411f87d88123 0x179c34187c10d92 0x31c07286cf1412 0x12cc0188117021a) (w 0x2bb411c84788127 0xc408b810d1156 0x77a049c093080a 0x106401b84090c22)))) (q (q (q (w 0x22401680110a76 0x48c5a1802f0062 0x34604980c7021a 0x22aa08ac97d05cd) (w 0xfe423f40d181a2 0xf3401b41198752 0x17c0688401052e 0x4606380110126)) (q (w 0x225c2c283270851 0x2edc40a876f1126 0x118c07284a3006e 0x2240178115185a) (w 0xc429d80c70246 0xd8c1d28497021a 0xb4200829708fe 0x31c0868123005e))) (q (q (w 0x14ec4db844680bf 0x48c01780310112 0x26d2049c0c7021a 0x7a437e4037806e) (w 0x80c0498295006e 0x17c20485090396 0x48c5a181190112 0x44086853b018e)) (q (w 0x1322008c0430062 0x8b4024837f056e 0x101414b822b0452 0x41c08180c70802) (w 0xde4be80310022 0x244021c53b00f1 0x4408382970206 0x42202fc0c70062)))))) (q (q (q (q (q (w 0x40c01b805f0806 0x4601880c70022 0x143c1cc897d156e 0xde00880310a76) (w 0x14ec22480270aed 0x112202fc10d0062 0xc40e280110a76 0xfa404b4093806e)) (q (w 0x25e1158229045a 0x60c049802f0446 0xc40638037030a 0x10c018403792fa) (w 0x11fc1d283cf052e 0xbc25b80c7006e 0x9c04382228087 0x31c15b805f0892))) (q (q (w 0xc400880430a76 0x1240638bc0804f 0x21c2244027804e 0xc400880430a76) (w 0x17c510802680bf 0x10c00880310a76 0x21c4958bc0804f 0x9c14b81170892)) (q (w 0xdc3ee80430092 0xc429d80c70022 0x11fc15b83348023 0xde5008027852e) (w 0xdc04b8223004d 0x1b24576821f155e 0x31c1118031118a 0xa5a013c97d021a)))) (q (q (q (w 0xde15b81cb0a12 0x160414b820d0811 0x744063803703be 0x112408b88070022) (w 0x9c044802f0832 0x2bd201bc0310a76 0x2eda021c2e104d6 0xc408181170d6e)) (q (w 0x54c27f889c80bf 0x12b436e898f0396 0x14ec23180e500be 0x44616808903a2) (w 0x31c0188117052e 0x72a02fc3f10812 0xdc021805f0a12 0x22401784490832))) (q (q (w 0x744018853b004e 0x12dc56840278022 0x440e8810d1686 0x2b4201bc031004e) (w 0x1e41e7404383a2 0xa5c23f83a50086 0x9c001853b018e 0x440188037020e)) (q (w 0x74429d8af2806f 0xdc01880870022 0x2d8c0054011804e 0x1d2005c97d0b0e) (w 0x13744824027840e 0xc64be8537096a 0x1124029804d004d 0x12ec32640278a6e))))) (q (q (q (q (w 0x49c08e8537004e 0x494048851f0006 0x147c00181270022 0x20144ac88be804f) (w 0x25f403183fd040e 0xdc0298030806f 0x4cc09c813711c6 0xc08e8127004e)) (q (w 0x9e38d897d0a3e 0x238a01bc97d075d 0x25f44ba404392fa 0x17e4be8904809b) (w 0x1a006c97d0019 0x25f4460400792fa 0x1d64be852280c7 0x1a92048c97d0bf1))) (q (q (w 0x25f455b409392fa 0x3464be89f4812f 0x2d2a084c97d0c19 0x25f4261410d92fa) (w 0x4664be83c4822b 0x83a08ec97d1599 0x25f43f6411f92fa 0x48e4be89d88243)) (q (w 0x241a093c97d06fd 0x25f44f4413392fa 0x4e64be84da826f 0x22920abc97d0e29) (w 0x25f4249416792fa 0x6764be8afc8337 0x13920d8c97d09a9 0x25f416441c592fa)))) (q (q (q (w 0x77e4be83e88397 0x15e2107c97d1289 0x3b4220421192fa 0x4b4351812e8453) (w 0x250c00b42358822 0x49400885ea847f 0xa1c1b28abc824b 0x2842121c32317fe)) (q (w 0x6b212bc0490646 0xda0d6c07502ea 0x16e442d426b859e 0x6fc37e42778fe2) (w 0xa1e29d865e8507 0xa3e092806312b1 0x2a7a14acb0d0681 0x5c422407f80fe))) (q (q (w 0xee41fd8036852f 0xb3e28f89b08593 0xe1a16dc0bd0a79 0x6e2172c1b7118e) (w 0x11c406742e791b2 0x7ec18b8678819f 0x1fe40fa87ee85db 0x30240fa883285e3)) (q (w 0xbc6178840b0a76 0x2f4325835d08b5 0xbd632584a10182 0x2aa217ec1f7129d) (w 0xc2e13b85190a2e 0x26ea0f3c1e70e11 0x244444941f183e2 0x30b40728092861b)))))))) (q (q (q (q (q (q (q (w 0x1aec34c8aa7060e 0x1ac151829d0716 0x152415788d6861f 0x2d64449844b0266) (w 0xf0c262804309ba 0x1dd461680230bd6 0xe0c07280e901f2 0x1cc41c4353903e)) (q (w 0x26bc18783530376 0x22fc1c186d5103e 0x3e4187809480e7 0xd4e10c8b14812b) (w 0xbcc1f5810d0b59 0xeec1f089390362 0x43613783cd08fa 0x26a20d8c20d0571))) (q (q (w 0xbce3408967085e 0xd662a4814d12f5 0x12f21aec1331041 0x1fe224843f00fe) (w 0x213a1b2c5c31159 0x138c13243698a3a 0xadc1da4375824a 0x1ed40eb889286f7)) (q (w 0xa840aa437f8f2a 0x20dc3da81530532 0x7540c382170f2a 0x1240ba817f109e) (w 0x30c0028a268533 0x6e20dfc1bf0192 0x55c449806b033e 0x23e4290859f0a2a)))) (q (q (q (w 0x22ac2e085330802 0x213c0ea81bf05c2 0x54c45087e10a3e 0x20dc0bf87b50196) (w 0x9dc0ba8795030e 0xdac0358956833f 0x16942cf827302ae 0x100447c837f0a42)) (q (w 0x54c45585c10a66 0x5fc3da81750196 0x207c0c38837057e 0x1bba0dfc2e1033e) (w 0x1514262848109ce 0x756449867d0de2 0x75455180bd10f1 0x170429988f90a2a))) (q (q (w 0x207c0df837f1156 0x32c0618153033e 0x67e0ba817f0f6a 0xe7455141bf80f2) (w 0x207c43c82bf01f2 0xa64381851f091e 0x1ed406181530092 0x67c0c3883702fe)) (q (w 0x6fc299815e8187 0xdfc0cf80c306f6 0x35a061c17f02ea 0x145445c88931196) (w 0x35e3ba88b9064e 0x61e3da81dd1125 0x17cc0c380b501ad 0x40406287750416))))) (q (q (q (q (w 0x14340e181190222 0x2a2062c2b50186 0x2a60ff81f9042e 0x35e15a80c310d5) (w 0xdfc52e88ed15d5 0x145444980d70f2a 0x20dc15a80c30a1a 0x21e43da80f91172)) (q (w 0x103c2e040c5818a 0x30c15a835f1156 0x316240881f018a 0x31606280c10839) (w 0x14062825f06e1 0x3163cb80c30012 0x1dd206bca6d10d9 0x224c0f18879037a))) (q (q (w 0x46620789ae8223 0x61e22585471125 0x117c0c38a8d0115 0x2400283b9146a) (w 0x145402685330186 0x30c2818097018e 0x67c2a589f6833f 0x3064207885708c6)) (q (w 0x14cc0618009135e 0x67e0628837057e 0xd920dfc0c31519 0x1c84024819f833e) (w 0x26ec4a681868387 0xc542ba831d146a 0x207c0df861f0636 0x70c04582e10a2a)))) (q (q (q (w 0x26bc0ce88571832 0x30c0048005109e 0x12406680c70a66 0x22e3a980c50e42) (w 0x22c28f819f103d 0xb82045c7210092 0x26bc42b8a350212 0x11d4390808b0266)) (q (w 0x46406280c30012 0x30e38d808b8186 0xd6417984311269 0x774427851f103e) (w 0x21b43ba811113da 0x31644988790f6a 0x98a063cb150ddd 0x1c22066c34d068e))) (q (q (w 0x56c18941098a02 0xd840fc87951126 0x30435b89ae8223 0x24440f78aeb1172) (w 0x224c3ca89db109e 0x15da08cc0fd0186 0x170c456820d0876 0x1240048005135e)) (q (w 0x466396811882b7 0xb5c45f82b702b5 0x71c0e880a882b7 0x213c38d815b16f6) (w 0x1be436080fd13b6 0x2444063839e8153 0x260427881f91126 0x21e421580fd0fc2)))))) (q (q (q (q (q (w 0x56e13b80c3110e 0x56c41b81110391 0x11a42df88bf0b86 0x3f44ed80c3110e) (w 0x462088c04910f2 0x2a643c80fd0152 0x4660ff8085038d 0x2a638d81110151)) (q (w 0x3f4088c5eb117d 0x15144b0891082b7 0x7dc4dd86bf0dea 0x131427188930daa) (w 0x1c6c08c875302b6 0x213c06180a90092 0x85a054c0fd13b6 0x13140a1895f0f12))) (q (q (w 0x30c4888795109e 0x304a088c8930222 0xb4c11082cb0622 0x142638615068a) (w 0xd0410b41198012 0x2400286ef12be 0x224c4888795109e 0x283408881190186)) (q (w 0x7fc07e89db109e 0x2340548105013a 0x2a404e81ff039e 0x2a607e8009000a) (w 0x187c2a286f50f5d 0x24440f788bf10ba 0x85c4278795106e 0x131c44988b90a3e)))) (q (q (q (w 0x32c064815301fa 0x5ac061800511f6 0x30c18640c98152 0x1d4a082c0a902d6) (w 0x26240f6884f04fa 0x22fa088c8930f2a 0x46643c80a916d2 0xb0a0a1c079117d)) (q (w 0x50c23488bf018e 0x221c08881190952 0x30c00288fb01fa 0x31e44980a902d6) (w 0x131437783510295 0x17040c9815e8223 0x12a4088824b0233 0x21b44498153110e))) (q (q (w 0x21e44a185c08223 0x2fc07e82010222 0x5ac061800511f6 0x3f606381050152) (w 0x1bd427e842d0a8d 0x4644fe86b30dd6 0x3f442782171312 0x41444980c710da)) (q (w 0x20dc3ca80c9103e 0x2a40a988fb02d6 0x8c0618887000a 0x7c434289a88153) (w 0x207c2bb83230762 0x213c3a98acb0092 0x1dd400281fd03f6 0x1c0c29d82b70182))))) (q (q (q (q (w 0x2a405e88790092 0x20da063c8bf1126 0x894427831d03ce 0x1dd4061851f05f2) (w 0x9142bb40c98152 0x1b044b680c9103e 0x24442a286f90de2 0x140e880c70f2a)) (q (w 0x21e415b80c10eea 0x224c05480bd0cb2 0x1512063c0c3117e 0x129a064c911081a) (w 0xb242f9829101b2 0x13b414083271446 0x145435b8aa51172 0x32438e80090a8a))) (q (q (w 0xec44d4896d0de2 0x21e400282b70aee 0x14ec04e881f0eea 0x224c05e865906f6) (w 0x1d4a06cc0c30152 0x32406c81f31682 0xec44d4896d0de2 0x31c04e881f0aee)) (q (w 0x14ec44988790cb2 0x1c0c15b837b017a 0x12445f89af0182 0x2a43ba80c3000a) (w 0x6d42be833c800b 0x7042bd40c78eea 0x32643c851f103e 0x1c341c5833116a5)))) (q (q (q (w 0x7437186dd0d82 0x1a3c36187170436 0x9dc22c84550d8e 0x22e439c81c081b3) (w 0xabc06c83ed12f2 0x146428b80c9109e 0x1245cd85c3073e 0x6d445087e10ea6)) (q (w 0x196410c84690eea 0x31c38d842b10f2 0x30c44380a9000a 0x5ac38d8b4104ee) (w 0x200438d40c79126 0x1b7c16180e502fa 0x27b4488840d0432 0x21e423480a91126))) (q (q (w 0x31c0618887000a 0x147c109809c8193 0x864161829302fa 0x21e4234889313da) (w 0x1d4c0f280c3110e 0x3243ca80a90eea 0x2d1a002c005018e 0x16002809d8a72)) (q (w 0x2a12054c1d1062d 0xf32061c8371506 0x245432a40c78a2a 0x2d416f824f08c6) (w 0xa1415e83870716 0x98c5538a73109e 0xf84635831d06a2 0x3e445087e10942))))))) (q (q (q (q (q (w 0x1aec340865d03d2 0x13144f68aa30cfa 0x19f437880c70a8a 0x21e444988871546) (w 0x1514171830a816b 0xf4c46e86f10c56 0x295c53986810cfa 0x78c07c8aa314f2)) (q (w 0x207c450884f0daa 0xf5c18540c79172 0x18ac316854505c6 0x1a0433e88dd0de2) (w 0x3260db8a5714ea 0xe8206cc2770cad 0x9dc36340fd84ee 0x44613b8876820b))) (q (q (w 0x193a08cc2770d99 0x9dc1cf414384ee 0x5ae13b848c82b7 0x308a0bec27705d1) (w 0x9dc000418784ee 0x2de13b80b68003 0x27320c9c277090d 0x9dc03d419f84ee)) (q (w 0x6fe13b863080f7 0x1e20e1c2770469 0x114c25083bd02b2 0x126c24a831f15a6) (w 0xf3413781e91636 0x1c6c09288be82b3 0x30422d41cf89be 0x5642958947039e)))) (q (q (q (w 0xc120acc4f3079a 0x287408f41cf857a 0x47e54080bd04ca 0x9fc202841300fd) (w 0x14c20c407f8472 0x1fc132811f0272 0xe9c09283c30ac2 0x188405e80d70022)) (q (w 0x1fe540811b0226 0x9a06bc5331585 0x74c1ea40278012 0x46e29c88f48227) (w 0x69208fc27b1019 0x8cc07041398466 0x6960ee81bc81c3 0x21ca0dec613165d))) (q (q (w 0x12a41a141d384c2 0x1fe03f88be83ab 0x120c00480cb0681 0x109445f81251492) (w 0x1fe03f80bd0c42 0x1f84449891102b5 0x1fc43c842b110e 0xa520f2cb9b0aca)) (q (w 0xd44d781e513a2 0x100c04b41e580fe 0x79e008836e812f 0x2400185330a26) (w 0x22fa0f4c2830806 0x109c0c4850f051e 0x62614184030a66 0x143c310828f03d1))))) (q (q (w 0x100c0048533090a 0x14c20f4c1890506 0x1341db844707ce 0x142a0f7c5330702) (w 0x188450b81ef03ce 0x100c00480030a66 0x7a402981890506 0x142c52f835a8007)) (w 0x100c29982830006 0xc461804c8007 0x100c29981e900a6 0x7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,120410416275595),(2,10671513712),(3,98967590600839),(5,7121199903511216791691),(6,98967590600851),(7,7084207329024163233825),(8,14161666199),(11,14362878139),(14,846849518089030855946956030024),(16,2547993),(17,1826969),(19,869281600038428811),(21,9076798002144061022343),(24,8006855315719552426126),(26,963884132261617799),(27,14228750536),(28,995381289220464673),(30,121506236358689),(32,7859263322892843270280),(33,119311441690777),(36,46),(37,19109802617489906538005272892369387551),(38,14832853192),(39,544759510605645776477924524178),(40,5801383230797404846343258486087702),(43,549711572035007005252333518987),(45,74960485185573317100970048),(46,864752707616120863),(47,8191331766408306016398),(49,14832836817),(52,4462655062553040171942969703858320),(55,4422025862299828705672540457263126),(57,614080828111832955135581224991),(58,121510733349021),(59,14967070816),(60,15503966322),(61,193132550029904561722414415878),(63,65894390201296924613787760),(69,120410415980656),(72,9076766470348458942617),(73,1040449725315334286),(74,4685749151916334920945208932958239),(75,986402128183541899),(76,284753715345052483775252078606),(77,136904902582386),(78,1761439),(80,1058466322915647623),(81,284755831075917288663582760974),(84,968361341596360737),(88,708186330525489717430808944659),(90,41376643463971897940603577925021941778),(91,34456525915544701768908806),(92,2028471242300489109506482273075206),(93,16644685944),(94,1761394),(96,1859698),(97,4422025842051427950707680817176598),(98,963883580559392880),(99,337592013149150625783680413238704514261018),(100,1349350269887736214376938461898709597021224982),(102,869296444452053104),(103,64987621918987124745617555),(104,999919527894008008),(107,1058466322848489614),(108,1823976541990764550),(111,64986847074673984699244608),(112,66498742295524109997809816),(113,105563586428961),(115,15235399794),(119,122607827943471),(120,1826846),(121,105563586494497),(122,66498483964537087903039633),(125,74961997971732838896312468),(126,1805998431794724936),(127,113643491624268673533354039),(130,1824012830304206920),(132,284745856257174233466464870422),(134,75264118777704949516443762),(135,34760011924706101771321366),(136,1747451636638908488),(137,86871888822305),(138,74357129256082150528745622),(140,1837523629186318408),(141,968361891486376071),(142,8191340768109532520602),(143,7084391982655930638369),(144,8670956116774760267930),(145,4482848325663525781442146834940040),(146,127008090284239),(147,74356981650585119456821362),(149,9799024774),(153,116562259992721),(154,1827031),(155,1058470171944542347),(156,66498631651092862805975184),(158,537328847096122236276697055372),(160,708167595791306962263798898753),(161,1751918947952836614),(166,106690950599804599530684447),(168,8228112634874803667008),(170,10551803340134145040398),(171,8744756606617729450126),(172,136901747949659),(173,156547503123621811077211596800599508926496),(175,1917134),(179,869296444452053127),(180,15705301151),(181,15089702383366206349318),(182,8080493645739030790198),(189,9187586551876387512472),(190,930967483754975380807849967688),(192,75263860388149140287922209),(195,14351814606019314769930),(198,999913480378310791),(199,8043618172539877081231),(200,7822338331537795268742),(201,2028471240184721180087657007497222),(202,544759510605645776477924458634),(205,1121495274805854322),(206,1058466322848104590),(207,29233222134314316329594321042099601097795785900042),(208,1490998),(209,1072112295786884207889086873625),(210,3579060206902305873945),(214,8080574712181725233299),(216,1058470720827179104),(222,1112518864762732724),(223,14315123814493904920648),(224,819738702582046743),(225,25577393817150391245278141298661327990851740188678),(226,1058472920589369458),(229,8523364149783822516369),(231,1396214294534086678),(233,846816881224260179240432631863),(234,8701693507767119348545638724198432),(236,86871620321313),(239,1058470171944542394),(242,38385880456146742192684230036786184224),(245,5030428816701378991707253570256921),(260,136905640812658),(261,1108019662846050418),(262,129208120270962),(263,64987289796530653948436616),(264,869296444452053131),(268,1826975),(269,194620672491619),(270,614092616946787540630640935050),(271,94018043199622),(273,124804368777350),(274,8338910223695779127410),(275,9150512907648506642489),(276,11437526309087280939033),(277,95117554827398),(278,99515601338502),(280,1581110),(283,810742502202245148),(284,15705333875),(286,1058466322848080019),(287,127008492757179),(288,10847144907794660253702),(289,6491138682434297600114784385359897),(294,1117027411990839411),(297,1116992773347090489),(299,11806208971388609568783),(300,284755831075917288663650066470),(301,75263491412736369298186390),(305,98967590600816),(309,1121531011081502834),(310,981901281160478835),(311,16712114290),(312,58034195383254618657792033),(314,927847086823956513),(316,13282160193960348811304),(318,932351236409311377),(323,932333094467510411),(325,1058472919582457970),(326,111829881506892948957519927),(327,1040453024387555530),(329,4422015950924079323985045283856416),(331,117660294316096),(338,33853022344527157685223464),(339,117269494144196338226946082),(340,73752813929218680074698866),(341,14966063134),(342,41210449345230768672792641907717226632),(343,105562780344367),(347,16577781874),(348,15436726368),(349,102816619585650),(353,460560846853634004508767567904),(354,11289920813158069854226),(355,11289920815357093109778),(359,122610244919350),(360,8191322748760469225625),(362,986406529451376754),(364,4381461043096104420541146531512456),(365,1004422577496768626),(366,15436611648),(368,15436898419),(370,19647258430245742634549270),(371,19647110820264355939172366),(374,968374535870193809),(376,1004408280220704793),(378,1121518917392867442),(379,1058473471284658290),(382,34155733486830477442940945),(384,12987052816778589241376),(385,11437499272096421175334),(389,289712427268423716297037643828),(391,4685749145266910867163423019622415),(395,968361891486474387),(396,6937198168602709920719459677266008),(400,105563720744993),(404,11806208973589042167833),(405,3579078226246335963158),(406,1012665177679264893948108488729),(407,1058472919582482546),(410,1108009767442727026),(411,20106906153539146450547657088990183446),(412,702645114417979425),(413,869293696008462448),(415,1121502421430018193),(420,11806461178467179749408),(421,69823657419017042332819571),(425,16711999647),(429,67103500542410331765948531),(430,8670969630322890776715),(433,1058472919313989746),(436,105563720384545),(438,8191345281052122964082),(442,8523413693780991352947),(446,65288156192370657376477319),(447,86871888494625),(448,121510196109427),(450,126453636219014),(455,136355213844595),(456,36574175444400187866800160),(458,711652313672720417),(459,16712040562),(461,9076798001593365766279),(465,1108009765295243378),(469,539806541522675632447970295863),(470,1098993770350174322),(473,1022573837773095336522956595222),(480,74357276780479199505956978),(484,7084261373319203307553),(485,12617969311018801094687),(486,16711909490),(493,15705358383),(507,130873119857255742324334617),(511,129207784661197),(517,105563720712225),(518,702645112270495777),(519,1058466323049865370),(522,299616249482075199291347124249),(525,136904970133618),(529,8117283551094550700171),(532,36573843362474465589395478),(538,29319845736435318991872026),(539,71032472508611135775236211),(546,990912328974811250),(550,842273746169413746),(551,13825605713),(555,16926990841650492131713038),(566,1121523315976560841),(567,74962403881174953736159346),(569,1058473471284396146),(571,127008291545202),(574,1099002568859426930),(578,67103463626397585247453299),(580,1572928),(590,14765432946),(591,55616823422433217888854151),(594,12618117929805699014681),(631,869289296821166134),(643,1117012560395837527),(648,284753715345052498618726211606),(653,15705260122),(655,1581239),(658,83569393803297),(659,12618090910408166268950),(663,549710363109187390622621900896),(671,1884256),(678,9076798001594171072659),(679,963873136808820790),(680,16644915320),(681,15704997946),(682,3579064710499651502097),(683,3579060201952221806617),(685,206716307021912),(686,113262583742497),(687,5821601264192622597786457839239190),(696,8191075032089131925643),(699,9076838540037124964486),(701,296761784718839399260195236691354751057942),(707,106114483200145),(708,1121523315305357481),(734,15705161824),(736,1884366),(741,36574175444400737622622240),(754,284755528844462396551161184281),(759,1116998272919207993),(762,13872496542212319518776),(763,14765465781),(772,130304007536784),(786,1540347076943732806),(787,299616249518986732075724759071),(788,1245208),(791,86446239720617418101612566),(808,71032878404550149320851595),(809,8670987639219748421766),(812,963853890657984601),(814,3449143),(816,3514655),(818,986376289995858059),(825,3449113),(826,3514649),(827,3547417),(830,3383583),(833,968361341193633816),(835,3547423),(838,963870386419859479),(839,3187043),(841,14352026281799475060742),(844,3383607),(845,102815948316811),(846,3186995),(852,1058466322848465038),(854,3547447),(855,999886538987937931),(856,3416379),(858,13872496542762679066649),(860,58034269170230913495998497),(864,3547457),(871,80273610948720),(872,16643981359),(874,1116998272918880313),(875,105563720646689),(877,968361891486441614),(879,284755528881373903497283764246),(880,3514711),(887,136353804058713),(890,3514721),(893,15839207605),(894,16510574799),(896,986394431937814670),(897,1687599),(899,67101286662872519668801671),(901,3383667),(902,3416435),(903,12986944724889504055321),(909,206),(916,15532703502249109282872),(921,29319808829438023770046493),(933,1687648),(936,1523770),(963,7600923335263932358715),(967,12987016787981636984849),(971,1827035),(974,932332544376094855),(975,1294366),(979,14631419994),(980,10588976090494949449784),(984,13825949754),(985,1053947876525031457),(990,8191286701821508403345),(994,837768498281513018),(996,864771402066083904),(998,927821796849270862),(1003,80273610948704),(1007,843872),(1013,13825916982),(1017,8191178615430451503246),(1018,284755528844466903997535723542),(1027,116009685147786),(1032,4503237210804313755287719671758870),(1036,869291496448450713),(1038,15704965174),(1044,105563317993505),(1049,13825998912),(1054,14966775872),(1066,64986551913254707258335368),(1071,5792971277609987088524),(1072,927847086958428193),(1080,8486367051903113371681),(1082,1035933478015475745),(1102,15436824666),(1109,1917158),(1119,230),(1121,999912930287362190),(1122,103),(1124,986375740105891990),(1125,136349643309145),(1126,10551947470165694996502),(1130,8670969627573977489550),(1134,3449209),(1142,2892063),(1144,1035907085978312785),(1147,932333094467477639),(1148,1058466873409683663),(1149,842260551895662704),(1152,12618117929806504124441),(1158,1441214007528063008),(1160,981870488190722141),(1161,106114214731921),(1165,864776897878794299),(1167,1121502422235340957),(1168,9113623905506985975943),(1170,4990044759108075033841701679734806),(1171,128656686448704),(1172,9187347838004714799200),(1174,96723215973969593341706272),(1176,11437526296992653131814),(1177,9076798001593903030422),(1178,10551974489564368805902),(1181,2629947),(1183,16926990787607296603275286),(1185,15503966423),(1187,14832697501),(1193,29319845736435871566266394),(1196,1040449725382910154),(1197,120959232483488),(1201,26297162157928486757777430),(1202,968376734893449369),(1203,3449175),(1204,27808651527870649867649046),(1205,26599578080260235488083990),(1206,3383639),(1211,1117010367546597430),(1212,284755528844462396549617623062),(1213,13825720350),(1215,999886538988003475),(1220,85769423691809),(1222,986406526632845459),(1224,1292580927314640918),(1227,995415927058317345),(1228,26599578080260235488075790),(1229,16711925975),(1230,15704768542),(1234,932336942758183047),(1235,67103463608377689448333345),(1236,12618009843414642122777),(1238,8191331763658922524814),(1239,234),(1240,122610244829238),(1242,1917024),(1243,14295900304),(1246,6678442016945235763340),(1247,2842935),(1249,65289669010057027776749704),(1258,986375739971518560),(1259,4464575984432851640345),(1262,999920078253801619),(1264,932333094467453063),(1266,9150310227517561577527),(1267,66495384587235043788128278),(1269,13651113095329869389874),(1270,117657945636953),(1271,126038633780181514431455287),(1277,113),(1278,11585073225236054728730),(1282,1693481561116835896),(1283,1040455769877454919),(1284,7932964730244871307328),(1285,26297162157915291007500302),(1289,1400667868462891030),(1291,1040449725315760270),(1293,12765664862997775466522),(1296,8191286724913869873287),(1297,13872496542762007986201),(1300,8191075032088930558091),(1309,837732760126152755),(1311,869297543158374545),(1312,10551929440923711389721),(1313,106115020095641),(1314,1116998822540869784),(1315,16926990841650492131688462),(1319,29319698144468883111936022),(1322,786479),(1323,29319698112917294823981078),(1324,29319698112917294823981070),(1325,106114483224721),(1328,990879889489027212),(1329,9113587888804125139090),(1330,29319845736440270149648410),(1334,79),(1337,26296202859679909463449626),(1338,16926990841650492131721238),(1339,26599578134303431016497166),(1340,26599578080272879938953242),(1345,981886980864598043),(1348,55616491349509745386070151),(1351,129205166882955),(1352,999912930286379079),(1356,12654984380961251581974),(1357,284752808613717738307371589654),(1358,284752808613717738307371589657),(1360,4990044759108075033841701747089430),(1361,10551929453568162258970),(1374,11437373169657520209951),(1375,65289410557456870878118033),(1381,15503966391),(1386,6899802945829683224716),(1387,15237447501882203758617),(1394,968376734960574611),(1397,12987052816778924843040),(1398,8523413693780991590534),(1399,36574286124867380379582496),(1407,106115221397649),(1408,14905428604010761609222),(1411,1108012517094400166),(1412,8228117146720902815777),(1413,29319845686869884500394006),(1417,8117432170432412352545),(1418,16711999710),(1420,16643981391),(1422,8043645190834743615543),(1426,36574286205931623916429337),(1428,3579060207452397232153),(1430,12214255663),(1432,7969808679346279465096),(1434,15772000349),(1439,53199119357155448965939336),(1453,1040445877024710791),(1455,62871706577752443885592712),(1457,106115020071065),(1460,1040449725315375251),(1462,26296202859679909463449614),(1464,810742502202261534),(1465,12953518113),(1466,10551929453568162258958),(1476,716157561896435770),(1482,55617118610871343442477204),(1486,8670969634721742692491),(1488,65289410719586457463455889),(1494,10603585566),(1496,1058466322915647630),(1499,136353804386393),(1504,1035908187906162735),(1508,106115221414045),(1509,103371201321300480420937750),(1527,11437499272096421175318),(1528,98967590600800),(1537,96),(1539,13825212463),(1546,932347937874485393),(1547,8523395675534191108231),(1548,8670969634721743102099),(1556,213862125977699),(1558,1753174),(1564,8117346603139205333137),(1582,75264709168094750700929176),(1584,14966013999),(1585,1826906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2547897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x62607c89911545 0xa3c170813707b5 0x12420182d50a1e 0x11dc45541e78a66) (w 0x14cc0f38009090a 0xa2c45f41e98806 0x2424281e900aa 0x14cc201809703ce)) (q (w 0x55c290844480ab 0x4dc2d1865105c2 0x14c02c84030a66 0x16602483db00aa) (w 0x5e402485b906fd 0x34204bc0550306 0x60c3cf413788c6 0x4dc0c4415780aa))) (q (q (w 0x11241d888c302a6 0x285c6168157012e 0x16402a80530806 0xc0248b2d0a66) (w 0x14cc60c86528007 0x277400182230006 0xc9c0e140558a66 0xb040a1811080b3)) (q (w 0x30a04bc3050bea 0x57a088c32301d2 0x1dd411c88ab06ea 0x2a0c5398c2d0222) (w 0x12209bc837057e 0x4c0004157853a 0x6023812f0162 0xf6400985190325)))) (q (q (q (w 0x4bc09685450a92 0x11c35586750dea 0x77422b830514ea 0x58c0e140b181d2) (w 0x24d42a285490026 0x198437a812f036e 0x62607481dd0cea 0x58c28c85cf14c9)) (q (w 0x1a740a180fd058e 0x1244069866d0cde 0x4b41ee80150166 0x2ce17181dd025e) (w 0x14641eb8097016d 0x15142a481630032 0x19f437c81b7126a 0xb8c05986710cee))) (q (q (w 0x1aac35a862d060e 0x3a405881890e46 0xe2a04bc4d903ba 0x19f435f81bb02ae) (w 0x213c0ee86710cea 0x4c0e140b38a3e 0x21e436f89790132 0x22842e2886d00fe)) (q (w 0x774059812f0fc2 0x13cc541816309b2 0x892009c7b50092 0x2a0c00980bd0182) (w 0xa92009c4f30f6a 0xa2412a85190a2e 0x1aec378838b0a8a 0xb941ec867d05d6))))) (q (q (q (q (w 0x4b40098a57036e 0x1ed40ee80b3025e 0x4e28f884f09b2 0x4e44db80e100d1) (w 0x26c2d5819a80d3 0x2f24133891f072e 0x291430486fa80ff 0x99c034803d00fe)) (q (w 0xce40e88bc90726 0x1da201ec829072a 0x152034c86f064e 0xd8a03fc0a10802) (w 0xbc0168c2d0af6 0x1b3c38080e5022e 0x26bc143808504fa 0x1714094886d000a))) (q (q (w 0x103445f80490b72 0x4a40e8851f0342 0x7743cf80490b72 0x1242dc81f5109e) (w 0x7cc02485b90ea6 0x26e2dc8775005f 0x14ec04d897f0d9d 0x1242dc81d1050e)) (q (w 0x278401e818c8137 0x14ec0e8809b11ee 0x7843da403d8e36 0xf601e89fb0ea6) (w 0x1e5204dc9fb0ea5 0xf404d81ed13f6 0x26e53687cc807b 0x108a050c20d0781)))) (q (q (q (w 0x14ec1ae80dd0a56 0xc744df83028167 0xfc40a381c51436 0x8ec1be8c2d110e) (w 0x1aa4224815301ba 0x1c1c09980330122 0xf1c49081030076 0x1405986cf182e)) (q (w 0x305402485b9106e 0x14ec3f981a111aa 0x2622019c1d1010a 0x18a4244803313f6) (w 0xce38d803d005e 0xcc4fd805d0f69 0x246536886080bb 0x207a059c2b70745))) (q (q (w 0x3a453a40b79476 0xd22060c2bf064e 0x6fa070c9fd1276 0x13844a340e9830e) (w 0x42c01d8b308253 0x50e55f89468273 0x18a20a3c0dd006d 0x4d42974157805e)) (q (w 0x250c4474187862e 0x12409a85c3031b 0x1f5a0abc1570327 0xd845728b891452) (w 0x55a0cdc11b026a 0x24cc0c841e19226 0x2b4108816700ce 0x4ec0988b3f014a)))))) (q (q (q (q (q (w 0xe3409a804f01ba 0x35461c800c814b 0xdc1db808e815b 0x13040d7806700c2) (w 0x4fc098802b031e 0x2b402780a501ba 0x23e09a838d068e 0x8ac0d9813f0055)) (q (w 0x4aa052c13500ca 0xd1c0f08211000e 0x2b60ab81d1071a 0xe6c59f80750149) (w 0x29609a822b0076 0x1d409d8933015d 0x9c0bc81af0352 0x4d40568065014a))) (q (q (w 0x2960e8838d02ae 0x3540d684e11741 0x7440ab80a50202 0x32c0a284be814b) (w 0x1940ca885f0246 0x2408080d5001a 0x50c02740ad826a 0x5140318b5e8257)) (q (w 0x18e027812b0086 0x69c38d8133015d 0x18c06e813b011e 0x18e1c68347015a) (w 0x9c11589fb04c5 0xd1c05680630216 0x7840e88157071a 0x7440ab8a3f014a)))) (q (q (q (w 0x23e0858a8880c7 0x27c021852d14c1 0x36c08088550296 0x52c09481b2813f) (w 0x27c116802700c2 0x9e1a380db011e 0x55c01385b90675 0x9e031804903a2)) (q (w 0x2c003800d0709 0x18745b185871226 0x2fc2005c157004e 0x296c11b8b7103ae) (w 0x55c0e8800b1226 0x2c1a38b728017 0xc4092400b82ae 0x16d40c640278126))) (q (q (w 0xf40c94031826a 0x2bb45e0400b8016 0x18e024851f0446 0x3440c834d1729) (w 0x23dc031408f817e 0x4d416886db00a6 0x1c5e4849e80c7 0x23c031808d02ce)) (q (w 0xb4436d8053020e 0x18e4ad8053826a 0xe4c08a86090379 0xe4117852d0a56) (w 0xb4403180530702 0x2c5218107026a 0xe605e81d102ae 0x1b6c01c80850e35))))) (q (q (q (q (w 0x2e0ab800b03a2 0x138c01540398aba 0xe2029c1350c26 0x4d40e680890102) (w 0x24201cc11703a2 0x10c03380a70106 0x1b5c01d832103a2 0x18e00580390816)) (q (w 0xdc00383bf1385 0xd5a003c06700ca 0x14c01582670c42 0x37400380a7015e) (w 0x18c09c8149029e 0xc8436b810b0076 0x2c0e881350816 0x21c444740078072))) (q (q (w 0xe400586d68057 0x14c01d840a80a7 0x1c6a029c0390016 0x42c0a480dd0266) (w 0xc84205805303a2 0x1c00580390dae 0x1374099809080a7 0x1c36b840b00a6)) (q (w 0x269a003c0390016 0xc8409a847b02ea 0xc04840398016 0x2c00380390792) (w 0x18a434188c88073 0x2c3eb87c903ea 0xe40e8898d000e 0x744083805680a7)))) (q (q (q (w 0xbc6034057826a 0x744332882880c7 0xe4005805300ae 0x1f413887d680a7) (w 0x3cc0718107038e 0x1c005813500a6 0x14e01c81d1131a 0x60c0b8827113a9)) (q (w 0x74401c898d00a6 0x9d201cc0070016 0x2c0718049010a 0x41c09a81d1039a) (w 0x732029c00b01e6 0x282202bc13503a2 0x1abc00581070a4a 0x1f4042805680fb))) (q (q (w 0x9a40224057826a 0x1c6a022c0a70156 0x7440c3805300ae 0x2a4007405780a6) (w 0x4d42b8800b000e 0x2c414810703a2 0x244007c05300ae 0x17444940538016)) (q (w 0x2c092887480af 0x10c092802b0fbe 0x2c20586d708ba 0xaa029c053001e) (w 0xae005800f118a 0x12fc01b80cb01e9 0x4d408080d50a9a 0x1f62708abe80bb))))))) (q (q (q (q (q (q (w 0x19c0d58b690121 0x74403e8037128e 0x1534080800f0016 0x35409a802b0c3a) (w 0xc84007800b0dae 0x24203ec00f0016 0xac005800f024a 0x6cc0c7813c8057)) (q (w 0x1b5c19081d11626 0xe42708053128e 0x1c03e83c900c2 0x3c01586d70642) (w 0x2c007840b0016 0x2b5434d83c8801f 0x3c00381d100ca 0x2c36b83210816))) (q (q (w 0x5dc1b9800e8057 0xe6007800b0642 0x9fc02485bf0f65 0xe6005800f0072) (w 0xfc42a82670245 0x3544de81ab001a 0xe41e481730202 0x102c007800703a2)) (q (w 0xac00586d70642 0x3416680ce8073 0x35455f803f006e 0x10c10781730202) (w 0xe403080670792 0x102c19086d70056 0x3c003800b03a2 0x66c08f81c8801b)))) (q (q (q (w 0x4d407980e3020e 0x34003800b03a2 0x7d406f4007801e 0x25943148829030e) (w 0x2c007800d000e 0x2bb41c2400783a2 0x1abc04d811b0446 0x7ec09a811b062e)) (q (w 0x6c05c400b85da 0x2a6c1e5854907a6 0x29cc5b6804701f2 0x2af435586f50dc2) (w 0x1bd4387400d857e 0x1ab40e7846e801f 0x151457786f90be6 0x10bc21889988057))) (q (q (w 0x1a4a01cc14d0e1e 0x5412e81bf0ad2 0x8a4575862d07b2 0x1ab4378871d025e) (w 0x293c371896d0cee 0xfe19380ed094a 0xc22029c5290939 0x27ec4f64061857e)) (q (w 0x4d46164065826a 0x16e02d884480fb 0x210419885cb10f1 0x21f409a88730a3e) (w 0x17cc4f54081826a 0x14541b88645057a 0x1c3436f805102a6 0x1b7407586871482))))) (q (q (q (q (w 0x86418c87b90dc6 0x147c09a88971112 0xcda042c0650102 0x19dc0cf408d88d2) (w 0x221a047c6c10d0e 0xcc42e5808d811a 0x194040883d00ca 0x7ac3da4093810a)) (q (w 0x147c04980eb0f4a 0x24e10c80650102 0x12b40b1808f0dc5 0x11a407584150662) (w 0x21fc10c87ad108a 0x21404987d51116 0x21603280810a3e 0x214c43781a50f71))) (q (q (w 0x24e2e580c4811f 0x14d404781350662 0x19404080850a66 0x14cc41e874b0a3e) (w 0x17bc0584081810a 0x20ec1b88017057a 0x1a1c55188cd02a6 0xc643dc80ed0dc6)) (q (w 0x229c3f388230432 0x20461680651112 0x2346164085826a 0x19412985cb026a) (w 0x2022046c1350d1a 0x204c20a8165002e 0x30b419385ef0f42 0x1bc3e180968137)))) (q (q (q (w 0x10a427b81650ab2 0x11a436f87f5082a 0x1c3c208800c80df 0x2fbc35586f503aa) (w 0x1f4c44088131056 0x2a64293400d80de 0x343d087ab0f46 0x211c3fa8096801b)) (q (w 0x1e9442187c71016 0x26c0068361002e 0x30b4032868d011a 0x86404281350102) (w 0x1a1c0cf8296801b 0x1b8c41686bb0ce2 0x74c0b281630766 0x1054592868d064e))) (q (q (w 0x8643d68897102a 0x343ea888b10fe 0x4d40408c2d00ca 0x1ee401c886e801b) (w 0xc9c3f5406f9046 0x14cc29a806f010b 0x4d40408c2d001a 0xe4413408d80ca)) (q (w 0x70c2a2409b9012 0x19d437a801b0e1e 0x1f2c3558a4702c2 0x2fbc15f80c110ce) (w 0x26c4d88039153a 0x14cc29a806f0d1a 0x4d40408c2d001a 0x1ba04dc08d00ca)))))) (q (q (q (q (q (w 0x3429985350126 0x19409a8081185a 0x4d42a7408d811a 0xe400b883e8127) (w 0x19404d808d0126 0x14cc09a8081185a 0x3c3554081801a 0x3e54e8bef085e)) (q (w 0x14d4299808112f5 0x34299874b001a 0x1b8c14b81a2801b 0x18c02440819796) (w 0xc9c040853300c7 0x76c075851f0342 0x8643d688970816 0x4d40068c2d005e))) (q (q (w 0xcb4096400d80ca 0x19bc1b380d306f2 0x1a7407e8119058a 0x6fc232846b0822) (w 0xf4c25683290a8a 0x19cc4b386bb0de2 0x19f42ab8a570d62 0x1440b2867f0d02)) (q (w 0x1f9c45382ff1076 0x3ac195851f10a6 0x1132028c7b91112 0xcac3cc8051006a) (w 0x21f416d87b901d6 0x2ea01ac889026a 0xd601a80518a76 0x30b43cf80eb0025)))) (q (q (q (w 0xcc403285cb026a 0xcc403285cb110e 0x340328035107a 0x17cc23183ac8027) (w 0x1b8c39289011446 0xd619882bb07ee 0x21f2009c2190025 0x694436408d811e)) (q (w 0x23419885cb00fa 0x14cc29a883d0f3e 0x147c03281350026 0x237450282f68027) (w 0x23344b586810762 0xaac03ec0eb02ca 0xcc409a8873011b 0x21fc28f8845112e))) (q (q (w 0x23343d4896a811f 0x14ec3d680eb02ca 0x4d443982b9111e 0x24c04789b48127) (w 0xcc40068065105a 0x21fc28f8845112e 0x6c42de408f8026 0x89401a87ad0a76)) (q (w 0x4d4439800d011e 0x147c0098845112e 0x18a009c01300ee 0x147c17840358a76) (w 0x83455040138026 0x15bc1b188ae80c7 0x29e449f83b10476 0x1443dc407782ca))))) (q (q (q (q (w 0x1544444807700a3 0x194411883b01da 0x94c09a8c2d001a 0x65c04b408f8026) (w 0x20bc1d587a30137 0x31a04fc8090f86 0x4d461687b51506 0x172c00688870706)) (q (w 0x4c1298065011e 0x24941d8803e814b 0x170407387031142 0x4d4616864b0fd6) (w 0x4d461681c10b96 0x1e9c01fc0650b96 0x94c00680a50a76 0x2b5a047c08f0026))) (q (q (w 0x151401586f108c6 0x1e3c45c402b826a 0xc743788aff0eae 0xcac03b867d0f32) (w 0x3b40288889119a 0x30b441188531076 0x159c13c4051826a 0x4140be87050b8e)) (q (w 0x12b42a284650a32 0x23744b386f107a6 0x1a0433e855714ae 0x20243d088cd02ca) (w 0xc9c19988171026 0x155c394881a80ef 0x23340b2807d0d02 0x1dc40988090f42)))) (q (q (q (w 0x32446e855a80fb 0x1e7c46681650d02 0x1f403b809f813e 0x5402c40a5985a) (w 0x1bc409783070a8a 0x25b40b086770d5a 0x26a453c8b290dc6 0x1663258062802b)) (q (w 0xec402c89d71105 0x22043d5882b002a 0x1dc03e80a50fa6 0x4d461680650d1a) (w 0x1f6009808480c7 0x288c17783d90615 0x4b409785450ab6 0x25b433b86f10e3a))) (q (q (w 0x3b44d48a4f0dc6 0xec402c85c0810b 0x30b4076853b010a 0x1f43f587a7026a) (w 0x19402880630a76 0x1460478013001a 0x30b403b809f1039 0x1a342a8851b026a)) (q (w 0x4d4009800d00ca 0x146028816900a2 0x24b4183829b0091 0x1ee40c486bf0d56) (w 0x222445387e71046 0x172c40f406384a6 0x22643ed809680ef 0x1243cf85c30656)))))))) (q (q (q (q (q (q (q (w 0x30b404283b100b2 0x1dc4438361026a 0x19434680630b96 0x94c0288135001a) (w 0x94c01f40638026 0x34031853b0176 0x18c29d87a70026 0x18e009881d007f)) (q (w 0x279c27a80c70f3d 0x30b428a85cb0706 0x4d4616802b026a 0x1a342a880630a36) (w 0x94c09a800d00ca 0xfc0b4803f0026 0xfe00b88428057 0x4d4031c01710a5))) (q (q (w 0x4d4009854e80ef 0x1e9203ec02b00a2 0x1f1c42381510136 0xd8400b808f864e) (w 0x14ec2e04097826a 0x2141d88059012e 0x1dc03e80ed064e 0x4d4616800d00ca)) (q (w 0x23a03bc02b00a2 0x18c00b89270a76 0x4c00680770a9e 0xac0288361026a) (w 0x4d4028802b007e 0x20b404680928057 0xc9c09a8c2d10fe 0x12201fc9b5102a)))) (q (q (q (w 0x14fc09a8c2d012a 0xa5c40a82db0f5a 0xfc09a874b0a76 0xac44b8815064e) (w 0xae009800d00ca 0x203c0d282cf1015 0x14d43cf8135185a 0x275c434403f8a66)) (q (w 0x14619383b100b2 0x4b400081990a89 0x25b434386770de2 0x29e44cc80150dc6) (w 0x57a000c3271352 0x219c3e5800100a2 0x1bc3cf803909e6 0x14d4346803f0a66))) (q (q (w 0x4d40098c2d0056 0x14cc3a58065001a 0x5601780018056 0xdc18282bd0669) (w 0x11437180670d5a 0xee421e8439094a 0x83402c83b1078e 0x44c0ec88c5111e)) (q (w 0x3b40e8864b05b6 0x68400a8897064e 0x4d40098c2d0002 0x401a8065001a) (w 0x44c0298a448027 0x3400985350816 0x544da800103a2 0x24340a040018c52))))) (q (q (q (q (w 0x360da86c10d0e 0x1514447820d1369 0x11f418e800d0df2 0x9bc1e6851518ba) (w 0x403281350c96 0x31842888836801b 0x3ac03280490b72 0x32009c135185a)) (q (w 0x30b402480ef0b86 0x67a009c013026a 0x19dc1918a4102c6 0x1f0c41786c10d0e) (w 0x14443718809104a 0x67a00ac0eb0a4e 0x58433a86610d76 0x2fbc53a86ab0d32))) (q (q (w 0x204c4158323057e 0x543e988811086 0x106c4d7401581d6 0x30b400980150057) (w 0xbe09a800100ca 0xaf40d083230609 0x259c25684630416 0x824032864b0cba)) (q (w 0x840cf40358002 0x204c4158b1d0486 0x290402387d31102 0x2022010c0eb0376) (w 0x6ec01088cd04ae 0xb7401a86bd0d02 0x4c00a80eb005e 0x860328135185a)))) (q (q (q (w 0x2d42d9800d1099 0x1a044b384ad08d6 0x146c40e88cd02ca 0x4d4616800100ca) (w 0x11b41fd826a801b 0x34106832f0552 0x192c09385650ea2 0x4d429e800105ea)) (q (w 0x49c075810d036a 0xbd401083550c96 0x4d46168013002a 0x792006c00100ca) (w 0x14f403280490b72 0x3445f81b5026a 0x264191830e8027 0x30b4630881f109e))) (q (q (w 0x19402485b9026a 0x6d409a853d0026 0x5646304013917e 0x4009800d0092) (w 0x3617880f10f2e 0x192c288817b0f89 0x30b403280170002 0x147c346879f026a)) (q (w 0x152c2364013826a 0x17cc30285d109d6 0x16241a7858d0c6e 0x149c36e870d0026) (w 0x4032864b08d2 0x14f428f868d185a 0x1e3c39e4013826a 0x18bc41688370b0e)))))) (q (q (q (q (q (w 0x1bc437186870a22 0x4d4616852712da 0x267459a86de802b 0x19400980150f5a) (w 0x5c28f868d185a 0x4e0068c63026a 0x864009802b0001 0x24a2009c8bf0f2e)) (q (w 0x44c0ec8b09067e 0x74400680010302 0x631482190026 0x3612080d90d29) (w 0x59445381bf12d1 0x133426580f908d2 0x4e61689770a0e 0x182000c0230001))) (q (q (w 0x3e4288401581f2 0x8e2ad88a68043 0x82015c0011595 0x403c402f899a) (w 0x135c15882a4806b 0xde038855505ce 0x1741368499009d 0x81430e84bf0696)) (q (w 0xbec12640398002 0x16a403386490366 0x81401c804309ba 0x145c28c80370ea6) (w 0x39461684350a2a 0x1dd448d837906ee 0x38409b80c314e6 0x207c36a80b70222)))) (q (q (q (w 0x16dc58c8165036a 0xbf403680e8806f 0xe43a182b305ce 0x135c072834b128e) (w 0x1da43c38c2d098a 0x3841c885cb14ea 0x203c11382bf0182 0x21b443387cb10de)) (q (w 0x1ec40b281b5006e 0x1e9c3a580010056 0xe60358a58806f 0x131426681251859) (w 0xdc0398048807f 0x30a400940378056 0x30b423480210096 0x4e41182bf112e))) (q (q (w 0x300a01bc9fb006d 0xe201bc03703c6 0x9e0928027098a 0xde01a80370911) (w 0x11cc583814701f5 0xe60e2820d056e 0x1ca021c04d00a9 0xac022c0490b72)) (q (w 0x12e41980478e36 0x4842258153004d 0x4941e1895909c2 0x2a4453c40278802) (w 0x3e4408815314ae 0x16c0138c2d099a 0x214c0da802b1016 0x12c2008047108a))))) (q (q (q (q (w 0x242013c001006e 0x10fa023c027036a 0x12e00083b908be 0xd6c008803b0081) (w 0x12c03a88f900aa 0x74401b80470802 0x1b5c190840b000e 0x4600081b5004e)) (q (w 0x83412483ff0071 0x91c05982ac8083 0x71401c82d9100e 0x104050820d07fe) (w 0x1f5c01cc03b056e 0xdc4cb8b9d06da 0x1b5c190840b03a2 0x4401381e3036a))) (q (q (w 0xe435c403b8002 0xdc2948b9d06da 0x1b5c205832103a2 0xec0138845036a) (w 0x1fa008c0010022 0x2bac18085150896 0x6dc0a98810804f 0x458a40378002)) (q (w 0x94410a800c8073 0xafc5f7815d0612 0xde4768036801b 0x7201dc51f1039) (w 0x103c36983d108c6 0x54c0b58781023a 0x6ec0dc815501ee 0x1be4378868712da)))) (q (q (q (w 0x159401d8401004e 0x208c3df8c2d0856 0x76000851f12ee 0x5b40c580cb01a1) (w 0x1aa40ce80d7078e 0x74035803b0802 0x400181b50a3e 0x10440828b00803b)) (q (w 0x151423383d3003e 0x29dc01184af0a92 0x54c231840e803f 0xa7c2a5836b0bae) (w 0x26bc011c04903be 0x1ac4386865d002a 0x30b45ba867f0d02 0x2c2a01dc01d057e))) (q (q (w 0x112c0a980550a2a 0x1aa45d8819d078e 0xec03589af0802 0x76616801d01f2) (w 0x26d201dc51f1029 0x8c00a4041803a 0x1a04358870d0cba 0x8e15f8b750cfe)) (q (w 0x1aa406b83c70085 0x104200802300d6 0xd4616801d0076 0x9c2668036803b) (w 0x3e42a9882d0802 0x20ec616851f1012 0x760008943003a 0x1bc400a8251003d))))))) (q (q (q (q (q (q (w 0x19f446e865d12ce 0x3e45ba8a470d02 0x1bd43c7401f857e 0x584006807b0d56) (w 0x284c184400d82ba 0x1c6a00cc0190036 0x81c277401b803a 0x1ccc3468781071e)) (q (w 0x25dc40984690a22 0x760da851f103a 0x8e443802f1171 0x1f4c2af800d1545) (w 0x7c010806b0032 0x415f80f90856 0x141c2668012801b 0x8c2d985b9001a))) (q (q (w 0x10ac28f8c2d003a 0x400d85651286 0x1c6c00080790ea2 0x2c5402485b91126) (w 0x20c21b400d8002 0x22c44986cf007a 0x12400680030b72 0x27bc36e4013935e)) (q (w 0x6628a86ef0a4e 0x20dc45c88870c4e 0x68407c80130b72 0x340038c2d0a3e) (w 0x17c0a7401b8092 0xb4012802904b6 0x430885810aee 0x282c1518962803b)))) (q (q (q (w 0x1ab400a401f81f2 0xa3405187130546 0x7c1d8801d0a96 0x11a40ee862906a2) (w 0x2a0c443889306fe 0x6d42dc8837016e 0x6840038c2d03a2 0x6c024851f001a)) (q (w 0x1e402487030026 0x1ef2006c8bf0002 0x8f40e440138002 0x1aa200ac00102fe) (w 0x24844f0808914c6 0x1bf40ef80150446 0x1e7a00ac0030a3e 0x544d7401b801a))) (q (q (w 0x334522401d8036 0xb0c28a8bc90bee 0x1f84443846902b6 0x1242dc88930dde) (w 0x250c58a8c2d071e 0x165421588bf0aca 0xadc45f401f8002 0x6c326801d003e)) (q (w 0x25ea00ec9af0002 0x7438d400d801a 0x60c2038484803b 0x77a004c0010012) (w 0x2884367401f85c2 0x77c2dc8573000a 0xc326801f0092 0x6c001c0010802))))) (q (q (q (q (w 0xa4c04e8c2c803f 0x80428f89fb1196 0x1792010c01d03fa 0xb0a011c77311e2) (w 0x11a401185b50cb2 0x2c544cd889d185a 0x7f410182010042 0x6c00f8001003a)) (q (w 0x27940768080803f 0xc41a98c2d176e 0x224c28f83830a7e 0x7c00182010ede) (w 0xe4d7801d0036 0xecc35a400d801a 0x7e3b4806901da 0x1dd40e08327001d))) (q (q (w 0x1bcc46e801f0b6e 0x2edc05d85490de2 0x1ec458a8943185a 0x113c100851f0b82) (w 0xc00e800d0406 0xe001874b0002 0xc006c035117d 0x3e00084488007)) (q (w 0x34200ec0011359 0x4242401f8002 0x6000823e8043 0x1c0a011c0071859) (w 0xc0e8801b002a 0x6408740158092 0x4c13e815301ca 0x20dc44986ef007a)))) (q (q (q (w 0x1c0e88703110e 0xd400a80030046 0x1242dc801b117e 0xe4d788bf0072) (w 0x4e2a5828d0419 0x1892001c0030461 0x1bc400f83b112da 0x100401380d70d52)) (q (w 0x122200ac089099a 0x21c10e40198006 0x1bd42a4801d0896 0x1afc01f81250786) (w 0xc157838b0e06 0x6e30e8893000a 0x42438180e50395 0x2eb400d800b0f2a))) (q (q (w 0xc9400188bf0022 0x12400c87510b72 0x3fc11d8a068017 0x237449884ab0026) (w 0x1af434c896d0e16 0xa6c12c40138d76 0xddc153868f0436 0x11a400983490716)) (q (w 0xc9415f85650b2a 0x1b3c00a87028027 0x1bbc00988870012 0x14449800b185a) (w 0x2eb42dc87e11142 0xc45f80110092 0x12436880190ea2 0x2eb40198a548013)))))) (q (q (q (q (w 0xc45f80110092 0x100401040038012 0xe4001800c8013 0xe0d089af117e) (w 0xe001802b117d 0x5bc001400b830a 0x461b98002801b 0xa009c8fb0005)) (q (w 0x5c0014015951e 0x60008002802f 0xe445f40038912 0xe00188be8033) (w 0x1e7c00c80450e35 0xe45f802b0006 0xc02485b906d1 0xe0018007002e))) (q (q (w 0x160411c859d0021 0xf1c4d28089001e 0x1c00a86ce800f 0x26bc02b88be800f) (w 0x25e43ba40178b72 0x221c22580e50206 0x30b40048b5b0f3a 0x4400a861d043e)) (q (w 0x1e4498003000e 0x3c22583f112a5 0x244404483c716b6 0x2c0068013110e) (w 0x26bc449800702a6 0x16e43818005117e 0x12400b80030092 0xc00088be8007)))) (w 0x8bf006a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h87 h94 h95 h97 h112 h120 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2547897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4029 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z809,Z1892,(R u126 Z2997 126)⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R Z1070 u87 87),(R Z2114 u97 97),Z3463⟩,⟨Z542,Z1344,Z2303,Z3793⟩,⟨Z658,(R Z1525 u62 62),(R Z2646 u119 119),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R u127 Z3063 127)⟩,⟨⟨Z395,(R Z4145 u120 120),Z395,Z395⟩,(R u55 Z1145 55),(R u98 Z2160 98),Z3560⟩,⟨Z561,Z1399,(R u126 Z2361 126),Z3861⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3964⟩⟩,⟨⟨⟨Z185,Z4068,Z185,Z185⟩,Z940,Z2006,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z440 65),Z1251,Z2221,Z3619⟩,⟨Z608,Z1428,Z2448,Z3904⟩,⟨Z752,Z1782,(R u63 (R u55 Z2823 55) 63),Z3984⟩⟩,⟨⟨⟨Z275,Z4103,Z275,Z275⟩,(R u82 Z998 82),(R (R Z2063 u112 112) u120 120),Z3337⟩,⟨(R Z509 u66 66),(R u18 Z1296 18),Z2258,Z3722⟩,⟨Z632,Z1447,(R u98 (R u82 Z2586 82) 98),(R Z3922 u87 87)⟩,⟨Z786,(R u98 Z1827 98),Z2948,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z817,(R Z1903 u97 97),Z3007⟩,⟨⟨Z344,Z4131,Z344,Z344⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3488⟩,⟨Z546,(R (R Z1367 u31 31) u59 59),Z2320,Z3830⟩,⟨Z664,(R (R Z1630 u31 31) u64 64),Z2670,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z901 82),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,Z1187,Z2170,Z3575⟩,⟨Z565,Z1406,(R u126 Z2365 126),Z3868⟩,⟨(R Z718 u94 94),(R u98 Z1739 98),(R u126 Z2787 126),Z3970⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R Z2010 u119 119),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u65 Z449 65),Z1262,Z2227,Z3637⟩,⟨Z613,Z1433,(R (R Z2460 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨(R Z773 u95 95),Z1792,(R u55 Z2866 55),Z3988⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4108,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),Z2076,Z3385⟩,⟨Z518,(R u18 Z1303 18),(R Z2270 u112 112),Z3737⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),(R u55 Z2601 55),Z3928⟩,⟨Z790,(R u98 Z1837 98),(R Z2959 u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R Z828 u112 112),(R u34 Z1916 34),(R u127 Z3049 127)⟩,⟨⟨Z372,(R Z4136 u112 112),Z372,Z372⟩,(R u82 Z1108 82),(R u34 Z2137 34),Z3496⟩,⟨Z551,Z1382,(R Z2327 u125 125),Z3840⟩,⟨Z668,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2696 u120 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),(R u55 Z1968 55),Z3112⟩,⟨⟨(R u1 Z411 1),(R Z4158 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R (R Z2196 u47 47) u59 59),Z3591⟩,⟨Z594,Z1413,(R u127 Z2420 127),Z3896⟩,⟨(R Z722 u94 94),Z1746,(R Z2802 u120 120),Z3975⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z972 18),Z2021,Z3318⟩,⟨Z459,Z1273,Z2232,Z3644⟩,⟨Z617,Z1439,(R Z2537 u97 97),Z3913⟩,⟨Z777,Z1799,(R (R Z2933 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z309,Z4114,Z309,Z309⟩,(R u82 Z1012 82),Z2094,Z3432⟩,⟨Z525,(R u82 Z1316 82),(R Z2275 u112 112),Z3758⟩,⟨Z648,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2628,Z3933⟩,⟨Z794,Z1852,(R Z2964 u125 125),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R u127 Z3056 127)⟩,⟨⟨Z380,Z4141,Z380,Z380⟩,(R u55 Z1133 55),(R u98 Z2152 98),Z3540⟩,⟨Z557,(R Z1392 u95 95),Z2331,Z3849⟩,⟨Z678,(R u34 (R u1 Z1666 1) 34),Z2733,Z3959⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4062,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1989,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4163 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1230 u87 87) u120 120),Z2212,Z3613⟩,⟨Z601,Z1424,(R u127 Z2427 127),(R Z3900 u87 87)⟩,⟨(R (R Z748 u31 31) u47 47),Z1778,(R u63 (R u55 Z2815 55) 63),Z3979⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4085 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z984 18),Z2029,Z3327⟩,⟨Z492,Z1282,Z2242,Z3671⟩,⟨Z627,Z1443,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z782,(R u34 Z1812 34),Z2940,Z4004⟩⟩,⟨⟨⟨Z320,(R Z4120 u120 120),Z320,Z320⟩,Z1046,Z2102,Z3445⟩,⟨Z531,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3764⟩,⟨Z653,Z1502,(R Z2642 u119 119),Z3938⟩,⟨Z804,Z1880,(R Z2991 u62 62),(R (R Z4025 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4030 u87 87) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z811,Z1893,(R u126 Z2998 126)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R Z1072 u87 87),(R Z2115 u97 97),Z3464⟩,⟨Z543,(R (R Z1363 u31 31) u59 59),Z2307,Z3794⟩,⟨Z659,Z1606,Z2647,Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3068⟩,⟨⟨Z399,(R Z4146 u120 120),Z399,Z399⟩,(R u55 Z1148 55),(R u98 Z2161 98),Z3561⟩,⟨Z562,Z1400,Z2362,Z3863⟩,⟨Z701,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3965⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4069,(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,(R Z2007 u119 119),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨(R u65 Z443 65),Z1256,Z2222,Z3620⟩,⟨Z610,Z1429,(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨Z754,Z1789,(R u63 (R u55 Z2824 55) 63),Z3985⟩⟩,⟨⟨⟨Z282,Z4104,Z282,Z282⟩,(R u82 Z999 82),Z2064,Z3339⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),Z2259,Z3724⟩,⟨Z633,Z1452,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z787,(R u98 Z1828 98),Z2952,(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,Z820,Z1905,(R u126 Z3010 126)⟩,⟨⟨(R Z347 u87 87),(R Z4133 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u18 Z1088 18),(R u34 Z2126 34),Z3489⟩,⟨Z547,Z1370,(R Z2323 u125 125),Z3833⟩,⟨Z665,(R (R Z1631 u31 31) u64 64),Z2681,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z584,Z1407,(R u126 Z2374 126),Z3875⟩,⟨Z719,(R u98 Z1740 98),(R u126 Z2788 126),Z3971⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z964 u87 87),Z2011,(R u127 Z3258 127)⟩,⟨(R u65 Z450 65),Z1264,Z2228,Z3639⟩,⟨Z614,Z1436,Z2488,Z3910⟩,⟨(R Z774 u95 95),(R Z1793 u97 97),(R u55 Z2869 55),Z3993⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,(R u82 Z1009 82),Z2077,Z3395⟩,⟨Z519,(R u18 Z1305 18),(R Z2271 u112 112),Z3739⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R u55 Z2606 55),Z3929⟩,⟨Z791,(R u98 Z1839 98),(R Z2960 u125 125),(R Z4017 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z829 u112 112),(R u34 Z1918 34),(R u127 Z3050 127)⟩,⟨⟨Z374,(R (R Z4137 u112 112) u120 120),Z374,Z374⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3498⟩,⟨Z554,(R Z1389 u95 95),(R Z2328 u125 125),Z3841⟩,⟨Z669,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2699 u120 120),Z3956⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R u82 Z910 82),(R u55 Z1970 55),Z3117⟩,⟨⟨(R u1 Z414 1),Z4159,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,Z2200,Z3595⟩,⟨Z595,Z1414,(R u127 Z2422 127),Z3897⟩,⟨(R Z723 u94 94),Z1764,(R u63 (R u55 Z2808 55) 63),Z3976⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),Z2025,Z3321⟩,⟨(R Z484 u2 2),Z1274,Z2233,Z3651⟩,⟨Z618,Z1440,(R Z2538 u97 97),(R Z3914 u120 120)⟩,⟨Z778,(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨Z310,(R Z4115 u112 112),Z310,Z310⟩,Z1023,Z2096,Z3434⟩,⟨Z528,(R u82 Z1322 82),Z2276,Z3760⟩,⟨Z650,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2634,Z3934⟩,⟨Z795,Z1854,Z2965,(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R u127 Z3057 127)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R u55 Z1136 55),(R u98 Z2154 98),Z3543⟩,⟨Z558,(R Z1393 u95 95),Z2333,Z3854⟩,⟨Z681,(R u34 (R u1 Z1668 1) 34),Z2736,Z3961⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,Z917,Z1997,(R Z3122 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1231 u87 87) u120 120),Z2216,Z3614⟩,⟨Z605,Z1425,(R u127 Z2428 127),Z3901⟩,⟨(R (R Z749 u31 31) u47 47),Z1779,(R u63 (R u55 Z2817 55) 63),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4095 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z985 18),Z2031,Z3328⟩,⟨Z497,Z1285,Z2252,Z3716⟩,⟨Z628,Z1444,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨Z783,(R u34 Z1814 34),Z2941,Z4005⟩⟩,⟨⟨⟨Z323,Z4121,Z323,Z323⟩,Z1057,Z2103,Z3452⟩,⟨Z532,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3765⟩,⟨Z654,Z1503,(R Z2643 u119 119),Z3940⟩,⟨Z805,Z1881,(R u126 Z2992 126),(R Z4026 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4031 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1894,(R u126 Z3003 126)⟩,⟨⟨Z335,Z4128,Z335,Z335⟩,Z1076,(R Z2116 u97 97),Z3465⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),Z2309,Z3799⟩,⟨Z660,Z1617,Z2652,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z896 18),(R u98 Z1944 98),Z3071⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,(R Z1150 u31 31),(R u98 Z2163 98),Z3572⟩,⟨Z563,Z1401,(R u126 Z2363 126),Z3864⟩,⟨Z704,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3966⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4070 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R Z2008 u119 119),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨(R u65 Z446 65),Z1259,Z2223,Z3632⟩,⟨Z611,Z1430,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨Z761,Z1790,(R u63 (R u55 Z2826 55) 63),Z3986⟩⟩,⟨⟨⟨Z287,(R Z4105 u112 112),Z287,Z287⟩,(R u82 Z1000 82),Z2065,Z3351⟩,⟨Z512,(R u18 Z1299 18),Z2265,Z3733⟩,⟨Z634,Z1453,Z2594,Z3924⟩,⟨Z788,(R u98 Z1829 98),Z2953,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z825 u112 112),(R u34 Z1906 34),Z3015⟩,⟨⟨(R Z349 u87 87),(R Z4134 u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u18 Z1093 18),(R u34 Z2132 34),Z3493⟩,⟨Z548,Z1375,(R Z2325 u125 125),Z3835⟩,⟨Z666,(R (R Z1653 u94 94) u95 95),Z2682,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),(R u55 Z1961 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z404,(R Z4154 u120 120),Z404,Z404⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨Z588,Z1411,(R u126 Z2375 126),Z3881⟩,⟨(R Z720 u94 94),(R u98 Z1742 98),Z2789,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z966 u87 87),Z2019,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u65 Z452 65),Z1267,Z2229,Z3641⟩,⟨Z615,Z1437,Z2511,Z3911⟩,⟨(R Z775 u95 95),(R Z1794 u97 97),Z2912,Z3994⟩⟩,⟨⟨⟨Z302,(R Z4110 u120 120),Z302,Z302⟩,(R u82 Z1010 82),Z2091,Z3412⟩,⟨Z522,(R u18 Z1306 18),(R Z2272 u112 112),Z3741⟩,⟨Z646,Z1490,(R u55 Z2607 55),Z3930⟩,⟨Z792,(R u98 Z1841 98),(R Z2961 u125 125),(R Z4018 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4041 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),(R u127 Z3051 127)⟩,⟨⟨Z377,(R Z4138 u112 112),Z377,Z377⟩,(R u82 Z1114 82),(R u98 Z2148 98),Z3505⟩,⟨Z555,(R Z1390 u95 95),Z2329,Z3847⟩,⟨Z670,(R (R Z1657 u95 95) u128 128),Z2700,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,(R u82 Z912 82),(R u55 Z1974 55),(R Z3118 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2205,Z3596⟩,⟨Z598,Z1421,(R u127 Z2424 127),Z3898⟩,⟨Z724,Z1769,(R u63 (R u55 Z2811 55) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z982 18),Z2026,Z3324⟩,⟨Z486,Z1277,Z2235,Z3661⟩,⟨Z621,Z1441,(R Z2539 u97 97),Z3915⟩,⟨Z780,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z314,Z4116,Z314,Z314⟩,Z1037,Z2097,Z3437⟩,⟨Z529,(R u82 Z1323 82),Z2283,Z3762⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),Z2636,(R Z3936 u120 120)⟩,⟨Z796,Z1867,Z2968,(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R u127 Z3061 127)⟩,⟨⟨Z389,Z4143,Z389,Z389⟩,(R u55 Z1139 55),(R u98 Z2157 98),Z3553⟩,⟨Z559,Z1394,Z2342,Z3858⟩,⟨Z690,(R u34 (R u1 Z1669 1) 34),Z2745,Z3962⟩⟩,⟨⟨⟨Z175,Z4065,Z175,Z175⟩,Z934,Z2002,(R Z3123 u128 128)⟩,⟨(R u65 Z434 65),Z1235,Z2217,Z3616⟩,⟨Z606,Z1426,(R Z2430 u112 112),Z3902⟩,⟨(R (R Z750 u31 31) u47 47),Z1780,(R u63 (R u55 Z2820 55) 63),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z986 18),Z2041,Z3333⟩,⟨Z498,Z1286,Z2253,Z3718⟩,⟨Z630,Z1445,(R u98 (R u82 Z2577 82) 98),Z3920⟩,⟨Z784,(R u34 Z1815 34),Z2942,Z4006⟩⟩,⟨⟨⟨Z328,Z4122,Z328,Z328⟩,Z1058,Z2109,Z3460⟩,⟨Z539,(R Z1337 u94 94),(R (R Z2300 u47 47) u61 61),Z3773⟩,⟨Z656,Z1512,Z2644,Z3942⟩,⟨Z806,Z1882,Z2994,(R Z4027 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,Z815,Z1898,(R u126 Z3004 126)⟩,⟨⟨Z341,(R Z4129 u120 120),Z341,Z341⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3467⟩,⟨Z545,(R (R Z1366 u31 31) u59 59),Z2311,Z3823⟩,⟨Z663,(R (R Z1629 u31 31) u64 64),Z2664,Z3949⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3087⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,Z1184,Z2166,Z3574⟩,⟨Z564,Z1404,Z2364,Z3866⟩,⟨Z715,(R u98 Z1737 98),Z2753,Z3969⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4071,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,(R Z2009 u119 119),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u65 Z447 65),Z1260,Z2224,Z3633⟩,⟨Z612,Z1432,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z772,Z1791,(R u55 Z2865 55),Z3987⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,(R u82 Z1007 82),Z2067,Z3352⟩,⟨Z513,(R u18 Z1302 18),Z2269,Z3735⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u55 Z2600 55),Z3925⟩,⟨Z789,(R u98 Z1836 98),Z2958,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z827 u112 112),(R u34 Z1910 34),(R u127 Z3045 127)⟩,⟨⟨(R Z352 u87 87),(R Z4135 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u82 Z1103 82),(R u34 Z2135 34),Z3495⟩,⟨Z550,Z1381,(R Z2326 u125 125),Z3837⟩,⟨Z667,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2693,Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),(R u55 Z1964 55),Z3111⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3589⟩,⟨Z590,Z1412,(R Z2377 u112 112),Z3895⟩,⟨(R Z721 u94 94),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2799 126),Z3974⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4075 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),Z2020,Z3317⟩,⟨Z455,Z1268,Z2230,Z3642⟩,⟨Z616,Z1438,Z2525,Z3912⟩,⟨(R Z776 u95 95),(R Z1796 u97 97),Z2922,Z3995⟩⟩,⟨⟨⟨Z308,Z4112,Z308,Z308⟩,(R u82 Z1011 82),Z2093,Z3417⟩,⟨Z524,(R u18 Z1308 18),(R Z2274 u112 112),Z3756⟩,⟨Z647,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u55 Z2613 55),(R Z3931 u112 112)⟩,⟨Z793,Z1850,(R Z2963 u125 125),(R Z4019 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z836 1) 18),Z1929,(R u127 Z3055 127)⟩,⟨⟨Z378,(R Z4139 u112 112),Z378,Z378⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3525⟩,⟨Z556,Z1391,Z2330,Z3848⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2732,Z3958⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4061 u120 120),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z914 82),(R u55 Z1977 55),(R Z3119 u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4162 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2211,Z3603⟩,⟨Z600,Z1423,(R u127 Z2425 127),Z3899⟩,⟨(R (R Z747 u31 31) u47 47),Z1777,(R u63 (R u55 Z2814 55) 63),Z3978⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),Z2028,Z3325⟩,⟨Z489,Z1280,Z2240,Z3670⟩,⟨Z622,Z1442,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨Z781,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z317,Z4117,Z317,Z317⟩,Z1038,Z2100,Z3439⟩,⟨Z530,(R u82 Z1328 82),Z2285,Z3763⟩,⟨Z652,Z1501,(R Z2641 u119 119),Z3937⟩,⟨Z797,Z1875,(R Z2990 u62 62),(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4046 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),(R u127 Z3062 127)⟩,⟨⟨Z391,Z4144,Z391,Z391⟩,(R u55 Z1142 55),(R u98 Z2158 98),Z3559⟩,⟨Z560,Z1395,Z2344,Z3860⟩,⟨Z694,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),(R Z3963 u87 87)⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,Z935,(R Z2005 u119 119),(R u126 Z3220 126)⟩,⟨(R u65 Z437 65),Z1248,Z2219,Z3618⟩,⟨Z607,Z1427,Z2446,Z3903⟩,⟨Z751,Z1781,(R u63 (R u55 Z2821 55) 63),Z3983⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,(R u82 Z997 82),Z2044,Z3335⟩,⟨(R Z507 u66 66),(R u18 Z1293 18),Z2257,Z3719⟩,⟨Z631,Z1446,(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨Z785,(R u98 Z1826 98),Z2947,Z4008⟩⟩,⟨⟨⟨Z330,(R Z4124 u112 112),Z330,Z330⟩,Z1069,(R Z2112 u97 97),Z3462⟩,⟨Z541,Z1341,(R (R Z2302 u47 47) u61 61),Z3774⟩,⟨Z657,Z1514,(R Z2645 u119 119),(R Z3943 u87 87)⟩,⟨Z808,Z1886,Z2995,(R Z4028 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
