import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2711946 : Store4 := (node (node (node (node (node (lf 57349) (lf 56628003282983) (lf 8707854109071898083468) (lf 68726792364093)) (node (lf 86321394720901) (lf 3154436111) (lf 136903762043033) (lf 3326235)) (node (lf 6641530511650192507012) (lf 101716973658265) (lf 140202833862875) (lf 3244381)) (node (lf 2213753419977885646860) (lf 34088887386144) (lf 1908841) (lf 136349911810076))) (node (node (lf 11074084997) (lf 127005875298439) (lf 16040845519) (lf 141304358887647)) (node (lf 7674566190327676371080) (lf 26941189333009) (lf 14832853147) (lf 3326247)) (node (lf 10268893319) (lf 104466222637210) (lf 53332690051105) (lf 3244397)) (node (lf 999903581619568790) (lf 1026937276964839556) (lf 1639378441399468076) (lf 123157382692916))) (node (node (lf 10134560903) (lf 8560118009301034123428) (lf 5704933395) (lf 3162371)) (node (lf 29138736029715) (lf 1482805) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 13745439023113) (lf 68723570810909) (lf 1876069) (lf 92368640737296)) (node (lf 10805813393) (lf 14564253833) (lf 140203773255855) (lf 123159530176596))) (node (node (lf 9740061028098481635332) (lf 4094009381) (lf 51682885550102) (lf 3244301)) (node (lf 83418980732527781374738436) (lf 34088551858198) (lf 121510330736797) (lf 3293511)) (node (lf 1270046982634954770) (lf 69823216672815) (lf 61029808365639) (lf 123155503644696)) (node (lf 55528894341157) (lf 5436448837) (lf 2072757) (lf 1835104)))) (node (node (node (lf 1106053) (lf 56628540203047) (lf 7449747535) (lf 563017030879117372)) (node (lf 112710479093893) (lf 4058562945784431820814) (lf 14564368537) (lf 3293473)) (node (lf 47830433718291) (lf 1116994424628740248) (lf 15101321431) (lf 3211615)) (node (lf 103914386186381) (lf 55531042086981) (lf 66527500738601) (lf 100066832859176))) (node (node (lf 11074183301) (lf 1384489) (lf 53331750395921) (lf 140754603065534)) (node (lf 1543675923) (lf 3288702993) (lf 68725987057755) (lf 3260715)) (node (lf 118207768879239) (lf 8389107771) (lf 53332622835744) (lf 3244399)) (node (lf 1318945) (lf 1468220762757849094) (lf 138554371768492) (lf 138550545711156))) (node (node (lf 11208417415) (lf 8560118009301034107016) (lf 1744981) (lf 3227907)) (node (lf 46732801122323) (lf 32988906012708) (lf 105181121531399715324264476) (lf 3277119)) (node (lf 17593863946260) (lf 139100906021021) (lf 59930430971973) (lf 117657408552976)) (node (lf 15100813457) (lf 1044949476048404616) (lf 1007699) (lf 136353669906516))) (node (node (lf 10268778631) (lf 11879686309) (lf 122060287959190) (lf 3277077)) (node (lf 117108257235091) (lf 105015777091735) (lf 1826911) (lf 3244363)) (node (lf 10537361555) (lf 17114325179) (lf 495453140528414790) (lf 136349643374616)) (node (lf 10773348927599370608644) (lf 7315497029) (lf 2039929) (lf 1867876)))) (node (node (node (lf 2483101701) (lf 10847144912192706764806) (lf 7449862223) (lf 69827243663455)) (node (lf 11745239183) (lf 12819226791) (lf 16711884953) (lf 3260709)) (node (lf 47832446984211) (lf 4094124083) (lf 140202699612375) (lf 3318163)) (node (lf 8117414157133615939732) (lf 14295867589) (lf 136904835915945) (lf 125355600674856))) (node (node (lf 1105927) (lf 26940786647049) (lf 14027448465) (lf 141304359002361)) (node (lf 3422740499) (lf 97318457409680) (lf 53332555767885) (lf 3211569)) (node (lf 118209782145171) (lf 4094074925) (lf 9445746397716005191888) (lf 3252619)) (node (lf 2214830097) (lf 13893165191) (lf 69826438291535) (lf 123157516910646))) (node (node (lf 1122313) (lf 163831125229612) (lf 46734747664404) (lf 3318163)) (node (lf 29138736029701) (lf 103916265447589) (lf 121510733455517) (lf 3227973)) (node (lf 101715094462601) (lf 1135011022429913260) (lf 486445941139456036) (lf 138548129792016)) (node (lf 123705863905425) (lf 647245) (lf 679987) (lf 125358687682646))) (node (node (lf 92919001325701) (lf 12684992653) (lf 123709622509781) (lf 3227927)) (node (lf 99516339658901) (lf 101167352037526) (lf 69825498701911) (lf 3211601)) (node (lf 1286173) (lf 17114325167) (lf 131407277777063) (lf 98966515908636)) (node (lf 125906229469349) (lf 3984911095072614285324) (lf 8389615675) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 127005875314855) (lf 14027448519) (lf 69827176546398)) (node (lf 26940249612297) (lf 16040583343) (lf 6376087635) (lf 3211559)) (node (lf 10256777044238822162438) (lf 8254906427) (lf 14967038159) (lf 3309923)) (node (lf 10403111055) (lf 14295801989) (lf 1117020816129425576) (lf 139649252048936))) (node (node (lf 4764852231) (lf 468400752277356552) (lf 123709085556881) (lf 141304291885304)) (node (lf 10403111059) (lf 3959873587) (lf 68725987057693) (lf 3277107)) (node (lf 118209782145159) (lf 8389107757) (lf 9445746397715736690848) (lf 3309947)) (node (lf 6509830169) (lf 127008023109831) (lf 1648378493358686254) (lf 136351656640566))) (node (node (lf 22541666164741) (lf 12483674284) (lf 52232641372183) (lf 3211529)) (node (lf 46731190509573) (lf 34638307680279) (lf 123709890928797) (lf 3162439)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 1892455) (lf 98966247473176)) (node (lf 29139809902597) (lf 1695949) (lf 2040021) (lf 138552827412566))) (node (node (lf 10268844169) (lf 3288719399) (lf 136904298930391) (lf 3162395)) (node (lf 117110136316053) (lf 136901614297269) (lf 12913153249393756520526) (lf 3162451)) (node (lf 33537319477269) (lf 4094042145) (lf 130857454854310) (lf 123155772080156)) (node (lf 1026919682631049348) (lf 14832738501) (lf 2072701) (lf 2080894))))) (node (node (node (node (lf 155653) (lf 30239321546759) (lf 1695823) (lf 68727664902236)) (node (lf 95118293082253) (lf 7449468967) (lf 15101272277) (lf 3178785)) (node (lf 7822230220957683957892) (lf 136901614280857) (lf 15101321435) (lf 3277149)) (node (lf 3394471143134332141580) (lf 4161142816) (lf 66527500755045) (lf 138548935098396))) (node (node (lf 13221568645) (lf 819750800968704134) (lf 16040714383) (lf 141304358887615)) (node (lf 7674638256168252850312) (lf 3288719377) (lf 122060556427418) (lf 3162411)) (node (lf 12282175639) (lf 1548349) (lf 53332689952801) (lf 3309933)) (node (lf 999903581619568782) (lf 1630279) (lf 1639370194458083372) (lf 125356405981236))) (node (node (lf 11208302727) (lf 8560081976655523119240) (lf 6107619411) (lf 3187075)) (node (lf 46730922074131) (lf 33538661834773) (lf 105181121531399715726983196) (lf 3309885)) (node (lf 18143619768329) (lf 68723570745373) (lf 59930162520133) (lf 98965710602256)) (node (lf 15100813469) (lf 14027366537) (lf 131407076245678) (lf 125358553464916))) (node (node (lf 84122371432583) (lf 3020201997) (lf 122610110881991) (lf 3178773)) (node (lf 83418980840616371454885892) (lf 30239925518358) (lf 139103053717661) (lf 3342663)) (node (lf 1270064574820999186) (lf 11732696719070832541742) (lf 61029808365607) (lf 125354526933016)) (node (lf 55528894275589) (lf 6241787981) (lf 1876181) (lf 136354475212896)))) (node (node (node (lf 9798992004) (lf 56628540137479) (lf 6375989319) (lf 68726725247036)) (node (lf 112711552966797) (lf 11879702695) (lf 16711950553) (lf 3178789)) (node (lf 30238247673863) (lf 1116994424628641944) (lf 140202833862863) (lf 3244383)) (node (lf 121506572230797) (lf 55531042021381) (lf 15638257893) (lf 116559507521576))) (node (node (lf 13221666949) (lf 26940786663461) (lf 1513254010252525584) (lf 140754602934462)) (node (lf 3422724115) (lf 3288670225) (lf 53332555816989) (lf 3309867)) (node (lf 118209782161559) (lf 33539064504349) (lf 53332488618016) (lf 3285391)) (node (lf 18143888220177) (lf 1468229558850871302) (lf 130307430383788) (lf 139650057355316))) (node (node (lf 13355901063) (lf 385069) (lf 51132995510293) (lf 3252619)) (node (lf 15944596496389) (lf 32988906012692) (lf 123709890978005) (lf 3350935)) (node (lf 13745371906056) (lf 103915996946589) (lf 57731139018789) (lf 123154966773776)) (node (lf 88521223381137) (lf 1044953874094915720) (lf 1007667) (lf 138552693194836))) (node (node (lf 11342520455) (lf 15906250925) (lf 118761685827734) (lf 3293461)) (node (lf 99516339626131) (lf 855785096552431766) (lf 53332690034775) (lf 3260747)) (node (lf 12550643867) (lf 12819292335) (lf 495453140528414758) (lf 138548666662936)) (node (lf 99517413531813) (lf 5167947789) (lf 1153058409375531192) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 10847144912193109417990) (lf 6375989263) (lf 69827243663423)) (node (lf 13892722831) (lf 11745419407) (lf 6376104027) (lf 3309861)) (node (lf 47832446984199) (lf 8254890043) (lf 14967070935) (lf 3342687)) (node (lf 8117414157133615890572) (lf 15369609413) (lf 15638257833) (lf 126455112319016))) (node (node (lf 1543577607) (lf 468400752277372964) (lf 123709085573265) (lf 141304359002337)) (node (lf 5570224147) (lf 3691421747) (lf 68725987057749) (lf 3309873)) (node (lf 12282159239) (lf 4094074909) (lf 8302034753247350751392) (lf 3187075)) (node (lf 6509830173) (lf 15503909063) (lf 69826438291503) (lf 125356540198966))) (node (node (lf 13745036271623) (lf 1433773) (lf 50583239688212) (lf 3326211)) (node (lf 46730922074117) (lf 846777897163456660) (lf 139103053766813) (lf 3260741)) (node (lf 119309428007063) (lf 1564735) (lf 468429893160960036) (lf 139647641436176)) (node (lf 1351717) (lf 745549) (lf 67076786634802) (lf 126458199326806))) (node (node (lf 10268778629) (lf 15906349229) (lf 14564384981) (lf 3277079)) (node (lf 117108525703317) (lf 104465886920854) (lf 69825498701903) (lf 3244369)) (node (lf 18143888236565) (lf 4228358193) (lf 128108608413863) (lf 100066027552796)) (node (lf 99517413499013) (lf 14027432133) (lf 8523833435) (lf 139653412798566)))) (node (node (node (lf 4630814725) (lf 127004935774343) (lf 16040730831) (lf 69827176546366)) (node (lf 44533509398537) (lf 16040452239) (lf 8255168603) (lf 3227943)) (node (lf 10268893331) (lf 4501284810151336230938) (lf 17114587351) (lf 3342691)) (node (lf 12819062935) (lf 15369543813) (lf 1941613) (lf 100067638165556))) (node (node (lf 2617434119) (lf 101716168335497) (lf 15101206673) (lf 141304291885280)) (node (lf 84672462880915) (lf 3691405331) (lf 68725718556749) (lf 3309875)) (node (lf 7896026202252887867526) (lf 8389107741) (lf 9445746396616225063072) (lf 3342715)) (node (lf 6509830161) (lf 127008023044231) (lf 1648386740299874350) (lf 138550679928886))) (node (node (lf 22541666230281) (lf 3288703013) (lf 51682885648454) (lf 3227913)) (node (lf 46732801187861) (lf 30239992635415) (lf 139103322218701) (lf 3211591)) (node (lf 7969822186296669536392) (lf 8523341879) (lf 61029942616135) (lf 100065759117336)) (node (lf 55528894308389) (lf 1794255) (lf 2039989) (lf 139652339056726))) (node (node (lf 11342585993) (lf 4228259887) (lf 123709622509721) (lf 3195163)) (node (lf 99516339626117) (lf 101717107875993) (lf 12913288357932669026382) (lf 3277139)) (node (lf 51129505521685) (lf 34088887386144) (lf 1071984270166769830) (lf 125354795368476)) (node (lf 1368103) (lf 15906480325) (lf 68727732019293) (lf 138555109113976))))) (node (node (node (node (lf 155655) (lf 56628540153895) (lf 5436465223) (lf 68727664902204)) (node (lf 112710479126669) (lf 4228243471) (lf 123709622493337) (lf 3211553)) (node (lf 1237015) (lf 136901614182553) (lf 123710025162959) (lf 3293533)) (node (lf 88521223397525) (lf 4026925088) (lf 57731273498665) (lf 139648446742556))) (node (node (lf 10000375941) (lf 1035923583082487942) (lf 1712209) (lf 140203773386943)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 1810525) (lf 3195179)) (node (lf 14429659287) (lf 4094124085) (lf 53332622934096) (lf 3342701)) (node (lf 999903581619536014) (lf 56630687948871) (lf 1639378441399271468) (lf 126455917625396))) (node (node (lf 13355786375) (lf 8560118005452542083208) (lf 5839151123) (lf 3195139)) (node (lf 29139004465171) (lf 29140480991253) (lf 105181121531399715726917660) (lf 3162431)) (node (lf 18143619751945) (lf 95509714816837451367415836) (lf 59930162520101) (lf 100065222246416)) (node (lf 10805780625) (lf 1044953874766020804) (lf 139654017433774) (lf 126458065109076))) (node (node (lf 9731907719) (lf 7315234853) (lf 122060287959238) (lf 3195157)) (node (lf 86321931657363) (lf 34088551759894) (lf 139103053652125) (lf 3162443)) (node (lf 1270064576834273307) (lf 12819325111) (lf 56631493189671) (lf 126454038577176)) (node (lf 10773132750418941878276) (lf 7315529805) (lf 1876149) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 10846928735012546469894) (lf 7449731143) (lf 1153060608667254972)) (node (lf 918828892453732493) (lf 11879702671) (lf 15101272217) (lf 3195173)) (node (lf 47830433718279) (lf 1116994424494424216) (lf 15101321423) (lf 3277151)) (node (lf 6936696433977169445004) (lf 1459212463857246212) (lf 128108608659625) (lf 117659019165736))) (node (node (lf 13221798021) (lf 22542605918217) (lf 1513262256791076880) (lf 1153061708313116862)) (node (lf 5570207763) (lf 11215841098488869093392) (lf 68725718605909) (lf 3326251)) (node (lf 12282159251) (lf 68723570860085) (lf 141302345474265) (lf 3309935)) (node (lf 2214830105) (lf 14430101703) (lf 138554371571884) (lf 116560447045686))) (node (node (lf 13356032135) (lf 483373) (lf 50583239802948) (lf 3260675)) (node (lf 29139004497941) (lf 29140413874196) (lf 139103322218715) (lf 3178821)) (node (lf 17593863946248) (lf 139100905971869) (lf 59930162274341) (lf 125353990062096)) (node (lf 123705863938201) (lf 1044953874766020744) (lf 811091) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 12684992677) (lf 999917878962077846) (lf 3326229)) (node (lf 117108525670547) (lf 104465954168998) (lf 69825498701915) (lf 3293515)) (node (lf 14698127515) (lf 140200551833775) (lf 468430992672604198) (lf 139648178307096)) (node (lf 95119098552453) (lf 7315628109) (lf 8523849851) (lf 139653278580836)))) (node (node (node (lf 2483134469) (lf 100617059377319) (lf 7449731087) (lf 69827243532351)) (node (lf 13892968591) (lf 16040452263) (lf 6241869907) (lf 3326245)) (node (lf 10256632912558071889926) (lf 4228341811) (lf 17114587355) (lf 3162467)) (node (lf 10805797015) (lf 13758931077) (lf 15638241449) (lf 1376296))) (node (node (lf 2617319431) (lf 468396903785332744) (lf 15101206733) (lf 141304358969569)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 53332555767837) (lf 3195187)) (node (lf 14429642887) (lf 8389107765) (lf 9445746397716005191840) (lf 3219847)) (node (lf 2214797329) (lf 14430036103) (lf 61029808201775) (lf 126456051843126))) (node (node (lf 22541666164743) (lf 1532077) (lf 990910679573102740) (lf 3350935)) (node (lf 46732801155093) (lf 1499191) (lf 123709890928845) (lf 3293509)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 486445941139210276) (lf 85772107743256)) (node (lf 29140078370853) (lf 745551) (lf 2072825) (lf 1753174))) (node (node (lf 11342520453) (lf 15906218125) (lf 119311441764505) (lf 3293463)) (node (lf 99516071190661) (lf 101717107974313) (lf 69825364451415) (lf 3293521)) (node (lf 33537051025429) (lf 4228358177) (lf 131407143297191) (lf 116558702215196)) (node (lf 810742502202318980) (lf 14832771277) (lf 8523833403) (lf 2031736)))) (node (node (node (lf 9463472261) (lf 100617059360903) (lf 16040714439) (lf 69827176415294)) (node (lf 2951695233922430500872) (lf 1450033) (lf 4501428942933745877018) (lf 3260711)) (node (lf 100615582834835) (lf 12819341499) (lf 17114587343) (lf 3178861)) (node (lf 14966546575) (lf 117111747289221) (lf 68726792429645) (lf 116560312827956))) (node (node (lf 4764917767) (lf 128105521160359) (lf 5839167571) (lf 141304291852512)) (node (lf 1220629) (lf 3959840787) (lf 51132995575837) (lf 3326259)) (node (lf 1253401) (lf 33538661785629) (lf 6913040483) (lf 83572547584016)) (node (lf 10625756950164750401552) (lf 14027382981) (lf 140203773452495) (lf 139650191573046))) (node (node (lf 9739988966106397196292) (lf 4094042157) (lf 51682885648406) (lf 3293449)) (node (lf 46732801122309) (lf 34638307581975) (lf 123709890863261) (lf 3227975)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 61029942616103) (lf 116558433779736)) (node (lf 55528088969221) (lf 14631420108) (lf 2072805) (lf 125359358771296))) (node (node (lf 11342651529) (lf 7449485359) (lf 16711885015) (lf 3244315)) (node (lf 117108525670533) (lf 136901614297257) (lf 12913288357382577635406) (lf 3178845)) (node (lf 51131384602653) (lf 4161241136) (lf 127558852591782) (lf 126454307012636)) (node (lf 30239724216359) (lf 14832738445) (lf 68727732019261) (lf 139654889193596))))) (node (node (node (node (lf 141838207991812) (lf 56627600613383) (lf 6376005711) (lf 68727664771132)) (node (lf 95118293049477) (lf 7449600047) (lf 16711885013) (lf 3244321)) (node (lf 30238247673875) (lf 1116994424628740264) (lf 140202833862871) (lf 3342685)) (node (lf 88521223397517) (lf 1613893) (lf 66527500754985) (lf 98967321215016))) (node (node (lf 11074117765) (lf 1035927981531652230) (lf 53331750412305) (lf 140754603065566)) (node (lf 1204243) (lf 26941055115281) (lf 53332555817045) (lf 3244331)) (node (lf 100615582834823) (lf 4094124061) (lf 53332622934048) (lf 3211631)) (node (lf 999903581216882830) (lf 56630687883271) (lf 139104127590605) (lf 1474612))) (node (node (lf 11208351879) (lf 8560118009301034123400) (lf 12470404365078758055954) (lf 3219847)) (node (lf 46731190509587) (lf 33538661720085) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 144128933447761928) (lf 103916399665309) (lf 55531981545509) (lf 116557896908816)) (node (lf 15100813465) (lf 972891882010476680) (lf 1007715) (lf 1736788))) (node (node (lf 92919001325703) (lf 7315365933) (lf 999917878962077846) (lf 3227925)) (node (lf 99516071190675) (lf 105015777091751) (lf 9298154428528259072156) (lf 3195211)) (node (lf 1270064576834265106) (lf 140200551866551) (lf 61029808136231) (lf 1245208)) (node (lf 10773348923201055662084) (lf 6241755205) (lf 1745077) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 10847144907794660253702) (lf 5302181903) (lf 2089087)) (node (lf 9731956871) (lf 16040468655) (lf 136904298930329) (lf 3227941)) (node (lf 47832447000599) (lf 4228358203) (lf 17114603743) (lf 3293535)) (node (lf 8117288054694580748428) (lf 1459221259950268420) (lf 16712016103) (lf 123156577386536))) (node (node (lf 7231862348606289805445) (lf 26940786663433) (lf 15101206735) (lf 140203706269886)) (node (lf 1812127763) (lf 97318524493969) (lf 51133398294557) (lf 3178801)) (node (lf 14429642899) (lf 68723570860061) (lf 141302345474257) (lf 3342703)) (node (lf 53328528777241) (lf 15503843527) (lf 1957999) (lf 117659958689846))) (node (node (lf 7305658333200028598407) (lf 483375) (lf 50583239802900) (lf 3293443)) (node (lf 46731190542357) (lf 32988905898004) (lf 123709890977949) (lf 3195205)) (node (lf 17593863929864) (lf 139100905906333) (lf 486445941139456068) (lf 1179664)) (node (lf 123705863938193) (lf 1044953874766004360) (lf 811059) (lf 123159664394326))) (node (node (lf 9731907717) (lf 11611185293) (lf 122060220711062) (lf 3211543)) (node (lf 86321931657349) (lf 104465954168982) (lf 53332690001999) (lf 3342667)) (node (lf 981886983818403986) (lf 17114325175) (lf 495453140528185382) (lf 92369446043676)) (node (lf 99517145063557) (lf 6241755149) (lf 8389615707) (lf 1884262)))) (node (node (node (lf 2483200005) (lf 100616656707719) (lf 4058707078566841466894) (lf 69826438225983)) (node (lf 927837190414786694) (lf 12819226767) (lf 8255152219) (lf 3162407)) (node (lf 10256777027746147745798) (lf 4228341787) (lf 140202699579599) (lf 3228003)) (node (lf 12819112087) (lf 15369674949) (lf 16712016041) (lf 138549740404776))) (node (node (lf 4764803079) (lf 468400752277372936) (lf 14027432081) (lf 141304224751841)) (node (lf 10134659219) (lf 3557187603) (lf 68725987057741) (lf 3227955)) (node (lf 14429905047) (lf 4094009373) (lf 9445746397716005126304) (lf 3277179)) (node (lf 53328528744465) (lf 15503777927) (lf 1648386740300070990) (lf 1490998))) (node (node (lf 13745036271621) (lf 1532079) (lf 1761367) (lf 3178761)) (node (lf 29139004465157) (lf 34638307680295) (lf 139103322218709) (lf 3342661)) (node (lf 7969714099905612644488) (lf 8523341883) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 55528357437477) (lf 181425459019852) (lf 2040037) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 1433647) (lf 15101272279) (lf 3326231)) (node (lf 117108257235077) (lf 101717107974297) (lf 69825364418639) (lf 3342673)) (node (lf 51131384569883) (lf 4228259873) (lf 130857454854342) (lf 117658213859356)) (node (lf 1026915284316102788) (lf 15906513101) (lf 13946306041455445753914) (lf 2064508)))) (node (node (node (lf 10000343173) (lf 127005875364007) (lf 13893165199) (lf 69826371108926)) (node (lf 6493974569610265067656) (lf 3288719401) (lf 14967087323) (lf 3309863)) (node (lf 118207768879251) (lf 12685107355) (lf 1843297) (lf 3195245)) (node (lf 999887088542466190) (lf 125908377182341) (lf 68726792429613) (lf 117659824472116))) (node (node (lf 4765048839) (lf 6789194545579406164104) (lf 6107603027) (lf 141304157634784)) (node (lf 15944596496403) (lf 11289668611578937106450) (lf 68725718556701) (lf 3195197)) (node (lf 18143619768341) (lf 68723570810925) (lf 194620404039779) (lf 85771570872336)) (node (lf 10805813401) (lf 15638077639) (lf 140203773452463) (lf 117661971955796))) (node (node (lf 9740061023700435124228) (lf 7315267629) (lf 47834259308566) (lf 3326217)) (node (lf 83417800140907063963435012) (lf 34088551858214) (lf 139103322218653) (lf 3260743)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 57731273252903) (lf 117657945423896)) (node (lf 29140078338053) (lf 1679437) (lf 2072789) (lf 126458870415456))) (node (node (lf 9887797121270329483268) (lf 4228243495) (lf 14564384921) (lf 3293467)) (node (lf 117110136348821) (lf 136901614297241) (lf 123710025195735) (lf 3195229)) (node (lf 51131384569877) (lf 4161241120) (lf 130857387475110) (lf 1277980)) (node (lf 25841275035655) (lf 15906480269) (lf 68727731888189) (lf 25841275035655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffe1d284ef08b5 0x2006031806d0015 0x3ec0f9834b05a5 0x3ec0f782d29007) (w 0x201e2f6861c900b 0x1132404c43d08b9 0x1872405c6030b92 0x164c1e4480d8b92)) (q (w 0x1a4039800a901f 0x204e06a82ca9023 0x145c23248158566 0x206606a8148902f) (w 0x6441fe849f07b9 0x43c0a443fd831a 0x206e2e582e0893f 0x2a40ec5d108b9))) (q (q (w 0xacc170481f81da 0x208e21e844e9043 0x632412c12508d1 0x2a413c16901d6) (w 0x119a414c11b0242 0x1a72415c505075a 0x71c0ae469d8e56 0x20be29e8568905b)) (q (w 0x20c6248848d0fc5 0x20c43b4848b0ec1 0x20ce39a86e69063 0x20d6246847f0f9d) (w 0xbaa027c3b5009d 0x165c2f5483786de 0x20ee1b782ee9073 0x11aa41ec3b30af9)))) (q (q (q (w 0x1424234483f8766 0x210e2e486189083 0xed4236484588b6 0x962423c51b08db) (w 0xd6c30e484983d6 0x19ee39a867a9097 0x1dd2426c66f0229 0x45a427c77101f2)) (q (w 0xa0416f48518cde 0xe4422a4281850a 0x214e0df819e850b 0xb3242ac48d0ef1) (w 0x194433a48578566 0x1aac38886ec8ca3 0xbc233ac25107ae 0x10544224859842e))) (q (q (w 0xed40054415881e 0x94432a86ac908b 0x216e10b82ea8d5b 0x209242ec5cf0aa5) (w 0x1cc4338485f8a36 0x3c4079879c8ce3 0x13841ee479d909e 0xbec3cd484f89a2)) (q (w 0xbdc3c448618f0e 0x1dca430c8610602 0xf32431c76f05f6 0x19da432c3cb07e6) (w 0x12443eb46778caa 0xd9c12c486788fe 0x21a6259876a86cf 0x119a435c43d08a1))))) (q (q (q (q (w 0x17cc30e486d8a12 0x21c626983dc90df 0x942439c5d108a1 0x143c29c46ab8d56) (w 0x86c1234875838e 0x203422e48778b26 0x49c08e800a90f3 0x12e41a0860690f7)) (q (w 0x3dc074800a90fb 0x220603c815690ff 0xacc441c3350591 0x1e343d781db110b) (w 0x176c3cf830505fe 0x17543ec85d70fa2 0x221e2f686068f3f 0x2a444c35b05bd))) (q (q (w 0x57a445c0ef01ca 0x21ec408888d81de 0x394408488f823a 0x223e447815d02b2) (w 0x1c9a448c5d10595 0x16e4449c3d71066 0x225e3988648912b 0x1ba244cc0070d4e)) (q (w 0x225e1eb8007112e 0x213244dc01b0469 0x191e00386450c8e 0x1ba2426c2b30591) (w 0x171c2a8489d8e62 0x2286278845a913f 0x228e0b684d30945 0xb7a452c35b0705)))) (q (q (q (w 0xacc16f48a78b9e 0xd241a782589153 0xd3e27288708693 0x194a438c1db0aa5) (w 0x17342a746538caa 0x3ac0054655889a 0x76c11948ab81f6 0x22be2f68602915b)) (q (w 0x113a458c35b1151 0x149a459c4b501b6 0xcd440a48b58372 0x22e619a82ca916f) (w 0x189a45dc3350c0d 0x1f1a231c5eb08c6 0x17643e348bd890e 0x23060878460917f))) (q (q (w 0x1e9a461c51308d1 0x33c3b848c58bb6 0x23262f688ba918f 0x192e3258649000d) (w 0x232e16685d1089d 0x682466c1b9029d 0x10f445048cf82d6 0x234e356872e91a3)) (q (w 0x180a46ac1050291 0x35442b48d787d2 0x226644c825091b3 0x35446dc5cb0595) (w 0x12cc46ec8bb066a 0x1a9e353825091bf 0xf5a470c5c70a9d 0xd1c12c48e38dd2)))))) (q (q (q (q (q (w 0x172430343478696 0x1fda472c44d0697 0x128a473c7f90c62 0x114a474c51502da) (w 0x33c3bf48eb896a 0x23be06a82cc91db 0xc82463c0d5118d 0xbe417748f182d6)) (q (w 0x23d62e5861c91e7 0x12c422648f79112 0x190c320800691f3 0x190e0dc814c8c83) (w 0x149a47dc4b5089d 0x43c22f48fd896a 0x2406082846091ff 0x1e9a481c36f0c5d))) (q (q (w 0x23fa482c5db11be 0x33c2274907887a 0x242e28a862e9213 0x1fda486c51f0c75) (w 0x532482c767120a 0x1754482490f8216 0x244621e845e920b 0xa1c2dc835711a5)) (q (w 0xb8a489c6190c3a 0x1440a649158566 0x241648288be922f 0x53a48cc3350c09) (w 0x172c303491b81a2 0x22e248fc2cb123b 0x1ccc33c4921819a 0x248e2ea87f68cf3)))) (q (q (q (w 0x3b4492c1690175 0x24a603680a0924f 0x239e3ec88d111cd 0x12442f585d50f96) (w 0xbfc2ec83a30766 0x17aa495c573120a 0x24b61118491060a 0x23443fe86290522)) (q (w 0x15cc02683a30fb2 0x1f2c49589050aea 0x24ae1d985d50bb2 0x1f2c49583b311cd) (w 0x239e1d185d50bb2 0x2432495c0db0595 0x16e2486c8e70bf2 0xbfc447492f91a6))) (q (q (w 0xf5c4198708911f 0x24a227ec4fd1067 0xc7c1a849298102 0x5a4038800a863f) (w 0x117c082819f02aa 0xa441b78223060a 0x25c026888b0746 0x24c6026862f0522)) (q (w 0x57a04bc293012d 0x1244182893380fa 0x223e248888e926b 0xff40ab81691021) (w 0x95c22f8351020a 0x24d4447822304a6 0x222c1d784911262 0x15d402683a30e7e))))) (q (q (q (q (w 0xb0447385f9120a 0xd460dd81b30352 0x28c21b890b07b9 0x1e414582930522) (w 0x57c17f822287fb 0x113a498c491126a 0x1e41fe8931017a 0x24142ba804d075e)) (q (w 0xd441fec8e70966 0x6a448687d5087a 0x71421e83fc86a3 0xff648687d5120a) (w 0x117a498c2ab0709 0x6fc44787b70226 0x64064877f000e 0x1924226844f1166))) (q (q (w 0x13ac1eb86e90e62 0x14ac21484270a4e 0x10f425983a30e9e 0x239c3ea835107fa) (w 0x172422d4351920a 0xd461a888be87fb 0x217a324c1231075 0x241448683510902)) (q (w 0xc0e18187a686a3 0xd462ed83510f4d 0x24b2374c4910bd5 0xd444828573009a) (w 0x239e09182ee911f 0x24142b982ff0dd1 0x17b4425490d86a2 0x1e7a49bc4f1125b)))) (q (q (q (w 0x12442f588d10766 0x24141a888bf0746 0xa4431487f90ae6 0x15d41a8890d111e) (w 0xbfc182822286a3 0x1fe431482910dd2 0x143c31346e9809a 0x23043e7479f8aea)) (q (w 0x13a43cf87610f62 0x15d41a883a30c4e 0x1e7c28d86268f3f 0xb9c314479f8aea) (w 0x1ec2173c5750f3e 0x20c43e7836f1182 0x18a431384e90916 0x17a417385eb08c6))) (q (q (w 0xd442ba85730746 0x15d42b986e90ff2 0x118e284853285cf 0xe122b9c38708a9) (w 0x18d43f046e9866a 0xb9e1a882e70ff2 0x181a1a8c2ff11cd 0x173c2a8479f897e)) (q (w 0x12fc4114831859a 0x68a460c0cf111f 0x12fc2274095812a 0x2416041819291cf) (w 0x18aa486c4ff08c9 0x1cd436749398a1e 0x12c02682f08d9f 0x139e27385308097))))))) (q (q (q (q (q (q (w 0x19d249dc41d0b89 0x89249ec5b10b66 0x12840b7493f8522 0xbbc025893e8943) (w 0x24fe095846b05e2 0x136c4a0c4350a75 0x250e039888c89b7 0x25160ae801f02b1)) (q (w 0x6424a3c47108d1 0x1142be494982d6 0x194e3298006808b 0x119a4a5c4ff08cd) (w 0x16243f4494d8a0e 0x254621d80a2929f 0xd9a4a9c0910349 0xa54176436786da))) (q (q (w 0xbbc14882f092ab 0x255e29e856a8523 0x1d3a4acc50708d1 0xa4c0d2495b8556) (w 0x15b24aec36b05d6 0x36c473495f8a7a 0x258e091815892c3 0x18aa4b2c5ed0c35)) (q (w 0x2274368496786a6 0x18aa44ec38f07ae 0x1fda4b4c25906d2 0x7da4b5c77f11ce) (w 0x25a0fbc02704de 0x11dc4154097808e 0x25b617b86489057 0x21da423c135108d)))) (q (q (q (w 0x72c494487780d6 0x105627b84149253 0x1a327c64f000d 0x193400346458c8a) (w 0x19363518250800f 0x942351c6a504a1 0x1adc15f42518d52 0x1aa635c82be8d4b)) (q (w 0xafa35ac6b5057d 0x1af415f46b78d76 0x1ae637283d6857f 0xf5a35dc6e707ad) (w 0x1bb41eb46bd8dd6 0xf5e37783d68dcb 0x111a373c6fb088d 0x1c5c29f44478df2))) (q (q (w 0x1bb638d853e8dd7 0x14fa377c7190a7d 0x1cdc2fb453f8e2a 0x1bee39d85f68df3) (w 0x1b122fbc7390bed 0x1ccc34b46c58e66 0x1b6639986d88d2f 0x1ae2326c7330c99)) (q (w 0x1ccc22346b98e66 0x14fe399853e888f 0x1a32332c7350cc9 0x1cd435f468d8e6a) (w 0x1bfe39a86fe8d7f 0x191238ac7350e3d 0x1cd435146458e6a 0x1ad639a86b48d47))))) (q (q (q (q (w 0x196a35dc7350d75 0x1cc4333465b8e62 0x1a3e398868e8ccf 0x1b4234dc7310d35) (w 0x1cc436e46d18e62 0x1a9639886a48dbb 0x1a42375c7310dd5 0x1cac36946918e56)) (q (w 0x1b7e39586de8da7 0x942003c72b000d 0x1cac35e42518e56 0x1976388865c8d7b) (w 0x19fa335c7110cd5 0x1c44344467f8e22 0x1b5638886d48d13 0x1bd2370c7110dc1))) (q (q (w 0x1c4438246f58e22 0x1c3e388870e8e0b 0x1b92327c7110c9d 0x1b2c34a46e58e22) (w 0x1a0636586808d2b 0x197a350c6cb0d41 0x1b2c336465f8d96 0xafe36582be8cdb)) (q (w 0x20c2365c5cf0599 0x2174164471183b6 0xe64005471783b6 0xccc19a87828e33) (w 0xadc15a88988e37 0xb3c16581d90e3f 0x1cc610c857c8e57 0x21dc122826903f1)))) (q (q (q (w 0xb2a399c21b0b26 0xccc1c247358566 0x97c1f486748e6f 0x2a39cc5510aa6) (w 0x160c3f7473b824e 0x21762fa884a9063 0x21de220843f112d 0x25be25a80cf08a5)) (q (w 0xb2a4b8c05510ed 0x81c44c497390e6 0x7ec11949758402 0x25e6083864a92ef) (w 0x58a437c4ed10dd 0x32c0a740af815e 0x25f6102895692f7 0x25fe00386730231))) (q (q (w 0x26060a682dd046d 0x228a4c1c2b91131 0x4bc05d48a38a26 0x25c205dc0eb02d2) (w 0x33c0a7844f00b2 0x42c32940eb896a 0x53c0a680d30186 0x261615d82e092e3)) (q (w 0x6a446a4987820e 0x129c276852691ab 0x262e28d862a9313 0x1b024c6c5430ba5) (w 0x2a360c34504a2 0x1c334498f825e 0x15440ee838c9323 0x8142b649938a9e)))))) (q (q (q (q (q (w 0x265e1d68816932b 0xb7a4ccc0bf0c9d 0x80c171499b8b96 0x20403780a4933b) (w 0x8942ba846e933f 0x694317808f0526 0x4dc28d836f05e6 0x25e608589789343)) (q (w 0x14aa09ac13508d9 0x1464233446d8966 0x26962f886069347 0x9f430d49a7865e) (w 0x9f430f49a984f6 0x1aec37849ab84f6 0x53401d8234935b 0x26b421549af80aa))) (q (q (w 0x26c62f087f6935b 0x26ce35c871d0b49 0x26ca4dac0590469 0x266c4d449b784be) (w 0x15524cdc27b04f2 0xecc23249b98032 0x26f612f85a49377 0x1b5a4dfc3ad07b9)) (q (w 0x644e0c38d0ca6 0x271623984689387 0xdbc31549c78f8e 0x272e09b89c69393) (w 0x27360a6822f05c5 0x15544e7c019029d 0x42c32281dd00b2 0x264c2e789cd020e)))) (q (q (q (w 0x1bc43678715137a 0x1a9435349d18856 0x16e430d49d3862a 0x275e2e7856c93ab) (w 0x17844ecc5e70f95 0x9ec13c82e493b7 0x277e29e85d293bb 0x167c4f0c25d0c15)) (q (w 0x16741c4865493c7 0x1aac37a842a93cb 0x27a619489a493cf 0x16741f088e10c05) (w 0x27ac20389e693d7 0x278c14f89e90a56 0x264407149e38372 0x26c415589e29323))) (q (q (w 0xf42b649e3916a 0x9f413c895693cf 0x164069814e93db 0x27c629e855093df) (w 0x113c229838910ed 0x27d6208856893e7 0x1644e749f78816 0x5340548652939f)) (q (w 0x27e611881dd029e 0x26e24f3c03b13cd 0x27e44da49b983ba 0x26d638e87250c82) (w 0x27e61f383ed0aa9 0x27ee06180bf098d 0x153a4fec08304b1 0x26da4c9c9930896))))) (q (q (q (q (w 0x1c9c4ea49ff87da 0x171c33a86bb06ae 0x27564fc855113e2 0x28064de86ad0e49) (w 0x280e25384ab01c5 0x21ba502c5c70c31 0x281e50089ff06ae 0x15444f885c71225)) (q (w 0x28042a84913940e 0x187c30c83570b8e 0x244e1f189130812 0x186c2dc853d1325) (w 0x1c9c36883570bea 0x264e35d88e30cea 0x53c4c984b113b1 0x13cc4ff89d50462))) (q (q (w 0xa9414f81b90926 0xd5c2fa861c9327 0x153c2048a0493b3 0x112c4ec8a010cea) (w 0x53c2f387cb1312 0x14a41f189130462 0x6e44f185e11326 0x13f2489c2a5053e)) (q (w 0x112c4e149938926 0x281e1f6854e940b 0x2fc3688701098d 0x2fe2258a05071a) (w 0x173c15d8a050aa5 0x27e44d789cd0292 0x281629e89e6939b 0x1bc43328a030d75)))) (q (q (q (w 0x27e44c946658856 0xe344de85549327 0x30c37886cf0e2a 0x264c29486650856) (w 0x53402c814913f2 0x26d438289fa8ccb 0x2fc2aa89bd0e46 0x164117866507aa)) (q (w 0x27e44d7814d0292 0x26840e0877e817f 0x1fe43a789cb096a 0x146c3fc46658f6e) (w 0xaac11486651327 0x1a9a332c91313c6 0xc8c1bf89a186aa 0x42c05e864b05a6))) (q (q (w 0x7740a6814f020e 0xa9414f81d30462 0x2704225814e936b 0x1aac1aa82df045e) (w 0x26f42aa85510b9e 0xa7c329864f0e4a 0x14a24e5c9f9054a 0x131c1ea849313a2)) (q (w 0x32c4de87230e0a 0x27bc4e7814f0aaa 0x2fc08389cb00b2 0xc2c4da89af13f2) (w 0xb0409e866505aa 0x6e448989e30452 0x102430c40bf8556 0x1812332c4f30a52)))))))) (q (q (q (q (q (q (q (w 0x198a489c59f04ba 0x53c05480e30d72 0x26d611881dd029a 0x18044e5c35706fd) (w 0x19944da89d50cea 0x12dc25982c10372 0x244c4d484b90952 0x15142e949138bda)) (q (w 0x238430249b58bf6 0x238418a89b491c3 0xe34326832906fe 0x111c36984b3096e) (w 0x2a407186630cd2 0x6e414f814d029e 0xb0412d823103ba 0x38e25984b90952))) (q (q (w 0x271a223c0a91321 0x179c3d649919326 0x12cc09b89909327 0xb7a4c8c4b31326) (w 0x1aac11785cf06aa 0x2704327814f0aa6 0x41c152829f088e 0xb74300837e845f)) (q (w 0x1644e782350aaa 0x26bc4c889cd045e 0x244c25b82c10372 0x2fc07184b30972) (w 0x15448740bf93c6 0x2fe05f87e881c7 0x113a117c0170469 0xf5a223c0c30166)))) (q (q (q (w 0x97c4f0455587d2 0x244e31f862a921f 0x20fa4c8c5e70f8d 0x12cc4d8499388e6) (w 0x192c37949919322 0x16c4f9842b0186 0xf9432a46f380aa 0x1534301465587c2)) (q (w 0x21dc471844d0936 0x8dc223803b0c96 0x27bc379814d0472 0x75c3604447880e) (w 0x8e411b830f04fe 0x1bcc07583850706 0x149c32a8407088e 0x182a075c9ef0a56))) (q (q (w 0x13cc30e44478a9a 0xb4c09b830a8de7 0x271c0828149017a 0x1a8c13f823303a6) (w 0xe0c4f483230672 0x13a4114813d070a 0x10ac37880bf0a4e 0x14ac293840713d6)) (q (w 0x462378c05b1322 0x260413f86a70ce2 0x8dc01d838313d2 0x75c0a6814f0152) (w 0x264405f86f10472 0x17d430d46f193b6 0x2fc16080ea9303 0x1fa40dc86f11322))))) (q (q (q (q (w 0x1b9439185a2817f 0x1bc619c889881d7 0x2fa4c8c3e50ce9 0xca44e540bf929e) (w 0xa7c15286aa935f 0x271e1ae83829383 0xdfa05fc0bf0fa9 0x1b241b149cb86c6)) (q (w 0xed409c846a939b 0x27464ec8674939f 0x11320bac1750939 0x2fc3fa49d5887e) (w 0x276e39685b8817f 0x119a4f0c4731375 0xf324f1c1050746 0x101c29349eb8766))) (q (q (w 0x12e419d860693f7 0x13cc27686e49407 0x13cc27688e29413 0x28362d7861e9417) (w 0x149a507c1371075 0x10a42954a118966 0x285625c85269427 0x119250bc3b308cd)) (q (w 0xf2a50cc3ad0a32 0x88a50dc8650742 0x88e2be8577052a 0xf1250ec51308c9) (w 0xf1250fc3cd0046 0xa642e14a218742 0xf1a511c62b0c4e 0x176c05f4a258082)))) (q (q (q (w 0xed409c8466817f 0x28a62f68618944f 0xe0a515c41b0b89 0x12642e94a2d93da) (w 0x27de4fb8528945f 0x1c8a518c03f0751 0x28ce2d1838f0daa 0x28d622782670032)) (q (w 0x202e2ce83891015 0xb7a4fdc9fb0a55 0xb8a51bc3590412 0x193c4bc8a398416) (w 0x15a251dc6ab0d4e 0x27dc51ec409080a 0x28fe10a82ec93ef 0x792288c51108c9))) (q (q (w 0x34c2294a4184ca 0xb9c2bc4a438716 0x168a522c60f0aee 0x29263268a478e3a) (w 0x14e2525c1b311f9 0x293e2868a4d885e 0x294603980f502bd 0x294e23d81251081)) (q (w 0x56a022c0430089 0x11a252ac2f10086 0x4ac2354a578256 0x296e090815c94b3) (w 0x2a52ec063038a 0x13a409a4a5f8236 0x564020815e94c3 0x1904366838e94c7)))))) (q (q (q (q (q (w 0x299e20683aa94cb 0x2a4aac29912a9 0x892534c12d0266 0x105420b4a6b8092) (w 0x105e1458224882b 0x149a536c13305e1 0xe12537c4a909d6 0x260a487c339121e)) (q (w 0xb9417089870412 0x124c24c844e9307 0x2236038888c8933 0x292a538c1b90291) (w 0xa6c0d24a7389e2 0xe6422a462d8c5a 0x94437c4a7581fa 0x29e621d853294ef))) (q (q (w 0x71c53dc48d0a69 0x16f41d7857694fb 0xc040f882d294ff 0x2a06217853283e3) (w 0x155a50fca1f1441 0x1cc0ab4a21872e 0x22060e288809507 0x552420c4791081)) (q (w 0xdfa542c1c500ee 0xaac1c14a87866a 0xecc2c788649513 0x2a361ad861a9517) (w 0x11aa547c1c90a71 0x2a462be804908fa 0xacc549c35b05c1 0x2a5e19982ca952b)))) (q (q (q (w 0x2a6628484770269 0x115254dc4350a65 0x9d42d64397872e 0x2a7628685328b5b) (w 0x2a3a54fc35b06f9 0xcd43054a8f8a1e 0xecc54882229543 0x3c40ac4a918b1e)) (q (w 0x2a9605e87349547 0xdfa553c1d30aad 0x12cc2264aa98366 0x2ab610c82449557) (w 0x49c557c06902b9 0x29560938a549563 0xe12559c36f05e5 0x8641784ab58376))) (q (q (w 0x2ae60e38158956f 0x2aee011802b02b5 0x123455ec07d02b9 0x2b0634d8212957f) (w 0xb8a0fac26f03e9 0xda4478426f903a 0xd54054889886d3 0x207616f8a3705c6)) (q (w 0xf5a147c28f0b89 0x19d2561c3ed0926 0x832562c35f06c2 0x2b1e2b4856d0506) (w 0x194a564c1430a51 0x2392565c0c901ba 0x10d41ee4acd8966 0x962568c42f159f))))) (q (q (q (q (w 0x7411f431d863a 0x7c11f401d804e 0x1c7c165423f8052 0x2b4e2f6887c8e3f) (w 0x55256ac33f0c0d 0x6c3234ad780f2 0xb2c16782b3056e 0x16343984ad98896)) (q (w 0x26d41328a4895b7 0x2b76303860507da 0x1a3c089899d03cd 0x2b7e35586a70c9e) (w 0x2024565849b0df5 0x10f42b285d30596 0x2b8e132860a95c3 0x193c1eb86ab0976))) (q (q (w 0xb2406e80c91596 0x126c2058ae10596 0x10f448885650ba6 0xcd453b4ae19012) (w 0x174c24d8ae10662 0x2024488843d0aca 0xa6c21185c294ef 0xcfc57182c895c3)) (q (w 0xb8c01f845e95c7 0x10141d54ae58226 0xd6c278887895cf 0x2ba637285f690f3) (w 0x2bae0d6833b06fd 0x1cb2421c84308b9 0x19942dc842b0dea 0x14a429383e30c32)))) (q (q (q (w 0x53a576c4f10372 0x197c02e4aef80b6 0x1b9e35e86e695e3 0x2bce2f684f10c31) (w 0x181257ac4b31045 0x11dc2334af78b46 0x2bee24785ea95f3 0x17741ff82750b55)) (q (w 0x24ca2d5c60d0326 0x1f40aa4933891a 0x15ce05e857295fb 0x55a57fc50f0a69) (w 0x17cc2e94b0180fa 0x2c161f184c69607 0x228245ac4f11169 0x2c1e33284050b92))) (q (q (w 0xf2a584c4250a51 0x47c41f4b0b8746 0x2c3e21d899e961b 0x2c321ffc3ff0b59) (w 0x160c4af45ad88fe 0x2c362c18a0492bf 0x27c2545c47d1515 0x12ec40549f18b06)) (q (w 0x1cce00487329017 0x1cca4bec58512f9 0x12ec4f2473380d6 0x19561f1865493cb) (w 0xae1e5802b1435 0xf5a50dc1db10ad 0x21c2588c4a70962 0x32c4cc48718a7a))))))) (q (q (q (q (q (q (w 0x2a44f388988197 0xb34164827b061e 0xacc45482e30466 0x9741644999840a) (w 0x81415989990466 0x2c4e4f682329333 0xacc4cc800f0599 0x14f41028585046a)) (q (w 0x1ca42dd458583b6 0x2c560f182cc9333 0x2c5e10380550469 0xb7a58cc6330c4d) (w 0x15aa58dc30f0622 0x229e13e827b114e 0x1ff258ec10f0295 0x1ea43b587bb12da))) (q (q (w 0x2c861d28896963f 0x2c8e404845b0212 0x2c9635d870909f5 0x2c9e1eb84ad0899) (w 0xb8a594c65314ca 0x1132595c1110576 0x1bc246bc4bb11ae 0x113c22686070032)) (q (w 0x190433180de8de3 0x2cbe1808afc965b 0x562598c25b03d1 0x9ba599c11f01ce) (w 0x16fc317426f821e 0x2cde3188626966b 0x43c08881131659 0x10bc28585369673)))) (q (q (q (w 0x2cf606a87109677 0x25259fc3390c0d 0x9c418e409586e2 0x214c0c78191052e) (w 0xec08b42978342 0x119a18ec2e105be 0x11a2026c049009a 0x2d06284812f825e)) (q (w 0x18625a1c3b31219 0x186a5a2c5f309ea 0x1b8c1d54b479036 0x13d427b86749693) (w 0x204e15a88129697 0x10e621c843307b9 0x149a5a6c6331391 0x21025a7c52907c6))) (q (q (w 0x1a7c1074841826e 0xbec3dd4b518c9e 0x1af43814b538ed6 0x26b4154867496ab) (w 0x2d5e2948b4f0553 0x16925accacb07ad 0x14f4438855107d2 0x190432b487183b6)) (q (w 0x1a4a5aec05f16b7 0x8325afc1e70c9e 0x187a5b0c6a70d36 0x13c42934b6389ee) (w 0x27cc24b8ae896cb 0x13c430f4ae98ba6 0x225a37cc5d30df2 0xd544e04b67880a))))) (q (q (q (q (w 0x28525b4c37f070a 0x173c2b54b6b8366 0x4c42344b6d85c6 0x2dc60ed82cc96df) (w 0x2dce12380210481 0x2dd606a80cd0ee9 0x9ce13a82730325 0x130213ac2f70521)) (q (w 0x2d7a148c6b90dfa 0x2dde16482cb002e 0x19d44b282831151 0xcb425d84ad158a) (w 0x9444e64b79867e 0x86c1dd857c939b 0x2dee0548b2c8777 0x2df627784eb11c5))) (q (q (w 0x247a5bfc27d0b71 0x18ba5c0c4bf01b6 0xccc4954b8386ce 0x3dc24484549257) (w 0x7c1e34b858732 0xb825c3c39908aa 0xeaa5c4c2b3021e 0x57a5c5c8e30dba)) (q (w 0x22a25c6c15d016e 0x3540a54b8f840a 0x9be102826e9723 0xbba5c9c205046d) (w 0x57a535c2ed14d6 0x194c5a44b9581ee 0xbcc1d189009693 0xb8c2e888fe9203)))) (q (q (q (w 0x2e66088845c972f 0x2e6e08f80e902b5 0x117a5cec12b02b9 0x101c44b4b9f8c8e) (w 0x2e8e091882c9743 0xbaa5d2c07d091a 0x2ea617d8ba78246 0x257c5d5c45905c9)) (q (w 0x9841338550975b 0xc9419886ac975f 0x25d25d9cb111763 0x282a5dac2b5056e) (w 0x275c4444bb78c96 0xce433a49d7840a 0x21425ddc3291773 0x172428c2bb0c8a))) (q (q (w 0x9841c24b5b96b6 0x2efe0dc8382977b 0x180a5e0c68f0d4d 0x24e25e1c5ef095a) (w 0x2eb41374bc586de 0x324323426f840a 0x275c5d588f6975b 0x56a5d5c20506b6)) (q (w 0x17b43024bc78056 0x2f2e254893c9793 0xb225e6c43d0899 0x30451d4bcf83b6) (w 0xad41644bd181a2 0x13cc2d8861897a7 0x2f5e586864e97ab 0x8d25ecc4ad13a9)))))) (q (q (q (q (q (w 0x193c4e04bdb8ace 0x75c152823897bb 0x11640878ac697bf 0x249a5f0c53d161a) (w 0x30c0a54927825a 0xe2c2a94be38212 0xe9c4af4be583ba 0x25ca5f4c20717cf)) (q (w 0xd5c4c04beb81aa 0x2fbe35285d297db 0x192a231c47708c5 0x180a5f8c6a70406) (w 0x208a5f9c5ef0926 0x194a5fac809027e 0x18125fbc109021a 0xb225fcc5f1065a))) (q (q (w 0xbd41774bfb8a9a 0x2ffe1c3886a97fb 0x2a1a314c63f0c51 0x43c4044c018372) (w 0x43400986529807 0x14ca602c14f0212 0x58c18d4c078906 0xdc01a8b969813)) (q (w 0x10ec29b4b97821e 0xc5e18b81649817 0xdfa606c6a30d31 0x30341074c0f86a6) (w 0x304609b8946981b 0x304e1ae83570d55 0x235a60acb0d1221 0x10341eb4c17887a)))) (q (q (q (w 0x306e18089329833 0x1cda60ec0f1165d 0x171c2b54c1f8556 0x308e1028b2a9843) (w 0x192a509c4b71425 0x8ac4544c258226 0x15aa614c37d184f 0x56a615c27f050e)) (q (w 0x146c48940f781ee 0xc740038672985b 0x30c623f8abc985f 0x22ca544c1bb1511) (w 0x2c02619c92b0ba2 0x3743254c3588fe 0x154086814a986f 0x30ee01f82369873))) (q (q (w 0x117c61ec3ab006e 0xf5c36d8bf7187f 0xcdc6094c418d76 0x1b8c61e4c43870a) (w 0x1540a0865308be 0x117c1d1857e988b 0xbcc1a98383027e 0x2dea623c23703f6)) (q (w 0x202422d8c49807a 0x2a44884c4b887a 0x19b436e80df187a 0x8e2626c3d711c6) (w 0xc820eec00f03ba 0xd1c12c816906ca 0xc8604780910016 0x117a627c50f1699))))) (q (q (q (q (w 0x6c11c4c519716 0xe0c0bc837c98a7 0x1e7e19d879e82f3 0x202462ac40b08bd) (w 0x311c0a08c4518af 0x30c0698559087a 0xc860418320988f 0x73c052899f0146)) (q (w 0x1dfc623895b0876 0x2c3c0054c47819e 0x6941108169012e 0x2c3e1b78ab30342) (w 0x131451487f90a1e 0x30f420183d5081a 0x2fdc37187070386 0x1f842ac880908b6))) (q (q (w 0x10f4227845107ce 0x70c5874c5982e2 0x310420184f70ff2 0x156462c84e90932) (w 0x113c22883e70fc2 0x17844b54b0f887a 0x2c3e21e8b0f12d7 0x28c4b5899f0641)) (q (w 0x256c21d81c9014a 0x311c228838b161e 0x1f843ca87e90ece 0x292190c7b7087a) (w 0x1d3c1b2843b13fa 0x17124cfc1a9036a 0x28c041842306ce 0x256c21d81cf014a)))) (q (q (q (w 0xa641a9899f0706 0x4341938bdc933f 0x5241c1837f0212 0x1dfc06781ad13de) (w 0x1edc1798353133e 0x15c43f087950ece 0x19122b8c58b0642 0x311436d82370406)) (q (w 0x30c404840b187a 0x10f408788ff01a6 0x27f61a382d2933f 0x29405181f70122) (w 0x18cc31541f78876 0x256c0e181f6961f 0x2f4067899f0efe 0x2e5c5c541f78f2a))) (q (q (w 0x114458e849907ce 0x202420581f7089e 0x1f843b3810f11fe 0x15c416a830b087a) (w 0x7de2f485590b16 0x9fc18782610d55 0xe1411b82390c9e 0x4fc0a0810d0706)) (q (w 0x5145de81e88617 0x11322b8c2370466 0xe9c22f499f94ca 0x27525decbf70ca6) (w 0x1b5c1eb838f0926 0x8dc019891097bb 0x892103c207074e 0xdbc0d280470526))))))))) (q (q (q (q (q (q (q (q (w 0x2d8a149c1c31566 0xe3c44e86d51826 0xc54188837c988b 0x2b0c2a74c478d6e) (w 0x126c4718389089a 0xc2c404845f0816 0x174c06180d3087a 0x2ef4327864b188e)) (q (w 0x81c06180d3087a 0x17f44f84c598a7a 0x311c1a281e50ba6 0xc3c5d786930d86) (w 0x2c341c183850c9e 0x11322fec53d027e 0x1e12503c389140e 0x16ea62dc7731566))) (q (q (w 0x8ac4ab895f081a 0x1c9439789bd13e2 0x13d44ec49ed93da 0x255c2d886ab07ae) (w 0x27b44de89f10456 0xa945de864f0e4a 0x315a62ecbe9053e 0xc54471837f027e)) (q (w 0x27a419485d3095a 0x193c32586ab0be2 0x315e06180d3087a 0x2c9e36b838f164d) (w 0x131462fc4970ba5 0x2ef43278707188e 0x318e5aa84c498c3 0x202422f84990816)))) (q (q (q (w 0xf9c1608c610212 0x10f4228838b089e 0x27d2630cbe90a7a 0x27d61eb8b23074a) (w 0x27c2632c43d177a 0x80411686750b3e 0x8cc0eb893c845b 0xaf41168c6792ae)) (q (w 0x2c9429e85ed0ba6 0x2f8c404845f0816 0x10f42568c650212 0x27d2116cbe90a7a) (w 0x6b4257814917ee 0x14f45f4822d18c2 0x11441c5844f07ce 0x143c14949f5887a))) (q (q (w 0x31862068a288527 0x3052634c4f708b6 0x6d402f4c15874e 0x102c4db89f098d7) (w 0x202422f82310932 0xf9c62e810917c6 0x10f4228838b089e 0x17ec15e85d298db)) (q (w 0x8c420589f10e72 0x4245f1880908be 0x2fa463684ad18ca 0xe2c22783e70a7a) (w 0x31b614f843d08a2 0x1fba4fac9f50fdd 0x13124fac9f518da 0x116c5fb84990e0e))))) (q (q (q (q (w 0x113c22883e708be 0xf542624c6f887a 0x9fc2ff837c98e3 0x1a6462382130ba6) (w 0x4342a386450c9e 0x2f8c0a582370472 0x8ca639c38b087a 0x17fc0fd85d30a8e)) (q (w 0x193c1c28ab3188e 0x4240a18c758ff2 0x102c20688091452 0x10f4228838b089e) (w 0x31d263bc0550f6e 0x116c084814309ee 0x1546208c7708be 0x1edc4d88c73095a))) (q (q (w 0xe2c22783e70582 0x50e2ac843d08a2 0x31ce26283d50755 0x17c411a854d0c09) (w 0x193c34c86ab0426 0x53c08683790c8a 0xa941c58be30296 0x31cc6374be3853e)) (q (w 0x2fdc0d686e30e0e 0xf9c0a5814f021a 0x31ce21e844f08a2 0xa6c2ba8ab31275) (w 0x7dc19083c90146 0x1445f18c728147 0x1edc21d81c90146 0x50c14e895b0fc2)))) (q (q (q (w 0x150409e89f50ab2 0x10f4228838b070e 0x171c29e8aec8147 0xd141258baf06c6) (w 0x6e45df8385061e 0x7de573845a8287 0x50c6368b7d0a52 0x113c25a84b307ce)) (q (w 0x1b8c325814f00b6 0x1b0c32286c717ee 0x52408681090c9e 0x10f4228838b0372) (w 0x50e20586b880b7 0x1bf4262822d1881 0xe2c22783e70286 0x102c24c843d08a2))) (q (q (w 0x31b45c5422d80b6 0x102c02a81ad045a 0x117c0a581490932 0x16c05181051012) (w 0x114422783e70582 0x43463240a3887a 0x6b425781490212 0x10f4227845107ce)) (q (w 0x28e0518794845b 0xa9414f8c5718b9 0x14f45f48a0718b2 0x34c160829b887a) (w 0x30ea190c0a30186 0x2fdc329845f00aa 0x117c2058c3c93eb 0x1b8c185843d1012)))))) (q (q (q (q (q (w 0x30c069843d13ea 0x2bb65bf898095cf 0x2f8e3538c1309ee 0x2bb63948aed0d4d) (w 0x2dfc50385c70c35 0x1aea61dc72f07ae 0xc6c39385cf140e 0x58c4c085f50b72)) (q (w 0x58e61d86810d5a 0x171c2a283290c09 0x84c62b86a7046a 0x43432586450d32) (w 0xa9406180d30282 0x12b44f44545853e 0x181a2dcc8e30d4e 0x2c9261dc4ad0bde))) (q (q (w 0x27942a2416382c6 0x1fe42878b4d0fee 0x27044ec87e10f6e 0x2024086864f0616) (w 0xc2a5a6c0c301a6 0x279406180d30a8a 0xde461d81628a8b 0x192c02a814d06ee)) (q (w 0x2b9c152829f0b72 0x27942a2845f0816 0x30c069843d1362 0x28c19080cf169a) (w 0x30c069829a8643 0x101425388e28537 0x14a422d8b4f0a4e 0x19542954545887a)))) (q (q (q (w 0x15142778b7d1622 0x6e40868bf70c96 0x13bc02a8b488b73 0x16e4404845f029a) (w 0xc8414d81b9087a 0x28c06180d30582 0x167c30240a38f2a 0xc861c4844c8537)) (q (w 0x2e2c1028b2b112d 0x12641f3838b172e 0x102c2278451163a 0x43c404843d11fe) (w 0xd641ad89988b73 0x2fa4137897d0c96 0x34c2058b4884df 0xddc11b49998186))) (q (q (w 0x38c101805505ca 0x34c061826f1332 0x10f447f840b0b72 0x260a071c10f1012) (w 0x38c3ca426f86b2 0xc5435b40a38146 0x8e413c821281c7 0x50c37e4315846a)) (q (w 0xf9c24c84c518de 0x50e21e844f08a2 0x5244cccbf71621 0x10f4227852109de) (w 0x194c02a814a9363 0x141d54ae797ee 0x2fdc57386db08be 0x8d25a6c3d70d76))))) (q (q (q (q (w 0x15422f8be9807e 0xc5c05a4c41821a 0x17c4c382bb0356 0xf5c340865f0ca6) (w 0x12641f3838b172e 0x113c228849f163a 0x202421e88ff0816 0x1bf426241ab821e)) (q (w 0x31660848a6498af 0x31961f38c5d821a 0x31b63db8ab30ff1 0x7ec2b383770c3e) (w 0x6c4f782350472 0x1312637ca650026 0x1b841d583d5035a 0x6e434c869f0dfe))) (q (q (w 0x4c00d89ef062a 0x116c2fc8c6f18ca 0x4240878105087a 0x2bda637c3e7021a) (w 0x19d438e8af78be2 0x1ff2639c4ad0d72 0x31cc63ac7bb1566 0x159c15283770c3e)) (q (w 0x8e41bc81fb0402 0x4c00d89ef046a 0x31de1f383a514ca 0x131463cc5f10c09) (w 0x168c1d586a307aa 0xa9437f87150dc2 0xde413c86990d3e 0xc5411c81b9035a)))) (q (q (q (w 0x4c00d89ef046a 0xf9c6378c7718ca 0x10f422d844f08a2 0x434084810f020a) (w 0x92c10946ff9012 0xc5459881e9046e 0x27644e0830a98df 0x31de084810d0c9e)) (q (w 0x92c130836306f5 0x31ee59881e9049a 0x31ec11a81fb18d9 0x193c363869318ee) (w 0x34c09f81410c8a 0x41405182c10dfe 0x20240868109021e 0x31b427b86b88dff))) (q (q (w 0x14842fc84c50dfa 0x26042b185d298ef 0x31cc62b4c7b8622 0x2bc18d4c7d8d72) (w 0x168c38e86790c9a 0x31d42e785c70c0a 0x31f420884f70ad2 0x31dc1bc82a506ee)) (q (w 0x7ec2908459020a 0x8d408781ad04f2 0x27bc009801b0472 0x126461c83e718b2) (w 0x10f422780a308a2 0x13dc6364c758dfe 0x31d418a86990d76 0x8d40fd810f020a))))))) (q (q (q (q (q (q (w 0xf9c62c80130036 0x1bfc24c8c39089e 0x31b621e84510146 0x52c20580591139) (w 0x12641f38c6d08be 0x28c21e844f08a2 0xca457b4c6d8dfe 0xc2c4e082a515ef)) (q (w 0x192c0678b7d098a 0x193c32086fd0e46 0x124c08680d30186 0x17d463d837e98eb) (w 0x2cc44e0823506ae 0x12c4185c4fb0616 0x1bfc2498c7507a2 0x31bc21e8709027e))) (q (q (w 0x191434c864f0d26 0x31b406981410186 0xb04051810f021a 0x1c2409f830a98eb) (w 0x1a64327869318de 0x43c08681410c8a 0xf4c1f0852b0582 0x31d42268c5d07a2)) (q (w 0x34c37f80a3087a 0x506636813f0186 0x27d43298b311881 0x159c30d430b8d2a) (w 0x27041bb82350bea 0xdf24fac6931662 0x7a42e982610c2a 0x8dc11c8c470aca)))) (q (q (q (w 0x193c5a4869313ea 0x1a3c57649f58816 0x96c14f8b3106ee 0x27d41d38c41187a) (w 0x1b8c22f840b029a 0xc442e949f58616 0x17d44c0837f0ac2 0x2bb615289c11826)) (q (w 0x311c30a85650ba5 0x1a4c57683830ae2 0x1540a2864f1692 0x1c4c27d814593ea) (w 0x28c06980c30616 0x50422f840b0582 0x31b437f8493087a 0x1bfc22f840b1622))) (q (q (w 0x34c06181410616 0x10f416080a318da 0xb941018b488ae3 0x15c44fac35b1756) (w 0x117c205849309f6 0x50418587130dfe 0x28c63680d30186 0xc2c588843d0582)) (q (w 0x28c63680d30186 0x50422f840b0582 0x2f722b8c6ff087a 0x512576c4fb07a6) (w 0x34c061845f0816 0x117c2058aed087a 0x34c061830b0e26 0x102c4fa4145887a))))) (q (q (q (q (w 0x2bb44fac43d08be 0x1bfc22f840b028a 0x30c0a0830b0e26 0xb040518c6d01a6) (w 0x2cc411a4141887a 0x2d2434982051726 0xf841c741458c9e 0x1b5c0a081b90a56)) (q (w 0x31b406980c30616 0x15c422682c10146 0x2cc411b40a3887a 0xf9c5324141846a) (w 0x1bfe0098a648ae3 0x52c20580131139 0x4c0a74aed88be 0x113c4d885211883))) (q (q (w 0x2bb24d8c43d08a2 0x11441f388090932 0x1e5262ec43d089e 0x159c17240a38146) (w 0x1c2427d835b168e 0x31b620586451692 0x31d621d86390a6d 0x1adc5a285671159)) (q (w 0x21c263bc9d91382 0x21c60ed82cf0662 0x21c43cd883b0f55 0x2d2429e85d318ee) (w 0x193c26283d5092e 0x31de30082ce90e3 0x1e9c59ecb3d03b6 0x43c082887118f7)))) (q (q (q (w 0x113c22883e7021a 0x116c57387250e0e 0x5c44048109087a 0x113c228880918ca) (w 0x310c1c14c7f887a 0x1eaa621c9d91382 0x1e6c3d487a1189e 0x76c19982ce9903)) (q (w 0x6b46218c811907 0xf9c087810510e2 0x1c1c086864f089e 0x42422d8ae70e4a) (w 0x21c621e84511012 0x21c44478b3d0ee1 0x319463f843d089e 0x10f422784511012))) (q (q (w 0xde416787a690e3 0x4c00d89ef0472 0x21c621e845110e2 0x21c4573c0d50f4d) (w 0x17a409e80a3061a 0x28a4206867490e3 0x31fe1d28674967b 0x13dc5a6853d0459)) (q (w 0xf9c24c8c810286 0x16e421e8451089e 0xb3c1998142845b 0x2bb2116c22d03b6) (w 0x8b42dccc3918b2 0x113c22883e70932 0x31ec227422d887a 0x28c438822d087a)))))) (q (q (q (q (q (w 0xf9c24c85b8845b 0x8b421e844f08a2 0x193c35b422d90e2 0x17b460b83d68b73) (w 0x2b9a5a6c4f509ee 0x31f2116c22d0146 0xa941bc87ab09ee 0x4f41868837035a)) (q (w 0x27bc58e84990f36 0xe2c22783e710e2 0x9e40fd814b020a 0x114400d82350472) (w 0x17a4051843d01a6 0xb3a438c22d00b2 0x6c11c887106f2 0x34c02c89ef08a2))) (q (q (w 0x3192116c43d045a 0x1144404810f00b6 0x27ba02dc43d089e 0x23e202dc05b0372) (w 0x4fc2a248718712 0x43402d80d30c96 0xc5202dc8090212 0x1a6459184051592)) (q (w 0x76c5fb86451622 0x434084810f0716 0x129c228845b1012 0x10f406a844f0962) (w 0x233637f88cc91f3 0x113c22884b111f2 0x424086805b01aa 0x190a02dc43d1012)))) (q (q (q (w 0xf5c3258bf700aa 0x34c27584ef16fa 0x21c402d89b10186 0x6e42954643887a) (w 0x2c4422683e110e3 0x30c321830b07ae 0x13bc21e89b101a6 0xc2e116805b09d6)) (q (w 0x16c18580d51361 0x784167405b845a 0x125c60c422d8662 0xc2e609861d0c3e) (w 0x8b45fb86438c9e 0x4241f380d50716 0xdd447a48f9821a 0x319400d88ef059e))) (q (q (w 0x1e6447c86ff029e 0x11441f3830d1076 0x116c3c380d5089e 0x4340848105087a) (w 0x28c404810f0f12 0x27be02d85e9027a 0x28a440382871679 0x52401b8c6a9593)) (q (w 0x197c5fb845f0296 0x3066082883a967b 0x102c27b845f0f32 0x6ac3c48b3d07ae) (w 0x113c22883e70716 0xc344f78499087a 0x1e1c06a85e9027a 0x131262cc05b0146))))) (q (q (q (q (w 0x246c16781ad066a 0x2fdc37e80130036 0x1e6427b83d70d72 0x41408787891076) (w 0xf9c1868c5918ba 0x126421e844f08a2 0x16c3c380d513de 0x27be2f4813d0146)) (q (w 0x4240868c591199 0xf9c4f789b11012 0x1e1c06a844f08a2 0x28e21e80a300b6) (w 0x23361d586e113b5 0x191c05885d30a7a 0x18745a2884b06ba 0x125c1ea845b007a))) (q (q (w 0xe2c40480a3087a 0xdf45ef8c1293b7 0x310c0d8817d00ba 0xf5c372865f1382) (w 0xce414d49ef93b2 0x1ae44f78c568537 0x2514558800a93df 0x315e17b81c7091a)) (q (w 0x84c62cc1d70465 0x276434f830b1382 0x319662b87b68617 0x1ec4635c2f705dd) (w 0xd6c32380a718ca 0x27bc2068b6306a6 0xf41f381050146 0xe2c404843d08b6)))) (q (q (q (w 0x277e4ef83aa93df 0x238c32986dd0162 0x28a42f6840d07ae 0x27bc3d34c65807a) (w 0x28c4ed876718ca 0x202422d844f07ce 0x276e21e84510716 0x1d644f7c5e10ed5)) (q (w 0x194c4f68c4698f7 0x14f42e980b10c9e 0xd161a2837c93db 0x84c127824b04fe) (w 0xc5402e82ab0466 0x1afc350865f0a8e 0x2c436d86e30ba6 0xf44f68b490756))) (q (q (w 0xd1235fc3e708b6 0xae44e0823303ae 0x14f410285d305b2 0x4443278b490d86) (w 0x12b422d803d0d7e 0x10f41ea8497095e 0xd161c588090146 0x1d9a35fcc4f0eb5)) (q (w 0xbdc55146c38146 0x178458f49ed838e 0x25aa623c0a31547 0x190437e84c502e2) (w 0xf41f38c470222 0x113c22883450716 0x10f422d880913b6 0x27b43bf496b8f4e)))))))) (q (q (q (q (q (q (q (w 0x27b6082848d0f6e 0xa5c299816d159d 0x71c28780f1091a 0xf5c20187f90efe) (w 0x4144f681110ca6 0x116c01e83e7094a 0x27b61c58809087a 0x2b3e0d28ae10c5d)) (q (w 0x27b43d34c4786de 0x25ac44787e1068a 0x114422789db0d86 0x15842e94345887a) (w 0xf5424b8b450756 0x31bc0d8805c92d7 0x227426283a51886 0x1a5432f870112d6))) (q (q (w 0x1b5436886970db2 0xe3c05886cd0dae 0x116c01e83e714ca 0x27b60888a6493b7) (w 0x116c01e83e713b6 0x2e2a4edc809087a 0x2274009801b17b6 0x2f6e2568a29081a)) (q (w 0x31fa506ca0d0af5 0x1a9c352821312d6 0x187a621c6a30d32 0x310c1ad8bab14ce) (w 0x276415289c10dc2 0x6c11c823504f2 0xf9c4ed80030026 0x202421e845b007a)))) (q (q (q (w 0x116c01e83e717b6 0x32024edc809087a 0x29940888b1f0bc2 0x1ec2533c3e7007a) (w 0xbdc1784bdb92da 0x31fe33881149887 0x21d2640c6510229 0x18cc4ad848d0876)) (q (w 0x8e43f087f90fee 0x202453380130036 0x21d64ed843d08b6 0x92c13f81e90465) (w 0x17fc4e0837d06c6 0x14fc34a85d30be2 0x1b3436b86d50d8a 0x29941c783a50162))) (q (q (w 0x1b1601e83e7113a 0x12b433a832918f9 0x1c5457b86a294cf 0xe9418a86990e2b) (w 0x8d413c82a514ce 0xf9c009801b0472 0xf421e86c515ef 0x226c53246c5895a)) (q (w 0x220244dc6ff040a 0x256c0788c7d891a 0x1f843d381050efe 0x1bfc532801b0472) (w 0x21d444786c50222 0x113c22883e713b6 0x202421e845b007a 0xd1605183450ece))))) (q (q (q (q (w 0x1b5c34b869518dd 0x15f2362c38f0d9a 0x194c32148758b16 0x14a41bb8b628c87) (w 0xa7c33a8405081a 0x80433a49db93b2 0x2b043534c6f874a 0x10345b1835d1583)) (q (w 0x276c11b8c6f1716 0x8d2642c9d917be 0xd7c16e86ab03ae 0x2c442068b6306c2) (w 0x321408886530c9e 0x202421e845b007a 0xa944ed4c85894e 0x2ebc55a805c93b7))) (q (q (w 0x319c5888c6f0cbe 0x2ad6253853d074a 0x17432f865d0615 0x14a45b181bb06ba) (w 0x2ad45c58405081a 0x116c01e89d913b6 0x32142538809087a 0x2ad662c86a68617)) (q (w 0x2641b0835f05ba 0x1014206852916c6 0x2d6c329864b1622 0xf4642830b0222) (w 0xf9c404843d08b6 0x25b43db40998716 0x171c11585508617 0xde415c831b05be)))) (q (q (q (w 0x174a62cc9c106ee 0x151c355837d0626 0x8e40fe82dd05b6 0x2f7c2d28c59046e) (w 0x15140dd8b5b18b3 0x193c392867d015e 0x2a8c08886530c96 0x10f422d803d07ce)) (q (w 0x12d425984a71012 0x28c3d380990716 0x19dc00181148133 0x2d8a633cb11113a) (w 0x6c206823505ba 0x226c37f8a651716 0x319a5b1c03d0222 0x1b5a633c4a707ce))) (q (q (w 0x1b161c786c515e2 0x6ec362801318a5 0x319c3ff84050a52 0x129c5b1803d13b6) (w 0x202421e845b07ce 0x276e2598aa28d8b 0x21d63f488750fdd 0x299400d823503f6)) (q (w 0x276c088889b0dfe 0x1e9c01e83a307ce 0x116c05180990d8a 0x11441a28809087a) (w 0x225a04cc43d089e 0xd1606c84af097a 0x8e2117c00f045d 0x2dfa362c00f002e)))))) (q (q (q (q (q (w 0x312c36282a511a6 0x23dc2068283068a 0x2a45d5835b0c3e 0x202421e845b007a) (w 0xbdc3dd489793b2 0x32044e0489b8ed6 0xf405486c513b7 0x310c3dd4af18c8e)) (q (w 0x1edc0fd8c4296c7 0x3c00b82350ece 0x314e40481051896 0x314c640c0d90c8d) (w 0x10f422d803d0152 0x31f43a74c539012 0xaac3b387e1020a 0x202405e8c4b0d8a))) (q (q (w 0x5fc0bd8b68990b 0x322606c864f190f 0x1a9c0eb83a50dd9 0x17dc11985d3068a) (w 0xd541ac82d905ba 0x5fc0bd843d06f6 0x192c32984bf095e 0xf405480d90c9e)) (q (w 0xf40548c8882ff 0x3214404843d08b6 0xb6604c80a318a6 0x4142f08b630ed5) (w 0x12be01e864686f7 0xa843534b6388b6 0x75419882ce8543 0x8e41b988f49913)))) (q (q (q (w 0x4c00d82cd059e 0x2eb606e8bac86e7 0x32241f383730c85 0xcc454f437388a2) (w 0x192c32786a71382 0x2a401e8af08c87 0x645a44af193b2 0x187c226840d1917)) (q (w 0x2bc41ad8bab112e 0xf405180990152 0x225e404843d08b6 0x187c2f9840d18c5) (w 0x1b541c74af18c3a 0x24ac5788c13191b 0x215c0ed8a64991f 0x202422d803d0222))) (q (q (w 0x10f4227845107ce 0x22c40fe86429923 0x10f422d803d13b2 0x225c06480dd1012) (w 0xb3c13385a48c87 0x3242649c1db0e22 0x2d8a648c85703b2 0xadc5b1c809087a)) (q (w 0x11440ed838b059a 0x323c22d4c95887a 0x10f4227845107ce 0x12b41968ac8991f) (w 0x2d8c15b82cb191e 0x116c0ec81db03aa 0x10f4227845107ce 0xb3415b83729593))))) (q (q (q (q (w 0x116c01e8ac906e7 0x2b2621e844f1012 0x2b245b1c03d1759 0x2b26404843d08b6) (w 0x225c56486431921 0x2a464046438146 0x38c20686e49593 0x38e2e588f50c32)) (q (w 0x1872640c7ff1139 0x2e2a647c5f5061e 0x311264bc4b1094e 0x7546408c97081a) (w 0x202422d803d03b2 0x325425884a708a2 0x113c1b9843d089e 0x202421e845b007a))) (q (q (w 0x10f422d803d175a 0x10345a443739012 0x3741ad8b8f0c3e 0x225c1b981111922) (w 0x10f422d803d0146 0x14a21b9c6431012 0x313c3f64643880a 0x191a44bc7b30fba)) (q (w 0x8e2622c03d03b2 0xad4257801313b6 0x12be01e8c45059a 0x202421e845b08a2) (w 0x1fdc2ee889693b7 0xe3a44bc33503b6 0xf9c26287030da6 0x1a9c368838e988b)))) (q (q (q (w 0x1b341d2853e9903 0x17fc2e9838f113a 0xb2a648c3e7188a 0x276c15b82cd112e) (w 0x225e1b980a30132 0x238a4edc48d02b1 0xa8264ac4bb095a 0x2d6c11a42a1854e)) (q (w 0x192c35382a104f2 0xa9e1968bd28543 0x182216cc2d90f4d 0x31c2197c5f1065e) (w 0xa841194bd387a2 0x28c5b1497592ea 0x202421e845b112e 0x3266054864698e3))) (q (q (w 0x202421e845b007a 0x1d6463e87429937 0x1b141558c530f42 0x41405e80a31936) (w 0x225e6388809112e 0x314e11981fd0d4d 0x15c6227857108a1 0x267a40ec2051039)) (q (w 0x1bea4cfc3d117a6 0x215a24bc4970626 0x15c2638c0dd03b2 0x326e638843d1436) (w 0xcc419289c118a5 0x267a64ec2b30592 0x20724cfc6530e0e 0x267c5a482b303aa))))))) (q (q (q (q (q (q (w 0xa8264fc43d01b6 0x8cc164825d1636 0x267c5a48205193e 0x327e06d843d0566) (w 0x327c650c1db1939 0x1a9a64fc64b0c9e 0x174c1be831906b2 0x20740de86ef0556)) (q (w 0x327419a81d516d2 0x10f4651c6870566 0x328406d864b0c9e 0x192c3278c9b193e) (w 0x44c08880a318e2 0x2d6c0d88182993f 0xf441e9814502ce 0x10f40bf844d14ca))) (q (q (w 0x44c088864b0cfa 0x328616e837c8307 0x1a9c1f582610305 0xd641aa8a650466) (w 0x5fc0bc844d05ba 0x44c088864b087a 0x2024625843d08b6 0x11341e88a6482ff)) (q (w 0xaac5ad82d9028a 0x2640bf81130222 0x202421e845b193e 0x5160518373112e) (w 0x10f461d85ef02e9 0xd5455a4175897e 0x192c0bc82dd06b2 0x264625814502ff)))) (q (q (q (w 0x44c21e845b193e 0x28c44b88090222 0xdfc0b98c588307 0x27045ad8355064e) (w 0x194c392864f0556 0x26462581450712 0x44c21e845b193e 0x28c44b88090222)) (q (w 0x321c22641738306 0x264625864f02e6 0x44c21e845b193e 0x28c44b88090222) (w 0x444089817e82e7 0x269c4e08c4b1012 0x193c0a28173097e 0x44c08880a31896))) (q (q (w 0x10f422d8c9f0132 0x32120a2c8971012 0x2640a280d90146 0x225c404845b193e) (w 0x14fc37c4145887a 0x1b34369832506ea 0x10341c782cb0a52 0xc15b87ff080a)) (q (w 0x116c01e84af18ce 0x12c42538809087a 0x44464d41738896 0x116c4048173007a) (w 0x32820b9c44b087a 0x2d6c64e8237058e 0x192c2a281bb0c8e 0xf405480dd0c9e))))) (q (q (q (q (w 0x5fe404843d08b6 0xddc1648c270c8d 0x27042a282b5064a 0x2a406e864f0c96) (w 0x5fc21e845b007a 0x10f40b984511012 0x29941f0852482e7 0x113c22680a901ba)) (q (w 0x10f422d803d02e6 0x5ce05181451012 0x2b2c20283e1164d 0x113c226852501ba) (w 0x116c01e81730966 0x5ce0a2843d1012 0x1e9c1bd820510e9 0x8d422d81fb0746))) (q (q (w 0x2024625800f002e 0x12d425980a3087a 0x5fe0b98099028a 0x149c00c81b31895) (w 0x28c0c1c43d089a 0x116c00c8c4885b3 0xdce21e8809089a 0x5cc04c817f05b1)) (q (w 0x1c946494173828a 0x12cc1c582b70ca6 0x113c22882cd0962 0x3274323417f83b6) (w 0x116c01e864f0c96 0x3740648809087a 0x116c404803d02fe 0x10f4051814503b6)))) (q (q (q (w 0xde4294417f82e6 0x84c16e80af0636 0x101438e86790d2e 0xf44db89bd1402) (w 0x171c29e825f04f2 0x2f944dc82350b9e 0x312c007801703ba 0x28c25384b1096a)) (q (w 0x5fc04c8173028a 0x84e21e845b1012 0x26410982d90289 0x5d45b3421382fe) (w 0x11341b985250716 0xf410984b31016 0x10f440480a908b6 0x2640b981450146))) (q (q (w 0x18cc3f0409982fe 0x5ce15a89c0828b 0x8920bac5dd0fd1 0x108c3174047808e) (w 0x5d43fb417f834a 0x13bc3828bd282eb 0x16944d983330e46 0x126464482cf13f2)) (q (w 0x76c21e844f0e22 0xb664e487b08427 0x64a1bbc03717d1 0x9641ee84e50116) (w 0x2b842df84230692 0x694317816d02d6 0x48c1b781bf0342 0x13a43b387b70efe)))))) (q (q (q (w 0x8d2045c0db017a 0x22c3fb437b8066 0x22e05180990426 0xddc22f803b06f5) (w 0x5d404587f886ef 0x24ac0b9837c8117 0x304c38184c50666 0x32241f386e50d7a)) (q (w 0x22720b9c44f08a2 0xaac0de437b81ba 0xb1c609837d06fe 0x1234540442383aa) (w 0xdec257c3df07ba 0x1f8406d877f039a 0x11342578c6286f7 0x73414b816d06f6))) (q (q (w 0x1edc3bf812309be 0x2f427487670fc2 0x13d427b817301b6 0x28c045809909e2) (w 0xc820b9c7f7087a 0x32432983d713f2 0x76c109837701ba 0x22c27a84f702e6)) (w 0x45c099087a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,6789194545579405975685),(21,70126110225840184721842312),(34,127558852092039),(35,1035923583082487951),(37,109413756493959),(38,999917878961823879),(39,7932847631706153353351),(45,50779349004302458756079641),(69,3407751859117066763501077770182697),(74,9408839390520346411162),(75,113260906021007),(76,50779349004306307181355049),(81,6198651001501764984857),(87,1270064574820999191),(93,118209647976595),(95,8412530502476195242009),(101,1823973793681547270),(113,2576098779594782961546606078746642),(117,4021840617514677665836),(123,65289853400911829846261893),(151,122060287959187),(154,122060287959175),(160,722988418703555085364703068164),(161,2515256504055548257719871319736324),(162,141304359002208),(177,42788241224567475544499296963469074238724731139003534442770956306),(186,1015908),(188,34088081924117),(191,9408839390521353044118),(193,240188780772717486578908463125),(213,30528587061574419704127508),(238,3837377657284981858309),(248,8449455562006065258644),(250,810740302977540228),(251,98531217857769513719308294),(259,31435871731119442756968455),(273,8560329690579020873862),(278,55528894341140),(279,468396903785209861),(287,6789194545579406041221),(296,220455974060076),(311,255032272557000152838045745156),(313,8744747577974843482260),(314,824258249356419222),(320,30239925592079),(322,990910679573176468),(327,139654017433777),(328,29017651170518961356374044),(329,77077507516117049029140630),(331,549711874266452900061037904020),(333,68727664844845),(336,17281140446292341691412265411371122692),(339,68723436593188),(340,27203819665191653647720494),(351,15089697890763104739346),(364,9445881506804471169078),(371,1121523314164293758),(385,136901614051380),(389,140199880499254),(394,727940178934492589958258294790),(395,1270064577169817627),(398,84023517582450822507331602),(399,1135011022027194523),(407,563009333223710749),(418,28110661603829374198628358),(419,103915996954781),(420,139100905914525),(421,68725651431484),(423,139103053660317),(424,136901949841561),(435,140200551833772),(436,140200350539933),(441,232760535889618931535023636501),(443,3837314625581896466439),(459,1031445275444158612),(477,1044962121572753543),(491,224306412503116),(510,67626274054214),(511,16913375373),(522,38387453479846891496267846),(523,1035925232349929606),(529,67131855435569889416421234017877295125),(540,123709689569425),(547,4612140932571918204965),(561,1013430876867526816),(566,563003285440167968),(587,15053110685878018875453),(588,52232909922324),(591,391843406298685460),(592,995397782700515474),(621,9445872500154570481824),(627,42540407589477549259031706479166587036),(638,4649007398023202455628),(648,1148538315999994054),(671,213861857525859),(674,14610258207224705490976),(682,1837528577391312965),(696,30226281806164425760096260),(697,990910679572062229),(706,463926290647785513),(725,77380587498732847067537556),(726,127008022667411),(732,17531416866987303042596868),(763,14905536733288342437946),(766,741805673227817892935831497199108707972097959504237445124),(788,9408974521053384278206),(790,77380661294717441678770326),(800,213856219611140),(801,436900846203625504),(802,216055242866692),(803,1992356458997280194564),(804,140200082071705),(805,218254266122244),(806,213858904293420),(807,222652312633348),(808,3318039),(809,224851335888900),(810,468429892288651341),(813,3252489),(814,3318025),(815,3350793),(818,572024229395554336),(819,3252501),(821,3318037),(822,3350805),(824,3252503),(826,3320765255823988736044),(827,3350807),(828,3186971),(829,3219739),(831,3318043),(832,3350811),(836,3318049),(838,3219749),(839,3252517),(840,3285285),(842,3350821),(843,3186983),(845,3252519),(846,3285287),(848,3350823),(849,216057927548972),(850,14646976032994075500562),(851,217707194990636),(852,14757656497436332810258),(853,222105241501740),(854,224854020571180),(858,14499402080404399087634),(859,14905230450026009223186),(860,213861052039244),(861,216060075294796),(863,9408979012002855174168),(864,37478951172067865758367772),(865,6198790622437203173461),(866,468400752277233669),(869,54429382639636),(871,3219781),(872,3252549),(874,3318085),(876,3187015),(878,3252551),(879,3285319),(880,3318087),(882,222657145061452),(883,27204004159657838140555282),(884,68723033899040),(885,218259904036963),(886,224307217989731),(887,222108194734179),(888,2535603285634474602736541807820806),(889,572024229395554366),(890,3318097),(893,15053110685878018850874),(895,3689691126247949672454),(898,3318109),(903,3318111),(904,3984965149811403989012),(906,14499703846869810921516),(907,3837377668281373466665),(908,117111210000518),(909,138548934582325),(911,18135842856281024290144260),(917,18135842856281025699545094),(920,1044962120432017577),(921,8523422683936004055175),(922,32989040254996),(923,29140279623709),(924,2109620692289712716710386317246500),(925,824242854582960260),(974,689132662241525788),(975,68727664713757),(1024,84122438606985),(1025,828761848849604741),(1026,6936804533563372576901),(1027,69827377741886),(1028,51682885672982),(1029,68726255427661),(1030,69825297276990),(1031,8523332619641111781512),(1032,10268852361),(1033,382838957635182617),(1034,382838957366747161),(1035,1148536666665377990),(1036,382835107532316694),(1037,67624126308374),(1038,255032272667680626076328968196),(1039,959353042293014660),(1040,34088551882774),(1041,50583374045204),(1042,122060287959193),(1043,6936791011218812985484),(1044,10268893316),(1045,123709488226454),(1046,8302007711854148894856),(1047,495453140528439366),(1048,126451958227045),(1049,192970331111500),(1050,119307280056406),(1051,1148519072331514006),(1052,1153058408301527209),(1053,140200082071702),(1054,127558852731046),(1055,127008090284182),(1056,136904298913975),(1057,572017632124526614),(1058,118210855846020),(1059,140202229817479),(1060,837769048171552933),(1061,69827176415287),(1062,32989040255012),(1063,121510330744989),(1064,25993934493259411985842180),(1065,8191061518541202309262),(1066,977366891314806812),(1067,30240126828564),(1068,828762948092739719),(1069,7010591510957722353799),(1070,69825297080375),(1071,140202229817497),(1072,833250047327371304),(1073,6825997952930667626524),(1074,1044953874564694152),(1075,119307280253014),(1076,9297843613625530097688),(1077,47834460618772),(1078,1013428677844189334),(1079,69825498669118),(1080,53332488618009),(1081,46733808001044),(1083,3136320334185749331972),(1084,572010484828921878),(1085,100615582834820),(1086,563017030140600349),(1087,117108257235078),(1088,972861642219094161),(1089,68723033915428),(1090,68723168157732),(1091,69827377725500),(1092,69822679760934),(1093,86321931657350),(1094,65288783422205409042309253),(1095,562997787881611284),(1096,45633759518740),(1097,201766424133708),(1098,4095636601008770613294),(1100,2140029502323630850052),(1101,9297992278594801811480),(1102,3689754181594427990020),(1103,554002134774620196),(1104,572010484829143110),(1105,139102919516317),(1106,69822679744544),(1107,3837386668333064380454),(1108,34088551882790),(1109,99516339626118),(1110,3837377660034230853670),(1111,69827377856604),(1112,69822679785510),(1113,436895898602479645),(1114,572010485164728345),(1115,562996686356914201),(1116,68723033915412),(1117,68727664771125),(1118,16711884884),(1119,2039892),(1120,562997787881611289),(1121,120411020517526),(1122,2039860),(1123,810733700538114069),(1124,69827377725493),(1125,414377898519330836),(1126,4095636594411230838790),(1127,8191210155471317213334),(1128,572010484829167686),(1129,201764276387884),(1130,88520819679252),(1131,563017029335531597),(1132,382836208453320729),(1133,67623992074260),(1134,563000536660877337),(1135,563003285439946777),(1136,4612172464368527114300),(1137,217709342736460),(1138,563000536661000252),(1139,562996688168656916),(1140,140202498285725),(1141,436895897662758932),(1142,85767611424789),(1143,382835108740366361),(1144,104466222637213),(1145,1121500773102297238),(1146,69825297104947),(1147,572008833883758630),(1148,172880225806060309890126654625872573833239),(1149,436895898602283028),(1150,436900846605959197),(1151,391858252256043033),(1152,7342659925882056720471),(1153,140203706269879),(1154,66497856833787026402869393),(1155,391859901523484697),(1156,414377900465430553),(1157,140203706245310),(1158,1013430327178879174),(1159,68725651120160),(1160,47834460635158),(1161,9408974521052444737726),(1162,30240126844950),(1163,75318694191126),(1164,68727664902197),(1165,238708374114467845),(1166,68725651243059),(1167,563000534983155732),(1168,562979093835128857),(1169,2039932),(1170,86321730322579),(1171,117110270566547),(1172,7674552683927042113669),(1173,46732801359901),(1174,69827377741879),(1175,4095636594410358423596),(1176,32988100558865),(1177,8301863588420205617300),(1178,1121489226686472340),(1179,572025878663061559),(1180,140754602959038),(1181,139654017376430),(1182,38387490413869084560539692),(1183,69521204589656107308613785),(1184,9445746396616225038496),(1185,7969822190145430036613),(1186,7969822190145161576581),(1187,1013431976379195542),(1188,8117414171977224265876),(1189,8302021240249378193558),(1190,9408852906269715513494),(1191,125352446599209),(1192,8301827554674377605256),(1193,8191210148874247389329),(1194,131403989049519),(1195,495453140528439334),(1196,1148541614534877334),(1197,9664077865),(1198,8191183131675536392342),(1199,544992186539229222),(1200,562996688168853533),(1201,7969822202790015082644),(1202,69827377872958),(1203,140754602934335),(1204,1153061707238981804),(1205,6612379995671306050116424070217734),(1206,140200014946457),(1207,436895897662758937),(1208,15089819488501457166344),(1209,382843355748802580),(1210,17282053177007426723718187985863229444),(1211,752158315597078564),(1212,1787959290313760772),(1213,144131132672245765),(1214,495452590638030889),(1215,3173083187703512612868),(1216,69826370846779),(1217,255034388472332383618454306820),(1218,34088551628819),(1219,34088551653395),(1220,572010485097603104),(1221,140754602877118),(1222,4501496501875354673202),(1223,118207634522244),(1224,32946549363266367393218604),(1225,127008023158934),(1226,3837386691973973729321),(1227,140202229817551),(1228,240188478356786131135161884676),(1229,69822679752751),(1230,247725470047715335),(1231,20605062413336741439133055663367831556),(1232,1783460090746355756),(1233,972895730905170070),(1234,68725651243067),(1235,68725651234845),(1236,69827176046639),(1237,69825296998447),(1238,405368501919383568),(1239,69827377455136),(1240,3579096240098713477140),(1242,37782953708079925550268453),(1244,3984965149810598518789),(1245,127008492945623),(1247,119861197504711),(1248,222105241526313),(1249,3099395315889445421062),(1250,122060220833942),(1251,69822209974304),(1252,140754602934455),(1253,96114251509117461299839008),(1254,4648863265240792809516),(1255,118761685704839),(1256,38386863166017186210103340),(1257,19042574141505591390339090),(1258,50583642480708),(1259,4685941425713019543593),(1260,8523595835),(1261,8301863583471933505684),(1262,30239858483222),(1263,807173781578177826368549961734),(1264,127008492937429),(1265,999917878961037335),(1266,563007134804648013),(1267,468430992672219143),(1268,8389361723),(1269,8560329700476840444040),(1270,247614304797868550980628430852),(1271,99516003876888),(1272,544994935452770340),(1273,30528771529027799841030148),(1274,21103604038919223993065111063061741572),(1275,3837386691975785865248),(1277,53332488609824),(1278,6789217066326187810964),(1279,4575283473772683313201),(1281,68727664812061),(1282,468430992873545735),(1283,3837377684775725842509),(1284,1824027674583752780),(1285,1783495277937418316),(1286,70126220825214540153864254),(1287,140202162454711),(1288,563003286044188704),(1289,563003284902903825),(1290,563003286043754525),(1291,1040453574210543766),(1292,14497276111),(1293,454893802491289620),(1294,120411020517574),(1295,70126110225840185393381574),(1296,1062977070777933988),(1297,1153061707776245966),(1298,7969930297429825085575),(1299,999917878961954951),(1300,69827377872990),(1301,139654017458350),(1302,3837386693622704234528),(1303,549493036985049138),(1304,1468220762757849127),(1305,4021840609817492029444),(1306,269901155104287026273338302525),(1307,56628540227631),(1308,463901001544548359),(1309,2089231806845254059076751080964100),(1310,468430992672694351),(1311,855785096552505513),(1312,10773389459995748507652),(1313,454914145603756037),(1314,1148554810150944999),(1315,1747456585514975276),(1316,4021840609816753848364),(1317,53332622876701),(1318,9445746397715736682656),(1319,1153045214162182304),(1320,7969822201690503454853),(1321,15101255833),(1322,7969822202789545279623),(1323,999917878961954969),(1324,972895730301067417),(1325,7969822190145161461895),(1326,972878684850626695),(1327,84122774061188),(1328,118761685311583),(1329,7969822190145161560199),(1330,3689691126247949647876),(1331,20771215912812273885561248037040652316),(1332,12282159236),(1333,8486358059002946240680),(1334,101167352037511),(1335,563003285842878496),(1336,53327991848980),(1337,572010484829167645),(1338,990910679572783237),(1339,171519428503378819233158244680865000112134),(1340,8302034753247350358161),(1341,9445746397716004733081),(1342,1153045214564941977),(1343,140203303690447),(1344,8302034753247350743200),(1345,7969714099905612644485),(1346,6789163011584847675537),(1347,68723637919776),(1348,53330475032593),(1349,1121523315238346888),(1350,69827176546359),(1351,9445881507353825247377),(1352,1121523315238158504),(1353,69822679760918),(1354,69822679785494),(1355,29140413816852),(1356,15101255815),(1357,8302034753247350726816),(1358,8302025743848535875744),(1359,69823015346224),(1360,68726725247029),(1361,6678288876409251594264),(1362,81917643251765),(1363,1062977070777794597),(1364,53330475188253),(1365,563003285440184388),(1366,70126220762173494038659208),(1367,7969822190145161576583),(1368,7969822202790015082631),(1369,140200014823574),(1371,1040432681274646678),(1372,8302007711854148894868),(1373,7969880750134456926341),(1374,7969822195093433688214),(1375,8301863588420205617302),(1376,30829748465705265861550086),(1377,1837528577726980174),(1378,38386715538020300621275180),(1379,727940178971584252433408524294),(1380,25691666045788415471034374),(1381,1842018980395655174),(1382,563003285440069692),(1383,9408875427564709216406),(1384,15101280465),(1385,572025878662783005),(1386,563017029805056045),(1387,6789122479188201341073),(1388,230282539526668469289428901894),(1389,1040457421293019305),(1390,309521885084379590869811314725),(1391,16617114660564635238629881849370001412),(1392,16040902799),(1393,563000534513369133),(1394,391858251249369095),(1395,98961750958101),(1396,11510708177673530382704159784512483238466725920772),(1397,68723637723161),(1398,16617276999079299553541270503644381204),(1399,184665178586120209),(1400,2576173057811192995662985037332508),(1401,572025879535558743),(1402,563003285574426644),(1403,93545605664988381443473181798442994119625301590851589),(1404,1013431976379072662),(1405,9445854489604955504793),(1406,6789163015433339715732),(1407,9445881507354093748384),(1408,7969754636150751019156),(1409,572011034853392434),(1410,105181121517887267174752284),(1411,4685909891720273322016),(1412,114905475432480),(1413,1044953873960206407),(1414,544992186538844167),(1415,1148557008301703358),(1416,1837521980522930254),(1417,31435871794148946349441060),(1418,454892702778163205),(1419,3837386660635610390535),(1420,1148557009174143198),(1421,33539064520742),(1422,391843405828882440),(1423,9297726534876007923736),(1424,255042852133805447216663412740),(1425,17115717215089039464917264092310323204),(1426,4649011904371877331020),(1428,2535548814157015163209898149330948),(1429,47832447107091),(1430,15717068780756244143063044),(1431,6678482550991082406036),(1432,10773348927599706152964),(1433,65289927187903518518485139),(1434,1148544913472209071),(1435,1148557009912447198),(1436,26296165952668867930267652),(1437,9445881507354093674656),(1438,123615875158381819930509316),(1439,68727664771117),(1440,123709555400851),(1441,1040455223679320279),(1442,69826371084375),(1443,572017629976780822),(1444,3763487110841554223108),(1445,38386900045993434027507756),(1446,15053115190025522962517),(1447,53332622811168),(1448,30829305680793252013326340),(1449,9297992271997732044824),(1450,191870819483724),(1451,240188780698889963043815800864),(1452,27203967239144242988359686),(1454,1475820599486753849348),(1455,30224768984008543076139012),(1456,17531416839961858464342022),(1457,25692293347692855265779733),(1458,572010485164728352),(1460,1819487238497837088),(1461,68725987065885),(1462,4058752127205888016406),(1463,999917878961954963),(1464,454892702778335252),(1465,8560118009301034123397),(1466,954848886466486293),(1467,247606143699950350403966746630),(1468,314474552341826793549437788213),(1469,15717068780757343856017412),(1470,1783478785128718412),(1471,1648378493358686257),(1472,562996686692458525),(1473,1148548761762848940),(1474,120960574496901),(1475,8117540287063663362181),(1476,391847256133115929),(1477,3763541157889266212870),(1478,7969822190145161552008),(1479,463904850171043881),(1480,382835107062530056),(1481,3837386668332997222408),(1482,65289853400915678338285701),(1483,391843405828792327),(1484,423386199232012307),(1485,65289927318509556509859976),(1486,65289927187904618030112904),(1487,215426352397745645625091866628),(1488,28715308994614063085436932),(1489,8302007711856162185352),(1490,1013411083510423705),(1491,855785096552431769),(1492,855784545857093785),(1493,4685941425714160394281),(1494,25691666153874806527926278),(1495,468429893160902701),(1496,224854221955118),(1497,29319882602901320837275694),(1498,31131795439656287464644612),(1499,38386973868998523199995908),(1500,37782252628212985899728942),(1501,4612091385279905505326),(1502,123616465476733266517180420),(1503,53330475089945),(1504,161082346160172),(1505,68726725238869),(1506,140754602959031),(1507,4706083593994918242252236141019272),(1508,69827377856572),(1509,2576175538225075449395465706487852),(1510,50583374045252),(1511,454896551270432809),(1512,2089231806845364757556692634509333),(1513,12839492374438441771036),(1514,572024229798355023),(1515,122408203811973330150506500),(1516,68725584339012),(1517,9408848383424473071670),(1518,123314123377395616809844740),(1519,468429889603969032),(1520,48851583274180361919220573648344784919),(1521,67134046527551793558364946191515762732),(1522,3837377684775725506565),(1523,4464575992130506637319),(1525,382843355748802585),(1526,8523726907),(1527,982961267046021349965711179794),(1528,143617668984422448746939432964),(1529,68726725271643),(1530,3468402264857574121497),(1531,1842020078028251140),(1532,68726724976693),(1533,4021845109568224796722),(1534,855784546662424726),(1535,108307734503444),(1536,563003283896442905),(1537,423386199433338905),(1538,123615875099830626728206356),(1539,8302034753247149424800),(1540,5719941592802475300182913255178258),(1541,9445746397716004733073),(1542,30829748429675369062522886),(1543,12818284576),(1544,1013431976379195575),(1545,222109872152620),(1546,4464575992130507022343),(1547,563017029469773901),(1548,140200082071575),(1549,8301850077621323505812),(1550,6678482550991350866070),(1551,238713322386726929),(1552,554003234286264358),(1553,463918594066292755),(1554,14647106637931078631428),(1556,2287666511357753499685),(1557,468430992672546863),(1558,9408974521052444680382),(1559,212944427136656475319624056836),(1560,7932928706946014584982),(1561,53332018634781),(1562,7932861148003331915924),(1563,14647097629632178044934),(1564,391835709247488007),(1565,68725584339004),(1566,98531291680769657035685929),(1567,6612323053149434420283905973493782),(1568,310765968152494085),(1569,824258248752439446),(1570,307039356430458420304583819268),(1571,9408875427564239454358),(1574,77831357261185869416809557764097539168355846354804740),(1575,140204712927415),(1576,252566972055261712116812529670),(1577,980479945325401194999694303268),(1578,427889798859579414),(1579,8301859091417178226834),(1581,6125021676485269176348),(1582,3689740674640413638676),(1583,441403896880578610),(1584,572025878461669447),(1585,37480242601799905253621788),(1586,21104029984378296954341960026960355332),(1587,16617317571325542482079106699482030086),(1588,572025877991931983),(1589,855784546662293654),(1590,1947346557761475209648865485570052),(1591,2089311044680134223620899460161575),(1592,382836208453361669),(1593,2535548816574977482903601574953004),(1594,628949711434207393823413502097),(1595,4612176961917619044372),(1596,68726724984891),(1597,83571205636120),(1598,1013394038865428625),(1599,14646958002100945174534),(1600,30225949706245196432637956),(1601,454892702174257172),(1604,29140078370836),(1605,30830486412042050748956678),(1606,1824012829767278596),(1607,69825297096763),(1608,1115167943809529880737083957033292312701272068),(1610,1783494178157273166),(1611,30831187487404843432730630),(1612,1992356458997481521156),(1614,122116118070788525983604772),(1617,2476809127838389826862462237870331444851746780153959727108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a0b9c6bf0ed9 0x9c0fa421385b2 0x7d626f8534804f 0xb660ea833d059d) (w 0xe2c56182b70ca5 0x113c2288711059a 0x102c5cf432183b6 0xc841c582b706f7)) (q (w 0x76c21e8451059a 0x12be15a89748643 0x15c42d2c1110169 0xb2c5728c7102ee) (w 0x1af621e844f0566 0x311435fc4ef1139 0x114424c83e70d7a 0x1af621e8c71089e))) (q (q (w 0x126c389899f09f5 0x207437685d30846 0x2b2c06d8c9d03aa 0x1904341864b0c9e) (w 0xacc57286bd0192 0x1bea211cc71087a 0x15bc37685d30632 0x26218cc2b31152)) (q (w 0x108e051808b0846 0xc6416e822b06f9 0x20741d585b708be 0x193c64e81d5058e) (w 0x13ac278872f0dc6 0x3243258acb09de 0xacc5728c710d7a 0x22c04c8423087a)))) (q (q (q (w 0x193c3258c9c8633 0xc640ed88570192 0x22c1598c7115ca 0x1904523408b887a) (w 0xadc16781d91912 0xa7c32643198596 0xec2d182370e3a 0x2274205845f0066)) (q (w 0xad430283190847 0xb3c16581d90b96 0x126425d83351912 0xc6621e844f08a2) (w 0x1824341c3e914c9 0xddc16185cb0896 0x32406e843d058a 0x192c1bd8c948587))) (q (q (w 0x32406e843d06ee 0xb14161844d06f7 0x168a161c319087a 0xcd4571860b07d2) (w 0x126c2e946bd8e4a 0xb0c56586bc8da7 0x108a37cc3190896 0x27a461d860b07d2)) (q (w 0x7541638423887a 0x10f422586f906ee 0x264045831901ba 0x45422f46f98146) (w 0xf5c33987038816 0x37421e8acb000e 0xa7c63940078192 0x304c27d47118976))))) (q (q (q (q (w 0x1aec384871106fa 0x12ec24984b30dca 0x1b240de89ca8e23 0x1b2635582510d12) (w 0x1ffe2d186eb0e41 0x1b242f88c790ba6 0x8dc2b782ab053e 0x13dc22f80330076)) (q (w 0x10f4388840b0822 0x1812388c4bb0966 0x1a3ffc5d30ffe 0xdec0ea82c70e22) (w 0x1be422684930976 0x26405183190586 0xb0e21e808b12c2 0x27c42e9859f095d))) (q (q (w 0x126c22f8b490a7a 0x324003864707aa 0x27941bb832101ba 0x28c21e82c303b6) (w 0x117a003c08b0132 0x12cc25d8c9113da 0x113c22884990596 0xacc5728c7112c2)) (q (w 0x8142b742c3887a 0x25842598ca2858f 0xb0c064864b0c9e 0x31c421e82b315ca) (w 0xc6435e844c8633 0x26405182c31596 0x10f41598ae50116 0x9ec45442c3800e)))) (q (q (q (w 0x193c35581fd115a 0xb24064832d067e 0x2b9416181db10ae 0x22c00382b318e2) (w 0x1a7418a4007887a 0xe3c36a86928117 0xcc01d81410587 0xc66000840b08be)) (q (w 0x1e9a190c001113a 0x2f6c3b0437b8bc2 0x1a7600c889c895f 0x48c35ec1c713b5) (w 0xd1606383448df3 0x1eec3f2889b0df1 0x174a388c7a90ed6 0x4444c2481d8c2a))) (q (q (w 0x207615d881d10eb 0x8d41d582db08bd 0x174c329801b0026 0x13dc21e86ef103a) (w 0x6c0098234912f 0x1fda44dcb2b0ca6 0xdc0a0497586f6 0x1914089820308be)) (q (w 0x100c1ee49858d1a 0xd6c43a89f4933f 0xa7c1528be29367 0x2ce4325864f02f2) (w 0x261439389b30226 0xd6c43a843d0032 0xae42e947279756 0x2cac11780de936f)))))) (q (q (q (q (q (w 0xf5c1f0852a937b 0x6459686530366 0x19a434881e89397 0x27d613281e893db) (w 0x14fc2e983110d51 0x30ec4fa868b0d22 0x5d434e849b17e6 0xc641bb80050032)) (q (w 0x10f41148099000e 0x1b3429f85d28d53 0x126c594838f0156 0x5d404c843d0d3a) (w 0x14fe35480190452 0x1aa429f8c9918a9 0x8a402d80190132 0xcc0a0453f887a))) (q (q (w 0x30f4354c45f0076 0x117a4fcc3771662 0x1b7c4fc8c990756 0x13ec384870d0d1a) (w 0xf441e983e9115e 0x26402d843d0a7e 0x112c1148175000e 0x102c354453f8032)) (q (w 0x198c33486b90d22 0x1aa6002800101be 0x117c36fc40b1715 0x194438149f99932) (w 0xc5434c869f0d76 0x27e4001800f002e 0x297c0ac47038d52 0x186a500ca6313f3)))) (q (q (q (w 0x2cb416b86c516fe 0x80c396881d0ba6 0x19b44de86e50dd6 0x17b425f84bb192a) (w 0x16c003843d169a 0xb5e11480990926 0x2cc2396c5f1136d 0x19a41bb82070d22)) (q (w 0x1c21e80df165a 0x117a103c22900b6 0xf4420583191932 0x1b7410288968633) (w 0x12bc3f346699136 0xc8433444af8f42 0x10f45a68c950dca 0x26427b84f5000e))) (q (q (w 0x19a625d85ed0452 0x1a463b9896d0f09 0x1b6440ec2011879 0x117c32c86570d46) (w 0x8cc11c8c9900ba 0x207411b489786ee 0x14054805d08be 0x193432e866b01be)) (q (w 0x7a434586930db2 0x6ec19c8379112e 0xfa4295860b0366 0x1c02d869d07c2) (w 0x27a404c84eb09de 0x2aac00c82290966 0x243c21146d9887a 0x31c0d9833b1396))))) (q (q (q (q (w 0x13ac277805b000e 0x6411484b30132 0x81a211c43d1556 0x80c4e5481d9846) (w 0x1afa44bc87505ca 0xdd430546bf89d6 0x1afc1f083e90a56 0x1b642118b39112e)) (q (w 0x13ac2598aab0032 0x1c04c843d09de 0x2992211c22900b6 0x30ec30583e90642) (w 0x36425f833b089a 0x1c04c843d018e 0x80411946bf8452 0x182c19c86a303d2))) (q (q (w 0x1c3c1f4868d1382 0x14fc27d8b250e12 0x27a421180070132 0x10f4114844d0032) (w 0xddc4f680de8db3 0xa7c1194897800a 0x159434a86ad13ea 0x2cfc22f85d317ba)) (q (w 0x126c5f980a90156 0x14fc36c820707a6 0x1afc21180070132 0x8a4226801913d2) (w 0x113400c8319087a 0x1c04c805b087a 0x102c59243198452 0x10f45bd853f88be)))) (q (q (q (w 0x124c211805b000e 0x1b6625d82290132 0x1c5608a87150cdd 0xa94533840b08be) (w 0x1b6400186c5053e 0xc6424984bb0d52 0x16c0038099087a 0xc6635f84230452)) (q (w 0x27d40bc82dd0465 0x193c22f868b1382 0x13ec572840b0c82 0x181c30587090b96) (w 0x269c19d89851876 0x10f406380d9097e 0x108c11480070132 0x1b4c27d46d98632))) (q (q (w 0x944353870d0dd6 0x2cb40558b2b03fa 0x2ce422f840b112e 0x182c1f48b2484a3) (w 0x108c12883391876 0x117c205881d13d2 0x1c22680191672 0x10f418c805b0db2)) (q (w 0x14fa128c2290132 0x108c003843d1672 0x26424986d90632 0x1b4e12884bb0452) (w 0x17fc35386eb0ba5 0x1a244e046eb8652 0x1ffc1bf85f1037a 0xb6e16d82dd0dd6))))))) (q (q (q (q (q (q (w 0x814533840b08be 0x8bc14f82a50556 0x94425d86d30d8a 0x16c04c843d0db2) (w 0x94618c84230452 0xaac19c8add0465 0x1741ae83571826 0x15942b0814112ca)) (q (w 0x2dec055845f0ba6 0x13dc37286a9040e 0x1afc2f68c170e06 0x1a5421e800709ea) (w 0x16c1288b4d0cbe 0x299a0a0c2290132 0x504362829f054a 0x108c21e869d089a))) (q (q (w 0x305c04c84f709ea 0x1afc11482510bda 0x2eac16b844c8283 0x94427b81410e4e) (w 0x8a40038099087a 0x174c64686ee8283 0x80464042078bfe 0x191c05882070ade)) (q (w 0x2c94205841108be 0x81e19c83290642 0x94614f82ab0d91 0x7a611982c303d1) (w 0xdf40f4827f1581 0x7a63ff85f104a2 0x181216bc1bd0709 0x7a42b485c71466)))) (q (q (q (w 0x1b1c367838e83d3 0x92c152837d06c6 0x191c05881e9049a 0x2c94205841108be) (w 0x16c00382070642 0x2bd404c849908a2 0x50422784bb111e 0x1c520f4c229087a)) (q (w 0x8e422f829f054a 0xc00d801315ee 0x1144190888f15ea 0x50424c844f0976) (w 0x8a402d8099000e 0x13dc44e4207887a 0x1264228820703d2 0x50422784bb0132))) (q (q (w 0x1aaa0f4c229087a 0xc842b8420786b2 0x102c22f8111000e 0x12642288669164a) (w 0x50422784bb15ea 0x7a421e82290132 0xa9415582da8497 0x4c11c8235053e)) (q (w 0x117c163824b0036 0x19a4592840b0822 0x223c57a849908a2 0x7a421e844f0976) (w 0x8a402d80990282 0x113c34e844c8283 0x5060a0817483d3 0x5d611b803308bd))))) (q (q (q (q (w 0x8d645782bf1319 0x19d4125cc6f1625 0x2dec22f840b1716 0x17c42a6859f06ee) (w 0x26461d86070c16 0x2794114805b000e 0x50421e844d0716 0x174c0558b2c857f)) (q (w 0x2fcc2a6854306ee 0x9fc4b242c78936 0x17b44d482330506 0x2f9429e831485b7) (w 0x37c000800f002e 0xaf412586aa862b 0x15442fd859f0ba6 0x17ec4c6424b8a7a))) (q (q (w 0xa1c544805c8633 0x141008957046e 0xce406f8c4d0d5a 0xafc32d86671382) (w 0xf5c37289e90716 0x12cc5558af516fa 0x26421e84ef09d6 0x5044f2805b000e)) (q (w 0x2a429f405d8452 0x102c0ff81748643 0x19ac35c864d1382 0x5d606f8b2d0cc6) (w 0xc842f6898d115d 0xce416381750156 0x11344f482bf0716 0x26402d843d1046)))) (q (q (q (w 0x8a40a089e5000e 0x124c59241ff80ba 0xb1e2468156857f 0x1edc3b38c570f4d) (w 0x102c22f84af020a 0x16c21e80a7057e 0x8a44f28099000e 0xafe0a081ff00ba)) (q (w 0x1a9a128cc7904a1 0x94419485ff17de 0x8dc2a3854d053e 0xec019837717be) (w 0x2c94205845f0c8e 0x1c21e838b057e 0x1740a089e500b6 0x8a404c81ff0926))) (q (q (w 0x92c4da854e84a3 0x124c19042bf8a7a 0x199c34d83148643 0x3c0458672862b) (w 0x22e1bb8b2d022a 0x26d40de89d306fd 0xca411b88e10556 0x5d401d8033049e)) (q (w 0x22c00b81d7165a 0x102c208845f105e 0xc8418a8687192a 0x1c21e825108a2) (w 0x1740a089e500b6 0x8a404c81ff0926 0x1b941258b8a80bb 0x2eec302408b800a)))))) (q (q (q (q (q (w 0x22c22f80b10632 0x3142045c5ed05b6 0x186c15e80b1127a 0x75c2a38c130ba6) (w 0x1b942f6843d0116 0x124c0a089e509ee 0x22e00282290132 0x2ac22f82bf1715)) (q (w 0x1404584510152 0x279427b86e5087a 0x1740ff84930282 0x1a92045c2290132) (w 0x15342e986050652 0xe2c32583770a8e 0x238c045831508a2 0x124c02e84f70bda))) (q (q (w 0x1c04c843d03fe 0x8a40a089e500b6 0x8cc13f86a680bb 0xddc150864b02f2) (w 0x31c06c854d0b3e 0x269c447844d0c16 0x10f402e84bf0676 0x176114814100b6)) (q (w 0x1b7a045cac51649 0x444595845f040a 0x1744f2843d000a 0x8a404c84930282) (w 0x10f404581628497 0x1744f282290132 0xa84629408b8282 0x150c2cf872d02c7)))) (q (q (q (w 0x192c0b142518c96 0x171c1a1860882c7 0x944197855102c6 0x36419d844706ee) (w 0x113c22681ff018e 0x174114805b087a 0xddc12841ff8282 0xce40b142518a9a)) (q (w 0x15442e386050652 0xd64144416386ee 0x2704209841103fa 0x192c3278c950d4e) (w 0x44c4d9853e8543 0x75c2a3872d0542 0x10f41c5825102c6 0x50402e89e500b6))) (q (q (w 0x8a404c84930966 0x1a8a0b1c1ff0496 0x6f4342867b1812 0x102c22f82dd06fe) (w 0x8bc14f82ab0116 0x173c29e8b2d03ba 0x16c003855306ee 0x8a404c84930966)) (q (w 0x58c228824b097e 0x167c2fd805d087a 0x22e0ff86010282 0x5c4da82b902e9) (w 0x1c02d859f0116 0x8a404c849313ca 0x11440ff824b097e 0x50402e843d02c6))))) (q (q (q (q (w 0xca419c817480bb 0x114402e88e11372 0x124c25f824b02c6 0x26402d843d03fe) (w 0x5044f28229000e 0x1762f0871080b7 0x14ca02dc05b0fed 0x12340fa408b95a2)) (q (w 0x178402d4099838e 0x1e11480070f4e 0xf5a02dc63314f5 0x11340618389177a) (w 0x50621e8a43089e 0x2c942058411105d 0x58e21e844d0712 0x16e434f824f0419))) (q (q (w 0x20bc2b583a70c9e 0x2f9c2dc41758a7a 0x5d42dd824f0506 0x113c0558bbd0e5e) (w 0x1c21e85d31486 0xe9c32541758a7a 0x238c22f80d9018e 0x77621e89e5089e)) (q (w 0x2d620fac3a308bd 0x2bd4159838915ca 0x10f43b587591556 0x92e06a844e83ff) (w 0x2b92127c7ab0eda 0xa8656582518566 0x13ea15ecae316ed 0x2df215fc3d107a6)))) (q (q (q (w 0x3543ad42db8712 0x30c5de43158f36 0xc6621e87590f4a 0x192a150c43d0541) (w 0x30c4bc814d172e 0xc8618a82a10eb2 0xe0c325811313b9 0x1aaa197c35910ea)) (q (w 0xc841eb4343921e 0x13bc1f0852316fa 0xaf2190c01909d6 0xcd412880c90566) (w 0x21c43b581ff0eb2 0x13bc00383150642 0x10f4226882309d6 0xaf64f4834283ff))) (q (q (w 0x1e5c3c48315865e 0x17dc2cf860a8643 0x1594355869d0ba6 0xd641aa8375041e) (w 0x1415d88751656 0x1b94333869b01be 0x6427584ef16fa 0x20401743438366)) (q (w 0x108e2a681e686c7 0x2df41648ae30d1e 0x182c30383e90b96 0x111e3cb8787066a) (w 0xaf41c2827b06fd 0x1eec2a8c3350a7f 0xaf43d445fb8f36 0x642fd82a1065e)))))))) (q (q (q (q (q (q (q (w 0xaf6411843d089a 0x2df41eb86e50c92 0x13ac27783e10a46 0x117a197c43d089a) (w 0xa841a1cb390686 0x1e6c55087ba8a47 0x182c1ba881a8bf7 0x1ea459c85ff982e)) (q (w 0x10f422683e90032 0xd0e0d983428c13 0x13bc5be86e50642 0x206a190c01909d6) (w 0x182c0d983751672 0xf841f48c170a56 0x21843cb83218642 0x64160830105ee))) (q (q (w 0x196e09e843d089a 0x197e28f85e90c7d 0x1b0c32483210f11 0x6400380a30f2e) (w 0x28e411843d089a 0x534329803708bd 0x10f40dc80c317ee 0x19a61a183148643)) (q (w 0x1b94190876b0eb6 0x13ac2778b7d07ae 0x19ce21e844d0032 0x21c433dc5e50ec5) (w 0x19ca344c38907c2 0x13a400386891392 0x197c411843d089a 0xc543fb46898582)))) (q (q (q (w 0x208c21e844d0032 0x2df437287b70686 0x6427584ef000e 0xb04411843d089a) (w 0x1eca1a1c689027a 0xfa42ff469d8bca 0x1faa2ffc43d089a 0x1a742ff86a98bca)) (q (w 0x14ac0d48b2f020a 0x2f41a1838907c2 0x28c21e844d1046 0x1a244b686890582) (w 0xd0e2e582c88147 0xf5c291c5230f6d 0x113400c84eb09de 0x1a260d9813d087a))) (q (q (w 0x322c1ac835514ed 0x1afe22f882105c6 0x2a843a88a85020a 0x182406482510566) (w 0x6ec34483e90bf6 0x7fc197852b0366 0x28c22380bd09de 0x10f422688230032)) (q (w 0x197c27489c9000e 0x6cc59c85fe8147 0x21c4295876b0eb6 0xb0432d867307c2) (w 0x10f42268019000e 0x6cc291432f9046 0x2df41eb86e5057a 0x6427584ef000e))))) (q (q (q (q (w 0x4f4411843d089a 0x1afa0ffc32f03fe 0xaf615980c9087a 0x6cc3048aa10fed) (w 0xf841f4852b0bf6 0x10f4226832f03fe 0x1b0a0ffc0a31046 0x1d62197c2f705ea)) (q (w 0xf5a291c76b1176 0x64438832107c2 0x1826411843d089a 0x13bc5be86e50cd1) (w 0x1fb232dc01909d6 0xb0432d83890bca 0x196e3fe843d089a 0x1eac15085551541))) (q (q (w 0x7fc3fe87bd0cb6 0x10f42268823000e 0x7fe27784eb0c12 0x31c0ee8b0d1395) (w 0x2adc0df87f30f0a 0x179409187ed165e 0x2c7c05187990eda 0x2f400382c1065e)) (q (w 0x182421e844d1046 0x7fc16a84ef09d6 0x2a140dd87528aab 0x1ff43d581230aa2) (w 0x182405e80a30eda 0x111c0ff84ef09d6 0x113441180190aaa 0x18aa2a8c007087a)))) (q (q (q (w 0x13a43b6836f0cbe 0x7fc27784eb0c12 0x1b941f48aa08c13 0x28c2a887fd0f56) (w 0x1554223860905f6 0x208c226801903fe 0x1c21e84ef09d6 0x7fe47f87668147)) (q (w 0x111e592840b0f6e 0x2d222a8c43d0146 0x27a45cb86f104de 0x9be21e845f167e) (w 0xb9401f89831691 0x9be137814d06ea 0x2ce422f87670186 0x181c59f833b0f6e))) (q (q (w 0x10f422680190582 0x154424d83d51046 0x1e3a2aac7f70aa3 0x2cba304c0070d7a) (w 0x14fc304862b8352 0x2ce4089833b0c9e 0x102c22f81050152 0x113400c80bd0582)) (q (w 0xb9232dc823087a 0x198c01f864d06b2 0x1bb232fc0df165a 0xd642a185650d5a) (w 0x2ac43a8b2b0ba6 0xcec59c845f0cbe 0x126c5f98c3b167e 0x1edc32d865f964a)))))) (q (q (q (q (q (w 0x6416080a313d2 0x4f4411843d089a 0x19a60e389328cb7 0x1f92339c0070f2e) (w 0x155432d87970cd2 0x208c05e80a3000e 0x1c2c38783148aab 0xcec59c84fb0bfe)) (q (w 0xf4c1e880190c16 0xc5621e844d07d2 0xe24160869d0d52 0x9ba2ffc43d089a) (w 0x2c9424d8c3b167e 0x28c2ff855484df 0x102c0ff45559046 0x31f43a041ff887a))) (q (q (w 0xcec327853f0362 0x4140548b390226 0x2f4003840b08be 0x208c21e844d0032) (w 0x2184180878f0cbe 0x28c0038551027a 0x10f422680190582 0x15464f485551046)) (q (w 0x15441c483150d39 0x113441182c10146 0x1ed22a8c7f7087a 0x10442ab85690b1a) (w 0x153459287b30816 0x172c2e382c903a6 0xcd42cd86071876 0x1c3c4879b0bf6)))) (q (q (q (w 0x154422683870146 0x15345bb4555887a 0x2a8419a8ae30592 0x113c06482510566) (w 0x9ba2ffc43d089a 0x7fc06188ff021e 0x113c22680190eb2 0x1dc16341ff887a)) (q (w 0x193c29f81b10e86 0x2ce408981c70676 0x102c22f81050152 0x1c3c380bd087a) (w 0x1e840ff813d0cbe 0x28c00385550bfe 0x10f4227844d0032 0xc520ffc55113d2))) (q (q (w 0x7fc1f485fb1542 0x1544226844f0146 0x123458041ff887a 0x2ddc12d837c84df) (w 0x41413742c78592 0x102c29fc45f062b 0x1c3cb843d164a 0x155638982bf0fca)) (q (w 0xd642fdc565041d 0x196e22c82e105c6 0x197e19283310d55 0x126c2e9865b0a7d) (w 0x193c0e6869f0aaa 0x944159876b0f06 0x35406d80c90542 0x1e5c3dd87a90fca))))) (q (q (q (q (w 0x2f4051800703fe 0x1544227844d0032 0x20ec3f941ff887a 0x2adc36b838f02c6) (w 0x102c22f810517ee 0x113400c80a3164a 0x7fc1978823087a 0x14fe1c487e882c7)) (q (w 0x1b0c2f2876702c6 0x1e620b1c43d089a 0x15460ff800712da 0x164c3bf81dd0fdd) (w 0x1f449983cb039a 0x10f42268387091a 0xe8c20584590fc2 0xcbc0b185510146))) (q (q (w 0x7760ff8823017a 0x310c0fd895f0fdd 0x77422f8105156e 0xcbc21e81630aa2) (w 0x25b43f641dd83fe 0x58c0ff85e503ba 0x7760e6893282c7 0x5341ba83790511)) (q (w 0x16dc01f80370072 0x43439486a708be 0x150c2e985b90d4a 0x113400c89e902ea) (w 0x2cfc30382c1087a 0x20ea01cc8230186 0x7bc01c87ed14d2 0xb4c16a86c30ece)))) (q (q (q (w 0xcbc30383230bca 0x12ba01cc823017a 0x4f42a8869103ba 0x2fcc303833b0072) (w 0xcbc0b183d50936 0x7fc16a80a30582 0x1e8201cc823017a 0x2fea0b1c76101aa)) (q (w 0x1d642e58aa1066a 0x208c2268ae70a46 0x1d920bac43d0072 0x74c2b485570b1a) (w 0x166c164840b0822 0x171c5508335164a 0x148c3ac87630b96 0x10f422683870146))) (q (q (w 0x12be0ba86c30072 0x102c22f810d14c9 0x28c25780c3164a 0x208c21e844d0032) (w 0x1c4c15f44af82ea 0xe8c56d83190aa3 0x117c5fb85508633 0x2a843ac87a30632)) (q (w 0x28c0ba84af07d2 0x10f4226801903fe 0x5d636180391046 0x5d424d8ae70a45) (w 0x181a0bac0391046 0x12be2a683198686 0x15463d38aa1066a 0x15a42ab858b0f25))))))) (q (q (q (q (q (q (w 0xb24205841103a6 0x30ec2e585c7164a 0xcd42cd83e90c0e 0xe1c3c387911542) (w 0x10f422680390aa2 0x1eaa2aac0070146 0x155417d80390c92 0x79a0bac1ff02ea)) (q (w 0x2b8c16485558586 0xcd41f486070b96 0xe42a881751542 0x10f4411844d0032) (w 0xd1c4024039800e 0x4cc09682150016 0x5d61b7883b05da 0x113c06785518f06))) (q (q (w 0x1ff40038797087a 0x16360ff832f0072 0x25541ec82190b85 0xd9c5c1808d05da) (w 0x7bc01782d304e2 0x7440e6811d0016 0x12344998a5502b6 0x2f4411408d80fa)) (q (w 0x1c3cb8387011a 0x16343b5844d065e 0x1f943fe84e9087a 0x2360ff80a30072) (w 0x1dac051cb530c91 0x2343d4844f01aa 0xb5401c87970ffa 0xe6003843d03fe)))) (q (q (q (w 0x6d439f408d8bc2 0xd542fb85d283ff 0x2ac43a845f0cb6 0x9c606f8b39000a) (w 0x22722c6c0070f29 0x16de0d9852b07c2 0x6922e1c53d0aa5 0xdc431645f795c2)) (q (w 0x1a2657387668c5b 0x231c3aa80db0eb1 0x1a760e185368d23 0x10f40468689089d) (w 0x54c585845e8d4b 0xdc459a4153820a 0x1a6c15082708d53 0x2df437283d70cce))) (q (q (w 0x199e27584ef087a 0x17e400381710a7e 0x10f4227844d0032 0xe435287b7027a) (w 0x1e941d1880e8a7f 0x44c60a842508be 0x1e1c4e5852b00fa 0x199c15081b3018e)) (q (w 0x17e4003838907ae 0x113400c83870072 0x4f421e808d089e 0x31e27584ef0d4a) (w 0x31c3d18c330ef5 0x31e04687b70a7e 0x2b5c12881050579 0x10f418387870e82))))) (q (q (q (q (w 0x6ec0d480bd0bd2 0x24a41d8800a8a7f 0xf7421880930792 0xf721d8c16902da) (w 0xa5c42984d30126 0x1d3c03e85950762 0x1e9c12882bd020a 0x14ac0d481bb0a7e)) (q (w 0x5c433383df07c2 0x2f42fc84e9000e 0x113c2268019070e 0x1edc277813d087a) (w 0x31c01c808d0d4a 0x642db8770857b 0x134e619877e8763 0x31c2a082bd0762))) (q (q (w 0x113c22684ef09d6 0x1dca063c43d011a 0x1ec406d86330132 0x23422784e90f36) (w 0x31c01c86a5087a 0x2663198098857b 0x2643c743b18f42 0x41413787e08133)) (q (w 0x1506205853f88be 0x126c2e9865b0a7d 0x1c04c8541164a 0xafc05e803909d2) (w 0x193c34f82a10e26 0x324226801904a2 0xacc0df843d089e 0xec435280c7057a)))) (q (q (q (w 0xe4352808d09d2 0x13341ee4099818e 0x71c527853509b6 0x13a43d08633091a) (w 0xaf406d877e857b 0x23422780390132 0xe606386a5087a 0x2660df81c70ef1)) (q (w 0x208a01cc0390ff1 0xbec32440c78d12 0x31c0038795057b 0x6fc0e2873e818f) (w 0x2340638038857f 0x48c0df8afc818f 0x2f406d878505f6 0x1e6412787ab089e))) (q (q (w 0x10f40468039018e 0x34c1904039800e 0x13bc5888767011b 0x3413840c78072) (w 0x2cbc08d81210016 0x1e5c3c187bb037e 0x31c2f0813d017a 0x12d42598007087a)) (q (w 0x1a8425884930dca 0x13bc01c8b110cda 0x93e4d88766818f 0x68c14680970039) (w 0x6240408371012a 0x7bc402802f068e 0x46c090800b00e2 0xc0407881bf165e)))))) (q (q (q (q (q (w 0x93c2f087970f06 0x10f40638451070e 0x12d425984e9000e 0x17842a8401d8072) (w 0xe425a84b30d86 0x4f45514095865e 0x7416a8095012f 0x111a00ec0390966)) (q (w 0xe425d8493087a 0x25600e85e10fee 0x17843cb8c1b0fc9 0x12ec1f38451017a) (w 0x124c003843d164a 0x25400e80990072 0x46e597878e818f 0x22e0b6848d0115))) (q (q (w 0x12942748189852e 0x46c2058911020a 0x41404c800701e2 0x20b208dc40b1222) (w 0x3d4005806710aa 0xc0433481ef81ce 0x41408d876f0ef2 0x31c20580071222)) (q (w 0x31e04a801d0072 0x19ca08dc5e10f2d 0x1c08d83010bc2 0xa36246882c84e3) (w 0xc04190c00b00ce 0x102c22f81050236 0x9c407a80e7000e 0x12f459287e1087a)))) (q (q (q (w 0xe424980c7097e 0x244204ac095003a 0x20ec0828b250816 0xcbc01c84bb0926) (w 0x46a00ec095003a 0x17843c140c7800e 0x6b460c814884e3 0x31ec0ba8271019e)) (q (w 0x56a063c0c7065e 0x31a0bac07d091a 0x25416a801d012e 0xd242d5401d8f4e) (w 0x86457040958c66 0x31e029814c812f 0x1f82093c12710b5 0x1692138c0390966))) (q (q (w 0x6c3258875062e 0xacc15082cd08a2 0xc5e340843d04a2 0x93c1d8c0d50ecd) (w 0x43c62e424f803a 0x51410941ab8356 0x58c0d587e509d2 0xb04003824f0ec2)) (q (w 0x2ba20a2c271003a 0x192c15b82cb064a 0x58e228838b0a7a 0x644041816b04b1) (w 0x1eda109c3490326 0x2c4425888e3062e 0xe424984b509de 0x28c3cb424f803a))))) (q (q (q (q (w 0x25c31740a3827a 0x6fc1b78837034a 0x93c3ca82fb0246 0x1dfc2748145000e) (w 0x1ec204bc039096a 0x1c3c78145057a 0x2b2c2284145812e 0x2c9427d83e70e26)) (q (w 0xc5c380424f8926 0x124c1278bd30e0e 0x24ac127c43d04a2 0x9c404b81450566) (w 0x79a04bc01d0072 0x153413281458d16 0x172c00d86050c82 0x4245f582cb059e))) (q (q (w 0x9c600380d5021a 0x102c19a89110ece 0x147c00e8493164a 0xc5e01c84bb012e) (w 0xa220b9c1730ed5 0xcc434b864d0422 0xad42b4837906ea 0x102c20984110dfa)) (q (w 0x53c16686cb059e 0x6c0008c63098a 0x11440a183e70026 0x10f418b817301aa) (w 0x7401c8493000e 0x1cda0a1c0970a3e 0x1c7c03f82118546 0x19f40b3818104c6)))) (q (q (q (w 0xb3c00d864b0cc2 0x42419981ad1026 0x2c94205845f021a 0x124c21e817308a2) (w 0x7406d80970a3e 0xe40a184bd097e 0x50e28f809880ff 0x155a0b3c0bd04dd)) (q (w 0x15343da87b30b16 0x74c30285690b36 0xb3c1c385cb0b9e 0x4140b384510596) (w 0x2c94205841108be 0x50c28f8493087a 0x1c3c4809700fe 0x7419a80390976))) (q (q (w 0x16e02d87ba8303 0x50c25284e90302 0x60601c809700fe 0x13a41b7808b0341) (w 0x102c22f8105094a 0x147c249843d164a 0x60404b807f0286 0x28a045c0390976)) (q (w 0x1c0c0808b189e 0x1dca045c09700fe 0x22c00388630c92 0x71c04b408b80fe) (w 0x313c3c440a380fe 0x16a0a1c0070f2e 0x12fc0518143057a 0x1294274807f0116))))))))) (q (q (q (q (q (q (q (q (w 0x182202dc0970072 0x1fe16a85e9060e 0x1fa045c9b511c1 0x2f418b809904de) (w 0xcd422f8735020a 0x124c25d8b250816 0x25c28f82c10072 0x1fe00e805b087a)) (q (w 0x93a051c5fb0ba5 0x25c28f803900fe 0x79a03fc01d00b6 0x1bec34585d30a8e) (w 0xcf42d286530c82 0x114400d832b02ee 0x36c25f88570596 0x16c12882b300fe))) (q (q (w 0x124c003843d003a 0xd9412c401d8072 0x14f4563403986d6 0x7600e87f880b7) (w 0x6401e8bf50c8d 0x2a4226845b0a4e 0x1fe21e88091046 0x2345fb8c4108a1)) (q (w 0x1014588408d887a 0x6e404bc08d0a52 0x12cc404845b18f6 0x1fe00e843d00fe) (w 0x1d9c0dc80970495 0x10f403f880908b6 0x60c227407f803a 0x300c3b34097887a)))) (q (q (q (w 0x1fe00e807f02ef 0x194c2a384970ba5 0x60e00d85710303 0x215a127c16d052d) (w 0xacc39a84510306 0xb2c58a81808307 0x10aa0c0c451059a 0x2b2c1f084050dee)) (q (w 0x149422680970376 0x116c01e85271046 0x20da04bc809087a 0x3bc072800b042e) (w 0x6fc60e429795fa 0x4143ca87a7057b 0x1fc00e8809000e 0x4f404b84b50efe))) (q (q (w 0x1fda18bc01d00fe 0x4f400e80970966 0x2d8c22d433d80fe 0x1fa2209c43d06cb) (w 0xf245c5859502c6 0x14a42a28425080a 0x11441c3845b0746 0x6a414b4163887a)) (q (w 0x1edc17d807d02c6 0xf4082813d0826 0xd220b1c43d08b6 0x2140528193055e) (w 0x145412740a5886e 0x4143a780a507ba 0x100c0d481bb00fa 0x2b2c3258b110a8a))))) (q (q (q (q (w 0x4440c180bd01ba 0x12cc25384a502c6 0x116c404803d0962 0x7404b8317087a) (w 0x163419e807f027a 0x7404b84b50efe 0x1f7203fc07f027a 0x2963d080978bca)) (q (w 0x2024082883b0f6d 0x22ac3aa4163803a 0x93e19787b68307 0x740bb81630f4e) (w 0x113c09e8ac882c7 0x9e416f4297887a 0x1a9c14b835902f2 0xfa42e58a650b3e))) (q (q (w 0xcec325860b0c0e 0x27a4054837301b2 0xf409e844f089a 0x5e6404843d08b6) (w 0xa5e3c782bd0ef1 0x1c3b780f113b5 0x5d215ec4bf0132 0x3c40f74317820a)) (q (w 0x12fc08282bd062e 0x3c4287818883df 0x2640f783010ede 0x20240828007052e) (w 0x1e9c0bc84bf094a 0x7be31987f682f3 0xa5e08d830102e9 0x2024082844f017a)))) (q (q (q (w 0x5e4003843d0fc2 0xaf600e807f02c6 0x41422781c702cd 0xaf43c387a11012) (w 0x1fc0b18007087a 0x1cec3dd4167803a 0x1c0828296857b 0x39c07a8320852f)) (q (w 0x41408d8301052e 0x5e43f08809000e 0x46e00e807f02c6 0x1ea4319850f14f9) (w 0x59c252811b0f42 0x1fc00e816302f2 0x58e19a82708237 0x2bf20b3c01b0ae1))) (q (q (w 0x4f45d641799116 0x18142a6857084e3 0x11442e582b70036 0xa5e21e82cb059e) (w 0x98c12d809d05ad 0x10142078b7700c2 0xb2456c8c950116 0x1a1413882b30bfe)) (q (w 0x374322864b0cb2 0x258419a82970152 0xf409e8007087a 0xcc40f082c88117) (w 0x2ddc19286aa84c7 0xb5e03f87e084e3 0xcd40b18bad052d 0x3545d64163807a)))))) (q (q (q (q (q (w 0x116c190c03d062f 0x74404843d067b 0x5cc16b43738236 0x74404845b02c6) (w 0x17a0b9c11b087a 0x8b432c86ab0422 0x6c37f86450c9e 0x6b415a82cf029e)) (q (w 0xf22108c92b0666 0x20ec559823d0476 0x5b4228838715a2 0x70c287836f0342) (w 0x313c21e83a30f06 0x116c0b181050d86 0xdcc3db8809087a 0x84400e811b05ae))) (q (q (w 0x11441f381730212 0xf40038373089e 0x46c404843d08b6 0x58e00e8177003a) (w 0x25626f862d0129 0x25204ec09d0379 0x1e5c3b786330a1e 0x2f406d809904de)) (q (w 0x116c0458105000e 0x58c00e8809087a 0x25603f811b05ae 0x2640b9c33315b1) (w 0x1144227803d027a 0x22c0a14177887a 0x74404843d08b6 0x1fc08d82d702c6)))) (q (q (q (w 0x4f45a98abe8287 0x84628083dc837b 0x123459d853509b6 0x129408281bd0c66) (w 0x5dc0a1843d089e 0x74404845b0116 0x25403f82d702c6 0x2d7a0a1c11b087a)) (q (w 0xb2c0c0801b0662 0x50c159811110ae 0x22c04a844f08a2 0x58c404845b007a) (w 0x1c21e807f0236 0x12d43c2401d803a 0x149c0468b1080ff 0x252412c408b8372))) (q (q (w 0x743fc408d8692 0x25613f820e803b 0x2d3208dc5930e61 0x1c0d5414397ee) (w 0x18541b080a282c7 0x83a051c2e105c6 0x123455841778506 0xb942b381768303)) (q (w 0xeaa0bbc35b168e 0x8f6107869f0dc2 0xb942b38283007e 0x13dc21e845f168e) (w 0xb5e003801d06b6 0x10342b382830479 0x1c1ad861f11ee 0x202421e845b007a))))) (q (q (q (q (w 0xe451f423d803a 0xdce4028803068e 0x10f4225838b1679 0x167c0f24403800e) (w 0x11442a7855301a6 0x1f7c0a0853d0806 0x1a541b98a69156e 0x10f44608b4d0ef2)) (q (w 0xcbc27b84f5000e 0x74278858d014a 0x7427885e10fca 0x191434c817683cb) (w 0x261c17280d3007e 0xd6c0878163120e 0x1c3b081e50f62 0x194a0bbc01d09e2))) (q (q (w 0x2bb20f2c0c301a6 0x13d441184038806 0x17b460b843d169a 0x27a411a440f803a) (w 0x30c069844b113a 0x2d3427b84f5081e 0x742f68c17087a 0x2441578950846b)) (q (w 0x6443a2834700f6 0x4ec0a680b9036a 0x7942528031006e 0x115c11a8451089a) (w 0x10f422f8b4d0b1a 0x1d6c46087730386 0x1ada09dc177003a 0x22bc2a185d30156)))) (q (q (q (w 0x64225889d13d2 0x1d52157c6e50bda 0x1df2209c00b06e6 0x2ef400583730236) (w 0x12fc20980c301a6 0x13d421e82af089a 0x104a08dc3a309ee 0x46c228888f046a)) (q (w 0x10f422f8b4d0b1a 0x4b400e85ed182e 0x4ec197813b0266 0x6d463a87448277) (w 0x7942528037029a 0x17a411a8451089a 0x2d342fc84e90c1e 0x1dcc0e1843d08be))) (q (q (w 0x5dc3ad801d1182 0x153c00b8a40888f 0x1d8c3b2853d0aa6 0x6444ae8346892f) (w 0x46c3be81690386 0x125c0f28031074e 0xabc22684a5097e 0x13d42748007087a)) (q (w 0x17b460b817709ee 0x179400e8b4d0d2a 0x46e2c6832f156e 0x194c05388590825) (w 0x1d8c3b2838b074e 0x223c11a8ab70bca 0x2d342c6811b08a2 0x4ec00e843d08be))))))) (q (q (q (q (q (q (w 0x1e0a08dc447065e 0x1fc209dc5e106e6 0xdce55b82358bc2 0x104e018800b025a) (w 0x30c21e81e5177a 0x1faa223c0cf0276 0x104c1d5449b8bc2 0x1b8c1eb8a070a7a)) (q (w 0x4ec24d80d3088e 0x13d421e89ef019e 0x1794197801d09ee 0xf9c20183d68277) (w 0x13dc27a84511046 0x1632201c43d003a 0x1edc4f784030276 0x46e21e845f0236))) (q (q (w 0x318c59e81ad1881 0x208c22883e707ae 0xabc34a84968277 0x13d4003843d169a) (w 0x742f68c1709ee 0x100c06981428807 0x41455b85e5003a 0x16343db832f0236)) (q (w 0x1d94586805a8807 0x5ac424405b8ec6 0x25741a3819105a6 0xe2c2f2877b0386) (w 0x2d34350805b0286 0x208c228888f094a 0x13a4003843d0806 0x179422c8177003a)))) (q (q (q (w 0xcbc08d8105156e 0x1ad202dc58d0f6e 0x18442e9837f0622 0x20bc29e86990c2e) (w 0x4fc24d823517c2 0x42422c8007087a 0x2adc02d89ef0276 0x4143db832f0bca)) (q (w 0x1634003843d0236 0x7427b84f509e2 0xb5c087876680b7 0x85c536405b80b6) (w 0x46e3ad8183065e 0x4ee21e840f08a1 0xe2c3ee8c750e99 0x53c0d481b50bca))) (q (q (w 0x46c09d8bf70026 0x183c2f485f9111e 0xf5c25284f109d2 0x13dc27a882307ce) (w 0x7421e80bd08a2 0x4ee1c5867a8237 0x1d9c0d68c050291 0xf5c278811b18c6)) (q (w 0x13dc27a882307ce 0x7421e80bd08a2 0x44c09d86528237 0xd6c16b816310ea) (w 0x11441f383d70236 0x10f402d80bd1046 0x7427b84f50b1a 0x305c21e82ae80b7))))) (q (q (q (q (w 0x24cc3d8411b8bda 0x50e49980a48277 0x2ae00280ab13bd 0x400b85c30755) (w 0x4f40a180ab01be 0x1b6c2f6845f0602 0x26427a84f70d76 0x406f40ab89e2)) (q (w 0x12fc05580a9022a 0x163421e811b089a 0x17b460b84f709ea 0x4f45a686770cda) (w 0x2cba055c01d00b6 0x264180813b0246 0x7427880ab111e 0x2ea2055c05b0b1a))) (q (q (w 0x2ac02e40df8072 0x16c09e801d09e2 0x1dcc0c0800a80bb 0xc0444780990ef2) (w 0x1f940e381bc8157 0x4ee03e828c8237 0x48c08dc5e10235 0x1f42468a5a8287)) (q (w 0x50c3d8800b038e 0x3c407380f50156 0x74278805d017a 0x17602d858d0602) (w 0x2ae06c8099165d 0xdfa06cc1750fb9 0x3640f883230c56 0xf5c1a2844d0712)))) (q (q (q (w 0x10f405586531672 0x58e08981050602 0x194c1c585e501b1 0x208c22883e707ae) (w 0xc04278843d02c6 0x4141ad88750b1a 0x16c02e82d70226 0x36600e84f509ee)) (q (w 0x58e04c88551579 0x2c033828d012d 0xf5c329838b0602 0x3d4411845107ce) (w 0x44c06c80bd01ce 0xd6c16b8875020a 0x13d427b805b00ba 0x163400e843d09e2))) (q (q (w 0x19c464a86f080b7 0x17b4403811506ba 0x10f422d803d13b2 0x191a02ec01d1012) (w 0x116c01e81050156 0x2024054813d087a 0xc040ba80a4812f 0x16c04b858c814b)) (q (w 0x6a463f8544812f 0x414054809715fa 0x202421e845b007a 0x1634180813d00b6) (w 0x46c2568c64812f 0x116c08280a50716 0xe02052c3e7087a 0x16cc49e8b57175e)))))) (q (q (q (q (q (w 0x255a055c53d0c3e 0x2ac1ae8613041a 0x319c058853d0ba6 0x2e2c25383e7022a) (w 0x151420286710d36 0x129c57e81a90a52 0x208c22883e7014a 0x4144ec8007012e)) (q (w 0x202421e845b007a 0xc0409e801d00b6 0x4ec3d840978b1a 0xc040b184bf0286) (w 0x1dfa052c809020a 0x3c441180a514e6 0x16c2c68097017a 0x34c5fb4097803a))) (q (q (w 0x305c02e84ad07ae 0x1144054844d0bda 0x103400e8809087a 0x7421e845b1452) (w 0x25ac4ff854e80bb 0x1b8c1d285fd0a7a 0x79411a85b90936 0x27bc55b80d3019e)) (q (w 0x4144ec80070bca 0x2a4226845b007a 0x296404843d08a2 0x292055c53d140d) (w 0x25c2c687b7065e 0x17602d805d003a 0x296054844b0de1 0x15842e980b101c5)))) (q (q (q (w 0x29441184ad1716 0x28a460b835d081a 0xf44ec85ed100e 0x74404843d08b6) (w 0x14f45818140814b 0x17941b9849b074a 0x17843dd40b1887a 0x41464c80b101b3)) (q (w 0xcbc06c40b1807a 0x116c00c844b0162 0x16e400e8809087a 0x27642c680a90032) (w 0x202421e845b007a 0x16c02e80a5003a 0x202408283728163 0x38e1c5849a81b3))) (q (q (w 0x16e459186e312d5 0x27bc06c80e3167a 0x27642c680070bca 0x202421e845b007a) (w 0xf9c02d80a5012e 0x17400e80b11046 0x1d9a02ec24f0f6e 0x25c404805d0212)) (q (w 0x1e9c02d823d00b6 0x22c0dc864280b7 0x55202ec43d08b6 0x114405e80db0132) (w 0x16c21e807d0246 0x22e17d801d09e2 0x25e30d8b7f06f9 0x10f422883b100b5))))) (q (q (q (q (w 0x1dba045c7b70116 0x2f406d84a50312 0x48c0e38451089a 0x22c36187890f1e) (w 0x13a402d8007087a 0x962045c01d09e2 0x2e92052c039119e 0x26a41be40b185f6)) (q (w 0x8b46098b4b01b3 0xc419a829681c7 0x1de457e80bd1116 0x16c21e89610132) (w 0x13c4058812305f6 0x30543ef4115803a 0x6c55b8653113a 0xccc49582cf056e))) (q (q (w 0x16c09182fb07ae 0x13d422583e718c6 0x46e00e84f109ee 0x2f406d809915f9) (w 0x48c08a811b1046 0x13c402d82fb0162 0x168a058c08b003a 0x1814167854d04ca)) (q (w 0x1c8c02d844b066a 0x13dc2f68c170dca 0x456045801d09ea 0x46e00e805b1192) (w 0x108a058c0b10f6d 0x181416782650036 0x92c291413b866a 0x17e405882c1022a)))) (q (q (q (w 0x10f402d801d0bda 0x6c071838e822b 0x24ac16785cb056a 0x1b94225805b0666) (w 0x13dc1f386b90d9a 0xf9c631801d09ea 0x7427b84f509e2 0x45608a808b01c7)) (q (w 0x16c08a83b11045 0x137c0c440b18162 0x113c05e80db0ede 0x48c08d879701c6) (w 0x1b0c3c4878f038e 0x13a4278808b0162 0x16c00e8007087a 0x3743258c948117))) (q (q (w 0x2c6228844d0192 0x112c64a868f0275 0x28a420680b10bda 0x45621e845b007a) (w 0x323c06480dd1131 0x454443844f15aa 0x116c514803d050e 0x10f42f688071012)) (q (w 0x22c02d801d000e 0x202419e8450822b 0x46e045805b087a 0x147c0b98099157d) (w 0xf408282fb027a 0x16c404843d08b6 0xb3a09dc11b0116 0x15c40a7801b06ea)))))))) (q (q (q (q (w 0x10f447c81090dfe 0x50601e83e70896 0x147c1f38af10ece 0x5cc0a088f48287) (w 0x50c0b1c03d1256 0x10f422d805b003a 0x46c08a808b1012 0x7e4120413b8276)) (q (w 0x24f430f414396e6 0xcc456c416b9826 0x5ae1f386e502d6 0xd4c0df812702f1) (w 0xbec253877915e2 0xf41d2816a824f 0x86429487de82d7 0xd4c16582eb06ea))) (q (q (w 0x103430c861f0b96 0x49c0b58b8b080a 0xf9c22589d902e6 0xf408282fb027a) (w 0x7421e880908b6 0x46c08a808b00b6 0x50457841278276 0x2b620a0c3e70ec2)) (q (w 0x1034294861f06ea 0x1740b58b8b080a 0x27640b18141094e 0x10f422d803d07ce) (w 0x49c02d81151012 0x74045811b0276 0xd94404405d8f6e 0x10f4227824b0116)))) (q (q (w 0x1762c6805b00ba 0x22e165826103cd 0x15941d54115859a 0x1a7c30a86e10ba6) (w 0x116405182e305c2 0x2741c140a389ee 0x2761ad899b0502 0x46e163833104e1)) (q (w 0x18404e820f0156 0xfbc34386570d32 0x1904322864f07c6 0x2c406e8c630c96) (w 0x24ac1ad88b108a2 0xab8566 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,544992735355641897),(14,567520080482197589),(19,98967322140813),(21,70126110225840184721842312),(28,12819292332),(34,127558852092039),(35,1035923583082487951),(37,109413756493959),(38,999917878961823879),(39,7932847631706153353351),(45,544992735355641908),(46,544992735355641910),(63,9371648620262064889941),(69,722987208043732520057752944644),(70,76472675441738631404036244),(74,10847144917140509089798),(75,110621398517228526578942012),(76,88520954478620),(78,392026390134663604430710823034498280685576),(81,2576101254568388528525618132090886),(82,67102135280663800793243798),(85,778585565569103067117554785144308226412196101497959890950),(87,1270064574820999191),(93,118209647976595),(95,8412530502476195242009),(99,144128933447737351),(101,1823973793681547270),(108,572024227046588463),(111,824253301151547545),(113,307045703586168311136834461765),(117,4021840617514677665836),(123,65289853400911829846261893),(138,88255274419400942389723140),(141,8194341086623437711433507585277958),(151,122060287959187),(154,122060287959175),(161,574473093789347045242760929446),(162,14315123785353289572356),(169,574463422419562005420531441746),(179,247613700556319662654749818886),(191,9408839390521353044118),(192,8301863596116787011719),(193,6678405983748827086872),(213,3210116305033042796564),(238,8301863588420004290708),(244,30226540096645993136242764),(247,141304358772860),(250,109407246106646),(251,98531217857769513719308294),(255,702640708921819161),(259,1819488887966720044),(264,1148541615004565708),(265,76472675441732034132869265),(273,8560329690579020873862),(278,55528894341140),(279,468396903785209861),(286,4464580491881843695671),(287,6789194545579406041221),(293,414377900465627161),(296,391858251249393671),(305,55528894382125),(311,8301796029477522948244),(313,8744747577974843482260),(314,824258249356419222),(320,30239925592079),(322,990910679573176468),(327,139654017433777),(328,29017651170518961356374044),(329,77077507516117049029140630),(333,68727664844845),(336,15089828512194930057237),(339,68723436593188),(340,27203819665191653647720494),(350,76167972019532010070442038),(351,88520953921552),(353,1319609671501783044),(364,238715522013962260),(365,119687382821052574121762885),(371,1121523314164293758),(385,136901614051380),(389,140199880499254),(394,8301796029477522931735),(395,3136189716049103593478),(396,563000534983155748),(398,84023517582450822507331602),(399,1135011022027194523),(400,3136266277794537988117),(417,67623992074276),(419,103915996954781),(420,139100905914525),(421,68725651431484),(423,139103053660317),(424,136901949841561),(433,59243416400319521383055493),(435,140200551833772),(436,140200350539933),(443,3837314625581896466439),(445,2072628),(459,1031445275444158612),(472,83568588398613),(477,1044962121572753543),(491,224306412503116),(510,67626274054214),(511,16913375373),(522,38387453479846891496267846),(523,1035925232349929606),(540,123709689569425),(561,1013430876867526816),(566,563003285440167968),(588,52232909922324),(591,391843406298685460),(592,995397782700515474),(599,37782953708079374922121269),(617,85768417222709),(627,42540407589477549259031706479166587036),(638,4649007398023202455628),(648,1148538315999994054),(682,30225949706237499448532996),(696,30226281806164425760096260),(697,990910679572062229),(706,463926290647785513),(726,127008022667411),(737,468430992873914404),(763,8818579617206003564694),(788,9408974521053384278206),(800,213856219611140),(802,216055242866692),(805,218254266122244),(806,213858904293420),(807,222652312633348),(808,3318039),(809,224851335888900),(810,468429892288651341),(814,3318025),(815,222105442885678),(818,572024229395554336),(821,3318037),(824,3252503),(826,3320765255823988736044),(828,3186971),(831,3318043),(832,3350811),(833,4021840605965778468868),(836,98966247743509),(838,3219749),(839,3252517),(840,810733705034899477),(845,3252519),(846,9445746397716005126301),(848,3350823),(849,216057927548972),(851,217707194990636),(852,140203236507823),(853,222105241501740),(854,224854020571180),(864,37478951172067865758367772),(872,3252549),(874,3318085),(878,3252551),(880,3318087),(882,222657145061452),(883,27204004159657838140555282),(884,68723033899040),(886,224307217989731),(889,572024229395554366),(890,3318097),(892,1013411083510292628),(895,3689691126247949672454),(898,3318109),(903,3318111),(907,3837377668281373466665),(908,117111210000518),(909,138548934582325),(911,18135842856281024290144260),(917,18135842856281025699545094),(918,563003834994483255),(920,1044962120432017577),(921,8523422683936004055175),(922,32989040254996),(923,29140279623709),(924,2109620692289712716710386317246500),(925,824242854582960260),(974,689132662241525788),(975,68727664713757),(1024,84122438606985),(1025,828761848849604741),(1026,6936804533563372576901),(1027,69827377741886),(1028,51682885672982),(1029,68726255427661),(1030,69825297276990),(1031,8523332619641111781512),(1032,10268852361),(1033,382838957635182617),(1034,382838957366747161),(1035,1148536666665377990),(1036,382835107532316694),(1039,959353042293014660),(1040,34088551882774),(1042,122060287959193),(1043,6936791011218812985484),(1044,10268893316),(1045,123709488226454),(1046,8302007711854148894856),(1047,495453140528439366),(1048,126451958227045),(1049,192970331111500),(1050,119307280056406),(1051,1148519072331514006),(1052,1153058408301527209),(1053,140200082071702),(1054,127558852731046),(1055,127008090284182),(1056,136904298913975),(1057,572017632124526614),(1058,118210855846020),(1059,140202229817479),(1061,69827176415287),(1062,32989040255012),(1063,121510330744989),(1064,25993934493259411985842180),(1067,30240126828564),(1070,69825297080375),(1071,140202229817497),(1074,1044953874564694152),(1075,119307280253014),(1076,9297843613625530097688),(1077,47834460618772),(1078,1013428677844189334),(1079,69825498669118),(1081,46733808001044),(1082,47832917008403),(1083,3136320334185749331972),(1084,572010484828921878),(1085,100615582834820),(1086,563017030140600349),(1087,117108257235078),(1088,972861642219094161),(1089,68723033915428),(1090,68723168157732),(1091,69827377725500),(1092,69822679760934),(1093,86321931657350),(1094,65288783422205409042309253),(1095,562997787881611284),(1096,45633759518740),(1097,201766424133708),(1098,4095636601008770613294),(1100,2140029502323630850052),(1102,3689754181594427990020),(1103,554002134774620196),(1104,572010484829143110),(1105,139102919516317),(1106,69822679744544),(1107,3837386668333064380454),(1108,34088551882790),(1109,99516339626118),(1110,3837377660034230853670),(1112,69822679785510),(1113,436895898602479645),(1114,572010485164728345),(1115,562996686356914201),(1116,68723033915412),(1118,16711884884),(1119,2039892),(1121,120411020517526),(1122,2039860),(1124,69827377725493),(1125,414377898519330836),(1126,4095636594411230838790),(1128,572010484829167686),(1129,201764276387884),(1130,88520819679252),(1131,563017029335531597),(1132,382836208453320729),(1133,67623992074260),(1134,563000536660877337),(1135,563003285439946777),(1137,217709342736460),(1138,563000536661000252),(1139,562996688168656916),(1140,140202498285725),(1141,436895897662758932),(1142,85767611424789),(1143,382835108740366361),(1144,104466222637213),(1145,1121500773102297238),(1146,69825297104947),(1147,572008833883758630),(1149,436895898602283028),(1150,436900846605959197),(1152,7342659925882056720471),(1153,140203706269879),(1154,66497856833787026402869393),(1155,391859901523484697),(1156,414377900465430553),(1157,140203706245310),(1158,1013430327178879174),(1159,68725651120160),(1160,47834460635158),(1161,9408974521052444737726),(1162,30240126844950),(1163,75318694191126),(1164,68727664902197),(1165,238708374114467845),(1166,68725651243059),(1167,563000534983155732),(1168,562979093835128857),(1169,2039932),(1170,86321730322579),(1171,117110270566547),(1172,7674552683927042113669),(1173,46732801359901),(1174,69827377741879),(1175,4095636594410358423596),(1176,32988100558865),(1177,8301863588420205617300),(1178,1121489226686472340),(1179,572025878663061559),(1180,140754602959038),(1181,139654017376430),(1182,38387490413869084560539692),(1183,69521204589656107308613785),(1184,9445746396616225038496),(1185,7969822190145430036613),(1186,7969822190145161576581),(1187,1013431976379195542),(1189,8302021240249378193558),(1190,9408852906269715513494),(1191,125352446599209),(1193,8191210148874247389329),(1194,131403989049519),(1196,1148541614534877334),(1197,9664077865),(1199,544992186539229222),(1200,562996688168853533),(1201,7969822202790015082644),(1202,69827377872958),(1203,140754602934335),(1204,1153061707238981804),(1206,140200014946457),(1207,436895897662758937),(1208,15089819488501457166344),(1209,382843355748802580),(1210,1015860),(1211,752158315597078564),(1212,1787959290313760772),(1213,144131132672245765),(1214,495452590638030889),(1215,3173083187703512612868),(1216,69826370846779),(1219,34088551653395),(1220,572010485097603104),(1221,140754602877118),(1223,118207634522244),(1224,32946549363266367393218604),(1225,127008023158934),(1226,3837386691973973729321),(1227,140202229817551),(1228,240188478356786131135161884676),(1229,69822679752751),(1230,247725470047715335),(1231,14631403599),(1232,1783460090746355756),(1233,972895730905170070),(1234,68725651243067),(1236,69827176046639),(1237,69825296998447),(1238,405368501919383568),(1239,69827377455136),(1242,37782953708079925550268453),(1245,127008492945623),(1247,119861197504711),(1248,222105241526313),(1249,3099395315889445421062),(1250,122060220833942),(1251,69822209974304),(1252,140754602934455),(1254,4648863265240792809516),(1255,118761685704839),(1256,38386863166017186210103340),(1258,50583642480708),(1259,4685941425713019543593),(1260,8523595835),(1262,30239858483222),(1264,127008492937429),(1265,999917878961037335),(1267,468430992672219143),(1268,8389361723),(1269,8560329700476840444040),(1272,544994935452770340),(1273,30528771529027799841030148),(1275,3837386691975785865248),(1276,65288783381669163501142148),(1277,53332488609824),(1278,6789217066326187810964),(1280,7969822190145161560196),(1281,68727664812061),(1282,468430992873545735),(1284,1824027674583752780),(1285,1783495277937418316),(1286,70126220825214540153864254),(1287,140202162454711),(1288,563003286044188704),(1289,563003284902903825),(1290,563003286043754525),(1291,1040453574210543766),(1292,14497276111),(1293,454893802491289620),(1294,120411020517574),(1295,70126110225840185393381574),(1296,1062977070777933988),(1297,1153061707776245966),(1298,7969930297429825085575),(1299,999917878961954951),(1300,69827377872990),(1301,139654017458350),(1302,3837386693622704234528),(1303,549493036985049138),(1304,1468220762757849127),(1305,4021840609817492029444),(1306,269901155104287026273338302525),(1307,56628540227631),(1308,463901001544548359),(1309,2089231806845254059076751080964100),(1310,468430992672694351),(1313,454914145603756037),(1314,1148554810150944999),(1316,4021840609816753848364),(1317,53332622876701),(1318,9445746397715736682656),(1320,7969822201690503454853),(1321,15101255833),(1323,999917878961954969),(1324,972895730301067417),(1325,7969822190145161461895),(1326,972878684850626695),(1327,84122774061188),(1328,118761685311583),(1329,7969822190145161560199),(1332,12282159236),(1333,8486358059002946240680),(1335,563003285842878496),(1336,53327991848980),(1338,990910679572783237),(1340,8302034753247350358161),(1343,140203303690447),(1344,8302034753247350743200),(1345,7969714099905612644485),(1347,68723637919776),(1348,53330475032593),(1349,1121523315238346888),(1350,69827176546359),(1351,9445881507353825247377),(1352,1121523315238158504),(1353,69822679760918),(1354,69822679785494),(1355,29140413816852),(1356,15101255815),(1357,8302034753247350726816),(1358,8302025743848535875744),(1359,69823015346224),(1360,68726725247029),(1362,81917643251765),(1363,1062977070777794597),(1364,53330475188253),(1366,70126220762173494038659208),(1367,7969822190145161576583),(1368,7969822202790015082631),(1369,140200014823574),(1371,1040432681274646678),(1372,8302007711854148894868),(1373,7969880750134456926341),(1374,7969822195093433688214),(1376,30829748465705265861550086),(1378,38386715538020300621275180),(1379,727940178971584252433408524294),(1381,1842018980395655174),(1382,563003285440069692),(1383,9408875427564709216406),(1384,15101280465),(1385,572025878662783005),(1386,563017029805056045),(1387,6789122479188201341073),(1388,230282539526668469289428901894),(1391,16617114660564635238629881849370001412),(1392,16040902799),(1393,563000534513369133),(1394,391858251249369095),(1397,68723637723161),(1399,184665178586120209),(1401,572025879535558743),(1402,563003285574426644),(1404,1013431976379072662),(1405,9445854489604955504793),(1407,9445881507354093748384),(1410,105181121517887267174752284),(1411,4685909891720273322016),(1412,114905475432480),(1413,1044953873960206407),(1414,544992186538844167),(1415,1148557008301703358),(1416,1837521980522930254),(1418,454892702778163205),(1419,3837386660635610390535),(1420,1148557009174143198),(1421,33539064520742),(1422,391843405828882440),(1424,255042852133805447216663412740),(1426,4649011904371877331020),(1429,47832447107091),(1433,65289927187903518518485139),(1435,1148557009912447198),(1436,26296165952668867930267652),(1440,123709555400851),(1441,1040455223679320279),(1442,69826371084375),(1444,3763487110841554223108),(1447,53332622811168),(1448,30829305680793252013326340),(1450,191870819483724),(1454,1475820599486753849348),(1456,17531416839961858464342022),(1458,572010485164728352),(1460,1819487238497837088),(1461,68725987065885),(1462,4058752127205888016406),(1463,999917878961954963),(1464,454892702778335252),(1465,8560118009301034123397),(1466,954848886466486293),(1467,247606143699950350403966746630),(1468,314474552341826793549437788213),(1470,1783478785128718412),(1471,1648378493358686257),(1472,562996686692458525),(1474,120960574496901),(1475,8117540287063663362181),(1476,391847256133115929),(1477,3763541157889266212870),(1478,7969822190145161552008),(1479,463904850171043881),(1480,382835107062530056),(1481,3837386668332997222408),(1482,65289853400915678338285701),(1483,391843405828792327),(1484,423386199232012307),(1485,65289927318509556509859976),(1486,65289927187904618030112904),(1488,28715308994614063085436932),(1489,8302007711856162185352),(1491,855785096552431769),(1495,468429893160902701),(1496,224854221955118),(1497,29319882602901320837275694),(1498,31131795439656287464644612),(1499,38386973868998523199995908),(1500,37782252628212985899728942),(1502,123616465476733266517180420),(1503,53330475089945),(1504,161082346160172),(1505,68726725238869),(1506,140754602959031),(1507,4706083593994918242252236141019272),(1508,69827377856572),(1509,2576175538225075449395465706487852),(1510,50583374045252),(1511,454896551270432809),(1512,2089231806845364757556692634509333),(1513,12839492374438441771036),(1514,572024229798355023),(1515,122408203811973330150506500),(1516,68725584339012),(1525,382843355748802585),(1526,8523726907),(1528,143617668984422448746939432964),(1531,1842020078028251140),(1532,68726724976693),(1534,855784546662424726),(1535,108307734503444),(1536,563003283896442905),(1539,8302034753247149424800),(1541,9445746397716004733073),(1542,30829748429675369062522886),(1543,12818284576),(1544,1013431976379195575),(1545,222109872152620),(1547,563017029469773901),(1549,8301850077621323505812),(1551,238713322386726929),(1552,554003234286264358),(1554,14647106637931078631428),(1556,2287666511357753499685),(1557,468430992672546863),(1558,9408974521052444680382),(1559,212944427136656475319624056836),(1560,7932928706946014584982),(1561,53332018634781),(1562,7932861148003331915924),(1563,14647097629632178044934),(1564,391835709247488007),(1565,68725584339004),(1567,6612323053149434420283905973493782),(1571,9408875427564239454358),(1575,140204712927415),(1581,6125021676485269176348),(1583,441403896880578610),(1584,572025878461669447),(1588,572025877991931983),(1589,855784546662293654),(1590,1947346557761475209648865485570052),(1592,382836208453361669),(1595,4612176961917619044372),(1601,454892702174257172),(1604,29140078370836),(1607,69825297096763),(1611,30831187487404843432730630),(1612,1992356458997481521156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac0718b7915b1 0x117c08884f709ea 0x7415982510146 0x17421e805b000e) (w 0x1c27880a3120e 0x7421e82510566 0x17411e805d00b6 0xd6c04e811a8147)) (q (w 0xe241f583e10566 0x13d427b83d700c2 0x92c00e800709e2 0x193c15080db089a) (w 0x190432b864b0d0e 0x113c064825101ba 0x16c02e843d0146 0x772003c05d047a))) (q (q (w 0x414559401d81e2 0x1760918ab880b7 0x1863c080cf0ed1 0x56204ec48b1071) (w 0xf22051c1cd091e 0xe541e340ab870e 0x17b43cf40b1886a 0x46e2598b6481c7)) (q (w 0x49e07a80e70015 0x68a09dc4b3089d 0x124455e414195c2 0x5ae1b4825882c7) (w 0x20b20b9c50d07b9 0x29120bac0670242 0x5aa0bbc5910b7e 0x3c44fe416b868e)))) (q (q (q (w 0x626113823e82f3 0x201a0c8c03f1691 0x13741ee41bd86ba 0x170431741dd899e) (w 0x7c6162855283cb 0x836167854d1231 0x25ca11ac0371715 0xd7406c420d841a)) (q (w 0x28c5318a5e81b3 0x19c52d423d891e 0x223411e80e50016 0x1d9c40a87b6847b) (w 0x9062d7857a847f 0x25ca125c60f0c71 0x6ec215424f8036 0xb8c205819084e3))) (q (q (w 0x64621e845f1012 0x2a146c4b31191 0xd42b6404b8096 0x9141458226852f) (w 0x107c1e342278492 0x7de0fb85248517 0xd42150c36b05e5 0x7b401c42af86de)) (q (w 0x2ab417e8ab714d2 0xb1639882ed0782 0x2262163c3a71641 0xe8c12042d78416) (w 0xbae258893c8483 0xb342b8801b08a1 0x59433c868a8623 0xcc419281e7094e))))) (q (q (q (q (w 0x113c0018111016a 0xacc18882cb059a 0x79a05ac43d1166 0xe2c4cc41659782) (w 0xcbe21e8451089e 0x81a19ec2a30705 0x59c167420786aa 0x44167416792e6)) (q (w 0xd96159892a868b 0x2e3a1b4c0db0f09 0x6dc577436b86b6 0xb6616c872a86e7) (w 0x15f21c0c54b08a1 0x2b2c37143898092 0x7de21e844f03ee 0x1d8a1e0c94f0f29))) (q (q (w 0xebc2bd43c98b12 0xf8e15b8570875f 0x1c42b854b10d5 0xfbe1ad837e87d7) (w 0x902201c2b70599 0xd5c49e424183f6 0x55a207c61d0c32 0x22cc3bf44138246)) (q (w 0x109c294441f8fc2 0xdce1b9874e8847 0x10ae17f812302b9 0x258a223c64f0cbd) (w 0xdac3f7445985fe 0x126e02a814c892f 0xa8225ec2b50ce9 0x17dc481421f843e)))) (q (q (q (w 0x100226dc36f0246 0xe4c2728437010a 0x75416444fb8b4e 0x14fe2ea87f48a47) (w 0x295a2a0c4771685 0xbd455b454388ea 0x151e23a8b9a8a8b 0x58a00ec3010039)) (q (w 0x161c5c94163860a 0x154610488a68a9f 0x1bfa0a8c15102a5 0xd045c04153806e) (w 0x15861828afa8aa7 0x159601c89530149 0x6822b8ca8107b9 0x142c526458d82da))) (q (q (w 0x169647687668a17 0x79628e837103c9 0x1f7a219c4330a6d 0x1d5a2d3c78f0b0e) (w 0x161c3ca43c98792 0xc5c1ba88da8b57 0x103429486190c3e 0x1174450803d080a)) (q (w 0x7da18bc43d09e2 0x10f422e803d192e 0x10f427888a1062e 0x23dc120861e862f) (w 0x2a72120c4f11142 0xd6c120442f885e 0x1c2c0843d062e 0x1c2ee83c0862f)))))) (q (q (q (q (q (w 0x160c3f945b78a7e 0xe8c2be45b98fda 0x156c22d45bf9142 0x54c202832e8b83) (w 0x12c40a788a10a52 0x21ac0a485270212 0x426278843d0372 0x1edc10c805b0291)) (q (w 0x6e408487f9093e 0x42606a837a80b7 0x16e3b385b700b6 0x1fe2197c8310fd1) (w 0xcbc02d87e1189e 0x23d224fc53f000e 0x1c1c1a984c509ea 0x13160828bf705e6))) (q (q (w 0x244401b84f71691 0xccc262814b08ba 0xe2c47782cf056e 0x17e424f87e90a96) (w 0xcbc10c805b0ab2 0x114422783e70b6e 0x14fc21e80070ece 0x28ac028880e893f)) (q (w 0xe8c2bd814b0532 0xbb40828c4f1222 0x127c3d382f50a8a 0x10f410c8451070e) (w 0x1f843b385b70b02 0x14fc003832f00b6 0x16c0d587b680b7 0x16e3b385b70452)))) (q (q (q (w 0x16e02d81090ecd 0x2ab4123826901bd 0xcbc10c807d0b02 0x14fc003805b05f6) (w 0x94405a40df8b6e 0x7d205ac43d07d6 0xe1c18883cb0222 0x10f443583eb04a2)) (q (w 0x123415980070b02 0x8a43d380b50fc2 0x1edc02d85b700fa 0x2d62f0853f01be) (w 0x86406fc36705d9 0x24442468b0a8213 0x2adc18b81050fc2 0x7e401681090ff2))) (q (q (w 0xbec122824704d2 0xcbc2ac85810432 0x42600387a700fa 0x10f422682db03ed) (w 0x1294482808c8357 0xe0c0dd874f0356 0x2d4413b82790692 0x107c10381bf1152)) (q (w 0x192c05e822904c6 0x1f8421e82510c9e 0x374064832f0ab2 0x4243db82b3016a) (w 0x1c3d385b700b6 0xc52046c7e90a7e 0x23428f81910132 0x37408487b70566))))) (q (q (q (q (w 0x16dc3d380db0192 0x14fc003832f0ab2 0x178405a80bd00b6 0x2363e3805b8bba) (w 0x8b416781e30e3d 0x426086845c816b 0x2320d5c02908a9 0xa7c4e3408d8bbe)) (q (w 0x7de2ef87c683eb 0x2820fcc5e30ef5 0x6660b681990872 0x15ea16dc0930349) (w 0x18641a985af1202 0x13c42df85c9101a 0x135c26f87748623 0x2040e18198862b))) (q (q (w 0xc9c19b86aa8333 0x110c2f9849c862f 0xad4165434989ea 0xe8c2d7857e87d7) (w 0x303220fc4611086 0x9fc5cb8261061e 0x2e241718b1d0e6a 0xc3e08782b310ae)) (q (w 0xcc4167825b0709 0x13c440682408873 0xb8c01f84608483 0x120c1cb449d8226) (w 0x127e0dc837e872f 0x2b7a24dc10d0935 0x11520eac1db03aa 0x106c1ee44c58e32)))) (q (q (q (w 0xdfc1ab89c089af 0xacc0ea457f870a 0x16de221845c83ab 0x198c07045bf89ea) (w 0x11145cc45e18c82 0x84e0e082128bef 0x178464c844508b9 0xd840fe88a8888b)) (q (w 0x17f604780a08bf7 0x26721f9c3f309ad 0x15cc16744d78226 0xacc5e745738e2e) (w 0xb3c15b89c28bff 0xacc10282e28c13 0x184e06687348c23 0x1aaa30bc0b70201))) (q (q (w 0xc5c5b4461986be 0xd6414f83828c57 0x1034466462b8c56 0xb7c45085670506) (w 0x44c406861f11ea 0x44e278887906b6 0x68a2b3c5f70bc1 0x16ac3f7462d8126)) (q (w 0x190e1028b6c8b57 0x1c5a263cb55098d 0x18260ed8bcf0c12 0x2fda031c06302a9) (w 0x1644bd464780b2 0x16602c891a8c93 0x1e9a32bcb070a51 0x9c4292430b8616))))))) (q (q (q (q (q (q (w 0x13c432b42718a4e 0xcdc15283848caf 0x13ac25585268cb3 0x10e414f872a8957) (w 0x5ec39a465b8e6e 0x21ec0ad417d82fa 0x183631e860c8cc3 0x1a8a31ec1111849)) (q (w 0x304329466786aa 0x1b8434f466981a2 0x2d142ad88a08cdb 0xd140a7455b8886) (w 0x19ce09982f2868b 0x1a9c327863d1471 0x118231ec355040e 0x29e21d3c10d074e))) (q (q (w 0x88433941cf839e 0x19ce05485e08443 0x19de156864d0d5d 0x19e60d981bb0e7d) (w 0x15f233dc1b30e6d 0x15ea33ec3b30b26 0x11aa312c46f0c4a 0x1cc07b46858902)) (q (w 0x1a1e259860681ef 0x113a238c47108c9 0x163c2bb46959122 0x1a7e0fe8bf08d2f) (w 0x116a352c59b1231 0x1ad651e84070b9a 0x34434f897905c5 0x288a34fc2b30182)))) (q (q (q (w 0x11a43ea46b78c66 0x14d404684a3032a 0x6c460f44cd899a 0x174415b81668d73) (w 0x1aee1d6846482cf 0x1aea35ecc210c35 0x293235dc50508ee 0x133235fc4770a0a)) (q (w 0x235441544cd89fe 0x134447446bf8d7e 0x534007814889a3 0x243c4f486a6801f) (w 0x1b162838b0e8d87 0x5240a7803313e5 0x1cc52f46c79486 0x1b260af815914c6))) (q (q (w 0x1112291c33f0a45 0x12a41eb44458ace 0xcc00988768acf 0x5240a78453089e) (w 0xd401b856c8d97 0x26b2366cb0d029a 0x27741c142a38546 0xae401a88988d9f)) (q (w 0xb84172800f029a 0xf02007c9870d9e 0x16c3d643938726 0x48c63546cf8f5e) (w 0x1b5e31a8bc48da7 0x155a36cc1b51261 0xb2c0e985cb0d4a 0x1f02352c335059e))))) (q (q (q (q (w 0x1bae02d86df8bbe 0x13e2377c3ed0521 0x141c58c46f19066 0x137626e8a9a8def) (w 0xacc06480dd185d 0x56461a83068df7 0x1bfe0648c368dfb 0x2502380c441089d)) (q (w 0x28c42b4470389aa 0x136422a47098ad6 0x1c4626585348e1b 0x1c4e25f834b11cd) (w 0x42238ac1b515dd 0x1304327844309ea 0x34406a80cd0182 0xd40a541098e0a))) (q (q (w 0x1c6621d84628e2f 0x11922b2c1370ac9 0x494436472788f2 0x18c44c5472988f6) (w 0x30c069864e8c63 0x15dc14a85c48e83 0x141c39347438afa 0x1c36242870c8e4f)) (q (w 0x4d23abc5050269 0x304322475989fe 0x14f46158a2c8eb7 0x122c31a8afe8ecb) (w 0x19603285fc8edb 0x24c22fec91d179d 0xb40d5476f8376 0x15dc2108464805b)))) (q (q (q (w 0x107421084668357 0xe261c482228843 0x99e133825f0709 0x1dc60668341059d) (w 0x1ac408680c70559 0x9ec35586a30c9e 0x64a3c3c38506fe 0x11a218fc18f063e)) (q (w 0xe7c1b1478989fe 0x1c36079870c873f 0xfba3c7c4d9180d 0xd4c17743ef8676) (w 0x1e5e0778a828f27 0x24a2051c0e50145 0xa2e03984310516 0x14e2218c36f0c61))) (q (q (w 0x11aa0cbc421032e 0x14841c14421937e 0x142429a46318c3e 0xeb41d98a228f33) (w 0x11dc31a850708ca 0x50e12981428f37 0x18ba3cfc3c308a9 0x106440b41418282)) (q (w 0x1e8624088248833 0x22023d1c9e71471 0x10ec54747a5824a 0x1ade28386b68f53) (w 0xbc22b2c1c10ac9 0x323c5dc41318262 0x17b430e8a29050e 0x127e1ad849e8f57)))))) (q (q (q (q (q (w 0x3c24f825d0705 0x3a3ffc1b906b6 0xd6c544400f84ba 0xa6614c85c4902f) (w 0x1ad22e2c0d10eb5 0x4442b46b5880a 0x1923adc91b01a2 0x3343bb4437886e)) (q (w 0x4c1c6481b8ebe 0x193438e85a0871b 0x13241e984c28b43 0x132619d87748987) (w 0x1c763c5805b0f19 0x1dfc3ea843d12c1 0x1f5a3c6c7c70fee 0x22523ebc7c900b6))) (q (q (w 0x186c13e84110926 0x24641f6837d0c3a 0x207619a88870bda 0x264207bc48901ed) (w 0xe141bf860b04f6 0x252411c90f13d2 0x2222336c3ab0cda 0xfb444948258b96)) (q (w 0x17b44438605012e 0x10442f686070926 0x18a04bc965100e 0x4fc1bf40638242) (w 0xb8404a82e28243 0x2dfc4cd88d2812b 0xdf412f8604905b 0x1424608437d8672)))) (q (q (q (w 0x1e8628987a09063 0x1c62342c12b0d09 0x14740bf41c98392 0x3f607e839e82ff) (w 0x19b20d5c3b90355 0x304201439f807e 0x100e23f86fc8773 0x1b32151c2a30551)) (q (w 0x54c48842a98b06 0x10f422783e70296 0x102c44e415390d6 0x24440a988090006) (w 0x19b65ff86a482a7 0x1a96003858101aa 0x1a942f2c5e50f4d 0x1c1e0805b0fee))) (q (q (w 0x1c2f283c08d4b 0x1c2c0866c8d9b 0xc642cd8aa68cdb 0xcd41c3844b1542) (w 0xc7c13681928897 0x9cc18f4027804e 0x21ec1c4426d87fe 0x9ce1e183bd02ae)) (q (w 0x14cc31c8a7f0421 0xe4c1cd82730a76 0x1294013826d0aae 0x19b405e844b089a) (w 0xb044b0877f039a 0x1a943b3848d0d9a 0x10f41e085ab0fee 0x17a402d80070b02))))) (q (q (q (q (w 0x3741288c6c804f 0x10f43d387b70192 0x21ac22684931012 0x5444888809070e) (w 0x24cc13782fb020a 0x1c2c0843d0a3e 0x1fda0a8c027003a 0xedc3d3832f0cda)) (q (w 0x21ac00583870796 0x54405e80e501de 0x16c0038581003a 0x76013807d091a) (w 0x223c3d380bd1835 0x10f43bf87f712c2 0x71c00e802700b6 0x3be02d87f6803b))) (q (q (w 0x152c0b3810d02a5 0xb3c165886b07ce 0xcd406a88dd1876 0x7407780070ece) (w 0x43c2a287b682a3 0x52a0a9c32f020a 0x113c1f384ad046a 0x1564077843d10d6)) (q (w 0x2444404840b065e 0x1d9c0a887a702a6 0x59e0038027003a 0x12b4605824b1649) (w 0xe1c22684a50423 0x1d3c03d843b101e 0x13a42f4851f1016 0x129425d8210846b)))) (q (q (q (w 0x10ec4078387089a 0x6d411a874d00f6 0x2d2401b814d0352 0x102c0b380d30186) (w 0x244440483a309d2 0xcbc3d3855902a6 0x10f4003851f0ece 0x7407785e900b6)) (q (w 0x179200ec151004e 0x275200ec01d02a2 0x12b461d8bc3146a 0x1a72013c43d07a6) (w 0x28a20a8c4cf0a06 0x15244ea41538b82 0x1c2568bc3004e 0x5860b08348804f))) (q (q (w 0xcfc5e482651099 0x17bc249860682cf 0x8d628384648423 0x1f44125c05b0f85) (w 0x9be2c5883c84db 0xf72139c085086d 0x141c09a431f89ba 0x6462af81908693)) (q (w 0xe2602d85df0f89 0x1f4a1c9c4990de1 0x70c3cc43898712 0xef623c863709be) (w 0x15c21e0c5090711 0xe2426f81c31146 0x141427f83dc8787 0x13721e1c3890786)))))))) (q (q (q (q (q (q (q (w 0xf061e183c10386 0xe261e084770711 0x28a21e0c40b18c1 0x1c421e1c409080e) (w 0x20c43dd43d38a06 0x1026092815c87ff 0x10de1e283f9143d 0x126624586350f51)) (q (w 0x26fa282c4d914e9 0x133c251453b89ba 0x11fc50b44cf82da 0x155e28d81250a97) (w 0xe7a2b8c47f0f49 0x2cac43a89110abe 0x18f2088c0070222 0x5b40a0455f946e))) (q (q (w 0x5b6248842a8283 0x18a215c9431051 0x11fc5574063838a 0x41c0a445ab8252) (w 0x1924315864f0196 0x15c15645c1835a 0x32c357814f0c57 0x266c18b864d0c9e)) (q (w 0xcdc0858107114a 0x6e424f87ff064e 0xc5e3ad84468197 0x1ffc08585c10195) (w 0x1a843978b7e8197 0x2c6c5f686f3041e 0x20b2107c6c10626 0x17b44b283290de6)))) (q (q (q (w 0x974107825d06b6 0x266c3ff810b062e 0x127c1ad8987114a 0x53a065c0cb0372) (w 0xe12107c1490c8e 0x2f2218bc2a50672 0x6f219bc59f175e 0x6e423641bd89e2)) (q (w 0xe761ce845488db 0x1aaa24fc95514d5 0x12cc5e645c18e82 0x191e1ad8aa88c7b) (w 0x1892324c2671791 0x15d431746258766 0x146c4e2466d88de 0x208c295469d826e))) (q (q (w 0x14941f286028d43 0xd6432643e5896e 0x275c4f182e48d4b 0x1abe1ad82050b0e) (w 0x1b3628781c30f1d 0x14ea1edc3db1445 0xd0439a453b88ee 0x1bce20585688de3)) (q (w 0xd6c10288250c35 0x1c460838a3a8dfb 0x1c663ac875707b9 0x17d415c835f0635) (w 0x17d625a87ca8637 0x55c0ac8077060d 0x21d41ac89a080ef 0x1a4c347866b01c2))))) (q (q (q (q (w 0x1112335c01703ce 0x177c1254445893a 0x12760dc83848497 0x21323abc1051041) (w 0x13541ce47599852 0x1e3e0348a5a873b 0x2a64005479994be 0x133e28184ce8f4b)) (q (w 0x59c40383e51589 0x286442745038bda 0xa223d4c00b14ea 0xa042d982090aa2) (w 0x1d6c4bc455186c2 0x8244cd82888fff 0xa061b082810b66 0x28ca144c32d1349))) (q (q (w 0x182c2a6880f87d2 0x3742268ae30632 0x12cc343891f0b92 0x9fc16b43198566) (w 0xb5e159882105c6 0x2a142c4d50509 0x11365288b330b56 0x4c1f0810b1741)) (q (w 0x14ac0a78441087e 0x23ec4b788fd0292 0x6be0d784b5019e 0xd8a363c9fb0d8d) (w 0x12e448e436380de 0x24fa411c9210682 0x30c44a2800b0b5a 0x2096095847f0b56)))) (q (q (q (w 0x108a416c08d0fed 0xf3a211c3d716fa 0x2e1c00f83b30b32 0x11dc21a84d5073a) (w 0x354465439d8732 0x1f6c00e87cc9067 0x1ddc00e8774907b 0xa1624182849087)) (q (w 0x2f24424c265059d 0x12e43ba4853867e 0x2d3c26348558966 0x1bae37587ce898f) (w 0xe32125c24b0fa1 0xe364f885c307d2 0x204a1f4c4b71795 0x197c2bf45c3864a))) (q (q (w 0x237c3e3457f83ea 0x216e3b387f710b3 0x1632430c0d515e9 0x11e426645158a2a) (w 0x172c48c44cd8c6e 0x1f1c02d87ce8b1b 0xbf42c882c490c7 0x188c14c42c58432)) (q (w 0x15e4162841d1072 0xbf42c882ed0e62 0x1ab214cc7b70432 0x163416542c58672) (w 0x17405e82ce8b1b 0x122c3f481db05fe 0x17543fb87a7066a 0x188c34482ce8c47)))))) (q (q (q (q (q (w 0xcd43e387e903b6 0x1e542ea87f70f4e 0x15ce0ed85728c47 0x15ce2b984a50bf9) (w 0x175c2ed85d90c45 0x22fa14cc7b70532 0x176442d462380b6 0x1e9c3f0813d0d13)) (q (w 0x1cc631182990bb6 0xd4c41cc4f1100d 0x1f8415783510ff2 0xa6439887670fee) (w 0x216a157c6230f6e 0x1f842ec83b30d0a 0x1edc14c85db0f4e 0xa662ea82af0faa))) (q (q (w 0x5b205fc0bf0f4d 0x64a0b6c079038a 0x22dc3fb41c5868e 0xacc45c42af80b6) (w 0x16c57a87f686a3 0x16de27585b68c47 0xb8c5a880350299 0x6e40878b8906b2)) (q (w 0x8a406880c10566 0xf72342c5590532 0x1a14538473189a2 0x2314342c299021e) (w 0x298c44689f890d7 0x1e3448f81bf017a 0x17e42ed87a7066a 0x1d9c24883050892)))) (q (q (q (w 0x21b645f84570966 0xf2c2bd83f30799 0x1dfc0e6823c879b 0x25843b38305091e) (w 0x22fc21e85db0f4e 0x8f649187e10faa 0x1f542ea886d0fed 0xec37d423d847a)) (q (w 0x2a5445882cd07e7 0xb7a2bdc2b306b6 0xfce15982e107e6 0x11be54a810508dd) (w 0x57c0e5871b0591 0x74c0f680290562 0x2c0388b73048a 0x119423482e7023e))) (q (q (w 0x1fe452281770c42 0x17ac2ea82990566 0x16441dd8481060a 0xa3c2ba814282ef) (w 0x7ec45841439276 0x1e9c3a181430af2 0xa6430785910bae 0xc1424081ab02ee)) (q (w 0x16442ed87a70ece 0xcd43ac4143847a 0x8f609289a282ef 0x5da147c5d70fd1) (w 0x17fc3ca42b186b6 0xa642ed87a7066a 0x24620a1c28f0286 0x205c3a3428f913e))))) (q (q (q (q (w 0xeee193867485cf 0x1fda240c5df0fed 0x68a0a1c5d50286 0x5aa1b8c09106e2) (w 0x6361b8818d0106 0x1161db80450795 0x12602080490799 0x280a1dbc33b0eed)) (q (w 0xccc30943cd8bda 0x1f0415787ce8aeb 0x164646f87be8af3 0x23140a187f70d0a) (w 0x50c14c85790baa 0xe840224613918a 0x287430940098012 0x287c20d822307ba))) (q (q (w 0x2414c82d50d2e 0x262c785d70bb2 0x21643e789070f81 0xe8c1d985d50fee) (w 0x2414c8143118a 0x16443e740098bb2 0x2a2c03a898e808b 0x17643998613107e)) (q (w 0x242eb88c50582 0x19f411d8a8a8447 0x8ec34287d48477 0x88c0048143118a) (w 0x17642bc40098fc2 0x50c14c82d51522 0x248a004c009118a 0x23142ec800910b2)))) (q (q (q (w 0x3543e340098286 0x1f1c15787d48447 0x176446281430532 0x6ac39387428477) (w 0x242c7823b0766 0x50c46c82988013 0x2445e88c503b6 0x102c1cf8b888357)) (q (w 0x23142ac845f08ba 0x6ac14c8143021e 0x122c02281428477 0x243fb847d090e) (w 0xb8a022c8c50baa 0xacc022810f0476 0x43e0a18299118a 0x10f43e0886b0f15))) (q (q (w 0x50c0d5810f008a 0x11600484870916 0x231446f85d70fb9 0x243fb848b0286) (w 0x1f0a087c0450baa 0x24243810f0bae 0x1a7c3534009808a 0x11615985230e6a)) (q (w 0x1e6c3ea82af0ecd 0x18d42ed87a70ac2 0xd4c0da8a86821f 0x1d7424c89390e8e) (w 0x1e9c2ea87f7021e 0x18d42b085d90bb6 0x1db428581dc821f 0x1eda0a1c48b0c6a))))))) (q (q (q (q (q (q (w 0x18d404e82fd021e 0x1bdc20c8196813b 0x272087c5070d6e 0x106c273409d8b2e) (w 0xf6c511862707b2 0x221c0bd82ca832f 0x5ee19d82b307de 0x5d43cc8029044d)) (q (w 0x71c49a81630246 0x165c004830500fa 0x1fe2014c7670916 0x354106409d813a) (w 0x175c3f483350bda 0x1754014809d0fee 0x7fa014c7c7118a 0x6a453c809d835a))) (q (q (w 0xa62ec802882c7 0xf6a0bac3550d49 0x238a0d5c0090a02 0x2b943258b770b3a) (w 0x17242f780c501ae 0x2b8c30387350c16 0xff20ffc2b30682 0xd040ff8607080a)) (q (w 0x180c2a481e8841b 0xb8a0f4c43d182e 0x640f485cb0322 0x18f431181111222) (w 0xb6a088c4b3000e 0x82c2e041918a3a 0xeb411e41e98412 0x8ee3248c128413)))) (q (q (q (w 0x1e9a11ec5e70f4d 0xcd448f40f181e2 0xabe47987a68533 0x6160d381850349) (w 0xb2a16dc8c30841 0xe1413d8439097a 0x12a429342e386fe 0x3fe07f81c4873f)) (q (w 0x7160d680cd0871 0xe1448c825b0685 0x264a133c33104ce 0x7cc3d343438252) (w 0x7ae0f587a683e7 0x1e9a1d0c8030f4d 0x3e43d342f985f2 0xb4e16987a681f3))) (q (q (w 0x1e9a1d6c8270f4d 0xb0408043d9900a 0x3ee07d87a68203 0x1e9a081c2c10205) (w 0x3d43d340e781ce 0xc0618087a681eb 0x1e9a17ac2f50f4d 0xb0418642f785ee)) (q (w 0xc261608308861b 0x1e9a183c2c1060d 0xd343d342d185a2 0xd1e1a387a6869b) (w 0x1e9a1edc96d0f4d 0x29443d340bb8176 0xff645587a687df 0x1e9a13ac2750f4d))))) (q (q (q (q (w 0xb04348440597fa 0x60e0c187a68833 0x1e9a210c5450f4d 0x5e43d3416b82d6) (w 0x117636987a682f3 0x100a22fc2c10c2d 0x11343d344038582 0x49e09387a6889b)) (q (w 0x1e9a03bc2c100ed 0x3fc3d3418d831a 0xe2c4398b1481ff 0x11442e888ee8583) (w 0x1f12009c0130022 0xb3a1c5c7c90012 0x7fa127c0dd049e 0x83429241ff8972))) (q (q (w 0x7fe25c81ff09de 0x1b3c106c10f0d89 0xe2c02d87d2890f 0x143c59b85af12fa) (w 0xa4004871d04da 0x121c10687f70bbe 0x175c3fb85df0dae 0xa600486350916)) (q (w 0x83623b83b30469 0x1b143198477021d 0x11dc106810e846b 0x18cc3eb810f8d8a) (w 0xa601487fb0bbe 0x1dfa136c5d90fe9 0x12943e3843d1212 0x2b443ea850f0a62)))) (q (q (q (w 0x1d9c13686350356 0x141c0cb41ab8916 0x122c00485f90356 0xa6014826d0c6a) (w 0xa40cbc1c30285 0xd1c482816a8053 0xe2e03780a08357 0xb12243c47713d5)) (q (w 0xdc41a342c58652 0x29d440f418d831a 0x12f623989968933 0x304a273c2f705dd) (w 0x6cc3728aa90cb2 0x2e1c4868ad08a03 0x15043f7450b88ee 0x149628489468a3b))) (q (q (w 0x20c43da8a95020a 0x1bc43be4545847a 0x15143f983490932 0xa143f8823d017a) (w 0x20c43da84770bbe 0x1aec28e83dc8693 0x2a1a4c3490a3b 0x142c05b83c70082)) (q (w 0xa141a489930766 0x11dc28e84350722 0xed4512846a8083 0x9ac18481888693) (w 0xe7420085a904a6 0x2dc0058b85004a 0x1042ac88310bc6 0x8f42ec82850bbe)))))) (q (q (q (q (q (w 0x11dc21a83910692 0x128c1ee40258a4a 0x9435d8947032a 0x1e4410287b28313) (w 0x16bc113882f0ade 0x18e42ac890b0612 0x128c0cd87f5065e 0x252c1ee4195877e)) (q (w 0x66e1da84771056 0x89e415878907b9 0x2de0128477016e 0x7c29981950a69) (w 0x6242ec802d07ba 0xe8c11e81010bbe 0x142435d894708e2 0x178c23b80b71532))) (q (q (w 0x9402085591062 0x2c094819a803f 0xb60128b8501d2 0x3b423b8a750f49) (w 0x131200fc02d003e 0x11dc012801f0e32 0x11a405c84a2803f 0x1aec00f83dd09fe)) (q (w 0x1cd200fc477004a 0x1aec1ee40258e36 0x7e00f84d50996 0xb616f85cf1329) (w 0x1f2c3f283ff0fb1 0x2de2f280be8083 0x1e02016c2050059 0x4a40ab40b99086)))) (q (q (q (w 0x168a076c06908fe 0x181c48c810187da 0x199433a4129866a 0x5160ba81448313) (w 0xa6419a844b1599 0xa1c45441958966 0x1bc43bb419b8506 0x45a135c0bd01e6)) (q (w 0x2224172803d0576 0x19c41028587005a 0xb61ad86a7125e 0xa9c5fc81db0201) (w 0x2f44294101849a 0x83c24d8668850f 0x8ee11d837e841f 0x12a412f89af0311))) (q (q (w 0x6e406c8385096e 0x17b419a88871232 0x97e276839e8313 0x2d8215dcad10a61) (w 0xc941f5403f807e 0x11fc09282da8693 0x20407d819285b7 0xefe12d884c873b)) (q (w 0x20ca1ffc47b14ad 0xfca21ac0d518ee 0x36c34a43f381aa 0x171c36d870881b7) (w 0x112e4c0861b0d46 0x11c64d482791841 0xee454803b1041 0x1b2a251c5cb15c5))))) (q (q (q (q (w 0x3ba1f0c45307c2 0x3b400544c5926e 0x11fc3cb80f10176 0x2b32276c125037e) (w 0x12cc19a8aa1095e 0x118e5688462895f 0x114a160c0dd0581 0x13bc08844ff8c02)) (q (w 0x3bc3118b391012 0x10ce28684328223 0x10665ba84190eb9 0x199a285c03b1819) (w 0x254410869906b2 0x1615980050152 0x25602c864f0afd 0x1f843fb81b90dd1))) (q (q (w 0x13dc20a40a98ece 0x304a1e1c3c30b62 0x87415044158536 0xd6c40e421d8272) (w 0x41c08586408543 0xd840b386188a3b 0x21542fa87828a4b 0x1f3402d87da8a63)) (q (w 0x15260ca87cc8a8b 0x1ec43d6801d0f5d 0x15be58b80948ac3 0x17e08c800300bd) (w 0x8ec16289a9138d 0x284c12f86e507ae 0x1e5211dc5ed0376 0xfdc1e342498492)))) (q (q (q (w 0x4ac13a43f787f6 0x15e631e80ee87f7 0x1e522c7c587000d 0x178c3d9406780ce) (w 0x91612287948b23 0xa3a2d1c5ad0015 0xa94356428f83b6 0x2ec41bf838506ae)) (q (w 0x104449745a983ea 0x23d42e4ca8d0b83 0x9ec38f45db8b96 0xe14019837f038a) (w 0x334199814f0292 0x33e06787128bcf 0xec2f7c0170ce5 0xd1a300c8210beb))) (q (q (w 0x85617a82ed042a 0x694129808f0449 0x23e1b7851b0aca 0x138407f82950c51) (w 0x27e037809e84a7 0x6360c6806f0331 0x1d9a0ccc4830a09 0x244023429587b6)) (q (w 0x143c1b781a5080a 0x6a416a809d18b6 0xa4c14a81ad0c1e 0x11c17a883a808f) (w 0x1c12987c0808f 0x1f3c37585a7010a 0x101404787e307ba 0x2acc28a82af0322))))))))) (q (q (q (q (q (q (q (q (w 0x11c3bc874b06de 0x6b40dc81b50352 0x24404f4047852a 0x2040998417044a) (w 0x8f43e0408f94d2 0xbe43f185a7000e 0x1f3c1b7808f05da 0x8541ec408f826e)) (q (w 0x29a41b7808f05ea 0x2a047c7790e96 0xdbc17a821507b2 0x17942cc84368123) (w 0x21c0c984d90a5a 0x5ac1a3841b083a 0x24e407d81e50c5e 0x1d3a04fc1a90a1e))) (q (q (w 0xb441ca802f00de 0xf740ee80890326 0x3ec04882f9013e 0x4cc096800b0282) (w 0x6b4023808f0a1e 0x6a414a81b50372 0x127c481408986de 0x4cc09680910112)) (q (w 0x11c047850f06de 0xa540da81b9035a 0x8f405c40898352 0x24628789690c6a) (w 0x132c1ee816f0c59 0x95446280b909aa 0x95c2508370813f 0x4cc04f80908267)))) (q (q (q (w 0x2e2048c36f0a1e 0x120c0b1409f918a 0x4dc0968091013e 0x23c044809d0a1e) (w 0x6d40dc81ad008e 0x1dfa023c1a9052a 0x23e3b38089835a 0x1d7c00e81990eb9)) (q (w 0x1aa407f40918ed2 0x7404087c709b2 0x143c00487f50e9e 0x2040c687488103) (w 0x23c1fe8091036a 0x88409b812d0016 0x6a4091850f06de 0x1f82040c0470012))) (q (q (w 0x1d9c04080918372 0x5fc0ee408187b6 0x5a400580870326 0x684052834707fa) (w 0xdbc110821f0a1e 0x23c02380810352 0x1c616875e810f 0xf741a784e10eba)) (q (w 0x6ec39e81910356 0x1da43b081830792 0x6a428a81710012 0x7cc1fc8362813b) (w 0xeb400580fb073a 0x1d2c0c8808307ba 0xd1c04e81b50372 0x88410f851502d6))))) (q (q (q (q (w 0x6a4047808706de 0x11c04084210bca 0x6a40c0404787b6 0x49c37c408185ee) (w 0xbc2040c2f70102 0x6c43bc40438086 0x9d40bc86790e96 0x3d40aa806d0042)) (q (w 0x48c04082f70352 0x10c492800a8043 0xbdc07881550087 0x1d2c17b8ad680db) (w 0x8403687790362 0x21e04081a90246 0x1f0443180e30fed 0x27422b8834813b))) (q (q (w 0x3e4073800b14ba 0x1de40d8874b010e 0x11c0d487e700da 0x84091808105ee) (w 0x20617b85aa80db 0x2f404086230eed 0x39c00580f10f3a 0x2060d980210352)) (q (w 0x6a40aa80790cf1 0xbdc091806d0102 0x1b404081550086 0x8409182f70352) (w 0x10e00e87d48043 0x2be2036c23d0f8e 0xbbc01c83a10096 0x1b409b85090176)))) (q (q (q (w 0x1cf40dc874a8097 0x6d40dd876080db 0x12c04887668103 0x843b3404b8042) (w 0x12c46287f4810f 0x21a010c021011e 0x7243a7404b8112 0x21c0da808d0faa)) (q (w 0x192044c04b09be 0xba40cf40838106 0x1bc005408f8346 0x5a40c580a100ca) (w 0x14340498433011e 0xe2c00540658876 0xff40c78169033a 0xf7429b808504e6))) (q (q (w 0x10ec0a8806503ba 0xbe431c804b0352 0x1d3c02380890042 0x6e43f08087036a) (w 0x177c3674021810e 0x12e108839e808f 0x196332825f13a1 0x1b2037c47f0411)) (q (w 0x4b4492406d8102 0x21e43080ee8103 0x1c0a044c11b01dd 0x145c4dd408f8906) (w 0x24e50880ee8123 0x244a04ec47f0899 0x9c077409f8012 0x28613e8470804f)))))) (q (q (q (q (q (w 0x362052c3350b19 0x17a401440b98bda 0x3661d283c28053 0x4a07ac1d903a9) (w 0x14f4154401381a6 0x3ee182879481f3 0x1e5207fc1ed0f29 0x165c3ca411b83d6)) (q (w 0x4ce2ca8794825b 0x1e520a0c5930f29 0x1ec3ca415185fa 0x1f603e879480f7) (w 0x1e52038c0710f29 0xbec3ca406b80d6 0x5ae17a879482c7 0x1e520b7c21b0f29))) (q (q (w 0x1d43ca41798432 0x60610b879480eb 0x1e520c1c3010f29 0x90c3ca418b848e) (w 0x63e1148224831b 0xc1a0c8c2290619 0x3c1bf41938452 0xae4016400f8706)) (q (w 0x6660bc857c805b 0x67623f807d0795 0x17820cfc3350ae5 0x2b6056834b0972) (w 0x10d42a684ff17d5 0x17441bb41a181aa 0x1b0a0d1c2c90c12 0x193c32589c10202)))) (q (q (q (w 0x164392872b0182 0x69619a820f0936 0x1b0c15684b70845 0x171432586530d62) (w 0x12c05a80d10182 0x300413d81b9066a 0x2d64d486768097 0xb9415c82830bb5)) (q (w 0x84435041ab85c2 0x1b0a0d8c52b080e 0x75607c87650c96 0xd6c546829b0355) (w 0x4416641ab8bda 0xf8a0eec0d10296 0xf9c1c741e58ba2 0x48c07b41eb88a2))) (q (q (w 0x1f412241ed82c6 0x1b40a741f382c6 0xba407f824480db 0x3fe03a862506ce) (w 0x82658680351721 0x33419983450bcd 0x1c04327420f835a 0x17445b842118e82)) (q (w 0xc0f34215889e 0x194432681170d16 0xb3432f83250662 0xfcc170820b0596) (w 0x2a8208bc2b305be 0xed452c420b8966 0x4ac0ad82179116 0x8660b1807d08fe))))) (q (q (q (q (w 0x5640ab819300f9 0x87e4f381468437 0x8865c6873b02b9 0x5e420f810505e1) (w 0xb2c00b81e6844b 0x1a8c19682b5054e 0xf40a542298d1a 0x213c53a4037806e)) (q (w 0x67e2c4819e807b 0x4c4177836d031d 0x1f4034800b0b5a 0x90e095815b00e6) (w 0x1f02026c04d031d 0x63a123c0d50bc6 0x146c26d418f944e 0x8865ca822084a7))) (q (q (w 0x5640ae80671115 0x95e1ad809684ab 0x97e00d801910ad 0x215c39a832d01e9) (w 0x9d619683ea84e7 0x9f61ae85b312c9 0x5ca149c2ab0a9d 0x132c568417387a6)) (q (w 0xa5624185390a6a 0x19e03380710015 0xbc2038c51b188d 0x4e60b581810272) (w 0xaa63d680070f5d 0x149a157c51b1391 0x1a3c39042cd8362 0x14541ee41e783ce)))) (q (q (q (w 0x10e4388417f82fe 0xb7e24a8c5e85a3 0xb3642a84c90599 0x81c0a28bd705ad) (w 0xcd4133837f06aa 0x58c5ce4145910a 0xbd628784da85d3 0xbe63b5820f0f05)) (q (w 0x7a609f81e905c9 0xbd217dcc0f05dd 0x141c1ff42f5838e 0x4a60f3812885fb) (w 0x90a0f3c5af0c5d 0x1dfc23f8163042e 0x90e3db87e11866 0x211c092888b0435))) (q (q (w 0x90c16a830188fe 0x1dfa182c1bf0bd2 0x90e121830506ca 0x13a16bc10505ad) (w 0xe1c017800b0302 0xee422081d308a2 0x69c4bf8169030e 0x1440098033030a)) (q (w 0x240c0a7807115c2 0x6e440c836f026e 0x115c3b387b70762 0x90c619877f0a36) (w 0xb0c08a402f8fc2 0x113c22884b10036 0x27dc58889f2809f 0xacc08a853d0f46))))))) (q (q (q (q (q (q (w 0x41c34586530fde 0x53c0a4851d0066 0x1d9c0dc80d50eb6 0xa74103838282d3) (w 0x41c028864f0492 0x10e40a781d30216 0x3543ad88d91032 0x5a42c087670372)) (q (w 0x5a62f482d50612 0x1f820c0c7ff0291 0xbe121802f02d2 0x1eda087c633021d) (w 0x734180416985fa 0x17a439a871b030b 0x1e0a0c3c10f05aa 0x43c16a85e9030a))) (q (q (w 0x6a40928402821f 0x1fbc16a85e9028a 0x2f406480dd021e 0xbc0b48365030e) (w 0x4dc26e817e821f 0x141c3dd81c306de 0x15342aa414588ee 0xb3c4b984bb04ca)) (q (w 0xcd446e80a5049e 0x51417c417f81aa 0x51611a876702fe 0x6044a683750ead) (w 0x70c26786a70a76 0x1e0c3f88331146e 0x35445b88150b86 0x51415983650ece)))) (q (q (q (w 0x43c23b8507046a 0x6fc201402f805e 0x51631f82ae821f 0x292017c02f0f8d) (w 0xa9a0bfc2751492 0x3444e685f10252 0x1ac41568a1302fe 0x12741bf827b0452)) (q (w 0x4a619a81b904ce 0x3ba0c2c0070fa9 0xcbc3f087d5032a 0x6c20c2c1850b02) (w 0x24e07780930966 0xbc021802f0309 0x1dd40d982cc805f 0x99c2908ae2830b))) (q (q (w 0x69e2ce8aa0830f 0x1112017c02f0f8d 0x5c159866b030e 0x2b1a0c3c351110a) (w 0x3e629e80f90752 0x217a067c33b019d 0x17943f4422988fe 0x92611487668487)) (q (w 0x1b1c06181d50fdd 0x90c12481b91486 0xbc3f089750966 0x1192061c0070faa) (w 0x1dfc0e184cf0a76 0x11dc28387f7019e 0x1f5406182350492 0x179419740c3800e))))) (q (q (q (q (w 0x4ea017c02f0186 0x442061c4b30696 0x9c2bc86230032 0x9e01787c68033) (w 0x168a017c1b30955 0xecc0a0819d0736 0xf72088c26f02de 0x11fc288809110ca)) (q (w 0x4ee1d9814100fa 0x24541a981050cd9 0x146c2be81fb1152 0x8d609d876682df) (w 0x1b6028807b00d9 0x22a203dc1810d4d 0x4c0fd864f040e 0x53c12281070216))) (q (q (w 0x1b413081d30292 0x1f8440a88570372 0xc2411a80d50f6e 0x1b609d81410bd2) (w 0x1b20c0c381009d 0x9c1d981410332 0x6542ee87f680db 0x8d63f080270282)) (q (w 0x94406480dd0d05 0x10f431185790416 0x1f52121c7d101de 0x90c2578245905a) (w 0x1b43f082350f6e 0x62c13480de846b 0x50403e816303e6 0x9c11a876702f2)))) (q (q (q (w 0x7ce07787d481bf 0x1b406f87e111be 0x9c10687d480db 0x1b603680df803a) (w 0x4e417680ff0015 0x1edc0b581790262 0x3fe03680270282 0x1ae03580750015)) (q (w 0x25c4103809b0705 0x6e421383d70dca 0x1b41bd409b8852 0x2ac5ec41318fee) (w 0x101c05d84fd00d6 0x11b4508877f084a 0x1d9c40581af0372 0x5041d9813b0fd2))) (q (q (w 0x1b4013860f0bca 0x1f8409880ff08ae 0xbb207fc1f30157 0x4c60b5817906de) (w 0x640d9833b0125 0x3fc09887b70faa 0x1f84055806d004e 0x5d4331401981be)) (q (w 0x24e00b80e10c02 0xd440c381e1000a 0x1f1a002c1ff110a 0x6fc12940198032) (w 0xbba055c7b70efe 0x4dc61980ab0322 0x642f487b706de 0x2ae02d87d50fc2)))))) (q (q (q (q (q (w 0x17a431f82af0f6d 0x1fbc2c787d481bf 0x2ae055801901be 0x7043b383b106e5) (w 0xd4c0828acf037e 0x1dfc5c786110a36 0xd9400c87ef0faa 0x16e3f0805b0156)) (q (w 0xc6206fc967171d 0x2ac3fb80e1866a 0x1c202dc7e100b6 0x3243804071826e) (w 0x1c60e180708157 0x1844064c10508d1 0x3fe283847b02d2 0x4c628381ef1391))) (q (q (w 0x2ed40bf85b50ad5 0x12ec0d080eb0b9e 0x2941278c3b0596 0x3224098833511ba) (w 0x4c61d887670b0e 0x37c40a833503dd 0x3fc3b381310f6e 0x1fbc02d85070032)) (q (w 0x16e02d801d0faa 0x37e28d81250a96 0x2ac32582890d4d 0x17a40c88a0e81ff) (w 0xecc2c5816e8263 0x4c43db8a1b0fd2 0x16c00c80df0762 0x16040ca894e80b7)))) (q (q (q (w 0x7400380ef0fc2 0x16e00c805b0faa 0xb94321835303cd 0x17a40a240df840a) (w 0x41428380de8263 0x256209dc50708d2 0xc2a0a2c12508f6 0x177405f416980b6)) (q (w 0x16c3f084570ece 0x1edc0b481310032 0x161c06480de8263 0x155c3f7847f0a36) (w 0x1d9a064c0190262 0x16c00c80c9016e 0x1ada05bc7e108ae 0x33c3fb81ef0d7e))) (q (q (w 0x1d9c03885a50efe 0x245c058407185fa 0x253400583dd020a 0x15040488a2716de) (w 0x8403884770766 0x2dc17e87670a0e 0x11dc09d407180b6 0x2da058c7ef0b0e)) (q (w 0x24418f40c9828a 0x1dfc26781c308ee 0x1fdc0648767019e 0x6402d80b106f6) (w 0x1c43db80b70a0e 0x1c2f2894e80e3 0x6402d80710faa 0xe3c22840198f8e))))) (q (q (q (q (w 0x2b8c407820a80b7 0x24609584e680e3 0x112058c2b30a45 0x1161ac8355066a) (w 0x68a05bc29f0349 0x180444240c983b6 0x28dc1688a7081bf 0xd42098c1b90566)) (q (w 0x12f451140df81be 0x177c31f851b0032 0x211209dc0190bd2 0x1f407b846b0a8e) (w 0x3de23981630256 0xcec5b584b90361 0x1cd41928130828b 0x4ea098c1b90eb6))) (q (q (w 0x51209dc019003e 0x278409d41458366 0x3ac5fc413b8032 0x1140bb40eb849a) (w 0x4ee28d813a808b 0x5a619a85df0fc9 0xfd43cf849908bd 0xf2c1e2804900ea)) (q (w 0xe4423983b31326 0x1d603f87cc8093 0x1fe1b0819b0c3d 0x19bc229825f0c89) (w 0xacc01d831d07e6 0x2f3c524416f8156 0x5e441b41758a46 0x6860df84088337)))) (q (q (q (w 0x1f1a0d1c9e70231 0x1fd42ec81a58966 0x1dea0d8c53f0fee 0x267a0f0c76301e6) (w 0x243f741e789f6 0x7ce1c487de83df 0xef4105c1b10fc1 0x8d60928254841b)) (q (w 0x4dc121c78915a1 0x92628484790a66 0x1d9c36c81cf0e9d 0x129423c8509066a) (w 0x73e105820d0fee 0x142439487a10a75 0x73e10581cf039a 0x70c1248335047d))) (q (q (w 0x73407d8234847f 0x82c23c81cf047e 0x129445f820d0fee 0x11e428482ba839f) (w 0x12943fb84cd0c6e 0x12fc3bf420b8fc2 0x73c0d888bf0416 0x73e00f87c68363)) (q (w 0x90c299420b8fc2 0x1fd2106c509024a 0x6943fb41b18362 0x8d6434875c834b) (w 0x4b623e812d0bd5 0x1ea211fc78908c5 0x90e2398927139e 0xf3a113c477044d)))))))) (q (q (q (q (q (q (q (w 0x133c1ee42498a5e 0x94e0748066849b 0xacc06280d7185d 0x986199888681af) (w 0x89e28484dd044d 0xacc4c385c31475 0xda4475878484cb 0xabe199864684d3)) (q (w 0x26fc00683df176d 0x4d409784670016 0x42c08384e91186 0x1f1c40c8527020a) (w 0x1fd423e81b104da 0x1d9c3f081b90ff2 0x175431d812c801b 0x1fd400687b702a2))) (q (q (w 0x1cd442087b6801b 0x1fdc3e383350762 0x1fd4006801f0baa 0x41e411877e801b) (w 0x1e6c2ea86890fc1 0x1fe2006c7f5001a 0x1dfa097c009092e 0x177c3fb87710486)) (q (w 0x1f1c1d88214826b 0x175c3f481db026a 0x4bc0d887b70ece 0x1fa2097c7f5001a) (w 0x243f787b70b0a 0x216c21881358bae 0x1f8209ac1350d3a 0x3409781350052)))) (q (q (q (w 0x294c31d400d8fea 0x217c07d85d5025a 0x19ec3bf402988fa 0x20940b681bf12b6) (w 0xa41b587b705fe 0x1fdc130877e825b 0xbfc41285d5039a 0x4b43f0836b0f6e)) (q (w 0x3401481ef0ff2 0x3411481b10fea 0xa641887dc801b 0x4b62688ad10d99) (w 0x1812063c1b7018d 0x4be2f688870dde 0x193c3538c130679 0x14e02980570c96))) (q (q (w 0x84a09ac1630449 0x12bc038415189c6 0xa6406e833511ca 0x16f41d740718966) (w 0x174129822081bb 0x1762428163038e 0xbd2033c11d00cd 0x5b60b181230336)) (q (w 0x66e246807d1745 0x1faa0d8c8290435 0x248c3fa41b78bc6 0x342ec878c83df) (w 0x7be0f787f50bf2 0x912109c08d0fa9 0x6fc22c400d801a 0x8962638526842b))))) (q (q (q (q (w 0x1eda114c3b90add 0x2f424880e1042a 0x1f1c0d2885b0532 0x17e40f787f50fc2) (w 0x952070c26d001a 0x103a07dc0fb0856 0xcd448f84ad0976 0x14cc274822d0bda)) (q (w 0x175c3f484cf15a2 0x129400487ef0916 0xcd40e180d5123e 0x1fd4006826d0f8e) (w 0x7ba004c0e103de 0x1fd400487f9032e 0x3ec3b3400981c2 0x50e0a187f881f7))) (q (q (w 0x1d9c0e6848f01f5 0x2c43d80a281f7 0x123c17f8ab11286 0xac43db40a3839a) (w 0x2407d87670146 0x3843fa81ef001a 0x243b381cd0286 0x263fa81ef01c2)) (q (w 0xb2a006c0b90e55 0x177c3c140a38242 0x3ee418877281c3 0x4864098165059d) (w 0xfe2b4803f0ad5 0x4041f681090e45 0x4ec3e9410197f2 0x4ec3de41438fe6)))) (q (q (q (w 0x4ec3ec41658f5e 0x5e418841978ffa 0x73637389b4834b 0x7be19f859f1791) (w 0x1f9a10ac1890f61 0x2f42122c7cf0276 0x73407542558566 0xa9c5fc82890952)) (q (w 0xd745df40eb856a 0x111c05140a18142 0x15441ad8a930076 0x28e06080d10566) (w 0x1c4207dc0fb0831 0x1eea0e6c2b3146e 0x21242c64047808e 0xd6c1f94261867e))) (q (q (w 0xcc41df8a9e84db 0xa9c2fa82e08577 0x17ba161c2b306be 0xd44426803b04da) (w 0xcd41ad8a9502f6 0x1fc40f9877c82f7 0xad419582ca83e7 0x524019814e84db)) (q (w 0x7c62e781f0859b 0x17a168c5df0f99 0x17e0a4814f059a 0xb861ad850b1161) (w 0x1f4203dc34900f5 0x662176c7ed0276 0x1f543db81410766 0x1aa065c0cb0fde)))))) (q (q (q (q (q (w 0x150456884871682 0x1f840ccc14108ee 0x83c06581f30faa 0x1f5409d87f88197) (w 0x32e00480cb03e7 0xadc1dc80b30301 0x606019801312fe 0x1464289804907b9)) (q (w 0x6040a7404993c2 0x6060dc80d51032 0x11bc0fd84e91419 0x32a17ac35b1162) (w 0x50402440cb905a 0x149c02d8b0485f3 0x17cc30a8529169e 0x8c43768bbf0ba6))) (q (q (w 0xadc1dc80b316e2 0x5240a78033012a 0x1b542d48059041e 0x88c0dc857f0e0a) (w 0x72202dc0cb0bbe 0x1dfc3f0874f09be 0x83c17ec715012b 0x32c2ef805b0446)) (q (w 0x32e0f9800880b7 0x2409d805b0ff1 0x16e3fb82130fee 0x73217fc5ff036d) (w 0x2a5415d837f064a 0x35416841cd86b6 0x6e43ad81cd0262 0x3e2168c0090276)))) (q (q (q (w 0xadc08a853d13ee 0x1a6c02f811900ae 0x197432886e10d1e 0x53c16686ab0d4e) (w 0x241a484390292 0x28411180578372 0x16c16885df08ae 0x17c0c087c680bf)) (q (w 0x16c16884570bbe 0xee43b2804e80bf 0x25fc02b82b70166 0x53c00980330302) (w 0x177c3e680d51032 0x115c09d82d100be 0x13e0dc800900b6 0x17e0dc875b0399))) (q (q (w 0x2343df80d500ad 0x15e02f85df0142 0x892050c1810f7d 0x3bc27886570ab6) (w 0x177c10780570142 0x13c02d805f0372 0xcc4192825480af 0x95202fc2b3146e)) (q (w 0xdfc426825b06aa 0x6e4098805f070a 0x151202fc2b3146e 0x15c050c5df0032) (w 0x8a2027c009009e 0xe0a02bc0090b0e 0x53c08282310f26 0x1edc11181b90292))))) (q (q (q (q (w 0x17a40c880570bbe 0x13c02d836b0372 0x79c44e40578012 0x114425884a705da) (w 0x2cc05588a316e2 0xb344bf8753056e 0x1f3406a88190e2a 0xb4410787850bbe)) (q (w 0x6e402c84570276 0x15c00480a10012 0x23ba027c05b009e 0x15e06a81e50116) (w 0x1b5410880b303d5 0x15c34586930c82 0x8244af405781aa 0x16600480d5006e))) (q (q (w 0x16cc100835d0d79 0x68c0a3408b8b0e 0x304c05a865100a6 0xdfc2e585cf056e) (w 0x71454b826d0e6e 0x33419981ad0aea 0x17cc517884a80a7 0x158c21683f107ae)) (q (w 0x2ae45882b30b62 0x112c30f85c70de5 0x1d6a059c35b151a 0x2cc2d080ab036a) (w 0x97c58a80150986 0x2ec432786f50e0a 0x261c01d83490cbe 0x28c42b87350aa2)))) (q (q (q (w 0x115c159835b0576 0x2b1c2d883a8802b 0x7742e780ab807e 0x194400180010232) (w 0x1a8c34c86ab0dc2 0x1c5c2b640018692 0x193c001c03713ce 0x408a85cf056e)) (q (w 0xd24355864d0d16 0x25fc5ae814a8003 0x173c15b81df0006 0xcc40da82cb059e) (w 0x2aa000c0010872 0x1a8c34c86ab0dc2 0x14c00a80008007 0x91c3ee40ab88ae))) (q (q (w 0x4dc0e1823e816b 0x1eb43ba80f988ee 0x2ac05a83150bbe 0x2ae22b8053002a) (w 0xdc0a5803512bd 0xd241168003140a 0xde29e800908ae 0x177c07d80f90f59)) (q (w 0x2ac01b86df062a 0x13c22b8053002a 0x1b74385401580b6 0x15a4205870909f2) (w 0x186c30f85c70be6 0x203201bc5b306ba 0x1c3c228843f09f2 0x2cc355801b0b62))))))) (q (q (q (q (q (q (w 0xd6c15d88d904ca 0x6e2e180d5006e 0x164001c22d0005 0x170c00d80010a7a) (w 0x115c01b801501aa 0xa00ac05b009e 0x402c853d0692 0x7406a801b006e)) (q (w 0x2400a86eb03ee 0x82a000c05b009e 0xcc02b4003809e 0x3540a4814f0026) (w 0x4c0da80948027 0x160c0278003041e 0x84c02d80090002 0x173c02a821e8003))) (q (q (w 0xccc0d68a9705b2 0xe0048587019a 0x70c00ac8a308c5 0x1b7c18a801f0eea) (w 0x6e004808b0006 0xc00d80d505f9 0x7da001c0090116 0x400186eb0086)) (q (w 0x6004805b009e 0x4ec3f3801f0f99 0x52001c0090142 0x16ea00ac4df0352) (w 0x844382872f17a6 0x1ec35586ad007e 0x14f416080590eca 0x5400984390b06)))) (q (q (q (w 0x1b42a287e70f0a 0x241a4820f0892 0x1d4a009c00301aa 0x1c543f384df0392) (w 0x4c00c85450f0a 0xc22480d5041e 0x2402d804f0002 0x23c0b940018fee)) (q (w 0x18e4001c483052a 0x62400040138386 0x1e1409d8776802b 0x4ec02487cc8037) (w 0x237c3ea81410012 0x2400a81430002 0xfe00c87cc806f 0x1d6c1aa80c10f0d))) (q (q (w 0x99c6008335061e 0x1ac0c640438372 0x1e143de8179124e 0x41c00040498282) (w 0x1004042874e809f 0x12c212810d018e 0x27c27481290a52 0xfc28f85f90722)) (q (w 0xd4c0dc8267010e 0x2419a849d1802 0x12c53f87308097 0x1fbc0a08049009e) (w 0x2fe425281d30b36 0x10c4e68289054e 0x1274133827b053a 0xfc19a81b91802))))) (q (q (q (q (w 0x208c00a8037010e 0x288200ac0090002 0x27dc07540378266 0xdc17685830a7a) (w 0x30425b81d30b36 0x9d414482a717f2 0x6244e68009007e 0x1274133805f04f6)) (q (w 0xcd40dc88df1802 0x159a01bc0150002 0x1ad42944043896e 0xa5c0a6404989de) (w 0x19a45de8bf70b9a 0x12dc2548043058e 0x12602480c101a2 0x4a2025c4a315a9))) (q (q (w 0x17c0dc80490b06 0x273413a82890012 0x1274133805f04f6 0x62419a81b91802) (w 0x560008015006e 0x1f7c3e782f90f81 0xa14217824c806f 0x1eb2024c4d90906)) (q (w 0xeaa027c7af003e 0x110c2df845b021a 0x122029c3d509ea 0x42420a40498386) (w 0xe5c024877b103a 0x2f241f684a50bda 0x1f1c05e8335110e 0x130202ac009003a)))) (q (q (q (w 0x1ab4371870700a6 0x7402a834904c2 0x221c5e483ed0172 0x1f841078009066a) (w 0x156024877e80a7 0x83c3bf812d0ff1 0x15e004801d007e 0x5402980598fc2)) (q (w 0x7c416f40538002 0x1dec097853d0b06 0xe5c22a83870092 0x129400483350906) (w 0x221c06c87c7017a 0x334004801d066a 0x13d41d3871e80b7 0xb3c52481e30cea))) (q (q (w 0x36413e834904c2 0xcd44438bc907da 0x17c02d87e080bf 0x400a805300b2) (w 0x7c024881a80a7 0x14c06a87c7017a 0x160c05187b080b3 0x1f043bc80370486)) (q (w 0x1643e78245016a 0x5400480d5019a 0x4c3bb403780a6 0x2e40904013803e) (w 0x2944b982cf0a9a 0x16619a824f04c2 0x17e42f480130f8d 0x83c02c80090c1e)))))) (q (q (q (w 0x4e000803700a6 0x1de41a882430f61 0x4c3e787c1041e 0x14c000801500b2) (w 0x7c3ea4013806e 0x2400a824500b3 0x1f3202dc0530026 0x2402d80190aa6)) (q (w 0x1f6a02dc0130002 0x59202fc01f025a 0xa6440a84a501f2 0x17c00c87cd0fb6) (w 0x4c122805b0036 0x5419a8053006e 0x5fa009c0010012 0x98416780b903b6))) (q (q (w 0xcd406a82990976 0x400987c7002b 0x90c3bc403780b2 0x8540c487cf041e) (w 0x543e04045808a 0x40098189008a 0xcd40064015806e 0xde024877a801b)) (q (w 0x3661c82610019 0x17442df8c69025d 0x4242bf8175027e 0x246405c810107da) (w 0x3342f68335110e 0x5400680d50312 0x7cc006c0130002 0x158012))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83571205644313),(1,140752589594784),(2,2535553769544134258025677606682648),(3,66527433515093),(4,983093),(6,83571406970905),(7,279253415614423062),(9,83566440808473),(10,83568655507481),(12,17114497145),(13,702630819223224348),(14,123703179010133),(15,15101255893),(16,12281348129),(18,1134992871695753236),(19,1148544363044741160),(20,8412683688641710293088),(21,70126110225840184721842312),(22,172883549220833401560147327164802207653912),(23,53332421566493),(27,8412728724635635187740),(28,12819292332),(29,34088551882759),(30,972894631326097541),(31,116556689252436),(32,9297717512285738139702),(33,1837537373954220110),(35,117659959001142),(36,123709353599124),(37,68725651185709),(38,69521425955105633276846121),(39,1013409977488539702),(42,123709353525276),(43,1013379191229816857),(46,1013427026428895272),(48,9150287705672744869909),(49,828746454008995975),(50,2576175541549400078886664677982240),(51,824242854582886440),(55,14430101657),(56,563003285439946802),(58,9371900838335818244189),(59,5030572426814613989120105539313717),(62,10268778536),(63,572008833413980207),(64,100615851245715),(65,7674624745370176069767),(68,572010484829167648),(70,2072663),(72,968378385771470900),(73,1703858596130952297462712003371026),(75,572025878998401084),(76,88520954478620),(77,240187571588616416826824531985),(78,968375085693083700),(84,1135030261600657456),(86,2535541386214584808419358486347780),(87,1270064574820999191),(88,562980193548214313),(89,314470019275912677502579228716),(91,309511305913497259296292077593),(93,118208037281844),(95,8412152194057900466201),(97,563003285440004116),(100,257522056758416179545309093929),(101,8456421429),(103,68725181227033),(107,212944427136669988867688013830),(109,414377898989232157),(110,1148545463832141990),(111,37782031195214961937973272),(112,117108458356764),(113,69827377668125),(115,84122639949876),(118,968361891083747463),(119,8322211925),(120,86321931657268),(122,215419098289421144135301373970),(123,968391030155190312),(126,69218862224589580804358277),(127,309512818251381413798393987076),(129,7822122130718134927413),(135,614083245963674894762587095093),(136,1040457422433624104),(137,69825498636343),(139,17115838899642535749075121038485159960),(141,95118829191208),(147,84122639843380),(154,69822218280196380820168744),(156,968374534258720808),(157,17114521721),(160,15638257704),(162,8389402653),(168,9335011863685711954065),(169,38388006931717495716503634),(176,698236568946338024480699547666),(177,101717107744808),(178,819724409534857270),(179,572025875844210733),(180,1008923420962299957),(181,101717106917416),(182,1148541612319776808),(183,27808467073957205939494936),(186,2535571094356827459098052686889001),(187,562984041973194793),(188,127005875298344),(189,4686035991958338838552),(190,418865005472260125),(193,101715093651496),(194,954848891298914388),(195,20771215915286340538405503059441713176),(197,8560118009300832550952),(198,8560081975006121230376),(199,569519521424225352752196542505),(201,1116994424627699753),(202,8560320643241886785589),(203,1134976383652405334),(204,127008694263848),(205,1013411083510292520),(206,8560257632985922347048),(207,65289853135181856356343849),(208,7969961814928018055304),(210,70126220757639103253241896),(211,563005484933161013),(213,4686036000757518884886),(215,436895896790343705),(216,614083548195143309218628534325),(219,138552760303716),(222,572025878663061551),(231,15101255764),(234,20771641863224014104114108463463940100),(240,8412674646252512837656),(244,2089298657723290842374773225496597),(246,959367336212602920),(247,572025878931218477),(249,8456708182),(250,69822142816288),(252,117108458160156),(255,37782510923150869070675997),(259,222105577119788),(262,8302025743849005252761),(267,7969961814378262241429),(268,968374535735943208),(269,614083548195143309218762883125),(270,118209782341767),(272,65289853400928323191906440),(275,8302007728897048944790),(279,468396903785209861),(282,9298113859840010592280),(285,572025878662987793),(286,1744948),(288,70126220505421030774784055),(289,118211795673245),(290,1008875593884500054),(292,77682044212921552397172872),(293,139103523487844),(296,391858251249393671),(297,959350843269783592),(299,572025878998384695),(305,55528894382125),(308,76772545497186835041386549),(309,529902717759412028285227819061),(311,127008962699430),(312,12396648918379894784076),(313,309511305987302251089151295506),(314,68723436593172),(320,572013781216280623),(323,671106171855609901),(325,65289632094028340084744325),(326,572025878663045173),(327,4612172464368526991401),(328,29017651170518961356374044),(329,4464575966838652018696),(333,68727664844845),(336,572025878998343733),(337,3320778767723590533169),(340,7896161326732369788982),(343,572010482681421853),(344,572025875844210729),(349,69822679785517),(350,76167972019532010070442038),(351,88520953921552),(353,2576175530063202664345054533058581),(354,224858516987950),(361,846777896022474804),(363,373889023844109959390608637956),(365,14430077081),(368,314467599726956802538291429416),(369,27203708975711215706963988),(371,64078381673879059237888041),(372,65289927183388373549121576),(373,2576140873485902440573578494033964),(378,70126220901793326004887605),(379,101717107744820),(381,828762946816933920),(383,76170185507176381109674025),(385,136901614051380),(395,68722496970784),(396,4612122914324514005045),(397,571990141984759834),(400,3136266277794537988117),(407,126459139006569),(411,4686036001857030864941),(417,1040449725718012039),(420,3959857172),(422,139100905775156),(424,68723168157716),(434,46732935602205),(437,572013781216305193),(445,2072628),(446,68727664525357),(454,802221719300356454291347898377),(457,29017724939481407440912404),(462,66497856775238581174181940),(464,828757449729155124),(475,963856090553565245),(477,27203708975711764993114141),(480,69827377619015),(486,69827377766429),(491,224306412503116),(496,27808430162463454560198676),(498,563017030140936269),(500,314474553005990655443782287404),(503,7969822190145161437236),(505,3173222820734921252885),(507,1067471872701546632),(509,968374536943902772),(513,614083245963688405561469206581),(519,38387896242240906133602348),(521,7969817686545534189704),(546,1906761929699564254969570930106372),(558,104465886814260),(576,1745020),(610,572010484829167671),(617,85768417222709),(619,391843407506776071),(630,118208037330996),(640,314466089750377500405987090461),(641,314474552489441285133971152949),(658,14905541237433698803765),(664,1135023664799686749),(673,999917329071923353),(674,1144053407936053374),(676,628943666104074446298487201845),(677,1040453574142926998),(681,68725181423645),(687,255041944553902433571421962244),(688,7896161326732369723446),(696,118207768854673),(697,534854476883333206077973372969),(701,38386567995581362793119768),(703,1819524072003149856),(712,117110202990646),(721,1040449721691324548),(726,127008022667411),(731,53332421566486),(732,9371981942711529709673),(736,4095636603756207259692),(740,314473645979548500905083387948),(754,1876020),(759,25388807397082652425232390),(763,51682885427219),(765,571987392802971689),(766,4612140932571314167849),(767,454896551404675113),(774,76776124715052714621108412),(776,463901001746030614),(785,53332153114644),(789,752682354924100121502851080197),(792,4685968444013792444464),(803,572010483016982557),(805,218254266122244),(810,468429892288651341),(812,24741763350557),(813,18135842833756429687619590),(816,65288783485251954930679940),(818,572024229395554336),(826,3320765255823988736044),(828,85771571437601),(831,3318043),(832,3350811),(835,563017030140862524),(842,414377898989232148),(848,37782510945688110338900000),(851,217707194990636),(854,224854020571180),(855,549710667369640007405794680873),(860,29139809837073),(864,37478951172067865758367772),(868,972878685320454292),(871,1139528367697477686),(872,3252549),(880,3318087),(882,222657145061452),(890,3318097),(894,572017632728244265),(895,1787975784867209222),(902,1013427027301343385),(909,138548934582325),(918,563003834994483255),(922,32989040254996),(923,29140279623709),(924,2109620692289712716710386317246500),(928,1824004580007124998),(940,279256165937225769),(951,53330340814865),(967,972878685320454279),(971,7969714102104837243013),(981,38388006882170751916015677),(1024,84122438606985),(1027,69827377741886),(1028,51682885672982),(1029,68726255427661),(1030,69825297276990),(1032,10268852361),(1038,572025878998401077),(1040,34088551882774),(1044,10268893316),(1046,1015895),(1050,119307280056406),(1052,572025878663061566),(1054,9371959417022582866041),(1058,118210855846020),(1062,32989040255012),(1063,121510330744989),(1064,25993934493259411985842180),(1070,69825297080375),(1074,1044953874564694152),(1075,119307280253014),(1079,69825498669118),(1085,100615582834820),(1086,563017030140600349),(1087,117108257235078),(1088,972861642219094161),(1089,68723033915428),(1091,69827377725500),(1092,69822679760934),(1093,86321931657350),(1104,572010484829143110),(1105,139102919516317),(1106,69822679744544),(1110,3837377660034230853670),(1112,69822679785510),(1114,572010485164728345),(1122,2039860),(1128,572010484829167686),(1131,563017029335531597),(1144,104466222637213),(1150,436900846605959197),(1162,30240126844950),(1164,68727664902197),(1170,86321730322579),(1174,69827377741879),(1175,4095636594410358423596),(1179,572025878663061559),(1182,38387490413869084560539692),(1185,7969822190145430036613),(1191,125352446599209),(1202,69827377872958),(1208,15089819488501457166344),(1211,752158315597078564),(1219,34088551653395),(1220,572010485097603104),(1225,127008023158934),(1229,69822679752751),(1237,69825296998447),(1238,405368501919383568),(1239,69827377455136),(1255,118761685704839),(1260,8523595835),(1268,8389361723),(1280,7969822190145161560196),(1284,1824027674583752780),(1285,1783495277937418316),(1290,563003286043754525),(1293,454893802491289620),(1300,69827377872990),(1307,56628540227631),(1317,53332622876701),(1321,15101255833),(1323,999917878961954969),(1328,118761685311583),(1329,7969822190145161560199),(1335,563003285842878496),(1347,68723637919776),(1348,53330475032593),(1350,69827176546359),(1353,69822679760918),(1354,69822679785494),(1355,29140413816852),(1362,81917643251765),(1373,7969880750134456926341),(1376,30829748465705265861550086),(1385,572025878662783005),(1397,68723637723161),(1401,572025879535558743),(1412,114905475432480),(1416,1837521980522930254),(1461,68725987065885),(1474,120960574496901),(1491,855785096552431769),(1497,29319882602901320837275694),(1507,4706083593994918242252236141019272),(1508,69827377856572),(1511,454896551270432809),(1514,572024229798355023),(1545,222109872152620),(1551,238713322386726929),(1561,53332018634781),(1567,6612323053149434420283905973493782),(1592,382836208453361669),(1601,454892702174257172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa3c2fe83ed0191 0x3402b8014808b 0x242c48044801b 0xa9405b4045866a) (w 0x17e43f080a90372 0x3400a80130002 0xecc17a40018ece 0xaec059400d8282)) (q (w 0x1c21e81528027 0x7b443d401581de 0x14e0bc816305e2 0x409e80d7152d) (w 0x15e1ad803b0566 0x1f843ea8a530001 0x16e092800080b3 0xd4c0b18179174d))) (q (q (w 0x4150881d0f5e 0x1743db405f8fa6 0x743e380010fc2 0x1ae00480590fc2) (w 0x1ac02c82a11059 0x1fe40b687b680d7 0xcd4552406d8002 0x92203dc5df0fee)) (q (w 0x2162428b850732 0x214414807b02ad 0xfc24281c70006 0x1643f08009003a) (w 0x1b40a0800100fa 0x92001c7e100d6 0x9600080bd01e6 0x40ac825302b9)))) (q (q (q (w 0xe00187ee807f 0x1eba035c12305e1 0x168a029c00100a6 0xecc1a1819d0732) (w 0x14e00080530282 0x3741c2884f0e35 0x21ec3fc829d170a 0x884178818b0352)) (q (w 0x177c3db816302f2 0x504000807d0912 0x3cc0df81b080db 0x2b4c2528773170a) (w 0x6940238335110e 0x115c244814100da 0xc00085e900a6 0x12029c0090ab2))) (q (q (w 0x160018001027a 0x4f416485ef0595 0x3cc0a8406d8002 0x1ee00080e10e92) (w 0x1f62042c47508d1 0x6ec274808500f6 0x9e414183830c3e 0x1b419282e104ee)) (q (w 0xabc15d88890076 0xc0008821020a 0xd6c15984490ab2 0x14c2ac82a100a6) (w 0x21600287f680f7 0x177c02985590892 0x90403d80878196 0x14c0a0808706b6))))) (q (q (q (q (w 0x1112029c5590006 0xb2400b8001027a 0x1f3203dc2b30596 0x24159801900e2) (w 0x2400c87f880e3 0xa0c31840878542 0xd240c682e1053a 0x15ec1f9816f03a6)) (q (w 0x222412081fb0f7e 0x1fdc2a2835b0576 0x4f403e8141010e 0x642ac80030002) (w 0x21e00482b300a6 0x1f341348125021d 0xac16a80190bd2 0xe1c23f811100fa))) (q (q (w 0x50400083b3033a 0x15640018053010e 0x34043402b8012 0xa343d6400d8056) (w 0x14c0068001026a 0xe2ac800309e2 0xae0b1817900d5 0x14c00680190f7a)) (q (w 0x1fda035c0010012 0x1fdc02f806b0006 0x1b3a001c06b0ab2 0x3400080030056) (w 0xc84404400380a6 0x3646884f10c46 0x219416d402b8f5a 0x11fc03e81410766)))) (q (q (q (w 0x69a001c0010006 0x13ac35686e50086 0x1ec1aa820709de 0x61c131833501be) (w 0xacc000813d146e 0x16224800503fe 0x86c02589e905ad 0x42f481a902fa)) (q (w 0x2439a80c505aa 0x96c2af4043866a 0x3140218385150e 0x1cd4426801700aa) (w 0x424482b3004a 0x11242ef8085066a 0x177c3fb80050fc2 0xfa002c00903e6))) (q (q (w 0x5e000822100ce 0x1eda01fc05d0fc1 0x2f43304005800a 0x129425b8b8505c6) (w 0xcd400084890d42 0x14a421382be8087 0x514537804309de 0x122400b81a900fa)) (q (w 0x5e01f800102c6 0x32c2408001000a 0x13d40be8290807f 0x201c1bf83ed09ee) (w 0xd6c19a8bc9110e 0x1eac33f81608087 0x21742928bd507d2 0x2140b385f700f6)))))) (q (q (q (q (q (w 0x13c42f6861d15e6 0x7bc1f488868097 0x1ed42c8833513b2 0x21f457983e50096) (w 0x177c224800309e2 0x112402140538bda 0x1fdc3db803f00a6 0x120400080170bbe)) (q (w 0x1c43f040178faa 0x1f3441e87bd01de 0x240018017004e 0x14e15087b4807f) (w 0x14c00a804b0f59 0xc278887d07ca 0x17b42fc8009002e 0x743e34015807e))) (q (q (w 0x5c00a87e1007f 0x3bc3e340158012 0x16e200ac017002a 0x3bc3f08581032a) (w 0x9c3e6883d000e 0x9e0048003002e 0x552025c00d0f89 0x6fc091840f050e)) (q (w 0x221c0c284b70952 0x12c03e83350d0e 0xb5400b800309e2 0x17b4000801502c6) (w 0x66c3f04017804e 0x400a8163002e 0x1d1200ac7d5105a 0x4940df80f300ee)))) (q (q (q (w 0x5145ea87730476 0x17a42f6817b00a6 0xc000813d08ea 0x2400a8457000a) (w 0x940878782802f 0x115c02b80010bd2 0x2400a8a95020a 0x9e00b85df000a)) (q (w 0x5c01385df0f75 0x9e02787b0802f 0xec036801f02d1 0xacc1ad8057152a) (w 0x9c00a84570892 0x112400a8457002e 0xd241754005800a 0xfcc0b782810026))) (q (q (w 0x409e87cb0fe2 0x21bc15d82b308ae 0x5e001801506b6 0x1bc1ee83df1279) (w 0x1dd403688a3064a 0x2ecc39a401f8002 0x16c400f83f302de 0x409e82810026)) (q (w 0xaec22b80570566 0xd6c437803b152a 0x298403f4013802a 0xd2420182e11116) (w 0x1f143be83f3037e 0x2a5408280170026 0x17a41ad80570576 0xc000800508fe))))) (q (q (q (q (w 0x1edc004801508ae 0xc8c1fb860c8027 0x222c2728735076a 0x228c20183dd017a) (w 0x6c09281bf00de 0x1f340b2819706ca 0x4ec22b85e90026 0x5403e847f0a3e)) (q (w 0x4e0008009000a 0x4f4146817b0f59 0xc640b240178002 0x4c19a80170f9a) (w 0x1400a813b08ae 0x5422b80590012 0x1f1c1408116800b 0x409e85830902))) (q (q (w 0x115c1ad82b30012 0x21144324013802a 0x1e5c20183dd01ca 0x228c23f807d00de) (w 0x1fc43be8125037e 0x17a400082af0026 0x160400480150006 0x137c1064013800a)) (q (w 0x20d43fb87e10efe 0x404c801508ae 0x1f841b281ce802f 0x1edc0098017002a) (w 0xd6c2ae89648027 0x17a42018000802f 0x5c029401f8012 0x4c00280031162)))) (q (q (q (w 0x5422b81f30f6e 0x3dc3e340038012 0x1600080150006 0x1447e84e914ad) (w 0x1f417481a90efe 0x400a800308fe 0x26419982fa800b 0xba40d48219000a)) (q (w 0x4ac0b1847f00fa 0xe00a80010006 0xc3b9836b0ef9 0xb3c0ed8590800b) (w 0x3cc00283330e6a 0x4e05e80030002 0x200ac2e70f59 0x242f481930342))) (q (q (w 0xabc3d640178006 0x4c00b80051866 0x242f4819302b6 0x6a009c0010006) (w 0x5941598a97037e 0x2f40ae84570026 0x242f4819302b6 0xf1a009c0010006)) (q (w 0x5c0818abb1612 0x64c0ae81a902b6 0x264c00180090bd2 0x152c27483b30b5a) (w 0x409280130002 0x5e0df801e8027 0x7e000811f01d2 0xabc199876f0e89))))))) (q (q (q (q (q (q (w 0x16b400f80050006 0x39400b401f8002 0x1200bc001023e 0x7c00a80171866) (w 0x2c2d680790006 0x4009807300d2 0x5941498752800b 0x2c2d680050fe6)) (q (w 0x14403c807300d2 0x4ec22b80010026 0x286a002c0090006 0x1f743e086a70dfe) (w 0x1d641378993064a 0x16c0fd82030fbe 0x22c42fd836b06b6 0x143d882450576))) (q (q (w 0x11fc004800308ae 0x67c3a840058002 0x15c438d876f0e9a 0x273c43f85df0486) (w 0x400480030bc6 0x2040054013800a 0x4ac0df879701da 0x1d1c60f8774802b)) (q (w 0x109c39f40178006 0x30cc4c485290dca 0x19e42bf8a09002e 0xc0958881002a) (w 0x5e00082db07be 0x1f1a00fc2170001 0x1400b801f09a6 0x67c02040138026)))) (q (q (q (w 0x11242f185df0052 0xb5422b80030012 0x1d2c35c8778802f 0x4ac0018881002a) (w 0x17743ee40278002 0x1de42a98c830fca 0x1f0401380bd003e 0x4c0018005002e)) (q (w 0x177c50a81968027 0x1f3403a80da802f 0x1f3403a8694804f 0x1400a80008053) (w 0x150c2748016802b 0x9c000800908ae 0x5400d81b30666 0x2422b813b0fce))) (q (q (w 0x196a00ac0050026 0x4001887f0062 0xccc0148333017a 0x2f400f801b0366) (w 0x115c00987e7002a 0x11fc00280090276 0x1ae400140058002 0x452980048027)) (q (w 0x6fc4a18a00800b 0x177c17f80250e36 0x64c00180010912 0x1402380030bd2) (w 0x4f40bd40158012 0x5449b80178002 0x200407e800a803f 0x51400d8093014e))))) (q (q (q (q (w 0x1d243e881d300c6 0xd443b785ff109a 0x409e826b066a 0x240588449000a) (w 0x8ac61f401b8006 0x13bc3088915015a 0x1ec2f781d90dc2 0xd444418145040e)) (q (w 0x409e8177066a 0xc15984d70162 0x64c224801f0036 0x2400a80030bd2) (w 0xc02285908037 0x6c00287af0892 0x178c3e8401b802a 0x240018005033e))) (q (q (w 0x7e200fc001090a 0x57c00580230e1a 0x29c062809914c6 0xd641aa884d01ea) (w 0xcd41a88025033e 0x17e4004800302ee 0x7c00087e1090a 0x5400185e90326)) (q (w 0x7e00d87e10012 0x121400f819f0b21 0xc000801b0fc2 0x9d200ac0150012) (w 0x6e000813d0586 0x16dc23083c10a05 0x9cc325822f05ba 0x13c400d85f70d4e)))) (q (q (q (w 0x2c42fd8ad31072 0x6e00182b309ae 0x4f42f181e1006d 0x8e00287d4803f) (w 0x2034497840d1141 0xdac1ad885d0c3e 0x17ec01184f10576 0x6400187f70a8a)) (q (w 0x1400a87e10552 0x5ec3ed40258012 0x40128019027a 0x2400280150552) (w 0x1c00d87cc804f 0x643f08025004e 0x2400280150552 0x1fdc04680228037))) (q (q (w 0x20f400b82a8804b 0x2400a80190036 0x10a00bc025000a 0x20f40128017000e) (w 0xaa400c801b0a3e 0x560048005002a 0x5e1cc828b0079 0x122403c815710f6)) (q (w 0x2b04368838c8037 0xc9413f80350d4e 0x2a2445682390662 0x5416a82ab0ede) (w 0x76c0048023000e 0x5c15e40278006 0x122403c8157023a 0x1d440e580f305aa)))))) (q (q (q (q (q (w 0x1f842f187eb004e 0x407085df002a 0x40798048802f 0x1d3200bc0e1002e) (w 0x1dbc00385e3008a 0x240018023066a 0x52013c7e1002e 0x40e580f30036)) (q (w 0x114001401b804e 0x9e0048023000e 0x5c013801b03f1 0x12140cf801e8037) (w 0x5c00180090002 0xad439c40178036 0x3245e783d10b9e 0x1cdc0db829f03b6))) (q (q (w 0xbc19981b3028a 0x5c2ef8003000e 0x6e3f080090046 0x2f40e880790825) (w 0x6dc0098c830ea2 0x121400b85df0006 0x4e00d80150002 0xd042b985e30fd1)) (q (w 0x121400b80030026 0x1c3e380010036 0x253a000c0090046 0xc00480010bc6) (w 0x16040ca87be800f 0x1400380138002 0xc158802a802b 0x15240128015000e)))) (q (q (q (w 0x1c00c80010b02 0x20f200ac0250012 0x543f085610562 0x640018005004a) (w 0x3fa00ac009000e 0x9443f081bd0966 0x7463887f702ce 0x1f443f687b3087a)) (q (w 0x162400a87c30496 0x1c00c80030002 0x9200ac0050012 0x4e00280070026) (w 0xcd448c89d902e9 0x15dc1d188a10ba2 0x6f457983e50b5e 0x1f343e285ed09e2))) (q (q (w 0x9400085870b02 0x2400380190006 0x42c081950026 0xfc0114013804a) (w 0x2400380130fc2 0x7400687e08027 0x4c3e187d10fda 0x1c00c801505aa)) (q (w 0xc00280010b12 0x13a435740018012 0x1600085e48007 0x24b2003c1cf0fa9) (w 0x17b40fa89af0b92 0x36000823c8013 0x201a009c0011189 0x13b2001c35b0006))))) (q (q (q (q (w 0x18ac4b840158002 0x2824588864b0d66 0xc4c42e86651416 0x97425984b10d82) (w 0x1acc15640178002 0x13cc1f0809b0e82 0x42c00b85270a56 0x261c0d7899b04ba)) (q (w 0x22944c4800f06fe 0x222007c1b906b6 0x41d040178372 0x7e00082d28037) (w 0xdea011c00101cd 0x41a640258002 0xa600080ba804f 0x2fa015c0010d81))) (q (q (w 0x41f7402f8002 0xd6000845c8063 0x49a01bc0010139 0x417b403b8002) (w 0xfe0008302807b 0xe72020c00101e1 0x40c140438002 0x860008020808b)) (q (w 0x46a023c00102d5 0x41fd40498002 0x13e00081388097 0x1fd2000c0010121) (w 0xdf401640518026 0x1bf42d985b11112 0x7441e85ed06b6 0x562016c2050032)))) (q (q (q (w 0xc4414800b0046 0xce42e040238f1e 0x25c40389650652 0x17cc249861c8063) (w 0x4fc46b839280a7 0x15644482e50ba2 0xc6c34080af1525 0x19d41eb82b90652)) (q (w 0x874478825880af 0x1e0202cc0290016 0x16202dc04101c6 0x1f1a02cc0270072) (w 0x1954151405d801a 0x292c295838309e6 0x12d40d98647064e 0x1dfa02fc35b10de))) (q (q (w 0x1743f4805f002a 0x17e3db8767000a 0x18e32a83bb0a01 0x11fc03e83b3178d) (w 0x16040928045065e 0x1402e844900be 0x1402f894f0ece 0x3c3db405f8fc2)) (q (w 0x17c3f08005005e 0x974015400f80ba 0x3e00787f480bf 0x292c40389ab00bd) (w 0xd4c1c1837f13b2 0x17e010813705de 0x11fc03e803b02b5 0x1d9c02780470256)))))))) (q (q (q (q (q (w 0xbcc0eb89768077 0x2a243b783530056 0x20c005402b8556 0x1cf40e0804300b2) (w 0x9c2c480290056 0x12cc11a84250ec6 0x149c294803d094a 0x4dc224805f13b2)) (q (w 0x140b8802103ea 0x2a241ab802a804f 0x1fda015c02103ea 0x1662598043804a) (w 0x5600280150ec5 0x19e2f682c50c0d 0xf5c033802b1359 0x14ac00a85890caa))) (q (q (w 0x5c401384f300b2 0x844c481f5026e 0x292c01e8754802b 0x63c178402780be) (w 0xf4025847f0a96 0x1964031852a8057 0x1d8c3aa8589096a 0x9c27484f30056)) (q (w 0x26240fa8137002a 0x5601d80050042 0xbbc005801b0071 0x13c02381370052) (w 0x14ac27983e08017 0x7c29880bd0a4e 0xdfc02480250646 0x2c17783530072)))) (q (q (q (w 0x540178047026e 0x3c010805d0892 0x56a00ac7e1000a 0x10449288671022) (w 0x6e3b4812b007a 0x6c3c083cd0085 0x1fec19d80c28037 0x2c3c08061004a)) (q (w 0x1f8c00d813d005e 0x1402e800f002a 0x44c005c0130faa 0x56416800a801f) (w 0x304c1f486f504e1 0xd5c2d8833707ca 0x160c29e88071452 0x143f485ed09e2))) (q (q (w 0x1fbc09a87b68037 0x1fd400d876709e2 0x3e007800b002a 0x14a411d84a91359) (w 0x6e41f28665116a 0x3c2f6800b09e2 0x192007c0130086 0x17b41f281bd062e)) (q (w 0xaa200dc00b09e2 0x6c01087b30b12 0x140058457126e 0x55404088108037) (w 0x1e0401e81bf0246 0x131402d8b6b0f72 0x13c400d87c90ed2 0x5c3e4401f8016))))) (q (q (q (q (w 0x54006801b003e 0x1fa2005c00f0016 0x4c005400f800a 0x1541c1400b8fc2) (w 0x2c28f899b0506 0x2a34496841106b6 0x20d401140158bda 0x114005851f038e)) (q (w 0x440198850802f 0x7f411b82331112 0xc40d5829f0023 0x1624021835b0006) (w 0x15640264003801e 0xd4c403803109d2 0x7d4000804b05e2 0x11ec010812b007a))) (q (q (w 0x11ec00187b70016 0x600b80430016 0x240d583790021 0xd6c01682570062) (w 0x10c2f6829b0016 0x1efc00780170b12 0x1b22001c00d0002 0xdfc1db88350082)) (q (w 0x2600581c70a3e 0xf400483530069 0x400185610042 0x10c006800b0a3e) (w 0x71c01b40018ece 0x1d9c00587f5007e 0x752000c0010faa 0x14f4069872d03d2)))) (q (q (q (w 0xc41c9843f00a6 0x2bac00a880b00ae 0x201c208800b0a3e 0x261c2f6837d12ca) (w 0x73c1ad8001001e 0x70c11340038016 0x33c3db877f026e 0x11dc00080430006)) (q (w 0x600580070faa 0x42c48199065d 0x143ea800f0016 0x7402e400180a2) (w 0x4c000800b0fea 0x3400c40018ff2 0x987f50002 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h64 h79 h100 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z943,Z1957,Z3178⟩,⟨Z284,(R u21 Z1141 21),Z2259,Z3449⟩,⟨Z506,Z1434,Z2411,Z3745⟩,⟨(R Z692 u142 142),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2647,Z3958⟩⟩,⟨⟨(R u65 Z64 65),Z982,(R u101 Z1998 101),Z3245⟩,⟨Z401,Z1188,(R u101 Z2311 101),Z3506⟩,⟨(R u79 Z543 79),(R (R Z1496 u89 89) u125 125),Z2439,Z3813⟩,⟨(R u79 Z773 79),(R Z1763 u97 97),(R (R Z2775 u53 53) u56 56),Z4041⟩⟩,⟨⟨(R u65 Z116 65),Z1037,(R u57 Z2074 57),Z3317⟩,⟨Z462,Z1288,Z2351,Z3602⟩,⟨Z567,Z1519,Z2541,Z3900⟩,⟨(R u79 Z805 79),(R u100 Z1853 100),Z2852,Z4115⟩⟩,⟨⟨(R Z165 u36 36),(R u21 Z1081 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨Z481,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2373,Z3649⟩,⟨(R (R Z639 u5 5) u15 15),Z1571,Z2606,Z3931⟩,⟨Z901,(R u37 Z1906 37),(R u122 (R u121 Z2979 121) 122),(R (R Z4137 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z954,(R u37 Z1961 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z291,(R Z1154 u151 151),(R u100 Z2264 100),Z3473⟩,⟨Z516,(R Z1443 u96 96),(R u79 Z2415 79),Z3752⟩,⟨Z705,Z1729,Z2662,Z4018⟩⟩,⟨⟨(R u65 Z69 65),Z989,Z2026,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z408 1),(R u32 Z1196 32),Z2332,Z3522⟩,⟨Z547,(R u32 Z1504 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩,⟨Z777,(R (R Z1787 u33 33) u36 36),(R (R Z2801 u117 117) u120 120),Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1041,Z2117,Z3321⟩,⟨Z469,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2355,Z3610⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1536,Z2553,Z3908⟩,⟨(R u79 Z812 79),(R u100 Z1867 100),(R u57 Z2924 57),Z4121⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1103 85),(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨Z489,Z1373,Z2382,Z3665⟩,⟨(R u79 Z645 79),(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),Z3937⟩,⟨(R Z908 u17 17),(R u37 Z1911 37),Z3052,(R (R Z4144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z960 u17 17),(R u37 Z1972 37),Z3225⟩,⟨(R u79 Z334 79),(R u85 Z1166 85),(R u100 Z2269 100),Z3493⟩,⟨Z528,(R u21 Z1452 21),Z2420,Z3756⟩,⟨Z720,(R u100 Z1749 100),Z2682,Z4026⟩⟩,⟨⟨Z88,Z1001,(R u100 Z2044 100),Z3291⟩,⟨(R u1 Z420 1),(R (R Z1232 u96 96) u120 120),Z2340,Z3546⟩,⟨Z554,(R u32 Z1511 32),Z2482,Z3854⟩,⟨(R u32 Z791 32),(R u100 Z1798 100),Z2823,Z4056⟩⟩,⟨⟨Z141,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3326⟩,⟨Z473,Z1325,Z2362,Z3635⟩,⟨Z599,(R Z1548 u96 96),(R (R Z2563 u58 58) u178 178),Z3916⟩,⟨Z821,(R u37 Z1873 37),(R u57 Z2928 57),Z4125⟩⟩,⟨⟨Z181,(R u85 Z1110 85),Z2250,Z3425⟩,⟨Z497,(R (R Z1391 u89 89) u123 123),Z2388,Z3690⟩,⟨Z671,(R u79 Z1599 79),Z2627,Z3944⟩,⟨Z924,(R Z1931 u166 166),(R u57 Z3112 57),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z971,(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z370,(R u85 Z1170 85),(R u37 Z2287 37),Z3500⟩,⟨(R Z538 u15 15),(R u21 Z1462 21),(R u79 Z2426 79),Z3773⟩,⟨(R u79 Z761 79),(R u100 Z1753 100),(R Z2695 u120 120),Z4033⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1015 u28 28) u148 148),Z2052,(R (R Z3312 u96 96) u120 120)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),Z2345,Z3559⟩,⟨Z558,(R u32 Z1515 32),Z2486,Z3871⟩,⟨(R u32 Z796 32),Z1808,(R (R Z2829 u53 53) u56 56),Z4062⟩⟩,⟨⟨Z155,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2188,Z3352⟩,⟨Z477,Z1353,Z2368,Z3642⟩,⟨Z614,(R u32 Z1558 32),Z2594,Z3923⟩,⟨Z897,(R u101 Z1889 101),(R u122 (R u121 Z2975 121) 122),Z4131⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1130 21),Z2255,Z3441⟩,⟨Z501,Z1424,(R Z2404 u15 15),Z3697⟩,⟨Z683,(R u32 Z1620 32),(R (R Z2642 u113 113) u123 123),Z3952⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z3158,(R (R Z4164 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z944,Z1958,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z287,(R u21 Z1142 21),(R u100 Z2260 100),Z3469⟩,⟨Z510,Z1436,(R u79 Z2412 79),Z3746⟩,⟨(R Z695 u142 142),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2649,Z3959⟩⟩,⟨⟨(R u65 Z65 65),(R Z983 u81 81),(R u101 Z2000 101),Z3246⟩,⟨Z404,(R u32 Z1190 32),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨(R u79 Z544 79),Z1500,Z2444,Z3816⟩,⟨(R u79 Z774 79),Z1765,(R (R Z2776 u53 53) u56 56),Z4042⟩⟩,⟨⟨(R u65 Z117 65),Z1038,(R u57 Z2076 57),Z3318⟩,⟨Z463,Z1294,Z2352,Z3603⟩,⟨Z570,Z1520,Z2547,Z3901⟩,⟨(R u79 Z807 79),(R u100 Z1857 100),(R (R Z2855 u117 117) u120 120),Z4116⟩⟩,⟨⟨Z172,(R u21 Z1082 21),Z2201,Z3412⟩,⟨Z484,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2374,Z3651⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1579 u15 15),Z2607,Z3932⟩,⟨Z903,(R u37 Z1907 37),(R u122 (R u121 Z2980 121) 122),Z4138⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z956,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z293,(R u85 Z1156 85),(R u100 Z2266 100),Z3488⟩,⟨Z520,(R Z1445 u96 96),Z2416,Z3753⟩,⟨Z706,Z1732,(R u100 Z2676 100),Z4023⟩⟩,⟨⟨(R u65 Z70 65),Z990,(R (R Z2034 u36 36) u56 56),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z414 1),(R u32 Z1199 32),Z2333,Z3524⟩,⟨Z548,Z1506,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z788,(R (R Z1788 u33 33) u36 36),(R (R Z2802 u117 117) u120 120),Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1044 21),Z2135,Z3322⟩,⟨Z470,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2356,Z3613⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1543,Z2557,Z3909⟩,⟨Z814,(R u100 Z1868 100),(R u57 Z2925 57),Z4122⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3418⟩,⟨Z491,(R Z1388 u89 89),Z2383,Z3666⟩,⟨(R u79 Z647 79),(R u79 Z1596 79),(R (R Z2616 u59 59) u179 179),Z3938⟩,⟨Z920,(R u37 Z1912 37),(R Z3103 u123 123),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z962 u17 17),(R u37 Z1973 37),Z3226⟩,⟨(R u79 Z335 79),(R u85 Z1167 85),(R u37 Z2278 37),Z3495⟩,⟨Z532,(R u21 Z1456 21),(R u79 Z2421 79),Z3757⟩,⟨Z723,(R u100 Z1750 100),(R u100 Z2683 100),Z4027⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1011 u28 28) u148 148),Z2046,Z3293⟩,⟨(R u1 Z421 1),(R u57 Z1239 57),Z2341,Z3550⟩,⟨(R u79 Z555 79),(R u32 Z1512 32),Z2483,Z3866⟩,⟨(R u32 Z793 32),(R u100 Z1799 100),Z2824,Z4057⟩⟩,⟨⟨Z146,(R u85 Z1060 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨Z474,(R Z1335 u89 89),Z2365,Z3637⟩,⟨Z601,Z1553,(R (R Z2565 u58 58) u178 178),Z3917⟩,⟨Z883,(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4126⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1111 85),(R u100 Z2251 100),Z3427⟩,⟨Z498,(R (R Z1393 u89 89) u123 123),Z2390,Z3691⟩,⟨Z672,(R u32 Z1608 32),Z2630,Z3945⟩,⟨Z926,(R u101 Z1932 101),(R u57 Z3117 57),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z972,(R u101 Z1987 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z372,(R u85 Z1171 85),(R u37 Z2290 37),Z3501⟩,⟨(R u79 Z539 79),(R Z1470 u157 157),(R u79 Z2427 79),Z3774⟩,⟨(R u79 Z762 79),(R u100 Z1754 100),Z2753,Z4034⟩⟩,⟨⟨(R u1 Z102 1),Z1023,(R u100 Z2055 100),(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1251 57),Z2346,Z3560⟩,⟨Z562,(R u32 Z1516 32),Z2487,Z3872⟩,⟨(R u32 Z797 32),Z1811,(R (R Z2830 u53 53) u56 56),Z4063⟩⟩,⟨⟨Z158,(R u21 Z1077 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3353⟩,⟨Z478,Z1355,Z2369,Z3644⟩,⟨Z615,(R u32 Z1560 32),Z2600,Z3924⟩,⟨Z898,(R u101 Z1895 101),(R u122 (R u121 Z2976 121) 122),Z4132⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1131 21),Z2256,Z3443⟩,⟨Z502,Z1428,(R Z2406 u15 15),Z3703⟩,⟨Z684,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2643 u113 113),Z3953⟩,⟨Z936,(R u101 Z1937 101),Z3166,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z945,(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z288,(R u21 Z1143 21),Z2262,Z3470⟩,⟨Z512,Z1440,Z2413,Z3747⟩,⟨Z698,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2651,Z3960⟩⟩,⟨⟨(R u65 Z66 65),(R Z985 u81 81),Z2011,Z3257⟩,⟨Z405,(R u32 Z1193 32),Z2329,Z3519⟩,⟨(R u79 Z545 79),(R u32 Z1501 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u79 Z775 79),Z1782,(R (R Z2777 u53 53) u56 56),Z4043⟩⟩,⟨⟨(R u65 Z118 65),Z1039,(R u57 Z2080 57),Z3319⟩,⟨Z465,Z1296,Z2353,Z3606⟩,⟨Z576,Z1525,Z2548,Z3902⟩,⟨(R u79 Z808 79),(R u100 Z1865 100),(R (R Z2856 u117 117) u120 120),Z4117⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1083 21),(R (R Z2217 u105 105) u123 123),Z3413⟩,⟨Z486,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2375,Z3661⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1591 79),Z2610,Z3933⟩,⟨(R Z904 u17 17),(R u37 Z1908 37),(R u122 (R u121 Z2981 121) 122),Z4139⟩⟩⟩,⟨⟨⟨Z35,(R Z957 u17 17),(R u37 Z1970 37),(R Z3208 u125 125)⟩,⟨(R Z297 u69 69),(R u85 Z1158 85),(R u100 Z2267 100),Z3489⟩,⟨Z521,(R Z1446 u96 96),(R u79 Z2417 79),Z3754⟩,⟨Z718,(R (R Z1734 u33 33) u36 36),Z2677,Z4024⟩⟩,⟨⟨(R u65 Z71 65),Z992,(R (R Z2036 u36 36) u56 56),(R Z3261 u125 125)⟩,⟨(R u1 Z415 1),(R Z1205 u56 56),Z2335,Z3525⟩,⟨(R u79 Z550 79),Z1507,Z2473,Z3824⟩,⟨(R u32 Z789 32),(R u100 Z1796 100),(R (R Z2803 u117 117) u120 120),Z4054⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨Z471,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3632⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1545,Z2560,Z3910⟩,⟨Z816,(R u100 Z1869 100),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨Z178,(R u85 Z1107 85),(R Z2221 u123 123),Z3420⟩,⟨Z492,(R (R Z1389 u89 89) u123 123),Z2385,Z3668⟩,⟨(R u79 Z648 79),Z1597,(R (R Z2618 u59 59) u179 179),Z3939⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z3106 57),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z967,(R u37 Z1974 37),Z3227⟩,⟨(R u79 Z346 79),(R u85 Z1168 85),(R u37 Z2281 37),Z3496⟩,⟨(R Z533 u15 15),(R u21 Z1458 21),(R u79 Z2424 79),Z3765⟩,⟨(R u79 Z751 79),(R u100 Z1751 100),(R u100 Z2689 100),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1013 u28 28) u148 148),(R u100 Z2048 100),Z3296⟩,⟨(R Z429 u137 137),(R u57 Z1242 57),Z2342,Z3555⟩,⟨(R u79 Z556 79),(R u32 Z1513 32),Z2484,Z3868⟩,⟨(R u32 Z794 32),(R u100 Z1800 100),Z2825,Z4058⟩⟩,⟨⟨Z149,(R u85 Z1062 85),(R Z2165 u105 105),Z3328⟩,⟨Z475,Z1341,Z2366,Z3639⟩,⟨Z612,(R u32 Z1554 32),(R (R Z2567 u58 58) u178 178),Z3918⟩,⟨Z894,(R u37 Z1879 37),(R u122 (R u121 Z2973 121) 122),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1112 85),Z2253,Z3428⟩,⟨Z499,Z1422,Z2394,Z3694⟩,⟨Z677,(R u32 Z1609 32),Z2639,Z3950⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R u57 Z3118 57),(R (R Z4162 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z979,(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z376 u136 136),Z1182,(R Z2299 u173 173),Z3503⟩,⟨Z541,(R u85 Z1475 85),(R u79 Z2428 79),Z3810⟩,⟨(R u79 Z765 79),Z1756,Z2770,Z4039⟩⟩,⟨⟨(R u1 Z103 1),Z1024,(R u57 Z2067 57),(R (R Z3315 u96 96) u120 120)⟩,⟨Z459,(R u57 Z1254 57),Z2347,Z3561⟩,⟨Z565,Z1517,(R u57 Z2490 57),Z3895⟩,⟨(R Z799 u15 15),(R u100 Z1845 100),Z2849,Z4064⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1078 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3357⟩,⟨Z479,Z1358,Z2370,Z3645⟩,⟨Z616,(R u32 Z1562 32),Z2601,Z3929⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u122 (R u121 Z2977 121) 122),Z4133⟩⟩,⟨⟨(R u100 Z187 100),(R u21 Z1133 21),(R u100 Z2257 100),Z3445⟩,⟨Z503,Z1429,(R Z2408 u15 15),Z3742⟩,⟨Z687,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3954⟩,⟨Z941,(R u101 Z1940 101),Z3167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z946,(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z290,(R u21 Z1144 21),(R u100 Z2263 100),Z3471⟩,⟨Z515,(R Z1442 u96 96),Z2414,Z3749⟩,⟨Z699,Z1712,Z2656,Z4017⟩⟩,⟨⟨(R u65 Z67 65),(R Z988 u81 81),Z2020,(R (R Z3258 u123 123) u125 125)⟩,⟨Z406,Z1194,Z2330,Z3521⟩,⟨Z546,(R u32 Z1503 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u79 Z776 79),Z1785,Z2796,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1040,(R Z2086 u33 33),Z3320⟩,⟨Z466,Z1305,Z2354,Z3608⟩,⟨(R (R Z586 u28 28) u140 140),Z1532,Z2551,Z3907⟩,⟨(R u79 Z810 79),(R u100 Z1866 100),(R u57 Z2923 57),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z175,(R u21 Z1085 21),(R Z2218 u105 105),Z3415⟩,⟨Z488,Z1372,Z2380,Z3663⟩,⟨(R (R Z644 u5 5) u15 15),Z1592,Z2613,(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z906 u17 17),(R u37 Z1910 37),(R u122 (R u121 Z2982 121) 122),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z959 u17 17),(R u37 Z1971 37),Z3211⟩,⟨(R u79 Z331 79),(R u85 Z1159 85),Z2268,Z3491⟩,⟨Z522,(R u21 Z1449 21),(R u79 Z2418 79),Z3755⟩,⟨Z719,(R (R Z1735 u33 33) u36 36),(R u100 Z2681 100),Z4025⟩⟩,⟨⟨Z87,Z995,(R u100 Z2042 100),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1214,Z2336,Z3545⟩,⟨(R u79 Z551 79),Z1510,Z2475,Z3825⟩,⟨Z790,(R u100 Z1797 100),Z2806,Z4055⟩⟩,⟨⟨Z139,(R u21 Z1050 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨Z472,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2359,Z3633⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1546,(R (R Z2562 u58 58) u178 178),(R (R Z3914 u56 56) u120 120)⟩,⟨Z818,(R u100 Z1870 100),(R u57 Z2927 57),Z4124⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1108 85),(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨Z496,(R (R Z1390 u89 89) u123 123),Z2387,Z3670⟩,⟨(R Z669 u69 69),(R u79 Z1598 79),(R (R Z2619 u59 59) u179 179),Z3943⟩,⟨Z923,(R u37 Z1914 37),(R u57 Z3111 57),(R (R Z4150 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z970,(R Z1983 u167 167),Z3231⟩,⟨(R Z349 u69 69),(R u85 Z1169 85),(R u37 Z2284 37),Z3498⟩,⟨(R Z534 u15 15),(R u21 Z1461 21),Z2425,Z3769⟩,⟨(R u79 Z756 79),(R u100 Z1752 100),(R u100 Z2693 100),Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1014 u28 28) u148 148),(R u100 Z2050 100),Z3302⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),Z2343,Z3557⟩,⟨(R u79 Z557 79),(R u32 Z1514 32),Z2485,Z3870⟩,⟨Z795,(R u100 Z1801 100),(R (R Z2827 u53 53) u56 56),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z152,(R u85 Z1066 85),Z2170,Z3351⟩,⟨Z476,Z1352,Z2367,Z3641⟩,⟨Z613,(R u32 Z1557 32),(R Z2590 u113 113),Z3922⟩,⟨Z896,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u122 (R u121 Z2974 121) 122),Z4130⟩⟩,⟨⟨Z184,Z1129,(R u100 Z2254 100),Z3430⟩,⟨Z500,Z1423,Z2399,Z3696⟩,⟨Z681,(R u32 Z1614 32),(R (R Z2641 u113 113) u123 123),Z3951⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R Z3129 u53 53),(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z980,(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u32 Z1187 32),(R u101 Z2304 101),Z3505⟩,⟨Z542,(R u85 Z1481 85),Z2435,Z3811⟩,⟨(R u79 Z772 79),Z1758,Z2771,Z4040⟩⟩,⟨⟨(R u1 Z104 1),Z1036,(R u57 Z2070 57),(R (R Z3316 u96 96) u120 120)⟩,⟨Z460,(R Z1256 u17 17),Z2348,Z3599⟩,⟨Z566,Z1518,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3896⟩,⟨(R u79 Z804 79),(R u100 Z1850 100),Z2850,Z4114⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1080 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359⟩,⟨Z480,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2371,Z3647⟩,⟨Z617,Z1566,Z2604,Z3930⟩,⟨Z900,Z1905,(R u122 (R u121 Z2978 121) 122),Z4134⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1140 21),(R u100 Z2258 100),Z3447⟩,⟨Z504,Z1430,Z2409,Z3743⟩,⟨Z690,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),(R (R Z3957 u56 56) u120 120)⟩,⟨Z942,(R u101 Z1941 101),Z3168,Z942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
