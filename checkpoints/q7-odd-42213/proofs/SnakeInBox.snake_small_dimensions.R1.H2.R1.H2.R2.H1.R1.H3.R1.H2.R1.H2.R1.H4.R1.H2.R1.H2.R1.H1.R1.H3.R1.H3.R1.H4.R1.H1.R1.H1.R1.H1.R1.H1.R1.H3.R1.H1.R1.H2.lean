import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (lf 7010483411371519295630) (lf 106115557187741) (lf 53332690034775)) (node (node (lf 110512261111941) (lf 3342675) (lf 110512261111941) (lf 110512261111941)) (lf 1026919682631049348) (lf 106115691421857) (lf 130307497435301)) (node (node (lf 29138736029701) (lf 117657408552976) (lf 29138736029701) (lf 29138736029701)) (lf 3154436111) (lf 7315628109) (lf 2023635)) (node (node (lf 720660063086346376) (lf 136351522422836) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579116744491030) (lf 14765670596) (lf 141304358756543))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (lf 18143888220177) (lf 9298023808194401697948) (lf 123710025195679)) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (lf 127005875298439) (lf 13758931077) (lf 131407143297191)) (node (node (lf 12147925125) (lf 125354526933016) (lf 12147925125) (lf 12147925125)) (lf 35737416622121) (lf 7449731143) (lf 16577781975)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953493673) (lf 1108007568553951382) (lf 141304224555201))) (node (node (node (lf 11208302727) (lf 3277117) (lf 11208302727) (lf 11208302727)) (lf 106113677910161) (lf 34638307647519) (lf 9371954918371161129118)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 385069) (lf 127008023109831) (lf 8120770601)) (node (node (lf 87421443301523) (lf 136349911810076) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 1712209) (lf 17114816731)) (node (node (lf 88521223397525) (lf 126458199326806) (lf 88521223397525) (lf 88521223397525)) (lf 1531963) (lf 14967070875) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (lf 29139809902597) (lf 105015911309471) (lf 141302345375905)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 936859236700815496) (lf 69826438094895)) (node (node (lf 7895918115861830975622) (lf 98967321215016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125460) (lf 941365585509941392) (lf 1153060609606910172)) (node (node (lf 8117414157133615890572) (lf 1884262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 123709890977949) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (lf 8191210140627843072142) (lf 139100906021021) (lf 53332690001951)) (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 17248559293) (lf 1062975421309026468)) (node (node (lf 86321931657363) (lf 1179664) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122137102) (lf 15906513101) (lf 2056371)) (node (node (lf 10404224882845128286226) (lf 109963377180726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282290327) (lf 14765555860) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (lf 53330676293661) (lf 35738356244535) (lf 140202833862863)) (node (node (lf 9961593105864873598982) (lf 3342691) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1384489) (lf 47834058006599) (lf 1108012517094375590)) (node (node (lf 30238247673875) (lf 138548666662936) (lf 30238247673875) (lf 30238247673875)) (lf 11215841098488869093392) (lf 100949364644900102929432590) (lf 3080313)) (node (node (lf 33537319477275) (lf 138551351017536) (lf 33537319477275) (lf 33537319477275)) (lf 16711590057) (lf 1794139) (lf 1157564759124213952))) (node (node (node (lf 13355835527) (lf 3326271) (lf 13355835527) (lf 13355835527)) (lf 123705863938201) (lf 96111964126363120197550110) (lf 1585320401457348688)) (node (node (lf 114908697059469) (lf 3375481) (lf 114908697059469) (lf 114908697059469)) (lf 1532077) (lf 963883583378350214) (lf 68726792233005)) (node (node (lf 118208171548823) (lf 98966650126366) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 44535388905489) (lf 2072701)) (node (node (lf 103914386186381) (lf 139652339056726) (lf 103914386186381) (lf 103914386186381)) (lf 8254873627) (lf 1810525) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10773348923201055662084) (lf 140200551833775) (lf 9445746397716005126304)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 12684992677) (lf 745551) (lf 140203773452463)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 5839151123) (lf 1153060608667254972)) (node (node (lf 34636696870935) (lf 2031736) (lf 34636696870935) (lf 34636696870935)) (lf 35738221977629) (lf 15101305037) (lf 3490073)))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (lf 35736342749213) (lf 139101174472877) (lf 52232909938719)) (node (node (lf 7379454317793767399556) (lf 3277149) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 96218610196615) (lf 1459208065542299652) (lf 7449927719)) (node (node (lf 12147925139) (lf 86871619387416) (lf 12147925139) (lf 12147925139)) (lf 12819226791) (lf 15906611405) (lf 1126035161941164210)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (lf 12282405017) (lf 1540282755446358038) (lf 141304359002361))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (lf 53330676293649) (lf 35738356211743) (lf 122610245099679)) (node (node (lf 96217938927759) (lf 3178861) (lf 96217938927759) (lf 96217938927759)) (lf 26940786647049) (lf 56630687883271) (lf 6913040457)) (node (node (lf 30238247673863) (lf 100066027552796) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766697) (lf 14027448463) (lf 8523849851)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (lf 16711688345) (lf 8255135771) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677861009) (lf 106115691405471) (lf 1585320401323032608)) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703013) (lf 5436416071) (lf 130307497500845)) (node (node (lf 100615985488019) (lf 117658348077086) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 123709085573321) (lf 1711436586065690684)) (node (node (lf 121506840682645) (lf 136354475212896) (lf 121506840682645) (lf 121506840682645)) (lf 12819325107) (lf 68725987057741) (lf 3326221))) (node (node (node (lf 92919001325703) (lf 3342667) (lf 92919001325703) (lf 92919001325703)) (lf 125906229469349) (lf 9371810785588751548574) (lf 194620404039779)) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 1794255) (lf 139654017433774)) (node (node (lf 10330320810210796666888) (lf 139649252048936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148056213) (lf 1728659) (lf 1720444884832075838)) (node (node (lf 86441664369572614550798350) (lf 139654620758136) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311901) (lf 123709890863261) (lf 3293467)))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (lf 53328528793625) (lf 139100905971869) (lf 69825364353055)) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774343) (lf 15369576645) (lf 13208364209366475784230)) (node (node (lf 12147957909) (lf 105563317338136) (lf 12147957909) (lf 12147957909)) (lf 16040583343) (lf 5436465223) (lf 16712130743)) (node (node (lf 120407060603027) (lf 139650191573046) (lf 120407060603027) (lf 120407060603027)) (lf 16711688375) (lf 122609976533143) (lf 141304358969537))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (lf 106113677910173) (lf 69823350956063) (lf 140202699579551)) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (lf 11879653543) (lf 113812943986823) (lf 6912811049)) (node (node (lf 30238650327047) (lf 123155772080156) (lf 30238650327047) (lf 30238650327047)) (lf 864788446912544936) (lf 16040845519) (lf 8523833403)) (node (node (lf 51131384569877) (lf 138551887888456) (lf 51131384569877) (lf 51131384569877)) (lf 1116998272919437464) (lf 16846135515) (lf 3260675))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 40133852209159) (lf 40133852209159)) (lf 7084274890716363292816) (lf 140200686117047) (lf 141302345490593)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 114912455614661) (lf 138554371571884)) (node (node (lf 118208171532423) (lf 1294366) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 114912724066449) (lf 141304224768221)) (node (node (lf 8117288054694580748428) (lf 1867876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3178773))) (node (node (node (lf 92918464454789) (lf 3342673) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 1441187619047702576) (lf 59930162520101)) (node (node (lf 29138736029715) (lf 92368640737296) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 7315529805) (lf 679987)) (node (node (lf 1261025489527668744) (lf 117659824472116) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 14832787653) (lf 141304358985951)) (node (lf 87421577519247) (lf 68723570745373) (lf 16980353181) (lf 3490079))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (lf 8191075032088930599054) (lf 139101174472891) (lf 69825498701915)) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 12953575585) (lf 129757741859012)) (node (node (lf 29139004465157) (lf 123154966773776) (lf 29139004465157) (lf 29139004465157)) (lf 7449468967) (lf 7315496973) (lf 2023603)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 12282388647) (lf 14765670548) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (lf 35736342732825) (lf 9298023808194401632412) (lf 123710025162959)) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (lf 819750800968704134) (lf 15369543813) (lf 1108016365720846534)) (node (node (lf 6641530511650192507012) (lf 126454038577176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605737) (lf 5302181903) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 126456722931776) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953493657) (lf 1108003719927611542) (lf 141303956119745))) (node (node (node (lf 13355786375) (lf 3211583) (lf 13355786375) (lf 13355786375)) (lf 123705863954577) (lf 69823216672815) (lf 9371950412022486253726)) (node (node (lf 26939175837705) (lf 3359091) (lf 26939175837705) (lf 26939175837705)) (lf 483373) (lf 118211393151111) (lf 1941613)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 53331750412361) (lf 17114816699)) (node (node (lf 103914654638235) (lf 1753174) (lf 103914654638235) (lf 103914654638235)) (lf 4228358203) (lf 14698569883) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (lf 55528894308389) (lf 140200551866551) (lf 1153045214564942032)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 110514207752328) (lf 1648378493358686254)) (node (node (lf 7896026205551489900690) (lf 100066832859176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1387137825643986964) (lf 1008921229322190992) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 16980353243) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (lf 8191210140077751713934) (lf 106115557138589) (lf 69825498701903)) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540203047) (lf 106115557105825) (lf 129757741613220)) (node (node (lf 10268876947) (lf 136349106503696) (lf 10268876947) (lf 10268876947)) (lf 11879702695) (lf 14832738501) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 117659958689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 1761367) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (lf 35736342700049) (lf 35738356244511) (lf 123710025097375)) (node (node (lf 87420906365063) (lf 3391845) (lf 87420906365063) (lf 87420906365063)) (lf 26940786663461) (lf 56630687899719) (lf 1108016365720617126)) (node (node (lf 47830433718291) (lf 86871887822876) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14027448519) (lf 17249018103)) (node (node (lf 51129505521691) (lf 139650862661696) (lf 51129505521691) (lf 51129505521691)) (lf 16711590041) (lf 6376104027) (lf 1157564758855778496))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (lf 106113677893777) (lf 96114251527134608856825886) (lf 1585320401457348640)) (node (node (lf 114909770817677) (lf 3408249) (lf 114909770817677) (lf 114909770817677)) (lf 1532079) (lf 1035941177416278150) (lf 1639370194458083372)) (node (node (lf 100615582834823) (lf 100066161770526) (lf 100615582834823) (lf 100615582834823)) (lf 12282405043) (lf 53331750395921) (lf 68727732019293)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 3178761))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (lf 99517413531813) (lf 140200551833759) (lf 1153045214564843680)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 181425459019852) (lf 131407143362735)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 99517816152213) (lf 1522266157846519826) (lf 2089087)) (node (node (lf 52231030431771) (lf 2064508) (lf 52231030431771) (lf 52231030431771)) (lf 68723839311925) (lf 16980386013) (lf 3522841)))) (node (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (lf 53328528793629) (lf 139101174472861) (lf 69825364451359)) (node (node (lf 1155085) (lf 3293533) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 13758963909) (lf 6912794663)) (node (node (lf 86321931657349) (lf 92369177608216) (lf 86321931657349) (lf 86321931657349)) (lf 11745419407) (lf 15906480269) (lf 17114800375)) (node (node (lf 102815008792731) (lf 1490998) (lf 102815008792731) (lf 102815008792731)) (lf 16711606453) (lf 1540278906820018198) (lf 141304359002337))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (lf 87046201075363972919820304) (lf 69823350956087) (lf 140202699612319)) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (lf 3288670217) (lf 12027736546106405347334) (lf 6913040425)) (node (node (lf 47830433718279) (lf 105563585773596) (lf 47830433718279) (lf 47830433718279)) (lf 97318390276241) (lf 14966972615) (lf 8389615707)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (lf 16711491737) (lf 104576584825608357357961242) (lf 3195139))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (lf 123705863905425) (lf 140200686117051) (lf 141302345490653)) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 44535120453641) (lf 138554371768524)) (node (node (lf 118208171532435) (lf 123155906297886) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 114912858284177) (lf 1711436586065559612)) (node (node (lf 121506840682637) (lf 138553498501216) (lf 121506840682637) (lf 121506840682637)) (lf 12819325083) (lf 53332555702301) (lf 3326223))) (node (node (node (lf 110511187370119) (lf 3359055) (lf 110511187370119) (lf 110511187370119)) (lf 125905424130181) (lf 9371810785588483047582) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 14631420108) (lf 1007699)) (node (node (lf 1261025489527685140) (lf 100067638165556) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846776247694688404) (lf 14698602707) (lf 1720444884831944766)) (node (node (lf 86441664369572614550765582) (lf 139654889193596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 33538661785629) (lf 139103322218653) (lf 3440925)))) (node (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (lf 35736342749201) (lf 139100905906333) (lf 105785658228184424664121374)) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360903) (lf 13490495621) (lf 131407143526599)) (node (node (lf 99516339626117) (lf 109961363914776) (lf 99516339626117) (lf 99516339626117)) (lf 16040452239) (lf 6376005711) (lf 17114783975)) (node (node (lf 120407194820755) (lf 109964048269376) (lf 120407194820755) (lf 120407194820755)) (lf 12282306713) (lf 135804653068439) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 3391803) (lf 4765048839) (lf 4765048839)) (lf 123705863954589) (lf 34638576148511) (lf 140202699514015)) (node (node (lf 113811198828687) (lf 3244399) (lf 113811198828687) (lf 113811198828687)) (lf 11342766217) (lf 127008023060679) (lf 8121000009)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 864788446912512144) (lf 14966972559) (lf 17114833147)) (node (node (lf 85835946946058649289785356) (lf 139651399532616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1116992775226982552) (lf 14832853147) (lf 3293443))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (lf 8265006124671490523280) (lf 106115691307167) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 110514274869385) (lf 1957999)) (node (node (lf 118209782210711) (lf 136350046027806) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 123709085556881) (lf 139105067180221)) (node (node (lf 8117414157133615939732) (lf 136354743648356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 12839492372788972978204) (lf 3277077))) (node (node (node (lf 110510650499205) (lf 3162451) (lf 110510650499205) (lf 110510650499205)) (lf 810742502202318980) (lf 1441187619047702560) (lf 13134568224772871192612)) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 5436448781) (lf 1666398938913718322)) (node (node (lf 10268893333) (lf 123157382692916) (lf 10268893333) (lf 10268893333)) (lf 1396149973036711958) (lf 14832787605) (lf 141304358953199)) (node (lf 122606218076311) (lf 95507501207548606221221916) (lf 139103053652125) (lf 3522847))))) (node (node (node (node (node (lf 141838207991812) (lf 3309861) (lf 141838207991812) (lf 141838207991812)) (lf 8191210140627843104918) (lf 103916399665309) (lf 53332690001999)) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 12953559217) (lf 129757741858980)) (node (node (lf 10182728842672787832836) (lf 125353990062096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243471) (lf 14027432133) (lf 2056419)) (node (node (lf 32437673631771) (lf 139650057355316) (lf 32437673631771) (lf 32437673631771)) (lf 12819292327) (lf 14094467220) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (lf 53328528777241) (lf 9298023808193998979228) (lf 140202833862871)) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035923583082487942) (lf 1026932878649892996) (lf 1108016365720846502)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 7449862223) (lf 16577650871)) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (lf 16711688373) (lf 1108007568553853078) (lf 1157564759124410592))) (node (node (node (lf 10134610055) (lf 3277119) (lf 10134610055) (lf 10134610055)) (lf 123708011454623) (lf 69823216672799) (lf 1843297)) (node (node (lf 44533509398537) (lf 3391859) (lf 44533509398537) (lf 44533509398537)) (lf 163831125229612) (lf 127007486173319) (lf 68726792429645)) (node (node (lf 87421443301511) (lf 139648446742556) (lf 87421443301511) (lf 87421443301511)) (lf 3557187603) (lf 53331750412305) (lf 16846119099)) (node (node (lf 121506840682651) (lf 136353804124246) (lf 121506840682651) (lf 121506840682651)) (lf 4094124083) (lf 16846119067) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 40134926016521) (lf 40134926016521)) (lf 55528894341157) (lf 140200551866527) (lf 1013431976714698912)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (lf 11879686285) (lf 114362699792520) (lf 1648386740299874350)) (node (node (lf 7896026202252887867526) (lf 105564391079976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136010772) (lf 1728595) (lf 1153060609606779068)) (node (node (lf 34636831121435) (lf 138553901154406) (lf 34636831121435) (lf 34636831121435)) (lf 68723570860085) (lf 14832853149) (lf 3424537)))) (node (node (node (node (lf 9798992004) (lf 3424553) (lf 9798992004) (lf 9798992004)) (lf 1318945) (lf 139101174472885) (lf 69825498701855)) (node (node (lf 7379454317793297612932) (lf 3440987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 56628540137479) (lf 17248559265) (lf 1892455)) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (lf 11879702671) (lf 15906480325) (lf 1859763)) (node (node (lf 10404369013426501156891) (lf 123157516910646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953510069) (lf 52232641372183) (lf 9445881518900173848766))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53328528744465) (lf 69823350956091) (lf 140202833862815)) (node (node (lf 96216999387271) (lf 3359079) (lf 96216999387271) (lf 96216999387271)) (lf 26940786663433) (lf 47833655336967) (lf 9076870067985174806694)) (node (node (lf 30238650343447) (lf 92369446043676) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 14966989007) (lf 17181909238)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 12953395353) (lf 6376087635) (lf 1157563659344150720))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (lf 123705863938193) (lf 96114251522628260181950494) (lf 12986944728738600452128)) (node (node (lf 114910844559501) (lf 3424633) (lf 114910844559501) (lf 114910844559501)) (lf 12483674284) (lf 1035945575865442438) (lf 139104127590605)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (lf 12550840499) (lf 53331750363153) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 126458870415456) (lf 121508719730843) (lf 121508719730843)) (lf 12819341499) (lf 53332555816989) (lf 3211529))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 92918464454791) (lf 92918464454791)) (lf 95119098552453) (lf 140200551768223) (lf 1153045214430625952)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 1695949) (lf 140203773255855)) (node (node (lf 18143619768341) (lf 1376296) (lf 18143619768341) (lf 18143619768341)) (lf 12685058213) (lf 1761491) (lf 69827243532351)) (node (node (lf 52231030431767) (lf 2080894) (lf 52231030431767) (lf 52231030431767)) (lf 35738221912093) (lf 15101304989) (lf 3195163)))) (node (node (node (node (lf 2483101701) (lf 3260715) (lf 2483101701) (lf 2483101701)) (lf 18144022437905) (lf 103915996946589) (lf 69825364418639)) (node (node (lf 15944059559941) (lf 3342685) (lf 15944059559941) (lf 15944059559941)) (lf 100616656707719) (lf 125907840344261) (lf 56631493189671)) (node (node (lf 10537345173) (lf 98966247473176) (lf 10537345173) (lf 10537345173)) (lf 16040452263) (lf 8707854109071898083468) (lf 16712130791)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 12953510057) (lf 1540282755446259734) (lf 141304359002305))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (lf 88521357631641) (lf 35738356146207) (lf 140202699579599)) (node (node (lf 113811198713999) (lf 3309933) (lf 113811198713999) (lf 113811198713999)) (lf 10920688686960707141640) (lf 118211393167559) (lf 8121016393)) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 16040714439) (lf 8389615675)) (node (node (lf 51129505521685) (lf 1638472) (lf 51129505521685) (lf 51129505521685)) (lf 864791196094234776) (lf 14967087323) (lf 3227907))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 13745036271623) (lf 13745036271623)) (lf 123708011454617) (lf 106115691372719) (lf 123710025212065)) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702989) (lf 4899528713) (lf 138554371768492)) (node (node (lf 118209782145171) (lf 125354929586206) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 121508719763613) (lf 139653010145376) (lf 121508719763613) (lf 121508719763613)) (lf 12550824091) (lf 68725987057693) (lf 3522833))) (node (node (node (lf 110512261111943) (lf 3178833) (lf 110512261111943) (lf 110512261111943)) (lf 99517413499013) (lf 1581121) (lf 15436906723)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 1679437) (lf 1007667)) (node (node (lf 1261021641035644936) (lf 105565196386356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 14430134419) (lf 1720444884026638398)) (node (lf 105014166282391) (lf 68723570810925) (lf 16980353229) (lf 3490077)))) (node (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (lf 53328528793617) (lf 7084401006900703232156) (lf 123710025195735)) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 125907571875973) (lf 131407143526567)) (node (node (lf 10537312389) (lf 117657945423896) (lf 10537312389) (lf 10537312389)) (lf 8781505959783715618958) (lf 7449747535) (lf 17114783959)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (lf 16711606441) (lf 1108007568553951430) (lf 141304224751841))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 69823216705591) (lf 9371954918371161194702)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 11342749833) (lf 118210990497927) (lf 8120999977)) (node (node (lf 47832446984199) (lf 126454307012636) (lf 47832446984199) (lf 47832446984199)) (lf 864788446778294416) (lf 16040714383) (lf 16980599003)) (node (node (lf 85837127663781805736280084) (lf 123159664394326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998272919339160) (lf 14967070931) (lf 3326211))) (node (node (node (lf 22541666164741) (lf 3260743) (lf 22541666164741) (lf 22541666164741)) (lf 1351717) (lf 140200686117039) (lf 123709890896033)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 114362699792580) (lf 69826438291535)) (node (node (lf 118209782145159) (lf 138549069316126) (lf 118209782145159) (lf 118209782145159)) (lf 11363464594523139899412) (lf 123709085524113) (lf 141304224653533)) (node (node (lf 8117414157133615939724) (lf 138553766936676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026805) (lf 15101305051) (lf 3293461))) (node (node (node (lf 92919001325701) (lf 3277139) (lf 92919001325701) (lf 92919001325701)) (lf 1026915284316102788) (lf 1441187619047604256) (lf 130307497681093)) (node (node (lf 15944596496389) (lf 105562780467216) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 6241755205) (lf 2056439)) (node (node (lf 10805780629) (lf 126455917625396) (lf 10805780629) (lf 10805780629)) (lf 1396146124410372118) (lf 14161584277) (lf 141304358887647)) (node (lf 122608365592731) (lf 95509714830349899919622172) (lf 9298167940976811278492) (lf 3293473))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (lf 8191210140627843104910) (lf 139100906021045) (lf 69825498701911)) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546759) (lf 12953559201) (lf 125909249589412)) (node (node (lf 10182836931262867980292) (lf 126453501706256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449600047) (lf 14832771277) (lf 2056403)) (node (node (lf 50029859676187) (lf 105565330604086) (lf 50029859676187) (lf 50029859676187)) (lf 12819292311) (lf 120960373522580) (lf 9445881521099734106302))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (lf 35736342732817) (lf 1564735) (lf 123710025162911)) (node (node (lf 918828892453707908) (lf 3228003) (lf 918828892453707908) (lf 918828892453707908)) (lf 1035927981128999046) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 17044108140563) (lf 136349643374616) (lf 17044108140563) (lf 17044108140563)) (lf 35737416572945) (lf 7449731087) (lf 2039929)) (node (node (lf 18143888236565) (lf 136352327729216) (lf 18143888236565) (lf 18143888236565)) (lf 12148088985) (lf 9076798001593970114710) (lf 1157564759124410560))) (node (node (node (lf 11208351879) (lf 3309887) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 69823216607263) (lf 53332690051105)) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1433773) (lf 127008023044231) (lf 68726792429613)) (node (node (lf 100615985504407) (lf 92369580261406) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 53331750395977) (lf 1144052860663316666)) (node (node (lf 103914386186389) (lf 138552827412566) (lf 103914386186389) (lf 103914386186389)) (lf 8254890043) (lf 9224371956933029675162) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (lf 55528894275589) (lf 105015642808479) (lf 1153045214564941984)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (lf 15906250925) (lf 114362699776136) (lf 140203773452495)) (node (node (lf 7896026205551489900678) (lf 109962437656616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170917) (lf 6107619411) (lf 1139548160517701820)) (node (node (lf 52231030448159) (lf 139653412798566) (lf 52231030448159) (lf 52231030448159)) (lf 35738221977645) (lf 139103053766813) (lf 3473689)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (lf 18144022470681) (lf 106115557073053) (lf 69825364451415)) (node (node (lf 7379454317793767399558) (lf 3178845) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10847144907794660253702) (lf 9445602264933595480224) (lf 7449927751)) (node (node (lf 10537312403) (lf 85772107743256) (lf 10537312403) (lf 10537312403)) (lf 16040468655) (lf 13758931085) (lf 1728691)) (node (node (lf 10404369013426501148690) (lf 125356540198966) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282405033) (lf 1540282755446358086) (lf 9408965512754617893054))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (lf 53330676293657) (lf 35738356211759) (lf 140202699612375)) (node (node (lf 113809185431687) (lf 3457383) (lf 113809185431687) (lf 113809185431687)) (lf 3288670247) (lf 56630687948871) (lf 8121016421)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783057) (lf 16040730831) (lf 2056315)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 16711688361) (lf 6376087579) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (lf 123708011454621) (lf 106115691405495) (lf 1585320401457250336)) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (lf 1417261) (lf 1646665) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 12396576851988690042896) (lf 1711436586065690716)) (node (node (lf 103914654638229) (lf 1835104) (lf 103914654638229) (lf 103914654638229)) (lf 12685107355) (lf 68725718605853) (lf 3178765))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 110510650499207) (lf 110510650499207)) (lf 125905692598437) (lf 9371810785588751548590) (lf 6913040483)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 12684992653) (lf 1794253) (lf 131407076245678)) (node (node (lf 13745439023113) (lf 138549740404776) (lf 13745439023113) (lf 13745439023113)) (lf 12685058197) (lf 1794259) (lf 1720444884832075870)) (node (node (lf 86441664369572614550798358) (lf 138555109113976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 139103322218701) (lf 3277083)))) (node (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (lf 35736342749209) (lf 139100905971885) (lf 69825364418591)) (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875314855) (lf 112713432342661) (lf 61029808136231)) (node (node (lf 10268876933) (lf 100065759117336) (lf 10268876933) (lf 10268876933)) (lf 12819226767) (lf 1695823) (lf 16712130775)) (node (node (lf 102814874558611) (lf 138550679928886) (lf 102814874558611) (lf 102814874558611)) (lf 12953510041) (lf 122609976631495) (lf 141304358969569))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (lf 88521357631633) (lf 69823350956079) (lf 122609976598687)) (node (node (lf 96217938911367) (lf 3342701) (lf 96217938911367) (lf 96217938911367)) (lf 11342766245) (lf 127007486189767) (lf 8121016361)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 13893165199) (lf 8523833435)) (node (node (lf 51131384602653) (lf 136352864600136) (lf 51131384602653) (lf 51131384602653)) (lf 1116998272919437480) (lf 14832853203) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 22541666164743) (lf 22541666164743)) (lf 123708011454609) (lf 106115691372703) (lf 141302345490641)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 12101424440460528091144) (lf 130307430383788)) (node (node (lf 100615985488007) (lf 126454441230366) (lf 100615985488007) (lf 100615985488007)) (lf 837769598330101906) (lf 123709085556937) (lf 141304224768237)) (node (node (lf 6936696433977169445004) (lf 126459138850916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845856923) (lf 68725718491165) (lf 3490067))) (node (node (node (lf 84122371432581) (lf 3293521) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 35738356260897) (lf 1876069)) (node (node (lf 15944596496403) (lf 86871082516496) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 6241787981) (lf 811091)) (node (node (lf 1261025489527685128) (lf 109963242962996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437260579116744491030) (lf 14698569875) (lf 141304358985967)) (node (lf 122606352326807) (lf 68723570810909) (lf 14832738461) (lf 3359007)))) (node (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (lf 53330676293663) (lf 9298023808194401697964) (lf 140202833862875)) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (lf 127005338427527) (lf 15369609413) (lf 127008828350631)) (node (node (lf 12147990677) (lf 123155503644696) (lf 12147990677) (lf 12147990677)) (lf 1450033) (lf 6375989319) (lf 17114783927)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711606425) (lf 999917328870719638) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3178813) (lf 10134560903) (lf 10134560903)) (lf 123705863954585) (lf 69823216705567) (lf 8265145767599913156766)) (node (node (lf 927837191354310790) (lf 3342703) (lf 927837191354310790) (lf 927837191354310790)) (lf 792726454291169416) (lf 127007083520135) (lf 6778593321)) (node (node (lf 84022336846697872777953286) (lf 1277980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466419) (lf 8781650092566125265038) (lf 16980598971)) (node (node (lf 85837127663781805736230924) (lf 125358687682646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116998272785121432) (lf 16846151899) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3293511) (lf 40133852209157) (lf 40133852209157)) (lf 29140078370853) (lf 140200686117023) (lf 141302345474209)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 7315234829) (lf 936859236700815496) (lf 69826438291503)) (node (node (lf 6715326495144419672198) (lf 139648580960286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136125476) (lf 1008921229322191048) (lf 141304224653501)) (node (node (lf 8117414155484147122316) (lf 139653278580836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026781) (lf 139103322218715) (lf 3211543))) (node (node (node (lf 110511187370117) (lf 3293523) (lf 110511187370117) (lf 110511187370117)) (lf 1026919682362613892) (lf 1441187618913386528) (lf 130307497681061)) (node (node (lf 29139004497941) (lf 109960827043856) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 7315497029) (lf 2023651)) (node (node (lf 10268876937) (lf 1474612) (lf 10268876937) (lf 10268876937)) (lf 1396149973036613654) (lf 14832672917) (lf 141304358887615)) (node (lf 105014031999119) (lf 95509714816837451367415836) (lf 1826911) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27d6108843108f5 0x163a4fbc4ab0b1d 0x227a4fcc4af0c0a 0x27ee3f2889f919e) (w 0x11144fec7310ee5 0x114c22e82cc93ff 0x280e37987729403 0x2816039807f0019)) (q (w 0x22aa503c79b0cd9 0x220c2ca48ab91be 0x5dc504c7e10f92 0x1652506c6091417) (w 0x18d42ce4a0f8c12 0x23a44414a118e3a 0x2856474882c9427 0x5cc1bd8a178fc2))) (q (q (w 0x18344ff4a198682 0x287646f88dc9437 0x192c3a78a1f913a 0x12510c6c50ba2) (w 0xde2511c05700ba 0x9a41628443050a 0x1ec43db87ff1026 0x1ffe00287af0f6a)) (q (w 0x1a92512c31b0179 0x1b5a513c7030e1a 0x14341b9827104d6 0x352135c70f0afa) (w 0x2be27980a7015e 0x28a638087070f09 0x7060e080e5033d 0x7640f083cf0345)))) (q (q (q (w 0x164450987e08347 0x1dcc37a837a9457 0x1f144768835145b 0x28be44288870f86) (w 0x28c6315862109e5 0x32519c6f90b21 0x160c0148a35821e 0x1c1c2c14a378b02)) (q (w 0xdea51dc7611473 0x28fe09d8a3d8682 0x1682520c73b0ec1 0x29160a48a438e3a) (w 0x167c2d087210995 0x292647488e6948f 0x292e0c8810d03ad 0x504526c1450019))) (q (q (w 0x167c38085a4949f 0x294631184b50b3f 0x484529c49b0b09 0x295e07f836094ab) (w 0x296e37c8a5987d2 0x6861a983510341 0x1d82507c12f141d 0x116c1664a5d8dfa)) (q (w 0x23a4464445188a2 0x1d9252fc72911ce 0x160a530c73b0f2a 0x233c3f94a638232) (w 0xd761ae81bf104e 0x26a23f9c8df109d 0x26aa532c7990f22 0x299653289f30f3e))))) (q (q (q (q (w 0x1d92533c8d910d1 0x10345304a698e76 0x29b6474889a94d7 0x29c63278a6f91ce) (w 0x230e3e488c30df5 0x209a539c7910e59 0x1e544d34a75919e 0x299653289ef13e2)) (q (w 0x220a53bca151045 0x29ee2c78a7994da 0x228253ec7c91045 0x2a064298a7f9146) (w 0x1fcc4124a838c9e 0x16c41e4818e950b 0xf2644e864c831f 0x1dba2d8c4bb0b45))) (q (q (w 0x2a262c78a878de6 0x1d8a545c4930b01 0x12f42d24a8d8e76 0x167a2d2c71d0c72) (w 0x10cc3b94a8f897a 0x2a4e474884c9523 0x1fb254ac79314d1 0x1f7c09f47ed91b2)) (q (w 0x1f7e50a884c827f 0xb3254bc119125d 0xc041bc4a998662 0x124c2c44301860a) (w 0x2a6e11a8202860b 0x260254ec34106c5 0x1f7c23e4a9f8232 0x2a8e3e287f49543)))) (q (q (q (w 0x234a552c11912fd 0x2a9e45087290f8a 0x13ac40b889910dd 0x4440064aa9858a) (w 0x148c2938a889557 0x2ab625e800c8a47 0x2062557c40d0ec9 0x232a40cc2c50f7e)) (q (w 0x1ca4558c82511be 0x160a55aca9d1567 0x280c2c74ab78ada 0x2aee20c87649573) (w 0x291255ec73f0599 0x45454b4a458c72 0x2afe2fc8582952f 0x1794560c5f709e5))) (q (q (w 0x138c28284e49587 0x2b1e46f8824958b 0x168a564c8a31051 0x43c2c44acb897a) (w 0x32566c4930bee 0x118c1664acf86a6 0x2b4654988e688c7 0x2144569c8cf1199)) (q (w 0x2b5e124818095ab 0x1dca456c8e91159 0x1cf42e34ad98e6e 0x205e40b82c495b7) (w 0x199a56ec5eb1529 0x142c2794adf8b76 0x171a571c5b515c3 0x16420ccc5770332)))))) (q (q (q (q (q (w 0x50c0064ae59406 0x17540df4ae7829a 0x130425b89ac95d3 0xa8c165835695d7) (w 0x11ea576c3af074a 0x20b41be4aef8fbe 0x16e43a34af18f92 0x238257ac2cb15e7)) (q (w 0x1d4c1b08a7594ea 0x2bde07f85d507ee 0x238257ccac3146d 0x29d43a94afb919e) (w 0x2aae0908aaa95fb 0x13ca57fc5d50ea5 0x7c1b94b018a22 0x17d4283842309ce))) (q (q (w 0x13cc00684930b12 0x2c0e387856f0ae2 0xd3c582c5b90e21 0x126c249800d09e6) (w 0x2aac58185850b06 0x124c08e85889607 0x15c4279800d0bee 0xc12583caf90ade)) (q (w 0x15bc2798b098bee 0x139c28385889617 0x15c42798a050926 0x1e3c3d44b0d8ade) (w 0x16d42f185b9161f 0x16142c1849309e6 0x42c0064b0d961a 0x2c365868b11822e)))) (q (q (q (w 0x139a589c0850301 0x17f258ac54100a6 0x160c57c84a10b72 0x15b42d04b178b0a) (w 0x161457185829633 0x2c3a58dcb1115c7 0x54c0068121162e 0xdda58ec56d0b32)) (q (w 0xdde21889f50fbe 0x168258fca1511b5 0xde2590c56d1636 0x1cc42198753163e) (w 0x5ec58b8ae6963f 0xe4c48b4ae78ada 0xeac4b94915922a 0x1c4248ac915073e))) (q (q (w 0x50c2c183570eb2 0x25ce2b68b2102f6 0xde258bc2a30596 0x2b8c5234b238866) (w 0x2c9e5778378964b 0x1fcc46e4b298866 0x18f2595c47b0fe7 0x82410085330b82)) (q (w 0x13c25b8b0c965b 0x12643434b0d8d42 0x2cc62b784f2965f 0x2c2a599c7450e21) (w 0xb2c5818af9023e 0x32581c2a3058e 0x15c42c48b0b823a 0x2c0a59acaf90bee))))) (q (q (q (q (w 0x2c0e1d283a90726 0xa459bc0e30019 0x16fc2c085830b42 0x2c9259cc56d0b72) (w 0xed457680ed01ce 0x1d1a576c56d0706 0xed415187990596 0x244610f8910964b)) (q (w 0x1b8c2758a671171 0x2be259dc43714cf 0x2cf602784c90ada 0x1f1447688871571) (w 0xde441888350f86 0x22123e2c4330c0e 0x163c4768885919e 0x1f1437a86f91522))) (q (q (w 0x1cec3c247c58c0e 0x20c646788309573 0x1dcc1bc8b3f91da 0x19603288f29683) (w 0x204c5a1c8c70f69 0xbb436c4b45800a 0xb325a3c6830d0e 0x17242c34b49882e)) (q (w 0x2d262038b489697 0x1d4a5a1cb4310d5 0x29b44164b4d943e 0x2d3e2518b4694db) (w 0x13aa5a8c34106bd 0x181c2c74b439686 0x2d56366868296a7 0xde25abc43308f9)))) (q (q (q (w 0x106c1664b598682 0x29bc3b94b5b8812 0x80c1e9846e96bb 0x1efc3de43d38412) (w 0x1ef61a780f288df 0x192a3dfc3510e21 0x228c4434b5f913a 0x139a5b0c835110f)) (q (w 0x10cc5ac4b6380f6 0x2d9e39e871096cb 0x19425b4c7310ea5 0x236c3a94b6b943e) (w 0x2dbe540847a96db 0x29ec3254b718c96 0x2cae595875294f7 0xd845b9ca8508f5))) (q (q (w 0x2d365a6864a96eb 0x2dde4ac8a0f1385 0x283c5bcca790c95 0x1c543964b7b8432) (w 0x2dfe3a182cc96fb 0xd0411783eb1651 0x2e0e5b0837c9703 0x2e1609a83410b2a)) (q (w 0x4bc5064b878c0e 0x1d5450e87e2941b 0x219645188649713 0x2e2e4c38b8512e9) (w 0x5e43f5c7c70fd5 0x2e3e2a08650971b 0x1ed63db87b50009 0x26923dbc7e302f1))))))) (q (q (q (q (q (q (w 0x64c1024b919646 0x2e5603081769727 0x1d3a5cbc819117d 0x227c40644ff89fe) (w 0x1f1c41b480d8ca2 0x227e14982cc906f 0x20aa5ccc19303b9 0x2d1416247c78f8e)) (q (w 0x153440682b49057 0x8bc0338909064e 0x204c16242b5936a 0x204e35f89d8901b) (w 0xb32435c86b09d5 0x25b2202c415080a 0x2e6e4da8b4580ce 0x2e764ee879113bd))) (q (q (w 0x27b45cfc79113d5 0x2e8e0ca85c69743 0x1a125d2c7410c66 0x237c3f14ba78da2) (w 0x7c0464ba9904a 0x10cc5508b22811b 0x218e46088629543 0x1c441ea83d10415)) (q (w 0x3c41ab4bab8e7e 0x2eb637a8a9081e3 0x2ebe41688e71646 0xfa45944bb18f92) (w 0x82411b88f89767 0x2ede3678684976b 0x24ca5dcc12d06fd 0x1dca5ddc22f044a)))) (q (q (q (w 0x285c0bb4bbd8dea 0x1ec43d78004942f 0x1ec62228bb88f5f 0x192a5dcc84f08fd) (w 0x2e0c2c94bbf844a 0x16525e0c1350682 0x18245bd4bc3824a 0x1f042ff8b5e96f7)) (q (w 0x2f16098817696bf 0x13ca5e3c2191419 0x233c3f24bc9832a 0x2d4a467c8510fcb) (w 0x1e1a5bcc60716f2 0x109c1bf4bcb8e76 0x2f3e097894a979b 0xc1c371842d172d))) (q (q (w 0xd8a5cbc76f0ee6 0x5e25e8c1791752 0x2a4c4414bd380be 0x2f5630389ec9527) (w 0x270a5ebc34106f9 0x17242c14bd98c0e 0x178c2794bdb81ea 0x16142c1850b17bb)) (q (w 0x2f762fa8bdc97bf 0x38c00680290b02 0x13042b685a117be 0x17fc5ec804f0e2a) (w 0x13042b68a4697b3 0x13c1c489c30976 0x26c11b81e0948f 0x172449f890916b6))))) (q (q (q (q (w 0x192c07a80ff0a9a 0x1f8444d81790c9e 0x2d4c3798b9697c3 0x2f843e4888311ce) (w 0x8bc5068959059e 0x3fc5c68888859f 0x64c2b2893f16a6 0x82c16782cd1756)) (q (w 0x19c1178a0d12b2 0x25b44d289b512fe 0x132428b85370a66 0xb3e34684a70b16) (w 0x127c444c81312d9 0x1cf43ac84f30b02 0x14cc2cb89b50e22 0x13c1678a471386))) (q (q (w 0x2df45ec879f0d3e 0xe2414e8297124a 0xb3e38a8383070a 0x1cf43ac8a8b09e5) (w 0x2c5432745978e22 0x16245dd80f502f2 0x226c3f085f5166a 0x2c565988596948f)) (q (w 0x2c52523c79f148e 0x165a523ca470926 0x1f244418b530aca 0x12ec25b89c3148e) (w 0x1c542538383059e 0x2df45ec869f009e 0x1f144c942cf924a 0x25fa523cb8b0b2f)))) (q (q (q (w 0x1f24426847b07d2 0x2eec4c98433175e 0xa0c3cf8bd9127e 0x270a58ac79f134a) (w 0x2c542fc8a370ada 0xa0c2538a47009e 0x2df43cf82cf17b2 0x2df43a48ba1124a)) (q (w 0x291e25b8b02859f 0x291a581c7491741 0x291e34f804f0e2a 0x2c56264856d17bd) (w 0x1f244168b911325 0x2de432586f91136 0x181c2e485f91776 0x26d259ac4a71386))) (q (q (w 0x342518b799026 0x2cd42c185890ae2 0xa0c0278aab0726 0x1e7c5238b150982) (w 0xb3c581804f1556 0xa8a581c92516fa 0xea44b64b158726 0xb3e1678b03166b)) (q (w 0xdf2581c89b0c95 0x25625c5c5930df2 0x7540e68b7b040e 0x1c1c4e185830b92) (w 0x13242998925094e 0x128c34341d5809e 0x2e363d4872c96f7 0xe9421181d50f1e)))))) (q (q (q (q (q (w 0xb3c55586a10e2a 0xc4c16582c70c8a 0x291c26485330622 0x1be42c941d5809e) (w 0x20b44418b8a9723 0x70e0e1820a9757 0x15b457c83a50845 0xb3c02781d50982)) (q (w 0x57a0eac2cb058e 0x16e4388834f163a 0x16841d2850b09e6 0x15b457185830b0a) (w 0x191438a84c10e5a 0x2aac167869f0d42 0x108e14e8311009e 0xdcc571c02b0019))) (q (q (w 0x160c2c4870f0ae2 0x2c760ea804f1556 0x352587c709161d 0x269415a80d903a6) (w 0x2c3c1b9825d011a 0x2c742e485fd0e5a 0x249435082830e2a 0x191416783a91556)) (q (w 0xc2c1888313166a 0x14ac27884ed03aa 0x291c21184c90a66 0x5da046c3a5009e) (w 0x2c520e9c47f119e 0x23602783a9011a 0x2caa0eac1351755 0x5e215ac7310866)))) (q (q (q (w 0x2bbc5ac430b8202 0x13c57c893e8847 0x291c57b89ea948f 0x2ce45924a478682) (w 0x261c1d78aed0e22 0x291e2b6804f148e 0x192c09285ff0b41 0x1f8c44e8173161f)) (q (w 0x17543a988dd0f82 0xfac57c893101fe 0x2c56117856d132e 0x2ca41f48af91285) (w 0x8bc58a83411702 0x15b40278283148e 0x250c5d989a8948f 0x2bb457c83af1776))) (q (q (w 0x1cbc3988711132e 0x13042b68a470dea 0x13c14187150976 0x23416789250d3e) (w 0x13c58384c8948f 0x2be60c881da95db 0x24945238b871385 0x291e4c984a70506)) (q (w 0xd84583c6f50ea5 0x1f0441288dd162b 0xcfc2138b74963b 0x15bc3a087110f1e) (w 0x109c427847a964b 0x1cbc412878f0f82 0xfac1178af706c2 0x2d7c4124b3581fe))))) (q (q (q (q (w 0xfac1178361166a 0x2cf259ac5d501fe 0x108a576caed0976 0x13044e1442387d6) (w 0x1d4c46d87c903aa 0x172451b41d5894e 0x1e3c383872f03aa 0xa0c38a8423084e)) (q (w 0x249411786a1009e 0x2bb43d4853307d6 0x24fc4c982cf0c8a 0x15b4587837c83ab) (w 0x1f044e4882d113a 0x208c4128bc10f92 0x2cd457b83610de6 0xfac0ea80ff0baa))) (q (q (w 0x1a841418715094e 0x8bc4c98341148e 0x2b241b041d5924a 0x7545d044238fd2) (w 0x27b20eac9a5148e 0x75652381d50f32 0x20962ca8a790c9d 0x20b64d2839903a9)) (q (w 0x27aa523c4a30b11 0x1afc49d4ac9859e 0x17542c0892d093e 0x2bb42798b4d0b92) (w 0x1c442ff872f1672 0x26d41c483830b42 0x1c5425d84c10ada 0x75414b869f009e)))) (q (q (q (w 0x2b241f58925045e 0x16fc31e4b0f905a 0x1eda3bcc5330ef2 0x139c46e80530f82) (w 0x172428380f50ea6 0x1c1c24985810b0a 0x1d043d44b358e5e 0x19142648b3509e6)) (q (w 0xfac1178475009e 0x394105892a966b 0xa4033800d141a 0x160c49b8935125a) (w 0x283602784a7146e 0x3141588bb5128d 0x11fc328836503da 0x209c0b9817908f6))) (q (q (w 0x1f0c3f1884f113a 0x2d3446e88e10f82 0x19142e485fd0ea6 0x16020f6c3eb045e) (w 0xe241c281ed141a 0x1de43978707045e 0x14dc27884ed0c8a 0x2b245878b35096e)) (q (w 0xb3c0ea8297105a 0x22244da41ed924a 0x3ac0ef892a8563 0x3417582e902a2) (w 0x283c15884a30d0a 0x220c3d489c316fe 0x191425387e10f92 0x1c1c2e4858708ea)))))))) (q (q (q (q (q (q (q (w 0x209e5cd81768f87 0x1d4c3a886c30f86 0x1f0e092872f045e 0x23743e087e3104d) (w 0xfac11781250f86 0x1f0e2538b768f83 0x71610581c50411 0x236c3e488830f86)) (q (w 0x160c2e485fd0ea6 0x7b407a87c1070a 0x13b42788537096e 0x1c1c3978779166a) (w 0xb3c34f804f0c8a 0x24940ea829d052e 0x2c3c4168ac907d6 0x1ea41c2878e83db))) (q (q (w 0x5e21c2c4750c8a 0x1e3c0f680ff1736 0x12dc29986a10e2a 0x25c23bcc925045e) (w 0x1ea23e0c9690c0e 0x1f8c23d84270ef2 0x11d41678645109e 0x2b241f58925045e)) (q (w 0x1d4c39783848ef3 0x1c543bc88df11ba 0x75429982cf0d42 0x1c423bccac907d6) (w 0xe123e1c57106a6 0x2b243bc85d503da 0xb3c350871503aa 0x64407941ed8a66)))) (q (q (q (w 0xd4c1c2c10f059f 0x7b44bf47798ae2 0x20b44bf41ed811a 0x25fa0f6c08d03da) (w 0x7b414b81d583aa 0x25fa0f6cb7d011a 0x1cb404684c9161e 0x1f2638a804f03da)) (q (w 0x1c54396808d03a9 0x236046897e83ab 0x209e47188291629 0x2c943e08b431445) (w 0x1814273849309e6 0x16bc27d85410bfe 0x194432580530256 0x5e40b981bd037e))) (q (q (w 0x228c3f487f51142 0x3fc2ea89c3104e 0xe7425d86a10d3e 0xfac492822f03aa) (w 0x1f240f6872d105a 0x2bb449f808d0e2a 0x25ca046cac903da 0x26143e289790982)) (q (w 0xa8c4ba87910596 0xeac1d983b11306 0xa0c396839f122a 0x1a7c02784a70e2a) (w 0x34a0dfc08d02d6 0xe7c04641d580ee 0x1f061f4893e83db 0x130439683b3162d))))) (q (q (q (q (w 0x23434f804f0e2a 0x6fe0f681bf06b2 0xa0c25385971385 0x26922cbc1bf03da) (w 0x165c34fc72d0f3e 0x2ae44f645978e2a 0x132429985971742 0x1a840278715037e)) (q (w 0x165e0ca81da837f 0xec415183111619 0x1c540df872d0766 0x7b40468645009e) (w 0x7b61d887a8837f 0x2345d086450ed6 0x6fe38a872d037e 0xd7a3e4c0e50405))) (q (q (w 0x130459047f596e6 0x23432281ec905b 0x1c420f6c1bf0e92 0x2c9a1ebc3d707aa) (w 0xfac1a08431043e 0x75604c81d49107 0x2f2444c3cf083d 0x4942c940bd8626)) (q (w 0x2376193847e9143 0xe061c08b610b25 0x2692470c5fd0b05 0x163a471c1ed0f32) (w 0x5f447049158de6 0x17245b648e1846a 0x5ec5d5858311d2 0x23841044973824a)))) (q (q (q (w 0x2c344b984c909da 0x1cbc3a0888312b2 0xc4c188878f0e0e 0x1c5414183b30546) (w 0x1914350804f094e 0x7b43cc8749011a 0x238c1ba81bf07d6 0x23861cf89929107)) (q (w 0x220e4e1808d1106 0x1e6432287151619 0x14cc26481ed0f02 0x220e046804f1106) (w 0x20b458d8ae70f1d 0xe7c1d982a30622 0x1a8402787150ada 0x2340df87490c8a))) (q (q (w 0x6fe0f688830982 0x2340f6c3ab12fd 0xb24212408d837e 0x23439641bf8842) (w 0x29dc1b0408d8e2a 0x11f43ef837e8623 0x81429b8bc88843 0x1992212ca310412)) (q (w 0x189c58c482d8c4e 0x238e28686849107 0x11fa03fc07f09cd 0x7c273497387d6) (w 0x260e2b6858492f3 0x27b4506c797139d 0x11fa511c08d16fa 0x1dca51bc3f10446)))))) (q (q (q (q (q (w 0x81a53bc6170872 0x2c406c4ac98176 0x6140c38aa895cf 0x61e33986a8830b) (w 0x1c0b04aed8e2a 0x26c0f04b0d8012 0x2c56311859c961f 0x2c5e2b9861d0b39)) (q (w 0x55458dc5750b45 0x15b42d14b218e4a 0x2c9e0aa800c964b 0x23fe033806111fd) (w 0x1006200840f0599 0x1bc2207c62d0f11 0x1b7c5544b358a6a 0x19cc3524b398dba))) (q (q (w 0x2d0e30b89fe967b 0x17bc5afc5570cd9 0x239e53e88e696db 0x199a457c8c1115d) (w 0x252253ec61d0bc2 0x2c418e4b7388be 0x2e0625386a896ef 0x1d4c466cafb1199)) (q (w 0x2e1e50988c895f7 0x1da25cdc19307b1 0x64c0ed4bab8bd6 0x1b0435b89b2975f) (w 0x270c25589b49767 0x2f0602186a8976b 0x15b45ecc1190b09 0x2f8e284866c97c3)))) (q (q (q (w 0x167a237c46f0009 0x18942cf4be58c3a 0x2fa639086a897cf 0x1af44ec4beb8ce6) (w 0x264c09d895897db 0x2fc6058820897df 0x1dd2231c46908c5 0x12fc2724bf395a2)) (q (w 0x2fde193890897eb 0x78242ac85710a9 0x2cc29f4bf98046 0x2ff624c827c97f7) (w 0x2ffe020804701a1 0x58e0b3800b02c5 0xb320b3c5eb0b05 0x1a8a600c4110806))) (q (q (w 0x215c3fd4c038ce6 0x301639887708ff7 0x11f2603c73114ed 0x137a604c72915aa) (w 0x109c3c44c0b894e 0x303637a872f06f6 0x1e22607c6c11369 0x30465bf82cd08ca)) (q (w 0x1e2e3c586fd0f19 0x9f23c6c61713f9 0x289213ec02305d6 0x11c05e4a258a7a) (w 0x304e38b872c817b 0x1692078c3d501e1 0x91c0ea43d582b2 0x109611d842483ab))))) (q (q (q (q (w 0x12291c6150a45 0x1ecc00245a58f76 0x163dc80048f67 0xb12070c7d701c1) (w 0x204416247b9901e 0xb1640a82c48f77 0xf2a184c81b0611 0x20ec1e547d79072)) (q (w 0xf2e41e83ca901f 0x13aa408c86709d5 0x21b4275481590d2 0x20e643784ea9037) (w 0x14a2275c87109d5 0x21fc2b5452990e6 0x20f643e856a9077 0x15aa433c8810ad5))) (q (q (w 0x222c2d9456b90f6 0x16ce44685b290d3 0x19c2436c8a70ce1 0x231437d46719152) (w 0x1fde47487f68df7 0x14a23ebc8e90fad 0x23a4434452991d2 0x203e46f880e90d3)) (q (w 0xc2237dc8df0df5 0x228c3f443099182 0x1fe645187f88fd3 0x1f52070c8a301c1) (w 0x215c1e547d590ae 0x1ee646b87b88797 0x15aa408c8d71021 0x2364400456b91ae)))) (q (q (q (w 0x1ece46c87b29003 0x20523ddc8d90f75 0x231c401481591b2 0x202646388089007) (w 0x21b242bc8c710b5 0x22f442e485b918e 0x1645e800490bb 0x206a162c8bd0589)) (q (w 0x22643ee481b917a 0x1fc644c87f08fbb 0x217a3fec8990ff9 0x226443b485f9132) (w 0x21be44c889290db 0x20e22d2c8990b49 0x226441d48399132 0x212642588489077))) (q (q (w 0x1f423e9c84b0fa5 0x212c41047d19096 0x2be00380ae9043 0x1c2c3aa86c30d11) (w 0x212e2c485850b92 0x15c4438c49b0019 0x17ac2c1858910e7 0xfa41f5894290ef)) (q (w 0x1b0435e89b090f7 0xd141a1882a90fb 0xd941b0826110ff 0x222e24c84e69103) (w 0x2236218813b06f5 0xa5c449c7230d51 0x23c441b837a9133 0xd042228b431147))))))) (q (q (q (q (q (q (w 0x18a427948a78276 0xbc43b248a98c3e 0x1c1c460c6d7117b 0x160c2c488c58a1a) (w 0x11ea463c5eb1476 0xfa421c872915aa 0x15a425687b491af 0x266246cc5910b2a)) (q (w 0x223246fc4390862 0x30564c988e98682 0x1aec4c44c1792fe 0x1abc4f04c19931e) (w 0xfac1f8892e9837 0x23064608760983b 0x1cec60fc5810a1a 0x26e2610c5eb1482))) (q (q (w 0x1ca2611c9dd0d76 0xa5c3524ad595aa 0x309e17686d6984b 0x1da43b282e71579) (w 0x30a639d8788957b 0x30ae19a832f0599 0x2b62616c1290f69 0x1c1c2d14ad98c06)) (q (w 0x30c607e8178985f 0x3ca619c34d1735 0x6441a7857502a6 0x29bc3254c35821a) (w 0x30de1a4837a94df 0x180c3254c398252 0x30f638e8c289877 0xdea61fc62f09e5)))) (q (q (q (w 0x1cfc3b24c418df2 0x210616288409887 0x117c61e43ff87fe 0x1f6a61ec7950c72) (w 0x173461d47db800a 0x311628780a69877 0x17e4623c11f0b05 0x1dd2625c56d1893)) (q (w 0x137a626c4450c1a 0x14443b24c4f8972 0x314e25a8a1098a3 0x160a62ac5f51515) (w 0x18c42794c578242 0x169262dc63718b3 0x1bd41bc4c5d81ee 0x3186143837c98bf))) (q (q (w 0x318e04c807b01b5 0x1dca632c7951851 0x4c46164c67887e 0x2d2e07a8b4a985b) (w 0x31a6125823911ed 0x2a3a635c12d06f5 0xab40bb4a8f82b2 0x3134293818498db)) (q (w 0x1fe447681f303de 0x183422288351062 0x1dcc52487e0830b 0xdec15686f502e2) (w 0x160c07a81850f62 0x111409685c90ba6 0x292451641858c1a 0x7ce452889b106e))))) (q (q (q (q (w 0x21121fdc83f07f5 0xf0c293c44b058a 0x143c01284a48ff3 0x20c608f81e10b0e) (w 0x20fe2b68c471265 0x167a516c1591595 0x1cd43a94acb8c6e 0x54c0ac800c98df)) (q (w 0x2c9e0ae8b2698e3 0x31ce17d82fd0ee1 0x31d617d82fd0ee9 0xef263bc7951519) (w 0x31ca63cc3730696 0x317e17d82f918be 0x21d62a7881110e9 0x31ee39084bb0b39))) (q (q (w 0x6c248846f10b1 0x124662489448037 0x30a242cc46716ed 0x56c58c4b7788d6) (w 0xbe41bf4c7d8e4a 0xb4c3aa4c7f85f6 0x320e1f08c6e9903 0x41a33cc6791185)) (q (w 0x1fac46a41078fb6 0x27cc31c895c8fb7 0x2fa625d8be893e7 0x25a642c54310d5) (w 0x3dc2ed4c8789f6 0x21ac40d87b51122 0x322e39c87729913 0x1e544d24c8d885a)))) (q (q (q (w 0x27ac648c9ed191f 0x325625d86a29927 0x11ea64bc56d0b0d 0x32663b2842707b6) (w 0x182c327851d0edd 0x3276216847a9937 0x19e264fc56d188d 0x10ac23d46798e96)) (q (w 0xa741c5474b87c2 0x2f1602b8bc49943 0x16c2640c2d71901 0x18e463e4ca38ada) (w 0x329e090800c994b 0x32a62b6811f0b0d 0xe2a655c4270ee5 0x22ec3714cad82b6))) (q (q (w 0x32c63058772995f 0x25c2a787d110f1 0x1ce43b844fb89f6 0x21e6096837c8fa3) (w 0x17f2659cc5309e5 0x2a3265ac5850a16 0x17dc6594cb78a22 0x1b8a659c56d0bca)) (q (w 0x15042724cb9917e 0x32761f08c9c9977 0x32f61908323102d 0x1dca65fc43708f9) (w 0x330e4268cc19492 0x1e3a226c8450899 0x2c9c2d048458e0a 0x5742d14cc58e4a)))))) (q (q (q (q (q (w 0x11ea663c725097a 0x330c23d4cc990aa 0x332e6468aa89987 0x5e2666c6bf136d) (w 0x29243ba48cf919e 0x2fce5f9847c999f 0x612668c73f0ecd 0xdea0c2c3210646)) (q (w 0x2eb650a8a49175a 0xdfa669c7070b01 0x1acc4f14a17942e 0x31ee2b68c7a99ab) (w 0x286a66bc6db0edd 0x33663d88a1b967e 0x129266dcbed13d1 0x33762c185850a16))) (q (q (w 0x20dc23e82ad0f61 0x29bc4fe42ad90aa 0x29be3978cc08f63 0x2b862c18ae10b09) (w 0x2cae2ea83f11655 0x337e305860310d5 0x2ada667cccf1135 0x253a670c0f50b92)) (q (w 0x1dd2671c9bb0c72 0x1b6c3ba4ce591e2 0x2a06540864a99cf 0x2a32674c7e902e1) (w 0x152c3284ceb8f22 0x33be2ea864a99db 0x33c60bc89fb0c9d 0x75a679c4b509e5)))) (q (q (q (w 0x13ca13ec37304fa 0x161455b84930bca 0x33d649f856d023e 0x20fe4998cb3107d) (w 0x32ce2b68c5319e9 0x191465984910f51 0x312449f44918ada 0x15b4248876b0f52)) (q (w 0xdea248cb790c8a 0x1bd4624c84d142a 0x32ce1f88b2b08f6 0xab40f781ad02e1) (w 0x6b6222812d0ff6 0xab628e86b30dc5 0x1aaa659ccb3173d 0x33d625d8c7b0efa))) (q (q (w 0x269409684311965 0x3132659c3931326 0x23c432688bf055a 0x6b419081851032) (w 0x27d423e83df07da 0x2eb442687e11136 0x4b44ec89ed0c1a 0x264c4d2856d0862)) (q (w 0x12444ac83931966 0x15b452a418599b6 0x156424b84e6835b 0x12460a9800c855b) (w 0x167224bc7f308fd 0x33ca3f9c4b50c6e 0x2c642d185c10926 0x4440a980f30b0a))))) (q (q (q (q (w 0x32079c56d069e 0x15b40d680f3145a 0x313603784e481e7 0x336c5bc871701e5) (w 0x6b400640f3830a 0x2eb62198bac830b 0x1aa435183150545 0xab603d82ac9967)) (q (w 0x33de2728ac50ac5 0x10cc5d6884d08f9 0x33ee088858499f3 0x33aa67ec3190ddd) (w 0xfc26f4c5198a2 0x1c5c079872c99d7 0x15d400640f399b6 0x336c1d280f299ff))) (q (q (w 0x3406398876e81e7 0x1c5c3968c4b0f51 0x8943228bbb107e 0x2de407983a5045e) (w 0x2740f040f399b6 0x312e05580d0907f 0x340e306843917e5 0x2542079c0f31385)) (q (w 0x14bc3784d05825a 0x4b4218837a9a0f 0x342e02982be9a13 0x3436217828b06f1) (w 0x30b4687c28d06f9 0x344640b880d0b4a 0x344e03680790019 0x11fa553caa70c95)))) (q (q (q (w 0x1aec49d4d15864a 0x18bc2ce4d17926a 0x1a8c51186a49a33 0x1d42511c7130ed6) (w 0x17742794d1b87d6 0x132268fc5e91a3b 0x166602685330b32 0x1b2a690ca7f11a5)) (q (w 0x15343274d239162 0x1a042c34d25845a 0x34a62a8866a9a4f 0xb2c2394d2b8c56) (w 0x1cc006447188e2 0x34b638f8bca88e7 0x1622697c5ff0b1d 0x1045e04d318bd6))) (q (q (w 0x1932699c7231783 0x17544b74a1f943e 0x34d6379859092df 0x29e63258a790b21) (w 0x2f2a690cd210c9d 0x14cc2654d378f2a 0x2ff269cc5a30b42 0x2dac3aa4bfd8936)) (q (w 0x1a8c04686a496d7 0x87c304864e811b 0x34f633986849a77 0x3269fc6730d05) (w 0x16226a0c15102ae 0xa845764d4397fa 0x351e01f80d49a8b 0x352620985f914c1))))))))) (q (q (q (q (q (q (q (q (w 0x2325aecb5d0c95 0x11ba6a5c7150ce6 0x14a26a6c12b0266 0x12ec26e45238a46) (w 0x353e2b685808a53 0x3426a8c7131851 0x12642c04d538046 0x6c60d881ee9aab)) (q (w 0x7620aec15d1649 0x29e20fbc1f703f6 0x7ee2e586010ace 0x355e1f78c8108fd) (w 0x35663988a5f0ee1 0x1ca26adc1350b25 0x28544644d5d970e 0x35861bd87291abf))) (q (q (w 0x19cc3884d638682 0x160401485829acb 0x35a611286509acf 0x5ca6b5c0ff02e5) (w 0x10cc5174d6d845e 0xc6c1044d6f8c0e 0x35ce46487289ae3 0x35d608e849b0b11)) (q (w 0x1a8a03bc0770301 0x35de38d86e7096e 0x2ec1044d798ce6 0x29162b68a449af7) (w 0x1e2a03bc11300ed 0x234c39441138c52 0x35fe39085a29afb 0x212a6c0c2ed04f5)))) (q (q (q (w 0x104c3b44d838932 0x16c639085b09b0b 0x16126c3c4130ec9 0x18ac6bd4d898932) (w 0x362e316878a9af7 0x1d9a6c6c4bb09c5 0x10443b14d8f8bf2 0x2cba3b1c6cf0e76)) (q (w 0x14cc2d14d918ce6 0x8f45894d938b42 0x29ce3898a729627 0x2ada6cac34118d5) (w 0x1e446a84d978bf2 0x160c28585849aa3 0x32d665a85829b33 0x28426cdc81f0651))) (q (q (w 0x312423d4d9d8982 0x3686193847c9b3f 0x199a6d1c4bb1589 0x1cc45484da58bda) (w 0x36562228d949b4f 0x36a63cb87130e59 0x16826d5c56d0b39 0x1b5a6d6c59d009a)) (q (w 0x130c2cf4daf8a1a 0x15b46d644c382b2 0x14e43784db18e2e 0x36ce35486a3053e) (w 0x167c296857309e5 0x1c5c2728ac50b46 0x169a6dac0410096 0x36cc2cf4db782b2))))) (q (q (q (q (w 0x131c354804b17ce 0x12c2d14be78e2e 0x36ee3cb872c9b73 0x1b4413d4dbd8e2a) (w 0x370668384e49b7f 0x1cb26e1c7051445 0x371e0b38dc58e02 0x1e226e4c06302ed)) (q (w 0x35523c2c78519fa 0x181c6d34cfd8bd6 0x37361a083609b97 0xd8412e80f51095) (w 0xfa41b04dcf86be 0x15b462a4dd18682 0x358637a8d609ba7 0x15b46eac115157d))) (q (q (w 0x376638387649baf 0x170e2e185bb0b05 0x138a6edc2190c95 0x2f8c3b44ddd897e) (w 0x1e8412a866697c7 0x37863d386669bbf 0x11ea6f1c0f51b11 0x2a3a6f2c3f10446)) (q (w 0xa645f54de78c4e 0x170456f4de9898e 0x2b7e2ab86648b83 0x5dc6bec7e91af9) (w 0x37b610b847a9bd7 0x297c5484def8862 0x12642c44df18e62 0x160a6fac1191be7)))) (q (q (q (w 0x2b5423f4df78ae2 0x37e617986d895ab 0x1a1a6fdc5711b11 0x18ac3324dfd8ce6) (w 0x380621984789bff 0x380e30f87410b8d 0x3816296852f0f15 0x1d82703c56f1c05)) (q (w 0x14242c08e098e0e 0x8fc3214e0b8a0a 0x383e04e81dc9c1b 0x38461a0843306f5) (w 0x15cc6d64e13826a 0x385e3ce872c9c2b 0x3392705c5071c15 0x36d43544ce5906e))) (q (q (w 0x36d625d87171966 0x36d2538ca710ee9 0x45455b4e198ce6 0x1f1614487c49c37) (w 0x137270ec34114ad 0x8a423d4e1f8932 0x1cc29684de9c43 0x602711c14d0b3e)) (q (w 0x18243254e2580e6 0x38a6265859c9c4f 0x353a08cc119156d 0x15cc2d04e2b8932) (w 0x1c940a78b189c5b 0x1a1c6c08682829f 0x37ea717c70b1b03 0x1c941c54e318216)))))) (q (q (q (q (q (w 0x38d604484e69c67 0x290271bc5eb0b01 0x190271cc5eb0f26 0xcfc1b0464189de) (w 0x235e10888d69c77 0xe2a71ec2eb04f5 0x11ea71fc71f08d6 0x28cc1be4e4187d6)) (q (w 0x11962328c329c87 0x167c2d084c719fd 0x2740ec4c338e42 0xc3c3784cff8be2) (w 0x2a661958a989c8b 0x13aa723c71b0d45 0x328a724c5010b56 0x1c8c3df4ca38e42))) (q (q (w 0x10f42218aa88f7f 0x3936015827a9c97 0x2fea727c6731131 0x87c47b4bfb8aa6) (w 0x8bc4884e518462 0xb345ad8cd09223 0x15c408887bc99a3 0x1f2607187c89ca7)) (q (w 0x154472ac55709e5 0x396635a89e09caf 0xdea696c4631a59 0x284c50a81351466) (w 0x39761e682cc9cb7 0x397e3b2876105e2 0x3fc730c5f9127d 0x39961078d6a9cc7)))) (q (q (q (w 0x346243fc87f06c1 0x2bfa68cc71d0ae6 0x193a57fc73107ee 0xafa10ec54d043a) (w 0x9b603c826d0666 0x1adc4f084bb030d 0x2a620c3cc0f17da 0x1c1411c848f1736)) (q (w 0x17a45454a998e1a 0x9a2734c70b1ccf 0x1694401813d18c2 0x1d52735c817101a) (w 0x14f43774e6d85b6 0x39b41af46ef8636 0x39b650e8ac707ea 0x284c1be803b0b25))) (q (q (w 0x4f446a88c9106e 0x39c628c84b29cdf 0x10cc739c60715c9 0x39de38b8b189ceb) (w 0x35742c88a5f1405 0x2d326aec6170872 0x5e273cc5d507e2 0x4bc6ae4e7b8fb6)) (q (w 0x39f62b285829abb 0x2cf273fc21108f5 0x12ec5f54b3d853a 0x3a0642b88ba97d7) (w 0x5e2543ca870b21 0x9dc5db4e8380c2 0x3a1e2b68d889d0b 0x169a744c70b165d))))) (q (q (q (q (w 0x3252745c7110d36 0x2cfc3b84c958ce6 0x1dba747c4331d1b 0x1e22748c7310c0e) (w 0x8840bc4e938e36 0x3a5e29a84c89d2b 0x8b43254e998d4a 0x3a760b685949d37)) (q (w 0x226274fc4990b0d 0x8647134ea19d32 0xa6425f86a89d47 0x1c4c3cc872c9d4b) (w 0x228625388a09d4f 0x1a0a754c50909cd 0xbcc36b4eab8a12 0x17cc3b24ead8a26))) (q (q (w 0x3ac638385869d5f 0x2b9a759cab306bd 0x14b43364eb5865a 0x3ae621c847a9d6f) (w 0x192a75dc4f70bb5 0x2d4a75ec607045e 0x3afe64d85190de6 0x2e6a59ec7231679)) (q (w 0x15043274ec186a2 0x15b45294ec38bfe 0x2f8e2f78be29d8b 0x378a763c56d02cd) (w 0x144c6fc4de38ada 0x1d8e3ca87629bf3 0x3592046c7150119 0x1c940ae4ec98e2a)))) (q (q (q (w 0x33fe1268cfe82bb 0x3082628c73b18a1 0x8a45954c218f26 0x340e10f8d029657) (w 0x3a2a67ac72119e9 0x1c0484e8b8e42 0xb1c19e408f811e 0x1bfc35540918676)) (q (w 0x1e44628433b8d4e 0x1a9e0718b1a867b 0x772355c2631569 0x3172287c50b0a1e) (w 0x28e455d40fd81fa 0x246a55dc5f9023e 0x782032c8ff00ca 0x2c6e3b488ff9d5a))) (q (q (w 0xd8a628c6711185 0x1e4c55c4c5d84ce 0x3b2e28687689d5b 0x390e50a8a131c85) (w 0x164a766c55d0cd9 0x2dda767c5690256 0xf141bc4b778e3e 0x4d40ba4ed18786)) (q (w 0x1cec3ca8e929da7 0x5dc06f801a9d27 0x4ac2c8401b82f2 0x205444b861a9dab) (w 0x225e25585928c37 0xdf276bcaab0b05 0x272276cc1370692 0x257a76dc60d0c12))))))) (q (q (q (q (q (q (w 0x3b6e76d89510c0e 0x3b764ec86bb1369 0x1c4276fc6e90675 0x1e3a3bdc77b0eee) (w 0x11145724ee18dd2 0x26d2771c13b0c2e 0x3adc3334ee58a9a 0x3b9e2f987669d6f)) (q (w 0x1ca22d6c5ad1079 0x8ac68a483d95f6 0x2b262368ac895f7 0x10cc1a08c4908f1) (w 0xc5c1778e5c9893 0x81454d81d903b6 0xfc021859e862f 0x189c0a98c329537))) (q (q (w 0x12ec58b4d158012 0x4ec1bf4b178e42 0x183c3b74e5d888a 0x185c5434ee98e6e) (w 0x18442c84eeb825e 0x35843b84611825e 0x3bbe43084b29ddb 0x3bc630786151551)) (q (w 0x3bce2ad855509e5 0x1d8277ac79316ed 0x161a77bc8c10d9e 0x85c0bb4ef98e16) (w 0x13dc3254efb825e 0x10e46f64efd8c9e 0x3bfe24d84e29bdb 0x18345de821f16e9)))) (q (q (q (w 0x202c1474f018872 0x206c4484f038b4a 0x11ba783cebb1e0b 0x3ec0f781f1006e) (w 0x223c75d8103035e 0x3bf428e84eb1022 0x21343fb864b0c9e 0x2aa201bc85314fe)) (q (w 0x11ea0f7c875064a 0x27f456c8f01006e 0x183421c8775043e 0x7c63398c24806f) (w 0x328c25d83890675 0x309666488f08fef 0xde10f8439006e 0x1f2e03487af0f95))) (q (q (w 0x332613485a51009 0x32f2780c46f09d5 0x3c2623d847f0852 0x248a677c22919dd) (w 0x3a345ac4f0b8d66 0x3a3614586df0886 0xd8a765c50b1d95 0x141c26f4f0d84c6)) (q (w 0x36646b3801d1e1f 0x1c243b04f118926 0xbcc17881e09e27 0x204444785d89e2b) (w 0xd8400c8cc89023 0xb9c247488f86be 0xd844c24f1785e2 0x3c663a986f50e62))))) (q (q (q (q (w 0x107209fc7b3027d 0x1aa278dc2c70596 0x18044354f1d898e 0xbf43714f1f8c0a) (w 0x3c8e231878e9e43 0x10c41bd87df13e9 0x126c08b85889e4b 0x162400e84de9e4f)) (q (w 0x4842c34f298936 0xd0409a837a9e57 0x185c09785909e5b 0x3cc639181f09e5f) (w 0x2a72799c0430991 0x129c19d4f3581ea 0x1a9402786a29e6f 0x36de2638db69e73))) (q (q (w 0x1c5c6d8856d1c51 0x3cee09a8e429c53 0x3bba79ec1350b29 0x1cc43a74eef88de) (w 0xe2c2538bc29e7f 0x3d0639186ad1787 0x3d0e1be86f91ab5 0x39363428e4d0d05)) (q (w 0x34da7a2c1370b21 0x12c1514d378e36 0x3d262f686649e8f 0x181c09d821f19f1) (w 0xa4072800c99f3 0x181c6b7859481cb 0x29245de83789e97 0x3d3646a88c9106e)))) (q (q (q (w 0x4d4620cc411ab5 0x232450988d5106e 0x3d462b68e369e9f 0x17ac7a9c56d1acd) (w 0xf741f388189eab 0x292450189f69eaf 0x2a1423c4f599426 0x109c092838a9eb7)) (q (w 0x3d7e117847c9ebb 0x36e27b0c31f1811 0x2bbc7964db9809e 0x3d8e398875095df) (w 0x35bc51988a30ee9 0x3d9630381350866 0x3d2c51986971681 0x10cc7b286071ade))) (q (q (w 0x172c59c4b41826a 0x3da61a087f49ecf 0x17f27b5c25d06c9 0x3db62c08585022a) (w 0x11fa540ca8108fd 0x28cc45148cf919e 0x369c7b7ca2f1147 0xd7a7b8c433026a)) (q (w 0x1242654f7384c6 0x40407c8d109eeb 0x3de61ed83609eef 0x1ffa79ec6071e79) (w 0xd7a7bdc1310252 0x1b743b74f7d8686 0x17b44164f7f8c16 0x3e063dc88b0905b)))))) (q (q (q (q (q (w 0xe127c1c5a51979 0xe162b8835302a2 0x17c02c87b3103d 0x15743324f858652) (w 0x203414387b49f0f 0x1cd41f287509f13 0x3e361178e409f17 0x3d0a5dfc5d5177d)) (q (w 0x3d0e09a80350066 0x3e3e14787bb100d 0x3e4621b842d102d 0x3e4e3d085f31b09) (w 0xdfa523c11d148d 0xb441af4f958506 0x3e6628e8aa89f2f 0x182409d8a331119))) (q (q (w 0x33b62e88cec9f37 0x20327cec13d0f69 0x1f640824f9f8852 0xaac1af4fa18f5e) (w 0x20dc3e3847916b2 0x8c46d042ab90aa 0x3e8e14082be9b43 0x3e9602b813302e9)) (q (w 0x11ba77ac62d1de9 0xc4c1524fa7827a 0x38fc2358209008e 0x38fc4954fa98476) (w 0x3ea27d5c931128a 0x14846804fa98c5a 0x208641083289f5b 0x3a4a7d7c6c70ea1)))) (q (q (q (w 0x1a5c1bf4e9388be 0x21041fe4fb19dda 0xf9c132836487fb 0x3ebe1f78fae9083) (w 0x230a673cce70675 0xa8435443c7878e 0x113c22a82cc9187 0x97c1f383649f67)) (q (w 0x319e39c8c669f6b 0x1ffa7dbc73709d5 0x1ffe131834104be 0x1dca7dcc0ab00a1) (w 0xe2a7ddc7390786 0xf947be4fbd8e3e 0x10ac21a880c9efb 0x3f0637a874e9f7f))) (q (q (w 0x25627e1c0470549 0x8c71e4fc596ee 0xfcc1b246898d12 0x4dc0704e3d84be) (w 0xa243b68c5081c3 0x3ab23b6c37d06f6 0x30da628c71b0dd2 0x1b3c13d4c37826e)) (q (w 0x3f2614484b29f8f 0x6e60dc81b508f5 0x25d44c28e9312f9 0xd1c1e34e939292) (w 0x4fe06f813e878f 0xfea7e5c42f102d 0x10ec30d43fb8f72 0x1b5a21dce4b1552))))) (q (q (q (q (w 0x7843b385131e2a 0x177c2f784f28c37 0x269411c893e8bdf 0x3f3e3cd89ce9f9b) (w 0x1d527e8c3411cdd 0x1bd41af4fd387d6 0x223c16884789fab 0x8ac47a4fd786be)) (q (w 0x3f6e25685929fb3 0x1b5a7eec46d0f15 0x7843b3809b013a 0x1c6c2368ee09fbf) (w 0x3f862a980d89dc3 0x37f27edc13d1fb5 0xcb40684fe384e2 0x7640f081f916b6))) (q (q (w 0x2c40684fe58132 0x15602a81769fcf 0xb327f4c12f1cc9 0x7840ed809b0326) (w 0x93c4a64feb96b6 0x11841664fed8476 0x14e431f446188ce 0x14231fcc291796)) (q (w 0x1da27f7c291016e 0x64418b42e985d2 0x3fc65a48764862f 0x243c086811b0019) (w 0xf9c132835e821b 0x2d6c5d782cc9fe7 0x3fd617f828e975f 0xc5a7fbced9186e)))) (q (q (q (w 0x2cd40f843178282 0xd7a0f8c7231c9e 0x2e4c1664ff985b6 0x31cc23c4b9388c2) (w 0x2cd42338d709ff7 0x1aa26b8c8990d4a 0x2cd43524e999d32 0x3ffe2348e5e9ffb)) (q (w 0x81a1fdc2dd07f5 0x1e4453450018dde 0x3abe3ce8eae94d3 0x1192801c26f176d) (w 0x5ca232c2cd16fe 0x18cc2795005826a 0x4026116890aa00f 0x1b62805c6cf0599))) (q (q (w 0x403e342900d8a1a 0x198a808c7b51e3d 0x13bc284866d1c1a 0x3836460876109da) (w 0x4032809c82f06f5 0x17c4279500d85e2 0xc0c3b850158bc2 0x4066376878ea02f)) (q (w 0x3ab280dc0331e05 0xb32756c6e70e36 0x18ec803501d869a 0x3fee21b8ffaa00f) (w 0x4cc80fc05902e9 0x408e253858ea043 0x138c273852b0999 0x409636d833a899b)))))))) (q (q (q (q (q (q (q (w 0x1322813cd4d09d5 0x1bbc3c750298dce 0x1c2c5a346ef8412 0x40b637f8686a057) (w 0x1fe2817cba902e5 0x3e04365503185fe 0x119e233838a9f03 0x32ea819c29703e2)) (q (w 0x187c2794cbb80a6 0x34be2538d2ea06b 0x76281bc21702e5 0x1c5474c5039832a) (w 0x40ee16c87f89d33 0x40f625884af1e01 0xb3281fc4a72049 0x40ca820c333065a))) (q (q (w 0x132435650338e46 0x3f2e2148fcaa087 0x1c6c374846d1795 0x17cc5ad8a949797) (w 0x6c60db81b0a08b 0xd920dbc6cf1519 0xb641fe5047802a 0x40de097903687fb)) (q (w 0x1a1a824cb5b0ec9 0x335c046504b84ba 0x1ffe13087fea09b 0xf4a5c1cb830b21) (w 0x413e37585390a7a 0x1e243b1c7631401 0x1e1c29c8c28a0a3 0x3a5c65950538e76)))) (q (q (q (w 0x2e561168b949d2f 0xd92741c22d1d05 0x38f4440505587b6 0x2f3641b8bcca0af) (w 0x304282cc7c706c9 0x30a42368b49036e 0x30465d48174836f 0x416e28885b509e5)) (q (w 0x2e0a82ec31b1659 0x1a1a82fc13d050e 0x1aa27e3c6831f8e 0x1af44e550618096) (w 0x25b2832c96b20c7 0x303c4b3506797da 0x34de3748d3692cf 0x2482834c6e90d49))) (q (q (w 0x3ff4354506b8d7a 0x41be61580a4a0db 0x82410086210341 0x10445008d368343) (w 0x41743544a019802 0xd441c18a27059a 0x41761ca89929a6f 0x41a2838cba906c9)) (q (w 0x41a638d82cd113e 0xd8a5aac49516a9 0x3b041665073977a 0x41d65688bbc9d83) (w 0x41de2198b2908f6 0x9ea83cc2231271 0xb84342507b800e 0xa0c81f42e19c9a))))) (q (q (q (q (w 0x1f1625587c4a0fb 0x2d6a83fc55301a5 0x3282840cd2d0dd2 0x1cbc8264ca188c2) (w 0x1ba4696504d8e0a 0x154431586629a5b 0x34c1868338a107 0x1c3469b430d81b6)) (q (w 0x15143274d3788c2 0x17fc3048fc4a10b 0x2dde8038b769f8b 0x3b02803c73f2015) (w 0x3b063b386cf08c2 0x402e36685fb0ec1 0x2562843c8391f21 0x1ffc1af5089847e))) (q (q (w 0x423602b8176a117 0x17bc3338b6d1461 0x19c6784b6d9a56 0x2f2c5ad4cf1845e) (w 0x1424460508f8eca 0x424e12680d8a123 0x2d6c3b290070ed1 0xf361e6841c8ed3)) (q (w 0x119a803d0910ec1 0x88c4674467853a 0xba45db48cf80ce 0x17cc3b442e98d9e) (w 0x42563748b3ca123 0xd7a84bc09d0a29 0x34dc650509984be 0x19cc17487691943)))) (q (q (q (w 0x41d45ba4d378e46 0x119e3918466a0eb 0xd042198f5b06c1 0x2dc18d9042a137) (w 0x9462240b78176 0x32563908c94988b 0x20b2564c63b1591 0x94c7c3482d8476)) (q (w 0x18462b3861084a7 0x382791c71f1e45 0x101423240e18692 0x3e1e373904e88cb) (w 0x3fda05bc313016d 0x15a40704ff78006 0x426084831681c3 0x3f9218bcb5b1d81))) (q (q (w 0x1e745be4ec1846e 0x30a46288e5e9fcb 0x31460338ed29853 0xb32821c6b913c1) (w 0xc5c382873f2006 0x1cf42ef8e0ca09f 0xa5c3918d709c1b 0x1bf4384838a9ae3)) (q (w 0xcec29886f0a13b 0xa640288fef09ca 0x2fc45c94fef897e 0x3a043714bf188c2) (w 0x18ec3738bfa9d03 0x42861118172a13f 0x812578caf10fc1 0x2b1c83950a3832a)))))) (q (q (q (q (q (w 0x41ce426884f1492 0x243a83ad07508f5 0x1382487c229045e 0x2782852c17700a6) (w 0x11b480c50a78512 0x2cc83f50198c76 0x19cc3738a22a0ff 0x42ae2aa8668a153)) (q (w 0x284c3f28f4302ed 0x42b64268851142a 0x10cc36f8ce51a19 0x29b6536865099cb) (w 0x251c857c6bd12a9 0x25ac35b89cca163 0x244c35b8922a167 0x244e8358912a16b))) (q (q (w 0x25b2835c6b712d9 0x41f43ba50b7981e 0x284c3038b531e9a 0x1aa27a6c8c91492) (w 0x18843335023a046 0x15446ff50b98bbe 0x42ee2198f4c9bff 0x1dd285ec4bf0019)) (q (w 0x1c3436d838b084e 0x129c09286a90676 0x284c5248b530b22 0x163a85fc6070e46) (w 0x1f6c0b9468f8d1e 0x1abc49d47db8e52 0x2d2462182cca183 0x1aec35789b29887)))) (q (q (q (w 0x26c435a89d6a187 0x306c4ec49d7a186 0x43163828764a187 0x413a863c31903e1) (w 0x109c7b0504fa12a 0xb0c1ee888e9ec3 0x249404489b4a193 0x27c45d0872ca197)) (q (w 0x433e28c8874a19b 0x434677e864f1876 0x280c3b78c9b1675 0x1bcc45288f11dfa) (w 0x19c1318bd09677 0x1c8c39689e897a3 0x28ae5158172a1a7 0xd8a839d0731ebd))) (q (q (w 0x40be1a2812b205e 0xd8c37a8c9b172d 0x2b1c52488a51f6a 0x98c3f187e10fd6) (w 0x32f47c89072a1ab 0x41ce13183dd07ce 0x10b45638cbd1771 0x1694839907506ca)) (q (w 0x43540bc8fa500ba 0x8bc131902f0c0e 0x15a40958a2a9773 0x27b45dc89d8a0e7) (w 0x15c41674bb98d1a 0x28265048172859f 0x21fa86ac133006a 0x2106420836504ce))))) (q (q (q (q (w 0x25b286bc1330b21 0x25fc4f487911772 0x1afc4da4bb9a1a6 0x43667c8847aa1a7) (w 0x436e4f48e17139d 0x423a5dccbb90e46 0x2302847c73b0f22 0x2ee449250dd8e7a)) (q (w 0x9c6a14bb99326 0x1a0c7e382ed0eba 0x19cc24c8b2f0e5a 0x150c84350df8e2a) (w 0x3ba467887751dfa 0x22943f08a490c0e 0x8bc03381790fd6 0xf041908aa8a10f))) (q (q (w 0xf6c16685cd119e 0x1da43b282e9127e 0x192c77e85430b92 0x1cec84a8fc519e2) (w 0x3ed48438ba113da 0x1f8c3f58ac7114a 0x26d44c9806702f2 0x1b6c11786730e92)) (q (w 0x1c5486d90df1a96 0x9c69843c19772 0x19cc24c8b2f1f8e 0x2ee62aa8664919f) (w 0x25fc4b683c113d1 0x1c5434f43c1924a 0x43c2b88abe8d3f 0x55c0378fb899e3)))) (q (q (q (w 0x1a7a7dac2a1097e 0x116482943c18782 0x181c3048e9288b3 0x27ec0b9469f8bfe) (w 0x36162fc8d8493f7 0x2fe2749ca0114c1 0x12645978fc7004e 0x16225fcc6730bf2)) (q (w 0x421e2518b7b004e 0x2af21e0c3c113d1 0x27b286dc48f065e 0x4bc3ed4fc59f8a) (w 0x1cec45e8a40a1bf 0x1c9c23a83be917b 0x181c7e250e18782 0x1ca44698a7f0c96))) (q (q (w 0x439674989eca1c7 0x436c2428ae71801 0x256422b89090482 0x4394303864f0a82) (w 0x29fc741817900a6 0x1ca446a88d30fd6 0x4396749895e95cf 0x438c2e48ae71349)) (q (w 0x2b9e1e090df21c2 0x25b2870c56716a5 0xf0439383bb15ce 0x438e11789a495cf) (w 0x242449f841321b5 0x109c53750e788ae 0x1ca486d87651192 0x23dc49586070826))))))) (q (q (q (q (q (q (w 0x438c73090e721ca 0x8941168219041a 0xf043938ae70776 0x11ac373878e94df) (w 0x3af432589450bfe 0x13cc39488d314fe 0xefa573c7231266 0x43961e08e618e4e)) (q (w 0x439e32586071925 0x43a64da8bf920cd 0x193a634c41318d2 0x181c27590eb9d7e) (w 0x324c2e685d308de 0x4ac8738c69127e 0x3e940bc817300ba 0x284c5248a7f1d06))) (q (q (w 0x235446488d30fd6 0x437c3a486c10e52 0x29bc872896d08ea 0x8348744a6f8782) (w 0x2ac59686a898d3 0x19cc523800d0542 0xe2a523c7790e46 0x1b0463450e9867e)) (q (w 0xf045378e610826 0x31a4112893e98d3 0x43a2537c96d14de 0x30041b08fb3053a) (w 0x31a639183db0822 0x419a537ca6f1249 0x4740f04e61919e 0x43b600690e98132)))) (q (q (q (w 0x164c877c51f1ddd 0x43c637c83451466 0x6540fc8ef301a5 0x43d613085a4a1e7) (w 0x43b287bc0b30411 0xa7484e50ed8ef2 0x2af62478765157a 0x2af2537ca6f139d)) (q (w 0x1b3c8574c6998d2 0x113c60082cd1756 0x4bc634845708aa 0x113e3d085eb024a) (w 0x11563d085eb21b5 0x19603288cf1209 0x11544d886cf1f65 0xf6c5d580651d9a))) (q (q (w 0x43c41b1836104c6 0x5d4033806100ba 0x1e842f5868d089e 0x2db405b40659f4a) (w 0x3004233870d0342 0x252422b8abd0826 0x1c8c2c58125025e 0x23ea0d0c7a10bd6)) (q (w 0x19c03089771d9a 0x17ac03281a102ea 0x115c4a340658f42 0x686092812f18d2) (w 0x17ac3b287071acd 0x1354777444f8f42 0x28cc2c9851f006a 0xf6c1b086f9068a))))) (q (q (q (q (w 0x3504007844f08ab 0x684346845718d2 0x436a227c5eb0f42 0x16442098a03084e) (w 0x83c30b88f9125a 0x5d42278947042a 0x3a4c4b881a102e6 0x1f1c3f5806512c2)) (q (w 0x23245248a1311aa 0x1963d085eb0e52 0x4bc4a3806111ed 0x91412b817902e6) (w 0x1fac5378065041a 0x43941e0872911aa 0x24941e087270776 0x29dc30b8d3480cb))) (q (q (w 0x83e73989f08343 0x27a212bc2c50899 0xafa1e0c065073a 0xb9c15f444d9c8a) (w 0x159c59d444f85da 0x264a26ac6070b22 0x119c59a43c18782 0x431438486a51132)) (q (w 0x241614b87230eca 0x258614b87231d41 0x42f24d8c43920e9 0x1c3c1a988991ace) (w 0xb1c7d14a6f8e1a 0x2cee68386a4957b 0x7843b380251d61 0x17ac11d811d11fe)))) (q (q (q (w 0x24e475e894498d3 0x2a9a739c5c90bf2 0x2a9e11786070b92 0x88c8508f5d08f5) (w 0x5e418f8d0a9d43 0x1dc44ea4d0b88fe 0x4940b9822f08ee 0x1b6c59a8319213a)) (q (w 0x431439786a51132 0xa5c3918e730eca 0x232452488d50fd6 0x24aa739c8d314fe) (w 0x178c49c8bbb15ce 0x1d9428885c90bf2 0xfa4739873b151a 0x1ca446a87eb206e))) (q (q (w 0x2264450890495cf 0x17e43b290c50e76 0x342c117893912a6 0xcfc37c825d1d42) (w 0x1c8c573836106ca 0x284c3e38855052e 0x23543f590371192 0x1e46a04ae78e52)) (q (w 0x2d6c1968467057e 0x8ac49c89531206 0x9747508d0b045e 0xf6c1b08365067e) (w 0x1fac3e3903715ce 0x1c8c39488d510aa 0x2b9e4d2897f052e 0x3a82685cf6b1a15)))))) (q (q (q (q (q (w 0x1d9a71dc3e91c76 0x97415f82e717ba 0x289c1b190690dce 0xa5c19f870d06a2) (w 0x113c6c74e738e76 0x39cc1c58fab08c6 0x1cec3b582970e46 0x113c1ed8d0a889f)) (q (w 0x5cc0bc812500a6 0x1c8c14b8e3b045e 0x494029844e9ce7 0x2f02750c17302f2) (w 0x38fc22790ed0e1a 0x17e44a982970e46 0x1e4760444f9272 0x240c2278d41023a))) (q (q (w 0x254c750820d0456 0x34ba03cc9390bf2 0xd847708edf0df2 0x24e403c83db16b6) (w 0x40dc71d8e7312a6 0x21543f587c71426 0x1c8c39488d51192 0x2dea03cc73b052e)) (q (w 0x25fa227c67304e6 0x2b9c39387ab00f2 0x2f0a03cc0650782 0x109c36d833b144e) (w 0x42fc3798a030ede 0x292450987230c0e 0x1ca44648c911787 0x2b9c03c899f052e)))) (q (q (q (w 0x35c203cc0650782 0x7743b381fd0e0a 0xafc14082eb05da 0x109c634847d063e) (w 0xa5c391838b2066 0x14d422641dd8476 0x289c1b1889904ba 0x7f614b833f0e1a)) (q (w 0x7f42f581dd127d 0x342c1ed895900a6 0x40dc0b98179024a 0x1f1c42a87eb1c76) (w 0x1c8c14b872911aa 0x36c3828b3a83bb 0xafc17682eb0ece 0xa0619982970e46))) (q (q (w 0x118414080871db9 0xe2c81984671212 0x21e2f582970e46 0x2584140c0810019) (w 0x1c341a981fd1782 0x2d6c49f41fd8e46 0x1fac71d8467010e 0x7f4391829710aa)) (q (w 0x162c39488d50f8e 0x3bcc28980d2810f 0x1d9c0ce81f90dae 0xafa0cec73f07b2) (w 0xb3419680b11aa6 0x31a447a826d033a 0x55c14b800d089e 0x11541c385eb02a2))))) (q (q (q (q (w 0x5d4029800d001e 0x21c092815702a2 0x38ec4648a130d1a 0x1c8c14b88550fd6) (w 0x1ca446a87c703fa 0x431c79840878b16 0x1fac81b8958833b 0x8ac043872911aa)) (q (w 0x4202043c1dd041a 0x3bd43b0892b05e2 0x21c54a873b0f26 0x1f1c81b8e3b0bd6) (w 0x1ca446a88550fd6 0x161a043c2970e46 0x1094100850d038e 0x289c78988990636))) (q (q (w 0x1184233870d0e1e 0xa5c11d841b16b6 0x21c4bf41c78bd6 0x411445e8d2c810f) (w 0x26920eec5eb0f26 0x1e403283c1010e 0x26411d90f280f3 0xf7c1f68816810f)) (q (w 0x1941ca807883f3 0x1e4c3168c2880cb 0x264a03cc73b0e36 0x1fb40c6406580ca) (w 0x1d47f7418d8b5e 0x19449241fd82ae 0x118c1a8838a80cb 0xe1e14b8bc284db)))) (q (q (q (w 0x3d3a1e0c34306c1 0x3bb439486db1e6e 0x28547ca81351492 0x10cc6b98425826a) (w 0xdd41dc444d92ea 0x144e032872708ab 0x16440f281a90319 0xa3c2b480e1100e)) (q (w 0x16402f83c31e06 0x3b4c0b98dcd05fe 0x1f1c5098f2d06fa 0x232446988370fd6) (w 0x4d41a0872911aa 0x240038164831b 0x156c51880a70412 0x30040588eb501a2))) (q (q (w 0xcdc86d84130822 0x3c0a0d4c5eb0f42 0x390c2c881e58ad2 0x110c0d4897b0d3e) (w 0x252447d8425084e 0x16402f8063041a 0x3b4c0b98ee300a6 0x23243f58a131492)) (q (w 0x4d41ba858b11aa 0xaa40c6851308ea 0x25ea0d4c68d00ca 0x3a4c49785eb044a) (w 0x1fac4c281731a92 0x63439488d50352 0xaa403281350d1a 0xf0c7c7418d8a26)))))))))) (q (q (q (q (q (q (w 0x373417f8f4305b2 0x284c796837d1da6 0x232441b87eb0f8e 0xd0455a872911aa) (w 0x1e845b641a9826a 0x390c83e8a868823 0x25ec34f85af9e7a 0x3b8c10689490822)) (q (w 0x1fac5098a4902e6 0x4d434688d51192 0x25dc289872908ea 0x1a3403282a90352) (w 0x437c5b9418d831a 0x25ec279822520a6 0x24bc2f585e30bea 0x1e5438d8d491d26))) (q (q (w 0x144c0d4818d130a 0xeec032868d0552 0x63603283750e4e 0x33440c98e0f0dad) (w 0x1046199832d059a 0x27a2289c10f15f1 0x269a34fc18d1fca 0x3ff457646d79fca)) (q (w 0xafc19684110ce6 0x144c00682990e2a 0xd8c1ed825d21d2 0x2b1c208c5f906c2) (w 0x27444a989031272 0x35b481b90a1105e 0x14c3b583411c22 0x4d40b9820d02ea)))) (q (q (q (w 0x164422181e491eb 0x4d45098e5b1c86 0x794411841083cb 0x181c5dd8219129a) (w 0x23d44d3899f11fa 0x1dac1a082a90d1a 0x5cc106817500a6 0x16402f8063026a)) (q (w 0x2a1a47dc13502ea 0x267c3038f3d207e 0x29241be8e110506 0x23ec3f08a151426) (w 0xd040c681350d3e 0x1e44f8469f80ca 0x23ee2f58fe512b6 0x223447d492fa06e))) (q (q (w 0x1b5c49787e1142a 0x17e484748fb8682 0x24e44e8895313aa 0x4d481b90a11ada) (w 0x25260c689e8925f 0x18cc2798f790679 0x27543c88d5120a6 0x12b427e84d692ef)) (q (w 0x20242a3828f0ca2 0x1804302880d1552 0xd94168847e95cf 0x2b9c46c4af987ce) (w 0x202414780011e86 0x8bc57c8135101a 0xd0409a837d0d1a 0x2b9e796842f0852))))) (q (q (q (q (w 0x2b9c4bbc97712a5 0x109c1a0888d0e2a 0x214c45289491e5a 0x2b1c50a8a1310c6) (w 0x1f843f387e90fd6 0x23ec154892f0fc6 0x2694032818d0d3e 0x139c2498a308d3f)) (q (w 0x26dc485855d0cca 0x23d47f285eb12b6 0x14c81b869f031a 0x5cc115820d02ea) (w 0x24ba3f3c065026a 0x1940c687e711f6 0x115622a80648fcf 0x4d470887492199))) (q (q (w 0x39c442e889090c7 0x159c52d803b0bb6 0x16543258efd0c9e 0x218c6a885ff0b22) (w 0x115438a8977045e 0x3844446842711f6 0x284c4528f2d06fa 0x1f843f58ac7142a)) (q (w 0x1a343a487e70fc6 0x1941a0818d026a 0x29242d744558d3e 0x16be30381351426) (w 0x86447e84111299 0x14c1068bbb045a 0x1f84411817502e6 0x2df45398a650b5e)))) (q (q (q (w 0x11544d386d7133e 0xd040c681350e92 0xebc4f4441180ca 0x2bba208c18d0822) (w 0x261222ac431042e 0x35b43f085af14e6 0xebc70b897512f6 0x4d420889810e2a)) (q (w 0xed20c6c18d00ca 0x634032841186ea 0x6362f58e9280cb 0x252434fc79f16f9) (w 0x280c85d406580ca 0x232452484330c0e 0x19603289248daf 0x23245248a031e99))) (q (q (w 0xec2ca47e78c0e 0x218e09e837d10bb 0x2df2446c5f92091 0x3bcc2b048918f22) (w 0x1ab247ac5050a56 0x227c27988fb8a5e 0x19a420d850511ea 0x3fb449948f59636)) (q (w 0x1cf447a8586925f 0x401c20487050e0e 0x8ec2f586691636 0x19dc46348f58e46) (w 0x23d44aa494981ea 0x13ca47ac98f1276 0x3c6c0f849758a56 0x35040e349779262)))))) (q (q (q (w 0x25ee4ca895b089e 0x393c4b0804d1ae1 0x264c4ac89858ce6 0x13ca532c4cf0ed6) (w 0x127c35486a50a6a 0x1cfc39e8587113e 0x2b9e33986fd0e0e 0x1d944bb823b12b1)) (q (w 0x19cc1748a6515ce 0x133c2f5876b11ea 0x3fc07a858b11eb 0x299630b85ff00ca) (w 0x24d44a7823b1309 0x17ac4638df31312 0x162c4a48a651677 0x19407f876b01ea))) (q (q (w 0x28ea532c6170bfe 0x17e455f8589118a 0x24140e18d36918b 0x7c40ce8d410636) (w 0x17e4462844f1e62 0x29944c6893912a6 0x3d42c585ff0c2e 0x67603280ff0ed6)) (q (w 0x1c243978cd71e81 0x284c5248cab0e0a 0x3d446341c38e5e 0x25dc57387648e13) (w 0x23162f5867305d2 0x3cc425386db1511 0x9059c9e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(13,693269394247027544480156811270),(27,4685909879624235917343),(42,10330320810210796642311),(50,9335092931777203462164),(59,5903665252851260727429),(60,9408979015306290364575),(63,936859236566245509),(67,557121078272726585324201902213),(70,1121527164602957921),(71,900812294652559497),(72,105564995911824),(87,4422080338314117699579800034803847),(91,609136323133382041685091147919),(94,113260906021007),(112,15827698258648691277843),(114,108312298430598),(120,100067639189659),(121,8412530502476195242009),(126,1823973793681547270),(131,1918587496001439842308),(132,67103500276667713489936531),(134,6678405983748827086872),(137,9445881514501254799550),(140,120960708944025),(159,16321605477540953281576964),(167,122060220588185),(174,118210789040263),(177,963870386419859607),(179,139103322128532),(194,968384432951148678),(195,1108003716974190633),(198,1148557008704381121),(199,1270082716897075218),(204,9224371956933029240979),(206,191585055178873839396327736503304458735409988253425689),(208,115465033918148489311936534),(209,544759509646406076895413289100),(212,299612320325443395514253123604),(214,118210990350469),(216,708130115659372115451963482134),(219,633902378470275646072586412191),(220,11806335077677747380245),(223,1135012671898681500),(224,837758051981418645),(225,1022614341068124937100999770199),(226,67103537305263849730130062),(227,42540427886743339006431605991442456726),(233,19647258394216945212899336),(234,7674552683927042113669),(238,9408979015306290061469),(242,68623971400984126681762589449790734340),(246,16711360564),(247,1825617434191872281639170223775790),(248,9371986446864738533545),(249,13023973324872827199510),(251,67405731727066671241920652),(252,1819489987679600669),(253,4612122917624860639254),(254,76775312846615148164800647),(263,7748727296357748973130680961056790),(270,12986944728737324982289),(297,8302034753246343667857),(299,38083487868852574695555102),(309,8744707058774215925929),(310,77078097640790622163222678),(318,4624854909797813294788254985568404),(320,905316443633033350),(341,1072075721353374567144484126761),(342,112713431916677),(344,15302459560),(346,38388006873149807557795872),(354,220455974060076),(359,6567757048903082606739),(368,8707894651362471190696),(372,9445872502354264948909),(384,1396146124410445839),(386,120960038019220),(388,128452426897000134244352014),(389,10330415389651463372805),(390,515041091128496350622567727240),(392,1400652473018236948),(395,626473226191728011716364329117),(413,130857387475110),(414,1148557009912176828),(430,1866130252360779871084523250941964),(443,160950341023760704156727484438),(448,215426352397781691466688806934),(450,100615985537171),(451,124830114095224165166227543),(480,1387141674538803220),(483,15237452002731642806327),(484,15348127970173423058976),(485,130870721258093759498174490),(486,7084410015749225414812),(489,5152281742740121736583994464714894),(490,1148536115969646727),(491,1108009767241474203),(509,32945590042491546430193692),(510,37479061866046405432614940),(511,37478951172067865758367772),(512,106115557081245),(514,103915996954781),(519,77380661420849020926410911),(520,864790095777169463),(528,19647332212727234408218646),(529,1265544484197122068),(530,1022608292601824830011570839577),(541,1947346557761733558664032065798188),(550,4685712041824969354593798757711897),(551,127008962322565),(552,106115691282591),(554,26296534923593984560586777),(556,77380661434359818600587447),(560,105015642783903),(561,140200551833772),(562,9408654724793481027741),(563,8523220018653901873302),(567,224851335888900),(568,1144019871287656606),(569,905307647540011140),(584,968361341193601156),(587,1715907196182986784),(609,999917328669073543),(614,8486466154740724072582),(618,8762847738151551168705753575063574),(629,224306412503116),(637,24483625863555102978187268),(639,14020088513049064480837),(647,7564052382712339865754),(649,8117414157133750182035),(657,68629144009654251201440942259461283910),(659,38083524784860919274766366),(660,1040449725382860996),(693,1751949738842415122),(715,66499000599473590939918484),(716,122608969900183),(719,122060220711062),(722,222652312633348),(726,1801492083522560018),(727,124830113842983000930181145),(728,1040449725517078678),(729,126941712488478997090025498),(736,1153045214363123867),(737,14698111124),(759,139103322218702),(776,1540281106178498585),(781,626473226154834526316784754836),(799,5192928284428498070106432943407262),(800,9371954918370355814558),(824,224307217989731),(828,1022576255403432186992226877477),(836,71335072983970160288530573),(839,12618072902607129206866),(847,139104932913345),(851,1108003719121903763),(853,4464566959640202780692),(875,113949781466451338357907511),(887,5172633493308243056721180897829014),(893,1878068121400131634),(900,1153060608130424853),(933,11806479192865621934111),(945,1148557008569901247),(948,9445872502353861918877),(950,562214267069036816479660004715971211501590),(956,824246153520529555),(957,9482775003198496850098),(962,77380661420849021262217422),(965,1153061708313116862),(966,14093884498192089202719),(983,213856219611140),(984,38388006895683750760792096),(985,216055242866692),(986,218254266122244),(987,1873515038850056200),(988,213858904293420),(989,216057927548972),(990,7748447747163028619411),(991,9224412492627606724791),(992,85766269542453),(993,1126035161940942995),(994,314467903397401870129397424169),(995,3547445),(996,8191075032088595030158),(997,21762140573662811898560516),(1000,1720444884026376251),(1001,3350799),(1002,3547409),(1003,124826092160020613624643610),(1005,544953148775776276),(1006,3318037),(1007,2629943),(1010,3449113),(1011,113949781466451338357882935),(1012,3514649),(1013,3547417),(1014,3219739),(1016,3318043),(1017,9076766473647598149791),(1018,19647332235247982129479712),(1019,1071983719337238711),(1020,38083524784862568542208030),(1021,3547423),(1022,3318049),(1023,6287861431433450082987026082316294),(1024,3219749),(1025,3252517),(1028,3252519),(1030,217707194990636),(1031,126035017979635242799349786),(1032,3542193746400837730332),(1033,15301419049),(1034,216060075294796),(1035,222105241501740),(1036,224854020571180),(1037,220458121805900),(1040,15089657353967874932752),(1042,29319919505397767626555414),(1043,15790975927630359339028),(1045,2140029502323630850052),(1046,1013428127618293917),(1048,564567156582745544208336289949),(1051,3547447),(1052,222657145061452),(1053,1824007332880343058),(1054,563017031751532604),(1055,66498484090639526938181777),(1056,762601591975086493424551100422),(1058,9408947493957323702462),(1060,3350847),(1061,114856402354971227422957628),(1066,3547457),(1067,3252551),(1068,71937838568131166416920721),(1069,218259904036963),(1070,12617996332613679366151),(1071,3318087),(1073,103374594981762691779411975),(1074,3514697),(1075,1837518131762454546),(1076,124826092304153396034289690),(1077,217709342736460),(1078,3318097),(1079,3318109),(1080,110514140233862),(1081,116011967225990),(1082,3320778767723590647824),(1083,1139534414272954502),(1084,11437229051169768464409),(1085,1134992872366907445),(1086,125357748330537),(1087,762589200042650530362150666244),(1088,762589200042650530363560067078),(1089,1108009217820975254),(1090,3449175),(1091,3514711),(1092,9298023808193998979227),(1093,125908041670792),(1094,1153060609606402205),(1095,6247229764068414440926157362839558),(1096,140204713124071),(1097,1040455772025577638),(1099,12618036865013211799574),(1100,1040455772025577641),(1103,1040433780048076967),(1104,1540340484101824594),(1105,115767265224433358701256726),(1107,4686035992508094652447),(1108,140202833862860),(1109,3416421),(1110,3383655),(1111,3481959),(1118,1153061709319733421),(1120,9445872513899271258316),(1121,9076838540037124972679),(1122,23386858736338801507994877119438233576691045154844),(1123,1153060608130424980),(1126,3121529),(1127,76473081517835372329337000),(1131,4686017966014822866973),(1132,119998505593084561550655492),(1134,11806208974137992675345),(1135,1144014365272825887),(1136,16711360566),(1137,1031448573240713380),(1139,3137845),(1140,11437373174605322559519),(1146,12857055412434554976709901798100871856347591148243046604455964),(1149,74357461319990176701268134),(1151,71637267518359673010102420),(1154,7748727289405724817838123871092823),(1159,702645111263600673),(1160,711652310518341665),(1161,1026913084218744856),(1162,1540298698834763846),(1175,8301899612812734611484),(1188,1153060607928082453),(1200,69823804974946435258982534),(1203,109962438058056),(1207,9297915671219567656989),(1209,11806479192865219412000),(1210,119860794851527),(1212,936859236566343813),(1213,2854839792377997424836979513575605219761766430),(1217,14430011540),(1218,42207674669833163772363867891761938591),(1240,314465182133594508309072961556),(1259,126459139653753),(1273,9298163434072474353694),(1274,11806208974138932191261),(1275,12618036868861838114889),(1276,12618036870511105556559),(1277,1589788262325731348),(1278,1720444885033271358),(1279,14093884498192558907423),(1280,1148557008704118973),(1281,1720444882952806462),(1282,110511187443849),(1283,9408852908468268966048),(1284,28412966809682178847457300),(1285,28412966809682178847457288),(1286,141304358969440),(1287,12618009843414641926169),(1288,1148536116574019782),(1289,3383639),(1290,3383607),(1291,18740379517029239962648584),(1292,18740379584583234373206036),(1293,11474446839726003904543),(1294,3416445),(1295,14056855885013754445856),(1296,37783433323428041827393568),(1297,1148554810150936802),(1298,131401304367238),(1299,130857387319462),(1300,1153061708313116883),(1301,28412966863725374375903252),(1302,9076766473647195152519),(1303,12655038443398636167190),(1304,123710025072799),(1305,1540282755446104086),(1306,86321663099012),(1307,11806479192864883712025),(1308,16846127252),(1310,1396149973036736534),(1311,11437373172956055117855),(1312,1153061709319864540),(1313,1148539965200285846),(1314,140202162249881),(1315,23203914540434385059577962842634227543257094733969),(1316,3383679),(1317,56826191963905616159858828),(1318,716156463526068356),(1319,87421443301508),(1320,1013428127551529110),(1321,115462211010693),(1322,115462211281029),(1323,11363464594523139842073),(1324,11363487112521276694553),(1325,11363568183911840456729),(1326,1153060609405583580),(1327,3137657),(1328,1148557007965921468),(1329,120960373399705),(1331,4095636601008770613294),(1332,1148557009912299708),(1333,1148557007965921461),(1334,1400672816600842272),(1335,8523386664485035335849),(1336,38387453493361538668937248),(1337,17114833145),(1338,3121461),(1339,14093884496542821785631),(1340,29319919527919614859411478),(1341,29319919527919614859722784),(1342,9445746396066401747101),(1343,3514721),(1344,29319919527907518755242016),(1345,1445708813008764960),(1346,2629941),(1347,115465033918161135642271766),(1349,120960373596361),(1350,1153061709319864508),(1351,999917328266420359),(1352,14093884496543291547703),(1353,2810177),(1354,1148557008301686972),(1355,84122639171612),(1356,633893913775676830700539207837),(1357,122060220211335),(1358,1387138925356941332),(1359,1116976830227611700),(1360,38385793097219529056239648),(1361,3514653),(1362,10268876852),(1363,66797837551691871193407513),(1364,3320765255823988736044),(1365,12147925126),(1366,968384434159108228),(1367,9445872513898734166197),(1368,3088693),(1369,2531449),(1370,544965795038658580),(1371,14765711508),(1372,9445881522749001547998),(1373,140754468380829),(1374,564555066070058200467288162436),(1375,139102315061396),(1376,121510666289309),(1377,14832746653),(1378,112713432350856),(1379,3416373),(1380,9408771818932743168154),(1381,968387732626989206),(1382,112713432014995),(1383,100617327526020),(1384,3137857),(1385,3449209),(1386,544971293066657824),(1387,8301741982433502462088),(1388,1720444883154198590),(1389,9335052421375286984858),(1390,140204712927420),(1391,8302034753246612496544),(1392,119860861976724),(1393,108312969494662),(1394,115465033918152339079282710),(1395,626473528497010444405973524628),(1396,703187724824897537175839735820),(1397,1040445326731427912),(1398,1121523316177813670),(1399,215421214167891416914290016281),(1400,1265541735216627734),(1401,1144052860663341242),(1402,1144052860663341231),(1403,37783433305389451108917273),(1404,96725429056282854917668884),(1405,11806208974138261053457),(1406,1391681012522254396),(1407,14020097521897922011165),(1408,130306960736462),(1409,1855536379099578400),(1410,9076816019291618558130),(1411,1711436584052031539),(1412,112713432014996),(1413,86321663197318),(1414,963857191877664901),(1415,66497856833787026402869393),(1416,10268876934),(1417,7416307274094698725521),(1418,9076811512392852299974),(1419,1040455223679312073),(1420,135254830145686),(1421,633901773084911518938060529812),(1422,15385147558008749203476),(1423,314474552304843223513463930918),(1424,118210789040275),(1425,11437553318590417354790),(1426,135254360244374),(1427,118209782145156),(1428,38385793119740276106379296),(1429,4612235510912603635741),(1430,5152286701149998147341654684778638),(1431,125909249630372),(1432,14161658060),(1433,9076816018191502762162),(1434,139654017376430),(1435,83023128215684),(1436,38387490413869084560539692),(1437,23386858736338801426857817713281924488313524437020),(1438,1071983720276615343),(1439,3137847),(1440,314473646016451012195346997273),(1441,14093884498192089145375),(1442,92363875885065),(1443,1135033015347019972),(1444,139100905971886),(1445,115461875015701),(1446,37783433305411993916112928),(1447,1135033015347019909),(1448,1387141674270367780),(1449,12618144956902162448454),(1450,1139536614974398665),(1451,11806488200064608370720),(1452,1396149973036736550),(1453,139100905914525),(1454,38387896215219308503482400),(1455,9445746396615486808224),(1456,2810167),(1457,936859236566179973),(1458,11437553318590417379366),(1459,9335160511064878760114),(1460,1711437685778513980),(1461,37782916796576829731733536),(1463,1589806406750928928),(1464,29319919527907518889558048),(1466,19647332235247982129446932),(1467,9445881522746182525087),(1468,15302459433),(1469,125909249327237),(1470,17181909223),(1471,140204578291884),(1472,1108012517094113351),(1473,28412966863738020437475350),(1474,28412966809694825110355993),(1475,3088727),(1476,1265580222016356412),(1477,103374594950228148538884118),(1478,9372081033456257859776),(1479,1585381974309830688),(1480,1540278906014556182),(1481,549700692219197856098387468438),(1482,10330613552982870114321),(1483,945824577910268267328631742508),(1484,66497856896837421320347788),(1485,75564874335441879278280861),(1486,9482747975546707083364),(1487,141304358969468),(1488,141303955308668),(1489,75566055071195379098968221),(1490,9408830389920510238877),(1491,1031448573240516772),(1492,2531609),(1493,1153060608667295932),(1494,15237582613718174720022),(1495,626464157218722868461999202452),(1496,15237582613718174720038),(1497,126457259958313),(1498,117661166788679),(1499,1139536614974136484),(1500,8302034753246746378385),(1501,864776896871931929),(1502,1720444882952634419),(1503,12987070831177568067609),(1504,1108012517093875847),(1505,124830114095222515898785879),(1506,10330424401798990340103),(1507,3579060201952221798408),(1508,927853684095951003),(1509,9445881522747994398879),(1510,1950163645703176214),(1511,6715326459403781218327),(1512,250085952787434856848778534932),(1513,10330505461644010881029),(1514,139644487065687),(1515,1396146124611698710),(1516,115461875736729),(1517,14093623317),(1518,16980353230),(1519,139102315462804),(1520,118210654806169),(1521,9445872500153832145056),(1522,1013430327111630998),(1523,9187519004481194483847),(1524,1040455773166575782),(1525,1040457422434017446),(1526,15301812265),(1527,100066162040855),(1528,549700692145356836058130727057),(1529,38387453479834795660148768),(1530,1040445876621869191),(1531,79169199677481),(1532,5132021627240442073776506730184861),(1533,71939277553794800009076881),(1534,905331838540906661),(1535,6494006103054195196039),(1536,139101174472878),(1537,1108016365720871110),(1538,1720444885033402430),(1539,14093884498192089227295),(1540,544971293200875552),(1541,936859236566106183),(1542,767600205018338591858888204310),(1543,13422764073),(1544,1391626030229389320),(1545,17181909207),(1546,11437801028665221750815),(1547,11437801079793988935711),(1548,1026930678418055222),(1549,15436030053),(1550,810733703222796349),(1551,77380587633867778487451858),(1552,1148557008503054546),(1553,1135032463845720185),(1554,1724914395572043808),(1555,130307430383781),(1557,106115355779217),(1558,1787959290313760772),(1559,1130538760830238870),(1560,10330320812410021150725),(1561,1040453574142902404),(1562,968373436358566035),(1563,1396163717401862163),(1564,1396149973036507155),(1565,12987079838376621506589),(1566,1148557007630377119),(1567,1148540514956067020),(1568,846844681832268996679970267158),(1569,9445872497403442348204),(1570,108313439338637),(1571,120960373399709),(1572,38385793119740276307787798),(1573,53198639737299335484866695),(1574,936859236700397703),(1575,7674777890300112208007),(1576,84628017435285879810891796),(1577,1148536116574019785),(1578,139102315454665),(1579,120960373399685),(1580,1004420928229703839),(1581,122609976574111),(1582,11363649242107861958661),(1583,14094708658021262041135),(1584,11437229051169969717255),(1585,62871559003799854209179781),(1586,9408979023552426025150),(1587,1720444882952609823),(1588,76472970819336187778670725),(1589,11437260579116744433689),(1590,84626615338612293112111126),(1591,1711436584052031547),(1592,118208171532420),(1593,1720444884831576111),(1594,1720444882952527919),(1595,1148557009039663292),(1596,614076294861681134167680811156),(1597,127008492937417),(1598,122060220588191),(1599,1396146124343336982),(1600,1711436584051941421),(1601,1711436584052072507),(1602,14610258205025279508553),(1603,9887819639268466335748),(1604,2515249074903823188992562502352900),(1605,1720444882952634427),(1606,1720444882952659003),(1607,141304359002176),(1609,141295700901952),(1610,1071983720276877513),(1611,120960709066900),(1612,792359005730277234365593821216),(1613,115465402853049207104331808),(1614,11806488233050628382752),(1615,120960708944029),(1616,345767763238335145307299757450892049375382),(1617,127008023060630),(1618,140202162446495),(1619,99515802730630),(1620,990910128676315293),(1622,74356870862035935812698271),(1623,1783486482179801134),(1624,14093884496543492988990),(1625,74357461319984127709347974),(1626,9298167939327006572692),(1627,9445881522747323556028),(1628,1837529677708247086),(1629,110514206810121),(1630,1819489987478298665),(1631,11806488200064138600480),(1632,1860056473280430142),(1633,38387896201692564689485856),(1634,999917328870596740),(1635,968389382095954055),(1636,30224768984008543076139012),(1637,7748194933777994114737284432904236),(1638,1117002666804551721),(1639,1589840494832894014),(1641,16846127300),(1642,1117019159478968361),(1644,38388006895662306659917849),(1645,16644866089),(1646,1026936177184374916),(1647,1783495277937418316),(1648,14429167637),(1649,8228216240753963761694),(1650,38387195225417763256680495),(1651,115460939060763134205345854),(1652,15827450544176243048456),(1653,7674750867053080666247),(1654,12987070831176427241489),(1655,12987070831177568362525),(1656,16979828883),(1657,981902929958609095),(1658,9482774998799712067750),(1659,8265069197059324772488),(1660,38386973832963681350451231),(1661,115461875736723),(1662,1139536614907330761),(1663,8301958157414907936913),(1664,1720444885033402462),(1665,4685968444011913281567),(1666,7895918079571503816727),(1667,139654017458350),(1668,11437274089915626545177),(1669,435612610616132115422792332304440208072724),(1670,11437445232199360462895),(1671,11437445226701466550279),(1672,51509674068472335329081600336944316420),(1673,92918531629193),(1674,1040455223410417811),(1675,1026930676673224732),(1676,140202431144134),(1677,14020088513050138124341),(1678,123709890871500),(1679,15101305038),(1680,1697910392141512736),(1681,1747456585514975276),(1682,12986944728737324933137),(1683,8744788136213368578196),(1684,9445746397715132653728),(1685,9445746389468392456351),(1686,77380661434351570652618924),(1688,139103322013844),(1689,1040455771018567815),(1690,1540298698834763798),(1692,74357424376962982666748038),(1693,12986944724889504325663),(1694,129757876101284),(1695,129757876101316),(1696,100615985488004),(1697,8117472710526579810452),(1698,9187519006128649724039),(1699,62870636553997930703454343),(1700,140204712665245),(1701,1121527164602982497),(1702,1842020078028251140),(1703,14765711556),(1706,125908847050953),(1707,114859759342597481028755488),(1708,572025880273862718),(1709,12617964804669589348377),(1710,4686017978110256078873),(1711,3088695),(1712,554009278781251606),(1713,544969643463712790),(1714,9224480049372071608498),(1715,14765670533),(1716,12986944727638283100185),(1717,10330415389651731947542),(1718,10330613566177009647636),(1719,103670074941846170930438166),(1721,3375225),(1722,120959769223301),(1723,1148544913740783817),(1724,1148544913942110409),(1725,68009715161149554038136982),(1726,2302073),(1727,1040449725517054102),(1728,8449626707038980866180),(1729,114856402377489225559810108),(1730,1153060608667033757),(1731,9445872513898734166173),(1732,125908175888532),(1733,9445881514501254660255),(1734,1040449724913057928),(1735,1139548160517439645),(1736,127008962584740),(1737,1108003719927685270),(1738,11437553313092724842521),(1739,139102650605716),(1740,14094540948),(1741,14462468055461750177808),(1742,1148544913002610895),(1743,19647332235249081641074710),(1744,11806353092076256960529),(1745,1040449725181534344),(1746,1153045214564450461),(1747,14093884498192558989367),(1748,17114800353),(1749,135254830145734),(1750,1108007568553951367),(1751,130307430326444),(1752,136904097587335),(1753,76775866384068991396659335),(1754,75264155684704446714396840),(1755,74357461301979076927676551),(1756,1108003719927357575),(1757,140204444664033),(1758,140204444541153),(1759,71637304344289428509073540),(1760,9372022460269601341576),(1761,1148555910400819431),(1762,17181909203),(1763,1153060609539711124),(1764,10330505461644010897425),(1765,115457101809195093984813111),(1766,1387141674270367764),(1767,940927525594490895379229745202),(1768,11363487113620989648916),(1769,139102650998985),(1770,139102315061401),(1771,139102650605721),(1772,1153060607593439420),(1773,12986944728738600050713),(1774,1040442027995627655),(1775,9335065933273747693721),(1776,628949711434207393823413764256),(1777,125908511432725),(1778,11806479192865823236121),(1779,1013428127148531847),(1780,1040457422433755271),(1781,544953148775776264),(1782,11806488200064943775769),(1783,11806208974138932191257),(1784,4686036011202409668663),(1785,125908846977172),(1786,1031445274437263513),(1787,14765162643),(1788,16913375373),(1789,125907571474579),(1790,127008962543780),(1791,8302025738900263403679),(1792,11806488200064943972400),(1793,9408852908469007302810),(1794,1153061706366836926),(1795,1148541614803345562),(1796,1153060608667254995),(1797,140754468610253),(1798,633902076238739675422775754905),(1800,11437553318590417379350),(1801,93696436884977388666396697),(1802,1108007568822427783),(1803,139104933036257),(1804,75264155698215245596508328),(1805,120960708747417),(1806,11363464595622852796441),(1807,125908041670854),(1808,11806353092076257116189),(1809,64987400661665223802036359),(1810,7416311777694326096007),(1811,12986944727638752886815),(1812,9187514498681872695496),(1813,125908847091913),(1814,1108007568822427798),(1815,8449559153044570308740),(1816,125907571515539),(1817,7932955736241568268438),(1818,936859236566376601),(1819,139103322128580),(1820,140204713017569),(1822,11363433064927097757716),(1823,9408663734191356371094),(1824,11806479192865823432736),(1825,15237433991081509568534),(1826,139654017433777),(1827,1148548762367180998),(1828,1837528577726980174),(1829,38386715538020300621275180),(1830,8707894651362471149736),(1831,1040457421293019305),(1832,711647912471830561),(1833,99516138307731),(1834,1013429776953229513),(1835,123709689569481),(1836,15436030025),(1837,15237433991081979469849),(1838,11437553330685045162015),(1839,9445872513898734149806),(1840,76473081499807778270937209),(1841,1139532205316579349),(1842,10330415389101976133654),(1843,123709152665801),(1844,124809670926537),(1845,421966752096624259329823143097241952206852),(1846,15385147558008279416877),(1847,13909236889828251287559),(1848,12027736547755672788998),(1850,945889557857517472536567668758),(1851,136904097587350),(1852,37783433305411992103944221),(1853,1697874653382606856),(1854,14765162579),(1855,11806208975238779363357),(1856,1472738107891236910),(1857,10330613552982870097937),(1858,1139536614974202029),(1859,125908511432852),(1860,125908242997412),(1861,619042261483807790925434208406),(1862,4686022490505305563183),(1863,11474446838077608960055),(1864,14093884498193632993367),(1865,1148557008704340161),(1866,10330307299411780313096),(1867,4990064567660894311008860789604486),(1868,75264155684703896891342982),(1869,12986944728738600001553),(1870,103366625956788304536084501),(1871,1031445275041407124),(1873,12986944727638752878617),(1874,9076838540037326184583),(1875,17114800321),(1876,1067465825119142024),(1877,1031448573509214404),(1878,9408979015306290381007),(1879,9335178538108174434461),(1880,138003474841748),(1881,544968543817842724),(1883,1153045214430617760),(1884,11806488200064943783967),(1885,12839492372788973019164),(1886,106390158035981836829073433),(1887,7748752081750438496603893685411872),(1888,42041297915282561720822145164371886213),(1889,1585389678407458848),(1890,118210990080133),(1891,139103322169492),(1892,9224493560170953719986),(1893,1153060606586691772),(1894,9445746396615218036881),(1895,1540278906014343187),(1896,1396149423549374502),(1898,12617996332616565071891),(1899,120960373399686),(1900,1396163716931960851),(1901,1144031963700273247),(1902,15302459513),(1904,9408965504507206557855),(1905,14094852773211485429791),(1906,109957673000977),(1907,9335178530961348853917),(1908,1720444884026613847),(1909,115465033918161135172050969),(1911,30830486416546749686530052),(1912,38386900045993434027507756),(1913,123709689569425),(1914,1148557008301383839),(1915,9445872513898734256301),(1916,124809335308436),(1917,10330568530181138620424),(1918,1585320401457225760),(1919,110514207260805),(1920,3320765255821304053764),(1921,30829305680793252013326340),(1922,191870819483724),(1923,37480131907819716311875612),(1924,122113313990051685577596960),(1925,1035911483957256216),(1926,11363649242107862130708),(1927,8154384229017440518280),(1928,945868635180155013),(1930,8744747577974843482260),(1931,9445800424966601416864),(1932,940927526516756041472816939028),(1934,9076838540038265684103),(1935,1783478785128718412),(1936,1648378493358686257),(1937,9408965508355497320620),(1938,19647258425752038611853334),(1939,120959769190533),(1940,990906280721301637),(1941,990907379897245829),(1942,11437373172956055117849),(1943,12618144951404268347417),(1944,1071983720276615337),(1945,963883583378350217),(1946,1387190602537803812),(1948,1108016365720846471),(1949,15237433991081509568537),(1950,103367843486942513972305945),(1951,1711437685778645084),(1953,103374594950219900188172295),(1954,12617996332616565317651),(1955,819750800968704151),(1956,1013431975908999325),(1957,38386973832966430800666646),(1959,13909236883231651323929),(1960,139103322169540),(1961,14765711493),(1962,139103322169477),(1963,1842007985816510510),(1964,124826276812127629019258942),(1965,1391648023146627120),(1967,11806353092076257017881),(1968,860284843727527968),(1969,1711437685778645052),(1970,38387453493357689371549721),(1971,2576175538225075449395465706487852),(1972,19647332235249081842434080),(1974,76170591758966841065111705),(1975,115759333124481663594061846),(1976,38388006882169101775986713),(1977,11363649245956354228265),(1978,1035941177416278159),(1979,51509674068472335439780080278497861653),(1981,421971238504781358268365899946336314384388),(1982,1387177408666705956),(1983,14093884496543895789647),(1984,4021840609816753848364),(1985,19647184611749197334495236),(1986,1480737233094692327419541605974025),(1987,591805161882311353947127013526),(1988,143617668984422448746939432964),(1989,1711436585125765173),(1990,96718677692073663508422681),(1991,30829748429675369062522886),(1992,1819524072808636460),(1993,1139540463197888669),(1994,1396207697866973206),(1995,11363464594523140005933),(1996,33551012273072582468943916),(1997,103374594995273491332653087),(1998,14647106637931078631428),(1999,14610114074992051601452),(2000,1033125766064871882756),(2002,10330568516986596392967),(2003,15089828495700107870212),(2004,5172583969358076896419974768468118),(2005,440756830163169145189180882972),(2006,14093884498192559104071),(2007,14020088513049668362285),(2008,7748648029807154386458399899836438),(2009,106115691372716),(2010,8523301086194899755143),(2011,1837538475210555468),(2012,59847953106111429574983815),(2013,1720444882952626235),(2014,9408695262138332397718),(2015,1783461190794838047),(2016,1711436585126035507),(2017,1035923583082487951),(2018,77380587332065571766001751),(2019,76473007717332334281031812),(2020,807160482324201356930176049158),(2021,1819489987813892140),(2022,88521356869660),(2023,141304358510688),(2024,13909236889828251312135),(2025,14020088505352482988085),(2026,1387176309222187044),(2027,435612606965040863805064487948814198652934),(2028,5756032705080064180249),(2029,12617964804669790674951),(2030,9445881514501053210783),(2031,5132068668660404439587100711616657),(2032,62569327548896196110172296),(2033,1040457421158785193),(2034,139104932913377),(2035,53199193144132843315757192),(2036,10330568523584068886553),(2037,626464157218668824716580651153),(2040,9445872513898734067886),(2041,11363649248705133297709),(2042,10847144917140509089798),(2043,93702598165064096694992915),(2044,11363685274753373192237),(2045,115464222261428487545389103),(2046,76775866384068989785850022),(2047,77380661434362018496241847),(2048,72241804224151581202047130),(2049,1139536614974136489),(2050,10330568524683647590420),(2051,9445872513899271258321),(2052,9150233644883486449689),(2053,9445872513899338244253),(2054,138554371514557),(2055,9298190461722317652132),(2056,29319956398883712532529156),(2057,1873531533537984534),(2058,123709890871453),(2059,14093884496541143916583),(2060,9408965512752537133215),(2061,30829305680793252013350916),(2062,99517816225964),(2063,10330505457795518857223),(2064,10330568534578782437383),(2065,846825344332520074560618029138),(2066,127006881923183),(2067,27204041026120535947534340),(2068,77077839584549018143350918),(2069,1135033014340387012),(2070,135805055565988),(2071,26296092093637178211598355),(2072,38083524784862568407949342),(2074,1148541615004565708),(2075,10330568530181138620436),(2076,66499000473372251483439244),(2077,38083524784862568542150686),(2078,31133160660864922755940356),(2080,102266461036689),(2081,15435636777),(2083,11363464594521126412293),(2085,125909249589285),(2086,115461677160245397711233118),(2087,5172640916414970042948776526864541),(2088,633902378470293669817414828225),(2089,9445881522749001294014),(2090,1387212592636002324),(2091,762589200042650528713487319046),(2092,1950091627557322772),(2093,130307094978766),(2094,12953395254),(2095,28412966863738020437499911),(2096,9076838540037124710535),(2097,1026943868463743017),(2098,1026943871618064480),(2099,15302197369),(2100,9408879933363091505321),(2101,11275280487),(2102,9372054001961546399910),(2103,61662338081325388810788996),(2104,1265544484197007380),(2105,3468379716618840866835),(2107,38386863053417298511839264),(2108,8264843959344669401113),(2109,810742502202318983),(2111,62569327476838052316414088),(2113,9445746396615621025951),(2114,12986944728737727643665),(2115,125909249785989),(2116,123705863905310),(2117,422001312835816003955621464240004060561414),(2118,10330361346455935041543),(2120,9445872502354197463197),(2121,68009751991577410062631048),(2122,1148544913941913775),(2123,71334740861516989099909265),(2124,11363464594523139973161),(2125,38385793119740276307787796),(2126,1130507972356915350),(2127,77077544328550300773507217),(2128,10330469431197724491796),(2129,67103463518288104782012566),(2130,693309293558915852772340604950),(2131,126447528517671),(2132,1148554809681158351),(2133,77379554490089513927573649),(2134,97019507005258390101475335),(2136,1026913084621398046),(2137,1035951070872805472),(2138,1035920283473485848),(2139,13423149177),(2140,9445872500154771439775),(2142,1040442028197036164),(2144,1026906485068455964),(2145,15436906617),(2146,1153060608063275196),(2148,6247229765579793089887425762836486),(2149,92917927051288),(2151,3320778766623810576400),(2152,7139722646575285913658079693742096),(2153,13422600233),(2154,28412966638541544381030407),(2155,12617996332616565071879),(2156,122113314269277611589206048),(2157,633901772789642017670159401105),(2158,9445872501804106473676),(2160,12618144956902430924870),(2161,105559626096665),(2163,871587465716047383480655937568),(2164,8117414157133615865989),(2165,7748752081750438496607742378762272),(2167,30831113605845255811284996),(2170,14942101413027458990086),(2171,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29244828a311295 0x25ec39488c91426 0x23d457387652016 0x23142f5867305d2) (w 0x1dac07f89490e12 0x23d62c5806501ea 0x71a4a4c5eb15cd 0x26244a78e4f0b32)) (q (w 0x3fc46288f51676 0xba44a487650ed6 0x1c246f9858b0ce6 0x71e03280f50bd6) (w 0x13cc15f856f1a4d 0x258429a830f1782 0x1c8c7278f3103e2 0x35744c341f18ce6))) (q (q (w 0x37cc0e381f1132a 0x1d848058409113e 0xba446289490eca 0x3d42c587090ce6) (w 0x17ac03280ff0ed6 0x3be42b29022838f 0x1d84460850d0b0e 0x29240e189050bf2)) (q (w 0xa5c39488c91426 0x26344e889390e46 0x19407f80f5038e 0x3fc49f419d833a) (w 0x71e5fb89468387 0xefa0f8c49f09e5 0xe1c4c9419d833a 0x6744f487291192)))) (q (q (q (w 0x7f443b419d877e 0x3b9c2528eb083fb 0x31a447f81e10146 0xba611d8b5b175e) (w 0x1dac2c589851db9 0x16662ff81c30476 0x2a1c46c8521195d 0x3fcc40b47098b2a)) (q (w 0x4cc23385a5067e 0xba417b8709024a 0x32344da890513b2 0x17ac07c81010d1a) (w 0x7f452488d50f8e 0x232450980f50ed6 0x70c2cc89a50e52 0x7f607a876b03fa))) (q (q (w 0x7f44d28d5d12b1 0x6743b587ab1326 0x12b450541fd80ca 0x7f44f442e980b2) (w 0x1eac73090b683fb 0x7f44f4819d0ed6 0x7f601a8eee833b 0x225473890e11d75)) (q (w 0x1b3c4a4459990c2 0x3e4c12787651636 0x1d943838abe918b 0x70c47ac4130bf2) (w 0x2416032819d01ea 0x67448287a1139d 0x25862b28abe9293 0x291c4ac49778b22))))) (q (q (q (q (w 0x49409788ff1f66 0x363c2c8824b1e2a 0x349438385651212 0x1dac2c589b5157e) (w 0x23fe2fc84130c0e 0x193a4bbc60712ed 0x5b46a690e70b32 0x23fc26789770266)) (q (w 0x3fc07a868d0e92 0x284c3d084750202 0x1ca44698a7f1192 0x25240e189930c0e) (w 0x27a40ce890500ca 0x4cc846419d92fe 0xba609982e88b33 0x2a1c2c883071405))) (q (q (w 0x38444d247098e12 0x4d439488d5106e 0x11344c048ff93d2 0x199a226c19d11fe) (w 0x24e247fc7a10bd6 0x8342ff88ff157e 0x15940bb8f3d0b2a 0x3c0c7e880330076)) (q (w 0x232450987eb0552 0x110c1a0813506fa 0x23fe46a88371e5a 0x2416131825f1cd5) (w 0x3d439488ff0775 0x3e408080ff06ea 0x104c3d088c49293 0xec79e48c58bf2)))) (q (q (q (w 0x4d45098e4303ca 0x23c410749778c0e 0x1dac7968a2f106e 0x4022107c607026a) (w 0xcc006817721d2 0x2e0a4bdcf03005e 0x8e4289897b1cfa 0x83c221844512b6)) (q (w 0xd0409a89770fc2 0xaa446289d10c0e 0xeec2fc84130d1a 0x3d434689491282) (w 0x3fc0ce844d06ea 0x67603280f90202 0x4d4721885d03c9 0x16bc46441e59426))) (q (q (w 0x6744bf420f8e52 0x11361ce8992833b 0x217667888710b11 0x2c0a438c44d0339) (w 0x2e042c949778c0e 0x273a4bdc5650e16 0x28c60ce89859fca 0x159451dcabf127d)) (q (w 0x181c07f80f50b22 0xa7418b4a479426 0x25644098bc3209a 0x3fc49f8e63136a) (w 0x25b40978a490c0e 0x398c42e4317948e 0xa8407f80f5127e 0x21ca18bc3171786)))))) (q (q (q (q (q (w 0x13942738583097e 0x17242a089b51027 0x192c3278053168a 0x1f8407a822f02ee) (w 0xc5c30389a51136 0x15c45e0800c90bb 0x160c2c480210e16 0x3282409c7151026)) (q (w 0x242411b8feb058e 0x3b9438a893f12b2 0x193c2e485411026 0x494097816d0c96) (w 0x162c18b889b10ba 0x191407f876b01ea 0x67403283b50c0e 0x67434f8a3110e2))) (q (q (w 0x8bc41b84d4862f 0x1a344d28e111ade 0x341a26ac3af026a 0x124c35184f30dd6) (w 0x162426c870b0ade 0x266c2fc8813157e 0x2b9242ec7151266 0x10cc7088d6f167e)) (q (w 0x4d44d288718c0e 0x284c524870890e7 0x3c5422889588e13 0x2424106821921b6) (w 0x1c243f08b9502ee 0x25b42098d8500ce 0x21cc3cf893f1cc6 0x40407f80f50d1a)))) (q (q (q (w 0x135626a8607026a 0x21c426a869f10b9 0x6743b580f51462 0xc5c09a806501fe) (w 0xc5e1158dc8833b 0x25fa22dc45b21b5 0x63449c419d833a 0x7744c9418d928a)) (q (w 0x6744f6893f139e 0x24120eec06501fe 0x19c78144d58682 0x3cb41be8177085e) (w 0x23141dd47099fb6 0x6360c68d4913aa 0x23544ac8837182d 0x273c4d2872900f2))) (q (q (w 0x6344f489ed1cc6 0x67407a81dd06ea 0x223203cc06501fe 0x22320c6c73b1796) (w 0x1cec2fc88bd1a5a 0x21760cc84f283bb 0x21ce14b8a6f1c7d 0x27b2446c3411a11)) (q (w 0x3d0c781419d833a 0x18c7608908918b 0x55c0bb800d00a6 0xefc14b8e3f024a) (w 0x4bc3048590920b 0x2694117890512b2 0x235446487eb1426 0x33c46a485f90e52))))) (q (q (q (q (w 0x3d455f85650e1e 0x19403c819d0386 0xd04384490593d2 0x1fac509822f026a) (w 0x23244d28993106e 0x3e4080872911aa 0x1c2607a8abf0aca 0xcb4058846d0639)) (q (w 0x8dc7f586e90526 0x241438489e88527 0x1e40e18d490d1a 0x3b72384c19d00ca) (w 0x228444c4905a09e 0x126c2c38ef90aca 0x21cc0a88157001a 0x21ce07a85f9120a))) (q (q (w 0x3d444cce9f20cd 0x164c30281fc9143 0x21cc1df41fd8b22 0x352439488c91426) (w 0x21ce0ce80650386 0x284c38d897b157d 0x1a92482c7291192 0x1c3c3858fbd0efe)) (q (w 0xa5c38d8125157e 0x77614b890503ba 0x283c5ca8efd219d 0x4bc3048d3b0c22) (w 0x26944b68959045e 0x1c2407a887303ba 0x232450988d50fd6 0x352439488d314fe)))) (q (q (q (w 0x67403280790386 0x5dc4b081fc83bb 0x21ce09a89928c23 0x284c46a87eb0c21) (w 0x21cc11787291192 0x269407c810101ea 0x70c6a487090d1a 0x7740ce806500f2)) (q (w 0x1e609a8bce80cb 0x672032c06513d1 0x25fc032c0651122 0x70e1e7841c833b) (w 0x776012802101a5 0x164220ec19d1249 0x1c2630786118ace 0x3faa439c5691e89))) (q (q (w 0x30ec6424891846e 0x1642482cefd0c9e 0x4fe7d0813f0ad2 0x3fea149c5f90525) (w 0x29241b090570dea 0x235446488550f8e 0x25b40068729005e 0xfa41cd89e913da)) (q (w 0x45c08580f5127e 0x25b24b0c41d022a 0xe6c85b497b97ee 0x28c620e89e9099e) (w 0x1ab4028853d09e5 0x12fc2498a478542 0x1c8c49a800d00e6 0x604699800c94cb))))))) (q (q (q (q (q (q (w 0x1c2c6988a650492 0x29960b3856f0ae2 0x3c9c0108ad71269 0x299669885eb14ca) (w 0x3c9c4dd81a1129d 0x4940a58147001a 0x29940d0ca491426 0x15c42f587291192)) (q (w 0x258420e8a3102ce 0x21dc0a58e2494cb 0x29944a089b70492 0x29965188961083a) (w 0x38924b3cf2712cd 0x27b44da88d72112 0x6841cd8967001a 0x17ac20e87291192))) (q (q (w 0x1420d0c1670ae2 0x52c52340518a7a 0x21dc25f849300e6 0x15bc53281a1136e) (w 0x1c8c0b38d310e16 0x273c20e8a3112c2 0x131402886ac8297 0x52c1cb89a480a3)) (q (w 0x185c4a6414b883a 0x6862ff8ddf1356 0x34a0a5c14b12fd 0x37444a549618156) (w 0x235c49849679256 0x37444c948d79dc6 0x23543e38a31927e 0x3d408a89e90e52)))) (q (q (q (w 0x128c76e4a47883a 0x124c76e4a659e4e 0x1c402884f303e2 0x17ac532800d0532) (w 0x15c438587011a62 0x27a420e81670ade 0x11d40a583b7148e 0x235c51f899880a3)) (q (w 0xeb44d248d791be 0x2b406848df883a 0x30042428c450ac2 0x1d9477b8e37119e) (w 0x13cc39e856f1c1a 0x1e843368eb71c16 0x5f400688df076e 0x42c2f5858b02fe))) (q (q (w 0x52c20e8115022e 0x8400640ad80a2 0x59c2b88d310302 0x26ac771894c919f) (w 0x284c12a823f130e 0x2f044674a479492 0x59c38587010302 0x291c6b989a6919f)) (q (w 0x14405688cf04aa 0x1464bf814b083a 0x284c52488d712cd 0x235446488370f8e) (w 0xfa479240ad8e52 0x26544a0895b0682 0x4540068145015a 0x49407a810b022e))))) (q (q (q (q (w 0x233e29786a2815b 0x199446bc50509e6 0x16442c985ff094e 0x27a24b3c8c91426) (w 0x5a411f89670e52 0x34c409285eb0b16 0x15c438585650e02 0x107405681670ade)) (q (w 0x141429784f292cf 0x259c0269060948f 0x2b40b387010e16 0x2b6028841d0296) (w 0xdf4279828311f5 0x19944c385050682 0x164c2ff84a71bbe 0x232441b8a130b22))) (q (q (w 0x23ee11f812511aa 0x343d084a3118d 0x5a447d8729134e 0x1c0469885eb0b16) (w 0x15bc2b8870b0aca 0x1114517416982ce 0x1ca44f8899512b6 0x6842c88a131192)) (q (w 0x59c2b28169028a 0x17ac0a580ad02f6 0x25fc0288125083a 0x1db417f881880a3) (w 0x4dc76c8c3710e6 0xd0435587ff0ad2 0xb644648a13106e 0x1ca446a87c71b9a)))) (q (q (q (w 0x4f463040ad956a 0x20dc1a080ad028b 0x273a056c72911aa 0x206465c405180a2) (w 0x5a62528e368297 0x3dca028c98500a1 0x1b5c4c941a19eb6 0x23244b683870d57)) (q (w 0xd047b943878e52 0x1db608585828daf 0x160222cc71f08b1 0x23ee2f188c78ade) (w 0x41724b3c2891c85 0x283c519869310f2 0x1f848358a151426 0x249409786091fd2))) (q (q (w 0xfcc818498793c2 0x28546e68f2d06fa 0x5cc3f187e1158e 0xfce07f81350682) (w 0xfcc4c9839520d5 0x8943b589e1130e 0x24944d28d49127e 0x5cc5d48dcc87e7)) (q (w 0x390c3498594930f 0x108c0b94a659426 0xd0409a822501fe 0x284c519836094df) (w 0x2a263f187e1158e 0x249c09780ff1cca 0x26de35c89b695af 0x3fc544ca8902e5)))))) (q (q (q (q (q (w 0x259e09d89669607 0x3e6a58dc1351729 0x1c4259dca151426 0x1b342794b458ade) (w 0x161c073835696db 0x11b472f4b738e22 0x41c40bc4b818e76 0x2f3e1f480ff1707)) (q (w 0x35b260bc5f91b0d 0xd041f480ff0846 0x230428685888847 0x2742614c73b1482) (w 0x4d44c34c45a0ca 0x44e22e811298c3 0x117649086bb1235 0x5a2634c8091175))) (q (q (w 0x281a0b4c5eb1ace 0x40d46ef4c8584aa 0x324671c86cd0bd6 0x380c5318dd50385) (w 0x70e2f58a950ade 0x19b47068e0b09e5 0x3ada650c5eb04aa 0x1bb40894cab84aa)) (q (w 0x28a453183cc8227 0x198c124852f1c0a 0x1ab2124c6291d6e 0xf36375829f098a) (w 0x17ac6428c91200d 0x3a4c8614a298e76 0x39644da4a638bd6 0x15bc6aa8e93190b)))) (q (q (q (w 0x17ac71c8a6316da 0x2a540898c0094c7 0x5f433641138bd6 0x17ac39d90071852) (w 0x32462a886629853 0x3282657c0e30245 0x198a650c5eb1956 0xc447964cb98aae)) (q (w 0x2b5e56b89408623 0x2f3e1118263179d 0x19b2668c70702d1 0x1d948038cd7890e) (w 0x382c66b8eca9a13 0x342438381690b02 0x382c6684cd78bd6 0x385a684c5eb200e))) (q (q (w 0x382471b4d278dfa 0x34b62f581f116da 0x349e2f58d270ec9 0x25b4697d0431369) (w 0x34ce3148eac9a63 0x285450984a71881 0x5dc14187e10676 0x205a50bc135142e)) (q (w 0x8944914c41887a 0x7e47844d37927a 0x35462e986509a77 0xc8423e4d538a8e) (w 0x34ee69d842f1ae3 0x159c39b89f7172d 0x6042b884729b0b 0x16c23744738b06))))) (q (q (q (q (w 0x41cc86a84eb10ea 0x3bf461d80ff02f2 0x11ca61dc6070c9e 0x11ce7938a4f1e4e) (w 0x4ec51788a315c9 0x434479e48a3888a 0x1fac5098a7f172a 0x181c46a88c911a6)) (q (w 0x2d1431f4ae5826a 0x361e39d871f0696 0x12ca6e4c21f1c4d 0x1a5c18185211d02) (w 0x1dd45de837916a6 0x39d4219813d1406 0x17e423943798c0e 0x226c6e44b53822a))) (q (q (w 0x29241bc4dc99676 0xde66b98a151426 0x422a6b8c4371ae1 0xd040a28873087a) (w 0x51464587fe9ae7 0xd044398d7306be 0x94612890da828b 0x27823ffc2252009)) (q (w 0x27b45008c8ba0d6 0x3d474f4d73934a 0x377e4398fa09ba3 0x322a171c2e30671) (w 0x38268298e058e36 0x1b344d284f30ec6 0x1d942f19067151a 0x35ce4f68d730e76)))) (q (q (q (w 0xe5c49286c11875 0x1fac209893f1326 0x20dc3e383db028a 0x181c3278ebf11aa) (w 0x284c52488d314fe 0x25b44bf87291192 0xe5c4924c3b881a 0x104c49f8993044a)) (q (w 0x1f1c5098a49028a 0x1ca446a88c9106e 0x25b44bf83db0c0e 0x26946b98c3b081a) (w 0x334e66987649877 0x9444848d551dc9 0x1c1c3978773084e 0x192c32785c90eca))) (q (q (w 0x23244698a4914fe 0x1adc4f042518e52 0x24941ac80651c1b 0x2b941c689929c1f) (w 0x24fc85b84cf0e52 0x2494707897f1576 0x30ec4b6860704a2 0x24fa128d0671ae6)) (q (w 0x2b44f081b317f2 0x5147dd906b216e 0x20dc3e38a131492 0xd6439488d51192) (w 0x2b64b6820d0c0e 0x2b40d9c3a312fd 0x1da2056c3971326 0x24fc48485f908b6)))))))) (q (q (q (q (q (q (q (w 0x864112822d12b2 0x419c10680ad124a 0x26941288c3b1ae6 0x218c87a835e815b) (w 0x9467e588730682 0x2aa42a18d551369 0x25642d4856f0856 0x264c38f8b770c7e)) (q (w 0x193c77e842704a2 0x1f1c5098a7f08f6 0xc841918855106e 0x2b5446a88c911a6) (w 0x2904366858b0e52 0x25fc6fa90b684a3 0xf6c056906704a2 0x109c704425192da))) (q (q (w 0x178c2fa8b7109e6 0xf6c05682510b92 0x2e04702878884a3 0x40c26a445b8e76) (w 0x28c41af842901f6 0x215441b87c708f6 0xd0456a88d50642 0x135649f89930e52)) (q (w 0x25fc5a486ed1fb9 0x178c2fa84f309aa 0x3f144ac845b0bf2 0x2b412885ff0c12) (w 0x9464f6896d07b6 0x256449f818d1915 0x322a0c6c21f0452 0x31b423f445b883a)))) (q (q (q (w 0x232442a87eb1c86 0x1356394813511aa 0x361c2b7867d0b0d 0x118c5bb863f06de) (w 0x116c26a89930e3e 0x162c45e8a410d9a 0x634128892512da 0x419c05683db13da)) (q (w 0x1c7c26a899288b7 0x2dc4279842720a6 0x116c2e485e30bea 0x634128892512da) (w 0x116e05683db13da 0x322a26ac41d1c19 0x256426a8b491796 0x634128845b0c12))) (q (q (w 0x6364b680ad13da 0x21b441c8d850a9d 0x193c77e8f911d7e 0x284c5248a7f08f6) (w 0x234c191832710aa 0x1ca456a88d51192 0xe444bf42518c0e 0x25b41ed82508723)) (q (w 0x1356035800c88b7 0x18f429681d501a6 0x1de410081950392 0x264c0a38bf108c2) (w 0x1f1c5098a49028a 0x1ca446a88c9106e 0x106c3b4897f0162 0x24fc48485f91576))))) (q (q (q (q (w 0x8a4118892512b2 0x116c106822f043e 0x25b40c6876b0c0e 0xf6c05690670b16) (w 0x42dc6bc89e0828b 0x1b342f184f320d6 0x27b439d8a8d0eca 0x9442fc87c0831b)) (q (w 0x94624c839119a6 0x1cf459e86eb09e5 0x107455387651886 0xde44c98251124a) (w 0x1a0c6c882ed16aa 0x2fe2128c4990ce6 0x834114893f1576 0x42dc36089e104a2))) (q (q (w 0x419c4b6818d20d6 0x2b64e78145015a 0x176a0a2c6171145 0x17e430d418d9e0a) (w 0xde602e8d4c84a3 0x218a20dc8731f4d 0x20dc237841b1466 0x2324509887311aa)) (q (w 0x116e02e8c308837 0x43aa2a7c05d0615 0x11fa2c3ca491426 0x3f1a1f6c3ed0646) (w 0x186e24c8df51e4e 0x18fe3b783070dc5 0x2fea33ec6f31406 0x1d7430d46e38972)))) (q (q (q (w 0x278424c86730d06 0x83c4c9461ba16e 0x186c20e8925071a 0x1adc64989a513c2) (w 0x1914056874912da 0x2934104420fa0ce 0x224423680b103aa 0x4242a0854d1212)) (q (w 0x8d45a94109846a 0x11b64ac893f03ab 0x1636253858d2149 0x7c427986cd212d) (w 0x1504084863b0c66 0x186a084c1150bf2 0x419c32280ad20d6 0x1c441b58e9e8c37))) (q (q (w 0x1a0c6bb875d1662 0x1c6c6c8841d16aa 0x278424c873b0ce6 0x186c83590b70f56) (w 0x419c32280ad0e4e 0x13aa056c20f08ea 0x11b44da420f8a8e 0x186e24c8e3486d7)) (q (w 0x5ac865888b1369 0x1de609b8f9c8edf 0xfa441c8fcb08f5 0x10a43dd47c19aa6) (w 0x228e3858b5490db 0x7bc3dd854b1b35 0xd6420e83f283df 0x280e09a8d6a917b)))))) (q (q (q (q (q (w 0x293608080f908dd 0x3c7c32784d30b29 0x173464444d39aa6 0x192c77e85950a32) (w 0x152c6a84aa78c9e 0x134c0348aa71e3e 0x3dc3da87b30f9a 0x4040d440698026)) (q (w 0xec29086971dde 0x134c54389ec89a7 0x165443980ad0552 0x217c40544d3826a) (w 0x1382405c4b30f9b 0x1d41404aa78932 0x1a42b481068503 0x16442ca8013006a))) (q (q (w 0x1a2a572c17702e6 0x3c8c24c826f0d9e 0x1cec4a5894f12aa 0x2b41d689249297) (w 0x1ca42a08d2096a7 0x1a3449290c30ede 0x2d4c4d24b778d6a 0x2e0620e892296a7)) (q (w 0x38c424c90bd09c5 0x25fa5e5c44f0112 0x2d4c0b5819d07e6 0x29242698e4287e7) (w 0x1ad439488c91426 0x25fc4c98607026a 0x134e1f98b5313da 0x40407f80f911fd)))) (q (q (q (w 0x6a44f3872901ea 0xfcc269899112fa 0x5ac0ce80ad0552 0x37ca1f9c9a516a6) (w 0x194451885c901ea 0x25643e38a7f03aa 0x182446a88d30a82 0x32145bb87290ede)) (q (w 0x1ad4492897f2186 0x7561f980ad0d1a 0x12fc00685710ed9 0x3b740448f2709ca) (w 0x40c20d84ea89a7 0x163c49f8a310ace 0x242426885430212 0x23543e3876f12b2))) (q (q (w 0x150430d8ee51426 0x1ca44648b3b015a 0x234c53f864f1dfa 0x134c4c983f30e52) (w 0x193c32585410b92 0x1ca44698a7f015a 0x2aa40f78d508213 0x11fc23d842f0852)) (q (w 0x27641b58ff307d2 0x264c76e84cf0682 0x1f1c42a80ad0552 0x1ca44698a7f11aa) (w 0x141434141ef87e6 0x11fa1b5c55f0a12 0xd043e083e91f2e 0x8d42fc8bae8837))))) (q (q (q (q (w 0x26d420d893f022a 0x1cec4ac8bcb1dc2 0x7bc4c986732006 0x17fc30286010c12) (w 0x21543e38a7f0212 0x2b439488d511a6 0x2e044f0897f07e6 0x1f9c394410983aa)) (q (w 0x1ca435589ec83df 0x7544f0810907e6 0xdf446281768213 0x10bc41b87eb1426) (w 0x40407c88d51192 0xd040d487291ac6 0x7564c8897d026a 0x3d474f85651ab5))) (q (q (w 0xdf46b685f90d26 0x20dc3f58a13127e 0xd0446a88c90846 0x27644da8729026a) (w 0x1abc35a897f1326 0x4240b5819d03aa 0x42605682a907e6 0x7cc51787e115c9)) (q (w 0x4d430384330b5e 0x3fdc4058d5a833b 0x181403481070ad2 0x5dc57280131e86) (w 0x20dc3f58a1314fe 0x1ca446a88c911a6 0x1a609a86bb0fb6 0x2b40eac3a11349)))) (q (q (q (w 0x1a44ec42358212 0xe9c49290c30d1a 0xd6405682a90e92 0x35b45a5864a80d3) (w 0x4d453287e11136 0x6dc3af837287e7 0x181c6b689ed01ea 0x17fc30489591afa)) (q (w 0x1264816868b07e6 0x249409a870b0e1a 0x32141388b2f074e 0x6de03489e1015a) (w 0x1c421f9c3a71249 0x41a4203834d04d6 0x27b4135c73b0e36 0x3a1434283f3033a))) (q (q (w 0x9c40db8fe30ce6 0x2b4154874900d2 0x42411a899306b2 0x13cc4518c5480d3) (w 0x186c47d84e30a56 0x2f52084c4990112 0x1ca44648a65117a 0x35244a489e6833b)) (q (w 0x24fc0ce89a30352 0x4244928225026a 0x32144c981d512fe 0x2b415487272186) (w 0x75446f419d80d2 0x24920cec0ad033a 0x6de8618c850212 0x8d6484829312b1))))))) (q (q (q (q (q (q (w 0x45411a838713d9 0x8c411482a9127e 0x67411781b7043e 0x8bc49280ad00d2) (w 0x3ba2034c069033a 0x160a0cec5670d1e 0x415211ac5710222 0x1c1477c876701ea)) (q (w 0x2b41ca80688527 0xd140998cc8870f 0xd840b98af906ca 0x1fac42a83e901fe) (w 0x106e39488d50f8e 0x24fc2fc811d1df1 0x3c1398b2f0836 0xe3c4bf8c1b0552))) (q (q (w 0x1a48618c850932 0x6dc1c389a5045e 0x411c0bc4423815a 0x1fac1f480ff0836) (w 0x106e39488d50f8e 0xcfc3878dd106c5 0x1634297894a89a3 0x55c27985ff0c12)) (q (w 0x3409285910b26 0x1c447de85650ade 0x1cec38f84630f86 0x32641c5455f86ea) (w 0x257a2c6c7010e0e 0x109c2308edb0ee6 0xf6c37a8765213a 0x3d4685903706c6)))) (q (q (q (w 0x8bc2c5858d1d3e 0x55c76d458d89a2 0x15942b8800d0b22 0x4940b980f51d3e) (w 0x13442af87ab0b1a 0x1c9c597825d056e 0x1fac42a8e590c8a 0x292450988d50f8e)) (q (w 0x17e421187291192 0x2694117841b127e 0x12641c7897f070e 0x162c0db8069190a) (w 0x1b3405682a91836 0xafa268d0c30d9e 0x14c14a838b1ec2 0x5cc0bc800d024a))) (q (q (w 0x19fc77c80f5021e 0x23543f586ff0e1a 0x24fc2fc84d10e52 0x108c1548c1b0836) (w 0x25fc1c389a5045e 0x1a40db8499071e 0xa5605690c3190a 0x1a0c345825d0525)) (q (w 0x106c49f85f9052a 0x1f1c1c389a5045e 0xe3c4bf872911aa 0x321460d81b70932) (w 0x1a405682a92186 0x1a41cd80ac836f 0xa4c1c7841c8527 0x1a60568069036e))))) (q (q (q (q (w 0x36445e582710839 0x6de07e81f8815b 0x13720fcc56f1749 0x2562149c4e70086) (w 0xe2a14ac4f32106 0x28a4650438782ae 0x108e2f587a11956 0x343a268c3e91cfd)) (q (w 0x3f2c40685a50ef2 0x3ec47a7455f8852 0x4cc25885948b1b 0x1a3e2b48ed48cff) (w 0x298a20dc2230835 0x70c27941138226 0x17ac54a87930492 0x70e71c86cf0d9a))) (q (q (w 0x4322124c069139d 0x395c27346938686 0x23ec2b882810d57 0x17ac64284991aaa) (w 0xa0664590c30492 0x10923afc7931851 0x1c0475244258866 0x309c1b9476d8e16)) (q (w 0x3f45e985a48edf 0x1f0628687668ef3 0xe1a3f3ccc11191 0x1db443b43878542) (w 0xdc415f480b82ce 0xcec2a88c211c8a 0xa6403a876d09ca 0x444090800d097e)))) (q (q (q (w 0x89c48448779016 0xd0449f83e916ea 0x27b41cd89930866 0x108c3af855d134a) (w 0x3d408a84d312fe 0x162c20e90671016 0x92476e85eb0502 0x3b7443b90668847)) (q (w 0x108e14082490846 0xdca269c0df1f41 0x202e3b3875f8d02 0x1a420e81c300a1) (w 0x44a0e1c4230502 0x1a402881c30f2a 0xafa028c2490502 0xb345e08a27061e))) (q (q (w 0x7540284069913e 0x88c49f4113a16e 0x1094426847b0387 0xf6c1f989ed0866) (w 0x320eac9930832 0x1c0c1a7834d00d2 0x2b9c0ea880a80d3 0x9ac08985eb071e)) (q (w 0x3f8c03482490d0a 0x113c801805104e2 0xa042118673216e 0x1f84850893e80d3) (w 0xfcc09a89ed084a 0x47c1c7899301ea 0x3f8c801826b00d2 0x14433982710d0a)))))) (q (q (q (q (q (w 0x44c1408423216e 0x395c25f84dc80d3 0x350c47d8111001a 0x14413c82490bd6) (w 0x126434180ad0d9e 0x108c33980691b22 0x1acc4d040518502 0xfa411487f480d3)) (q (w 0xca43dc881c815b 0x2d046b78d348227 0x3dca0eac607026a 0x8a41f4847f150a) (w 0x9ae2198f688493 0x272c4d786bf12d5 0x25c421989628503 0x1ce421e877287e7))) (q (q (w 0x1eec1ee835e8847 0xa3c781880704ce 0x30dc1bd813d1fe6 0xd0441b87c716b2) (w 0x1c0e312859c884b 0x346a405c62518f5 0xa147c44877919a 0x22f639a8b591147)) (q (w 0x1ed443585cf1f41 0x1ebc09c837e8b9f 0x1b2c3eb88b11146 0x346c3a98501035e) (w 0x285407d8103117a 0x97c13184d1109a 0x2dd41a082110fea 0x213c50e82110682)))) (q (q (q (w 0x97c451413989a2 0x21343fa8b290fae 0xd040d781b9036a 0x422a0d7c10301f6) (w 0xa1c41b87c70796 0xad458f88e5034e 0xd0407d81af16d2 0x1f5c55441a78e62)) (q (w 0x16ac29285010356 0x369c3b88b691a36 0xc841918a4911ca 0xd8484d88230f8e) (w 0x27b439881a716ea 0x27ac4e783410f2e 0x25b40f6887b127e 0x36a44e741a78766))) (q (q (w 0x18842ee86648357 0x6d63158bb8835f 0x69c21981ab13d9 0x4e20d3c39f1326) (w 0x25b44ac893f0862 0x264c5d0887b0766 0x1ea43b5839f03da 0x4e61d881a70c8a)) (q (w 0x193a04bc503012d 0x30b41be41a78462 0xd0407c81011146 0x1a8c02782a28373) (w 0x1bfc5a3425f8d4a 0x13bc27885608797 0x13446aa900689a3 0x198c2b785df0e7a))))) (q (q (q (q (w 0x13462ef86670486 0x59c2e383cf0381 0x1d942ef873d0ade 0x13442ef86670e7a) (w 0x8ac10b88f689a3 0x253410a88fc8a07 0x187426842158a06 0x2302458c7a10faf)) (q (w 0x22c44e148bd9aaa 0x231624387649163 0x237e3d0873d0bbe 0x17fc4c08ad712b5) (w 0x2abc33383992172 0x22c43b283db11be 0x5ac39e85df0f42 0xe641cb89268bbf))) (q (q (w 0x305c45880510bbe 0x27a22efc7a10e7a 0x237e02888b18732 0x167247fc6bd1389) (w 0x23fc4df4949896a 0x2c8400648ff92d2 0x335c6e98cc719e6 0x177c3d0856d1eaa)) (q (w 0x23fe46f839911fe 0x34b24a5c6231921 0x15b47aa8cc50c46 0x23fc3d085df1386) (w 0x39322efc39511be 0x252246fc68505d6 0x188c69448ff8c46 0x258e75b84f29293)))) (q (q (q (w 0x30ba381c71d0e05 0x1c0af496b8dfa 0xfc41fc87f892e3 0x7e62f281f89303) (w 0x391a514c3f714dd 0x3872517c6e70982 0x4c0b94a3187ee 0x320c406401382ee)) (q (w 0x1c546014a639aae 0x7c42f4858094df 0xfd484c4a8589e6 0x2b5e3878d98952b) (w 0x13aa09fcddf027d 0x357c63f4ae58b96 0x20aa573cc090e52 0x4c0bb83470066))) (q (q (w 0x1fac573837b06fe 0x1ca446a88371872 0x2d2e1178c089683 0xda52fca5f18bd) (w 0xfac01b4b5387d2 0x586071816096ef 0xc425c0c22b11b9 0x296c44b43118682)) (q (w 0x1f8c3f08ac71426 0x3aca44bc0ff2142 0x3cc4b44ba587d6 0x204628088109797) (w 0x2b7a5e9c5ed03c1 0x10c45ba45f18be2 0x2fe653a8afe95bf 0x2d7a5fdc52b0995))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c6094b5f8bd2 0x1f4621e87d09807 0x1f7e1bd87df1ebd 0x20ae08080f91055) (w 0x2cd2610c7a30e59 0x1c5457686a51b52 0x3b2c0e7866c984f 0x30be3118daa9853)) (q (w 0x199a618c7191c2d 0x17b464f4c3b8bba 0x159c30790d69887 0x3fc07c85d90b4a) (w 0x31f2437c86f0202 0x56c5f84c6d8c4e 0x167476184de97e3 0x31fe3c88c1298fb))) (q (q (w 0x32261a083eb1b3d 0x1aa435183150de1 0x5dc0298c7c9927 0x234c09287eb14fe) (w 0x75a63ec5a311aa 0x17b42c041d78136 0x327e38a8cb29933 0x36b2650c6f51079)) (q (w 0x18746d64cc18c46 0x33263798592998b 0x13425a2c7411689 0x3aac5a344d18f26) (w 0x1382685c4dd19af 0xbb4284827b003e 0x1f02270cb470d06 0x1612285c7050a16)))) (q (q (q (w 0x3e43d94117822e 0x30dc79681068f67 0x343e03789608f83 0x2b1c50e8b071ee5) (w 0x237611888dc960f 0x1942690cdc50b05 0x1cb2696c5470ba2 0xac13f4d358e32)) (q (w 0x35526a1c5891be6 0x9c13f84991c5e 0x12645a3427f9a86 0x35261448bd69a87) (w 0x4d45a88ba902ed 0x35463188e2c9753 0x3f2a6a9c3eb0fe9 0x33243a74325864a))) (q (q (w 0x208c3e38a1311ca 0x18142a188249abf 0xa3457881769adf 0xbf434c4d7380b2) (w 0x20cc3ef86f7115e 0xa2c686842f0702 0x9c2c24381826a 0x1cb23efc56d0056)) (q (w 0x9c7e348338dfa 0x16d429981f0915f 0x1c842b68c330b46 0x1a8c29c859c8a67) (w 0x14e42cf4d798e42 0xe40bb4d858a6a 0x41846594d8780b2 0x1c842608b149b37))))) (q (q (q (q (w 0xb7416b8ad4962b 0x3716339889285bb 0x374607f83f706c9 0x228a67dc57119f5) (w 0x2a5407c810107ca 0x1f1c1be8a9d16a2 0x34ea6efc341106e 0xd045d24d3b81fa)) (q (w 0x4cc02a83289beb 0x205c3dd85a5103e 0x15623f847b05f6 0x782702c5ed1be5) (w 0x11fa444c1d91112 0x38b2704c3f1044e 0x18c40f84e0f8c3a 0x45e24d81169c2f))) (q (q (w 0x1a1a70ec5e50b05 0x389624c8d890e16 0xd0411180ff16e9 0x369c29287709c4f) (w 0x3ec01c8a490b9e 0x367c2eb884d0032 0xad423d8d5316ea 0x389c39883411652)) (q (w 0x168a2e7c3f10866 0x13c42fe45d78286 0x2cfc72e4b2989da 0x1bfc7338d429c5f) (w 0xc6c05f4e358e02 0xc6e0f9864c817f 0x18c471bccf30b45 0x56c2b68dd31632)))) (q (q (q (w 0x1c0462a88bc9c73 0x17ac45ec72d0dfa 0x31c46194e3b8f3a 0x3916003812298e3) (w 0x57271ace350e59 0x1e64609415d898e 0x4c41438af09c8f 0x27f2727c6f9178a)) (q (w 0x181c09a8e5d9ede 0x399638a8c209cc3 0xf5c38885c50e8d 0x2a5e0d28a969ce3) (w 0x16842dfc5bf0e21 0x1c42739c0e301ce 0x16142dc853301da 0x1c842b68e730b06))) (q (q (w 0x27ec32845338ce6 0x39d673d872893f7 0x132a73dc0090a65 0x2fa265cd191c2a) (w 0x1643da40bf8a7a 0x40043c74e1580be 0x39fe21987709cfb 0x16c063801702f1)) (q (w 0x31e38b8daa802f 0x2ca24fcc9f91551 0x40aa0e2c531038a 0x31a740cd890932) (w 0x35843f34e9f8a56 0x1f9e222812d0e52 0x3a8630684390ee9 0x1d8e38e876320a5)))))) (q (q (q (q (q (w 0x3a963ca871d20a1 0x374c24c8cf309b9 0x3ab63ca87629d57 0x318a759c1251945) (w 0x26483f4c639856 0x18343f34eb580f6 0x190627686408fcf 0x258231fc63f0ee5)) (q (w 0x8dc5f8406b80d6 0x182c2a1864892c3 0x35fe2638d7e97e3 0x39da75dc11d1469) (w 0x376a59bcdb1166e 0xc0c40b4ddb8c1a 0x2e8e2f28ba29d7f 0x171a722c00b1c89))) (q (q (w 0x40e2072c58101ca 0x10045cc4ec18bca 0x1e12197c32f1856 0x128c64b4b998e82) (w 0x3b4e1698b409d87 0x1e2472f83191571 0x2cdc55b4e5f8e76 0x368276ac56d1ace)) (q (w 0x91c0534da18866 0x1bc276fc0d501b2 0x2c9c6514ee58632 0x19cc8014ee78936) (w 0x1aa426d8dfc9ddb 0x1c5433982bb057a 0x1ece08087b2857b 0x2ad22c3c6070b0d)))) (q (q (q (w 0xc2e1858101002a 0x80277bc5591a1d 0xd440c9838b017a 0xd463448514817b) (w 0x1a2648e80ff126d 0x1ee273cc2291cf1 0x3b32215c4350856 0x230a21ac24d0bda)) (q (w 0x2c12766c723097e 0x15dc5994f058aee 0x3c261c487bc9667 0xa7459e83190715) (w 0x3ff44494b3d8e46 0xd2c2b8871116fe 0xb2416587230ce6 0x3c4c0888f089e27))) (q (q (w 0x19cc391857107ae 0x3c26088837287af 0xb3413b868505e2 0xf5c1a58673053a) (w 0x1c443c18ee49e27 0xd2c07180e90716 0x3c4c35288930a6a 0xdca772c7230ce6)) (q (w 0xbc613b868505e2 0x3c6e5aa873d09e5 0x1c4478d8af31dad 0x2cf40aa80ef0992) (w 0x3b9417882cd212a 0x3c4c44986a50a6a 0x19cc391800b07ae 0x2dec00643d78696))))) (q (q (q (q (w 0xa84579c00d04f2 0x1c8c1eb86730d4a 0xbc42be86869dcb 0x1e0c231871104ee) (w 0x13459e838b166a 0x19cc57982a11126 0x3b9439183d70696 0x1c8c26388c287af)) (q (w 0x230e2b98b669127 0xdca59ec55b2125 0x242220bc277082e 0x2d9e4b689a51702) (w 0x2e063a384f10de1 0xe1a772c5f50ecd 0x2d1427943878e46 0x7c43414b458dce))) (q (q (w 0x9b613682cc9e27 0x3c4a78dd0b713d1 0x19cc2798f318da2 0xa84391909504da) (w 0x37f2136c00d009a 0x19cc0f88f131b7e 0x14942d58a669b7f 0x11e43b9877105fa)) (q (w 0x232452488d510aa 0x2da43988d1b0a02 0x1dce4658a1d07d6 0x382279bc5e909e5) (w 0x1fc13d4327864e 0x3d0635e893a9c13 0x2aa27a2c511168d 0x11ec3aa82fb09f2)))) (q (q (q (w 0x320e6ab8c8308fe 0x1d3c3a983c307f5 0x3cec2c882ff0de6 0xfee09a8a131cb6) (w 0x20dc01a80331715 0x2e2e4648a1311aa 0x1f3625987cd1fe9 0x18f272dc0ff1d29)) (q (w 0x1ed231ec4ed09de 0x1f0274ac45b0b32 0x40141bf80130076 0x1fac41b81351e9e) (w 0xf5c4ab47c191aa 0xdec7fa837c9e9b 0x11e416b87509e9f 0xc1c6804f5b87de))) (q (q (w 0x64c103430793fa 0x11663ca84589ebb 0x134204bc2df012d 0x17a465c42df8c3e) (w 0x187e3ce8dc689a3 0x1a8a65cc79d1a4d 0x15cc6624d278e2a 0x175e2ba85d68ae7)) (q (w 0x2e8a656c7251959 0x13046bc4ba38ade 0x35e62968e9e998b 0x309a3e6c03b0f99) (w 0x12a46b74c278ce6 0x71629681c48953 0x40ba197c24b065d 0x13dc7834d6f81f2))))))) (q (q (q (q (q (q (w 0x2b9e2178ae689ef 0xc126b9c1311ae5 0x1abc4aa4dc7821e 0x3c544444e9f92ae) (w 0xfbc5a048899bf2 0x676307819c9e0f 0x18fa57dc3ef15f5 0x3edc45f84eb0c1e)) (q (w 0x3d8c16d8b509e2b 0x287446a87c707ea 0x1acc4e64f619196 0x16ac3a94f699396) (w 0x1e4c72f4f6b8e66 0x2b446f647938c4a 0x4d453c4f6f980e 0x10640f04f79845e))) (q (q (w 0xfdc52b4f898be6 0x3e4e0a6800c94af 0xf0e1e283c306f5 0xf163398f450b11) (w 0x36b277bc09d1ded 0x39fa7a2c71d0c4a 0x3e5e1118433184a 0x1f326fbc10f1bed)) (q (w 0x4d46ad85910c0a 0x45469a83b49f37 0x29f47794f9d8f3a 0x3e8612685f30cda) (w 0x27047a881f12185 0x15746424fa380a2 0x27047d1861d0cca 0x3e8e2f9824d00a2)))) (q (q (q (w 0x3e8c2aa86230cc9 0x17cc7d0879d13c6 0xa4415f4fa1849a 0x3e74340904100da) (w 0x424460b87610812 0x1cf447d800d1972 0x34847798d09023a 0x19b421a8abb1bee)) (q (w 0x270402889e30f3a 0x10262f9824d1f42 0xf6c10d80f51361 0x279c4ab81671346) (w 0x18842de8c170eca 0x13cc2ff873d05be 0x241c2f98eb70cce 0x1e7455d897d0812))) (q (q (w 0x59e4e0805113c6 0x59c30f81cf1971 0x1444f1879d1c16 0x20cc75741679382) (w 0x1e740b3866d039e 0x270402889e30be6 0x270402889e30c3e 0x13cc7058c2882cf)) (q (w 0x3d4476a8ab70c46 0x59c3ce87d70be6 0x430c7158c8485bf 0xb7c4f181670be6) (w 0xb7e28f8fac82cf 0x102628e851b1a01 0x41a2decf610e51 0x2e2c009817310e6))))) (q (q (q (q (w 0x235446487eb1426 0x182410c87291bd6 0x188461d48338baa 0x2aee674882892fb) (w 0x35d260bc34116e9 0x17842e34c298bda 0x17746aa45e1832a 0x1a5c5434c3b8ade)) (q (w 0x1fac452858699d3 0x1345964e0b8fc2 0x14d405b83190992 0x132465940b7966a) (w 0x157e686855e965b 0x39f63a081951cf9 0x13825c5c0311715 0x13863398d910932))) (q (q (w 0x363a654c5f91951 0x2c24383870f0ede 0x47c2fc84190b06 0x363e25c84e48edf) (w 0xde60b9837902f1 0x3132757c607060d 0x181c7b84c4d897e 0xf841a38d9e9f3b)) (q (w 0x3e8e09a90ac9f43 0x28545098b9106f5 0x3e9e25085889723 0x2f47d6c29b0599) (w 0x190c0ab84610716 0x15b459b8cdc817b 0x23c442a8da08c87 0x160413f8e88966f)))) (q (q (q (w 0xc8c24b8fae84ff 0x2b446b8449787de 0x214c53f858695a3 0x14247044da1909a) (w 0x37f469f8b4705da 0x2cde59b8dca9c13 0x29ea744c4331c41 0x3d8a53dc6010ace)) (q (w 0x17546b44fb185ba 0xb345bf87be9ad3 0x3ece2a1864e8f7f 0xfc47dbcc830ca1) (w 0x4c81e4fbb8baa 0x192427c874e9f8b 0x1a3c7e24fc78ba2 0x182410c8a0f025e))) (q (q (w 0x3f6e09785949f8b 0x37c27eec42f0f71 0x85c7834df18c0e 0x407a6f7cdef025a) (w 0x8ec7a44f078262 0x13c45cc4fe38c5a 0x3dd629b8f749733 0x3bf432782d31f31)) (q (w 0x3a8463a8ad918ce 0x21545248a7f1d72 0x302446a88c911a6 0x25d263ac439043e) (w 0x10344bf49758a12 0x13f627e84fe881b 0x1ca446a88551bdd 0x37be02889ea89ff)))))) (q (q (q (q (q (w 0x344275cc5c91bb5 0x33042794d118252 0x3a1c07945738ae6 0x1d043c44cc18b16) (w 0x20c1db4f998e36 0x10bc7cf40838302 0x200c3ee8105186e 0xede00c8269100a)) (q (w 0x3f9a09fc863027d 0x2b523eec401065e 0x17942cb4805845e 0x3e7e1cd90668b2f) (w 0x3d727f3c52d09e5 0xcd6615833508a2 0x37f2228c635187d 0x3b9c2714f5d83e2))) (q (q (w 0x110480d4feb8976 0x3fbe6bf800c9fdb 0x35fa7fac5e91f4d 0x2cc42c14ffd829a) (w 0x3cf2800c11f1612 0xe944bf46978d2e 0x27ac3808cfca007 0x2b1c4ec8a570e5a)) (q (w 0xa241be882f0d66 0x278267ec1350682 0x249467e900596fa 0xe644c94cfd927e) (w 0xec48018cfd200f 0x26d41d7896d0f46 0x406e35989d8a013 0x3adc2ab84f31876)))) (q (q (q (w 0x2df42f689e10cda 0xebc4b687a32012 0x34a42795009936a 0x252468f4d299152) (w 0x187472a501f8f46 0x25264a486670cda 0x1e8c80489c3203e 0x18bc5cc4e55936a)) (q (w 0x2cbc4578d0aa013 0x3cf425384991b12 0x1bfc380871313da 0x1acc44389d90e5a) (w 0xd64144837d106a 0x401409a834112da 0x304c4e183991326 0x221e4e783af124a))) (q (q (w 0xa243a78e4311b5 0x1a2c4f085c90d86 0x97424c8d9104fe 0xd64786836313b2) (w 0x3cea13fc34112da 0x1a2e30385af214e 0x23c428b84b10cf9 0x20dc279905f170a)) (q (w 0x165c58487b51146 0x3e408081b9117e 0x9fc406881901ea 0x10f43458823152a) (w 0x4d472e89590886 0x24fc4b68607028a 0x9fe398834115ee 0x2b0c6b385130019))))) (q (q (q (q (w 0x1a2e2b687f3145a 0x98c7868f7d1055 0xa144f08e1913b2 0xd0454a8289050e) (w 0x2562142c96d1326 0xa1466c82878d16 0x1cc41a08af7127e 0xa164c9827f1386)) (q (w 0x208c50a8d95050d 0x24fc13f89c3050a 0x1cac4c9834115ee 0x27b439884890732) (w 0x9fe3cf89eb0f32 0x294a142c6b313c1 0x9fc4924287823a 0x26d472a8887139e))) (q (q (w 0x9fe1d790030762 0x362459780271b01 0xa345c2468b8932 0x1e7e50d8d948e57) (w 0x181c53c86f316b9 0x221e5fc8dd09057 0xebc4b6824f19f9 0xa2403289e09147)) (q (w 0x285452b837d13d6 0x280c3f187e1158e 0x249409a897f0682 0x1f844b39004915f) (w 0x256448486091636 0x22bc49f8fcd0496 0x11d424688a3139e 0x264c1d7896d041a)))) (q (q (q (w 0x24941d2897f0732 0x228e13f89b50762 0x270c38b848d0e59 0x13ca13fc27f1146) (w 0x1f5c2f58dd31296 0xf2c3f9448d8f42 0x38ac24c8ac30bee 0x37fc27948a38ada)) (q (w 0x13d42f68c3b115f 0x181c30a843b139e 0x4d4796819d14ca 0x26d486188a31386) (w 0x27843988e8d0b7a 0x24fc4648a491426 0x20dc6ca89591f9a 0x1ca446a87c714ae))) (q (q (w 0x3cd20cec9eb0682 0x18842f0443b84ba 0x6760ce89ec8bc3 0x2adc451c0511385) (w 0x2a744a5c0f51cc6 0xd044a5836092cf 0x280e02889e89297 0x8941858f7b02e5)) (q (w 0x1fac41b834107c6 0xd6c16c872911aa 0xa2c62f830885b3 0xc0622183010dbe) (w 0xff476886910fa1 0x259c4a582d90602 0x234441b87c71492 0xd0439488d51192)))))))) (q (q (q (q (q (q (w 0x12344e142d98e92 0xb644e780510603 0x11d44f6819d1836 0x9fc4da89e113d2) (w 0x189475290c2833b 0x2c0453042d98e76 0xf6c8618763151a 0xb644e78219130e)) (q (w 0x11d4647871d2012 0x270c61e8959025a 0x398c55b42d980a2 0x270c16c830981ea) (w 0x134467942d980a2 0x3f3c31287032012 0xf8e2b6871d139e 0x12f44ac821918f9))) (q (q (w 0x124c6e3800d07aa 0x314c5618d750e3a 0x664556448d8ada 0x34640ccc7410c5e) (w 0x2b0c6ba848d09e6 0x23543e38a57127e 0x15b462983e30e52 0xf8e16c834113d6)) (q (w 0x19ae335855d1211 0x299410682210bfe 0x28c41fb8823130e 0x22a2381c13501fe) (w 0x17b433686670aae 0x3f3c381893f049e 0xf946e64703939e 0x3f1442381010896)))) (q (q (q (w 0x12bc7e38839207a 0x1a3c2ca86f30ace 0x28743e387eb0b22 0x29fc4648a131196) (w 0xdf41458f2d11a6 0x4d439488d5106e 0x1cd441e48478682 0x21ac22585d107ca)) (q (w 0x4043d987b51086 0x40ec6e6444b81f2 0x1804302844b156a 0xa2c14688470c12) (w 0x20dc3e38f2d06fa 0x4d4381872911aa 0xb644f583e31386 0x11d44f0819d0ed6))) (q (q (w 0xd0413f89e9136a 0x20f473687f8833b 0x3d0c30481770c8e 0x4043798f0310c6) (w 0x232c0d48f9b01f2 0xbfc4648a130fd6 0x3cb41a0813506fa 0xa2e39488d5106e)) (q (w 0x9741318d9113b1 0x26d409a828b1bbe 0x1ca446a89eb0d1a 0x31ec2468c3e8517) (w 0xdf4141833b0dce 0x1f1c52b893f106e 0x27ac1a0872911aa 0x270c75989b50976))))) (q (q (q (q (w 0xa2e3b589b50516 0x18bc2798cb72189 0xa0c63290530d52 0x28546358879084e) (w 0x4b410c81730fc2 0x30f418484bb12b2 0x1945008c8f1386 0xd644da84750516)) (q (w 0x5ac1a0827f13d2 0x1e4a145c19d0e36 0x19469989c30bde 0xb6638d816b06b2) (w 0x19aa1f1c24f1b49 0x1fa46b5820d0442 0xf8c49f8a311052 0x261c1fb893e8897))) (q (q (w 0x281c07a820d049e 0x155c24985e90b12 0x270c09a844b1152 0x3f3c16c89eb1016) (w 0x6744da828b139e 0xd6403283008517 0x229c4ac42d982d6 0x155c27989c312fa)) (q (w 0x17b43368eb71292 0x2acc52b893f049e 0x27b41a082d913d6 0x365459f89fe85b3) (w 0x3c5416f85948603 0x232440c8a131492 0x1ca42de8443087a 0x13cc09a8e5d09ea)))) (q (q (q (w 0x189c31586211386 0x1e844f5830112b2 0x114006444b8bfe 0x65410282071bee) (w 0x30a42f88dff09e6 0x295c213893f0bda 0x91441b87c706f6 0x514394895911aa)) (q (w 0x27ac63d89c3026a 0xd0416c87a10896 0xff216cc9ed0d1a 0xdf41bd83c305fe) (w 0xd6c7598173044a 0x1944b3894b1386 0x5ac1a083590e92 0x23543e387eb106e))) (q (q (w 0x328c4e1435b8e52 0x270a1e1c125026a 0xeec54c85af17d2 0x23240b5835906ea) (w 0x28744f58aff127e 0xa0c3f389591196 0xf0c1bd842706fa 0x20dc1a0847506b6)) (q (w 0xeee4f4872911aa 0x19e441d8ef110c5 0x9a42e585d10b4a 0x3d8c07c81010372) (w 0xf6c6e68b51107a 0x205c40688030776 0xdf41bd82ff087a 0x1e9439885bd0786)))))) (q (q (q (q (q (w 0x2874509835b13d6 0x232c46488370f8e 0xb644e7872911aa 0x11d40ce828b13da) (w 0xd0413f89e9136a 0xa2e74390c2833b 0x3dcc16cc3ad12d9 0x97407a8d8313b2)) (q (w 0x1f1c50e8b5106c2 0x26d439488d51196 0x27ac0ce89250682 0x419a1adc27f13d2) (w 0x45458483ad1d02 0x24fc13f89e9136a 0x24944f5835b07ee 0x3b14006435b833a))) (q (q (w 0xeee0a681431622 0xa2e1dd8ca30515 0x137a1e1c4992185 0x167c1e188fb1fce) (w 0xa2c5888073097a 0x270c6e983bb1946 0x27a41ad892500a2 0xa2e0ce89b504fe)) (q (w 0x273c7e78b5f1a51 0xc162f4830486b7 0xdcc6ad801f1815 0x20f446483db1426) (w 0x15444f687310e52 0x1624279835b0b92 0x3fd438785650ade 0x19140908a550936)))) (q (q (q (w 0x419a1e1c05113d6 0x4446fd83fd8742 0x24944bf83c3001a 0x27a44da828b0366) (w 0x2c5486143c384fe 0x37ec73385dd09e6 0x6142ba8111046a 0xa2c4bf83c31386)) (q (w 0x61613f89e9136a 0xf0e4bf83a11915 0xf0c73387210ae5 0x1774703444b8ada) (w 0x19147e7835b0b82 0xfc55389d886b7 0x109c72582090d8a 0x1b6c1fc87711dd2))) (q (q (w 0x14fc41e8f3f127e 0x18ac05c85c90bda 0x395c28b84b91bfe 0x5144ac873109e6) (w 0x232452488cb143a 0xfe602889eb0e52 0x24240b98221127d 0x160c2ae80f5023e)) (q (w 0x399c1fc85dd035e 0x1fac0a28959026a 0x1992110c72911aa 0x395c1fc85ff0bd2) (w 0x8842b2856f0b22 0x27b439488c91426 0x112c4e1813506b6 0x6cc492897f030a))))) (q (q (q (q (w 0x9fc4f489b50516 0x17fc07a8a2a830b 0x17a424984d10b12 0x22a424187888443) (w 0x5144f68fcf0442 0x1c1c2b2856d1386 0x4b410686450e02 0xff2110c24512b2)) (q (w 0x12e426e43f99b12 0xfe4088857f001a 0x295432e85dd09e6 0x3e6486143f99cce) (w 0x13cc70181c108a6 0xfe464885831aaa 0x9143228fcf1152 0x31ec86141c19cce))) (q (q (w 0x270c74385830caa 0x8840e089ed028a 0xf0a1fcc24512b2 0x44400685730e42) (w 0x27b40a289c307f2 0x88452a8e670382 0x2494122895912fe 0x26d414581850366)) (q (w 0x3f820c2c27f13d2 0x30ac27980ab00de 0x144c0c9809d001a 0x165c0ed81e121d2) (w 0x17242ea893f0816 0x1bb437141c18482 0x26c00682cd09e6 0x43a42898193013a)))) (w 0x8862cb81db03c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(9,1261025489527685125),(11,693328631907169929454030012421),(13,693269394247027544480156811270),(27,4685909879624235917343),(40,16979533911),(42,3568500362472524113080327141714204949563457540),(50,76473081297118850762317849),(52,1026926275069476905),(53,62870046294220767264604295),(59,5903665252851260727429),(60,819741999438700567),(63,936859236566245509),(65,5030513005693466192156705556693137),(67,557121078272726585324201902213),(70,1121527164602957921),(71,900812294652559497),(72,105564995911824),(75,1207024624592855044),(86,29318849481636657039179805),(87,4422080338314117699579800034803847),(91,345767763400611756925353383680031602245791),(94,23204081787855600190437895772152417621635981508743),(95,131402243891334),(99,136904097587398),(112,15827698258648691277843),(114,75566055071195379098886278),(120,100067639189659),(121,8412530502476195242009),(126,1823973793681547270),(131,1918587496001439842308),(132,1139536613296382105),(134,6678405983748827086872),(137,2140043014223769698320),(139,115462211051653),(140,120960708944025),(156,77682782190736253192970305),(159,465557787439442404442638990741024547184644),(162,69824827285535),(165,4095636594410358423596),(167,122060220588185),(174,127008022913159),(176,7895918115861831000198),(177,963870386419859607),(179,1139537164662710374),(180,9335079445721226248392),(194,123708010725431),(195,1108003716974190633),(198,4575211414528572620828),(199,1270082716897075218),(204,631415919036265033522105000068),(206,869234314192527385),(208,250083535267882063511752671273),(209,544759509646406076895413289100),(211,12986944728737795022865),(212,299612320325443395514253123604),(213,17114800224),(214,118210990350469),(215,1013430326641557663),(216,708130115659372115451963482134),(217,12953264180),(218,8302025738897511932049),(219,19647295278696244109811718),(220,8052884153005523859052699559600149),(223,1135012671898681500),(224,4077242229898909980789386196557917),(225,85766269313049),(226,623989487800132324496889864342),(227,6198817656676733558814),(233,19647258394216945212899336),(234,38387195238940657437827097),(235,56825896815999337094086801),(238,7674732831760427630725),(242,8376949633909195151582347344945156),(246,16711360564),(247,69820152100728444130148407),(248,125908712800453),(249,13023973324872827199510),(251,67405731727066671241920652),(252,140202430685341),(253,4612122917624860639254),(254,56826565865771390820551685318968942596),(263,15052980062794308763721),(266,864777999537676313),(270,12986944728737324982289),(272,42373645605330576864342357484747522193),(282,14765432979),(292,250093206785087918140614320157),(296,76473782489586229948162196),(297,8302034753246343667857),(299,38083487868852574695555102),(303,74357719596934550942761128),(309,38385793119740276307689504),(310,5172586446448372684998147017162884),(318,4624854909797813294788254985568404),(319,16711688264),(320,1026943873765933152),(322,15435866153),(323,115462211084421),(325,106107704369205),(329,114362699776135),(330,77379554481081214960214046),(341,1072075721353374567144484126761),(342,112713431916677),(344,15302459560),(346,38388006873149807557795872),(350,9187519006128850935945),(354,220455974060076),(359,6567757048903082606739),(364,12953264168),(366,544995482657988640),(367,1720444885033148487),(368,8707894651362471190696),(369,864795044183654568),(372,3468379739159299039239),(376,8449626698792509481108),(384,38388006882151508784439321),(386,123708817088660),(387,1720444885033271343),(388,1139528906781696021),(389,84629271732816998652125189),(390,515041091128496350622567727240),(392,26296424243129542303227924),(395,10330505479785952755729),(397,2576106208444534829790038247866390),(402,14905261980171404451857),(403,11806479192864413949969),(407,66498041319241612252029068),(410,549703714644373313368162967694),(413,130857387475110),(414,1148557009912176828),(424,4787215711312213236697871265726632),(429,1148541613528064160),(430,1866130252360779871084523250941964),(437,8449626722434090123464),(443,160950341023760704156727484438),(444,123622995624112820179902484),(448,2089328375840462830992616904319001),(450,100615985537171),(451,8523251546600273862791),(456,12282175540),(475,421966752096641590490151750466759366475797),(477,118210990121111),(480,1387141674538803220),(482,9298226493270263365780),(483,15237452002731642806327),(484,15348127970173423058976),(485,1135042911152996548),(486,9076838540037728886919),(489,5152281742740121736583994464714894),(490,1148536115969646727),(491,127008962437301),(497,1153045214564720797),(502,11806208965891655467037),(505,9371765736939972976680),(509,562209611018724086137806109663644539387929),(511,37478951172067865758367772),(512,106115557081245),(514,103915996954781),(516,1720444885033164879),(518,139101174472756),(519,77380661420849020926410911),(520,864790095777169463),(523,9335083925129450070164),(525,299611715862578624195939508249),(526,1139537711398584407),(528,19647332212727234408218646),(529,1720444882952609847),(530,71946534327728328561881216470743367720),(533,1751935993403244575),(538,1153045213155139729),(541,1387199404939075637),(550,16711491638),(551,127008962322565),(552,140202699579596),(554,26296534923593984560586777),(556,1148557007093506231),(557,10330361346456203501573),(558,1026930676404789272),(560,105015642783903),(561,140200551833772),(562,9408654724793481027741),(563,8523220018653901873302),(566,1139521216911228956),(567,224851335888900),(568,1144019871287656606),(569,8117472703928905965716),(584,968361341193601156),(587,37783433323410446352719904),(596,3579060206902842753046),(609,999917328669073543),(613,631423777459952433327421112520),(614,8486466154740724072582),(617,1033125767164584837124),(618,689131017068421252),(624,76170850062918520694800552),(629,224306412503116),(635,4575211414528773963804),(637,24483625863555102978187268),(638,1711436586065436741),(639,37783396267791063751843865),(641,711647910324084761),(645,1139535514053419196),(647,7564052382712339865754),(649,8117414157133750182035),(657,68629144009654251201440942259461283910),(659,38083524784860919274766366),(660,1040449725382860996),(665,8523427206779433541764),(679,10330415394599735599109),(687,51509674140275880401838574466934915076),(693,1751949738842415122),(697,9076811512392852275335),(707,124834577955048838641868832),(710,520014102812356786808349774545902649942038),(715,8080520668986331078804),(716,10330568516987066195975),(719,122060220711062),(722,222652312633348),(726,1801492083522560018),(727,124830113842983000930181145),(728,1040449725517078678),(729,126941712488478997090025498),(734,4686036011199792324653),(735,9076816020391130185906),(737,14698111124),(743,38388006751547119590703133),(747,1108003719121936531),(751,139103321989303),(752,9224385467181551575197),(760,8302034745000006516893),(776,1540282755714834454),(781,1031438677367398553),(783,139104932864148),(798,1144037465621446861),(799,115465919361883271307444302),(800,1144037465621373086),(801,9187505491482617905284),(824,224307217989731),(830,115465919361872275654205518),(831,12618036868861837647879),(836,7895909108658213396501),(837,8449626714736971645096),(839,1540282755445891091),(841,762601289743627086167227383814),(843,6936898554770341732061924385153049),(847,139104932913345),(851,1108003719121903763),(853,1013429776416276616),(875,11363649245956488470569),(887,5172633493308243056721180897829014),(893,1878068121400131634),(900,1540300897656692758),(917,255044061059598031454329839623),(933,11806479192865621934111),(943,71637304308265030409142420),(945,77380661434350473288736961),(948,9445872502353861918877),(950,1040447525889581191),(951,1139536063540666525),(953,113945944534679554819080245),(956,1002816059321899812604786917382),(957,9482775003198496850098),(962,77380661420849021262217422),(965,1153061708313116862),(966,14093884498192089202719),(975,38388006895662307666550809),(983,213856219611140),(984,38388006895683750760792096),(985,1769943792292634630),(986,218254266122244),(987,1873515038850056200),(988,213858904293420),(989,216057927548972),(990,7748447747163028619411),(991,77077544414123640489361580),(992,113944468511401040792485913),(993,1126035161940942995),(994,314467903397401870129397424169),(995,3547445),(996,8191075032088595030158),(997,21762140573662811898560516),(998,30830486416546752706707495),(1000,1720444884026351671),(1001,3350799),(1002,3547409),(1003,1153060607929049303),(1005,544953148775776276),(1006,4462608014786180301107984052879496),(1007,14429757573),(1010,3449113),(1011,4686017983607143129113),(1012,3514649),(1013,3547417),(1014,3219739),(1016,3318043),(1017,9076766473647598149791),(1018,19647332235247982129479712),(1019,1071983719337238711),(1021,3547423),(1022,3318049),(1023,84628386433217747979804692),(1024,3219749),(1025,3252517),(1026,4464548950739721256985),(1028,3252519),(1030,217707194990636),(1031,126035017979635242799349786),(1032,4021822604766240948252),(1033,9187519001181518635156),(1034,216060075294796),(1035,222105241501740),(1036,224854020571180),(1037,220458121805900),(1040,15089657353967874932752),(1042,29319919505397767626555414),(1043,15790975927630359339028),(1045,38386973855493774584840214),(1046,1013428127618293917),(1048,564567156582745544208336289949),(1049,20771641845889830722894291787378270230),(1051,3547447),(1052,222657145061452),(1054,563017031751532604),(1055,66498484090639526938181777),(1056,762601591975086493424551100422),(1058,9408947493957323702462),(1060,3350847),(1061,114856402354971227422957628),(1066,3547457),(1067,3252551),(1068,71937838568131166416920721),(1069,218259904036963),(1070,75566055071188231870718099),(1071,3318087),(1074,3514697),(1075,1837518131762454546),(1076,124826092304153396034289690),(1077,217709342736460),(1078,14499433610549794291756),(1079,67299104185161602566683815973759426581),(1080,38386973832963681350492182),(1081,1540282755446136851),(1082,3320778767723590647824),(1083,13909408048607880814645),(1084,11437229051169768464409),(1085,1134992872366907445),(1086,125357748330537),(1087,762589200042650530362150666244),(1088,762589200042650530363560067078),(1089,1108009217820975254),(1090,3449175),(1091,38388006895661207014055961),(1092,623993416772076007855203000468),(1093,125908041670792),(1094,11437274089915827871769),(1095,6247229764068414440926157362839558),(1096,76472675441731484377055377),(1097,1040455773166428295),(1099,255041944922882352690147565590),(1100,8117513258866144608377),(1103,1040433780048076967),(1104,8117513258866144387093),(1105,16980295801),(1107,4686035992508094652447),(1108,140202833862860),(1109,3416421),(1110,3383655),(1111,68010194902612205722927263),(1112,12953510008),(1118,1153060609539670217),(1120,9445872513899271258316),(1121,9335160511064878801074),(1122,9445872513898734166177),(1123,14765744324),(1126,3121529),(1127,9076838540037863366854),(1131,74357461319995124637810885),(1132,119998505593084561550655492),(1134,11806353092076122742801),(1135,8707894651362471116941),(1136,16711360566),(1137,1031448573240713380),(1139,3137845),(1140,11437373174605322559519),(1146,1153060605781057684),(1149,16980336836),(1151,9076811512392852299977),(1154,980554901272057160655507292189),(1159,702645111263600673),(1160,711652310518341665),(1161,1026913084218744856),(1162,1540298698834763846),(1175,8301899612812734611484),(1200,67103315912816914783772817),(1201,9445746396616359248032),(1205,138003139313814),(1207,9297915671219567656989),(1208,6715326495144419672197),(1209,11806479192865219412000),(1210,130306759336135),(1211,15200689127221835259936),(1212,936859236566343813),(1213,92368640942129),(1214,1153045214363123871),(1216,38085775287639561107390493),(1217,14430011540),(1218,139104932913248),(1219,18135916674775919785852948),(1240,314465182133594508309072961556),(1243,1117002666804568105),(1259,126459139653753),(1273,9298163434072474353694),(1274,11806208974138932191261),(1275,12618036868861838114889),(1276,56826586148181901351099326660969087020),(1277,29319845686869884097708052),(1278,1720444885033271358),(1281,16980574295),(1282,110511187443849),(1284,28412966809682178847457300),(1285,28412966809682178847457288),(1286,141304358969440),(1287,12618009843414641926169),(1288,1148536116574019782),(1289,3383639),(1290,3383607),(1291,589329277375936477927898816520),(1292,18740379584583234373206036),(1294,3416445),(1295,14056855885013754445856),(1296,37783433323428041827393568),(1297,1148554810150936802),(1298,131401304367238),(1299,130857387319462),(1300,37782510923150869070585881),(1302,9076766473647195152519),(1303,1148544913740849359),(1304,11363757329598631878681),(1305,1540282755446104086),(1306,86321663099012),(1307,11806479192864883712025),(1308,16846127252),(1309,139102314987548),(1310,1396149973036736534),(1311,11437373172956055117855),(1312,1153061709319864540),(1313,1148539965200285846),(1314,140202162249881),(1315,131406270963909),(1316,3383679),(1317,56826191963905616159858828),(1318,1842001386330562566),(1319,87421443301508),(1320,1013428127551529110),(1322,115462211281029),(1323,11363757328498918924313),(1324,11363487112521276694553),(1325,11363568183911840456729),(1326,1153060609405583580),(1327,11437553349376742924335),(1328,1148557007965921468),(1329,980563370873363775201135149088),(1331,4095636601008770613294),(1332,1148557009912299708),(1333,1148557007965921461),(1334,1400672816600842272),(1335,1121527164602982598),(1336,38387453493361538668937248),(1337,17114833145),(1338,3121461),(1339,14093884496542821785631),(1341,3579082731498989207584),(1342,9445746396066401747101),(1343,3514721),(1344,29319919527907518755242016),(1345,1445708813008764960),(1346,1031448024357421262),(1347,115465033918161135642271766),(1348,232759023736076107084845989908),(1349,120960373596361),(1351,999917328266420359),(1352,14093884496543291547703),(1353,2810177),(1354,11363757328498919055401),(1355,86321931657268),(1357,122060220211335),(1359,1116976830227611700),(1360,38385793097219529056239648),(1361,3514653),(1362,10268876852),(1364,3320765255823988736044),(1365,12147925126),(1366,968384434159108228),(1367,9445872513898734166197),(1368,3088693),(1369,2531449),(1371,14765711508),(1372,9445881522749001547998),(1373,11400231966485950660616),(1374,564555066070058200467288162436),(1375,139102315061396),(1376,121510666289309),(1377,14832746653),(1378,112713432350856),(1379,3416373),(1380,9408771818932743168154),(1381,968387732626989206),(1382,112713432014995),(1383,100617327526020),(1384,14130777953351474946080),(1385,3449209),(1386,544971293066657824),(1387,13758783636),(1388,1720444883154198590),(1389,9335052421375286984858),(1390,140204712927420),(1391,160950341023774221552746487828),(1392,119860861976724),(1393,108312969494662),(1394,15053106167432971141196),(1395,4464404830053214715926),(1396,703187724824897537175839735820),(1397,1040445326731427912),(1398,1121523316177813670),(1399,215421214167891416914290016281),(1400,1265541735216627734),(1401,1031448571629682822),(1402,1144052860663341231),(1403,37783433305389451108917273),(1404,96725429056282854917668884),(1405,11806479192864682352657),(1406,1391681012522254396),(1407,14020097521897922011165),(1409,232759023736076107085114449942),(1410,9076816019291618558130),(1411,126035128835757662777286697),(1412,112713432014996),(1413,86321663197318),(1414,963857191877664901),(1415,66497856833787026402869393),(1416,10268876934),(1417,7416307274094698725521),(1418,1040455223410835663),(1419,1040455223679312073),(1420,135254830145686),(1421,84628386433217748785111057),(1422,15385147558008749203476),(1423,314474552304843223513463930918),(1424,118210789040275),(1425,11437553318590417354790),(1426,135254360244374),(1427,118209782145156),(1428,1135030266232430748),(1429,4612235510912603635741),(1430,4990044759108665712519609887031430),(1432,14161658060),(1433,9076816018189959184531),(1434,139654017376430),(1435,314474552489409746191140593681),(1436,38387490413869084560539692),(1437,15237447501881062907935),(1438,68009641311112967805321352),(1439,3137847),(1440,299601136839274751560570314774),(1441,14093884498192089145375),(1442,77078097875004194689745074),(1443,1135033015347019972),(1444,139100905971886),(1445,4464548950739855474713),(1446,37783433305411993916112928),(1447,1135033015347019909),(1448,1387141674270367780),(1449,4685909879623765975069),(1450,1139536614974398665),(1451,11806488200064608370720),(1452,1396149973036736550),(1453,139100905914525),(1455,1153045213423935648),(1456,2810167),(1457,936859236566179973),(1458,11437553318590417379366),(1459,11806780990671209070617),(1460,1711437685778513980),(1461,37782916796576829731733536),(1462,1139541013222342862),(1463,1589806406750928928),(1464,29319919527907518889558048),(1465,5071211535724672334564730135298228),(1466,19647332235247982129446932),(1467,4686035998006323879967),(1468,15302459433),(1469,125909249327237),(1470,17181909223),(1471,140204578291884),(1472,9372081034555299414190),(1473,18135842811238431282331656),(1475,3088727),(1476,1265580222016356412),(1477,1697904891965546503),(1478,9372081033456257859776),(1479,1585381974309830688),(1480,15237402456538739040278),(1481,549700692219197856098387468438),(1482,10330613552982870114321),(1483,945824577910268267328631742508),(1484,9445881518899636977883),(1485,75564874335441879278280861),(1486,9482747975546707083364),(1487,141304358969468),(1488,141303955308668),(1489,1126021967331451037),(1490,4612230989719984816164),(1491,1031448573240516772),(1492,215419702752330945951726510088),(1493,1153060608667295932),(1494,15237582613718174720022),(1495,626464157218722868461999202452),(1496,15237582613718174720038),(1497,126457259958313),(1498,117661166788679),(1499,1139536614974136484),(1500,8302034753246746378385),(1501,864776896871931929),(1502,1720444882952634419),(1503,12987070831177568067609),(1504,1108012517093875847),(1505,124830114095222515898785879),(1506,10330424401798990340103),(1507,3579060201952221798408),(1508,927853684095951003),(1509,68916667739741308687400985),(1510,1950163645703176214),(1511,30527775260712291088408584),(1512,250085952787434856848778534932),(1513,8301881597870711406732),(1514,139644487065687),(1515,1396146124611698710),(1516,115461875736729),(1517,14093623317),(1518,16980353230),(1519,139102315462804),(1520,118210654806169),(1521,9445872500153832145056),(1522,1013430327111630998),(1523,9187519004481194483847),(1524,1040455773166575782),(1525,1040457422434017446),(1526,15301812265),(1527,100066162040855),(1528,12987079838376689000521),(1529,38387453479834795660148768),(1530,1040445876621869191),(1531,79169199677481),(1533,1035942826683719814),(1534,905331838540906661),(1535,6494006103054195196039),(1536,139101174472878),(1537,139104932782273),(1538,1720444885033402430),(1539,14093884498192089227295),(1540,544971293200875552),(1542,767600205018338591858888204310),(1543,13422764073),(1544,1391626030229389320),(1545,17181909207),(1546,11437801028665221750815),(1547,19647332235249081842401300),(1548,1026930678418055222),(1550,810733703222796349),(1551,77380587633867778487451858),(1552,136905708282049),(1553,1135032463845720185),(1554,1724914395572043808),(1555,9187519006130461589670),(1556,123708548292741),(1558,1787959290313760772),(1559,1108009217821368518),(1560,139104932864183),(1561,1040453574142902404),(1562,968373436358566035),(1563,1396163717401862163),(1564,1396149973036507155),(1565,125909182669001),(1568,14905541203348301398060),(1569,123709488013469),(1570,1117018066947211360),(1571,120960373399709),(1572,38385793119740276307787798),(1573,53198639737299335484866695),(1574,1040445876621942919),(1575,7674777890300112208007),(1576,84628017435285879810891796),(1577,1148536116574019785),(1578,139102315454665),(1579,120960373399685),(1580,1004420928229703839),(1581,122609976574111),(1582,11363649242107861958661),(1583,14094708658021262041135),(1584,26296350433634148407255060),(1585,515043811986434799428110000261),(1587,1720444882952609823),(1588,3006759),(1589,11437260579116744433689),(1590,123709488029855),(1591,1711436584052031547),(1592,1040453574142976132),(1593,1720444884831576111),(1594,113945944516662409476710431),(1595,1148557009039663292),(1596,614076294861681134167680811156),(1597,127008492937417),(1599,140204713124055),(1600,1711436584051941421),(1601,63144820480369490933441471402379542560),(1602,15436677241),(1603,9887819639268466335748),(1604,37781330218940160975044630),(1605,15436415097),(1606,1720444882952659003),(1607,141304359002176),(1609,9372054001961546662086),(1610,1071983720276877513),(1611,120960709066900),(1612,123709152592029),(1613,115465402853049207104331808),(1614,11806488233050628382752),(1615,75264155684695099590377606),(1616,563016480049299507),(1617,127008023060630),(1618,140202162446495),(1619,99515802730630),(1620,1139528916379541661),(1621,9445746396615620960409),(1622,7932955736241568268447),(1623,6641530511650326749316),(1624,14093884496543492988990),(1625,74357461319984127709347974),(1626,9298167939327006572692),(1628,139104932864188),(1629,110514206810121),(1630,1819489987478298665),(1631,11806488200064138600480),(1632,64987179210636852304617497),(1633,38387896201692564689485856),(1634,1040455773166649551),(1635,968389382095954055),(1636,1540298698364862486),(1637,7748194933777994114737284432904236),(1638,1117002666804551721),(1639,1589840494832894014),(1640,9335183030162929844424),(1641,1153060607593316540),(1642,1117019159478968361),(1643,1135033015347060932),(1645,16644866089),(1646,1026936177184374916),(1647,1783495277937418316),(1648,14429167637),(1649,8228216240753963761694),(1650,38387195225417763256680495),(1651,115460939060763134205345854),(1652,7748727257969004527485739950465046),(1653,7674750867053080666247),(1654,12987070831176427241489),(1655,12987070831177568362525),(1656,16979828883),(1657,981902929958609095),(1658,9482774998799712067750),(1659,8265069197059324772488),(1660,38386973832963681350451231),(1661,13154820243),(1663,8301958157414907936913),(1664,1720444885033402462),(1665,4685968444011913281567),(1666,7895918079571503816727),(1667,139654017458350),(1668,9445872501804441936072),(1669,9298190461722586300612),(1670,11437445232199360462895),(1671,62871558931741709610090631),(1672,51509674068472335329081600336944357380),(1673,92918531629193),(1674,1040455223410417811),(1675,1026930676673224732),(1676,140202431144134),(1677,14020088513050138124341),(1678,123709890871500),(1679,15101305038),(1680,140754200264852),(1681,1747456585514975276),(1682,12986944728737324933137),(1683,1121527164602958022),(1685,9445746389468392456351),(1686,12987070831176427577376),(1687,15436677161),(1688,15436677288),(1690,17181909175),(1691,8486204919017993150497),(1692,74357424376962982666748038),(1693,6490532021997884431945185305468934),(1694,129757876101284),(1695,129757876101316),(1696,100615985488004),(1697,1135033015347019977),(1698,9187519006128649724039),(1699,62870636553997930703454343),(1700,11437445226701668032534),(1701,1121527164602982497),(1702,1842020078028251140),(1703,14765711556),(1704,1108005919286091926),(1705,37781330218939061262123040),(1706,125908847050953),(1707,114859759342597481028755488),(1708,572025880273862718),(1709,12617964804669589348377),(1710,4686017978110256078873),(1711,93394131737687874263891990),(1712,554009278781251606),(1713,544969643463712790),(1714,9224480049372071608498),(1715,14765670533),(1716,12987070831176628543513),(1718,10330613566177009647636),(1719,3209972179399069605907),(1720,11806488200064071442464),(1721,31132533327436932286980103),(1722,120959769223301),(1723,1148544913740783817),(1724,136903627776207),(1725,68009715161149554038136982),(1726,2302073),(1727,1040449725516660871),(1730,131406069620886),(1731,10330505465492771381255),(1732,125908175888532),(1733,9445881514501254660255),(1734,1040449724913057928),(1735,936862535436533895),(1736,127008962584740),(1737,1108003719927685270),(1738,11437553313092724842521),(1739,139102650605716),(1740,14094540948),(1741,74357461319984127709347991),(1742,1148544913002610895),(1743,19647332235249081641074710),(1744,11843381705806361255968),(1745,1040449725181534344),(1747,14093884498192558989367),(1748,17114800353),(1749,135254830145734),(1750,1108007568553951367),(1751,130307430326444),(1752,136904097587335),(1753,76775866384068991396659335),(1754,75264155684704446714396840),(1755,74357461301979076927676551),(1756,1108003719927357575),(1757,140204444664033),(1758,140204444541153),(1759,571997517196726894896272965764),(1760,9372022460269601341576),(1761,1148555910400819431),(1762,1040457421293019302),(1764,3579082729298489434143),(1765,115457101809195093984813111),(1766,1387141674270367764),(1767,940927525594490895379229745202),(1768,11363757328497979400217),(1769,139102650998985),(1770,139102315061401),(1771,139102650605721),(1772,1153060607593439420),(1773,12987079838376688607257),(1774,1040442027995627655),(1776,628949711434207393823413764256),(1777,125908511432725),(1778,11806479192865823236121),(1779,1013428127148531847),(1780,1040457422433755271),(1781,544953148775776264),(1782,11806488200064943775769),(1783,8322490455),(1784,38388007003771790749605943),(1785,125908846977172),(1786,4612230989720119058468),(1787,14765236371),(1788,16913375373),(1789,125907571474579),(1790,127008962543780),(1791,8302025738900263403679),(1792,11806488200064943972400),(1793,9408852908469007302810),(1794,1031448023216136340),(1796,5111739217637712799111837010690201),(1797,10367642179909597126688),(1798,15436029993),(1799,1108009218089869462),(1800,11437553318590417379350),(1801,93696436884977388666396697),(1802,1787969185918369801),(1803,8449613206687204286623),(1805,120960708747417),(1806,120410617389204),(1807,125908041670854),(1808,11806353092076257116189),(1809,64987400661665223802036359),(1810,125907571605652),(1811,19647332235249081842376729),(1812,9187514498681872695496),(1813,125908847091913),(1814,1108007568822427798),(1815,14130777965446639697951),(1816,125907571515539),(1817,7932955736241568268438),(1818,9445868009749955223753),(1819,74356981655105213906362518),(1820,9335160505016356626591),(1821,139104932864201),(1822,11363433064927097757716),(1823,9408663734191356371094),(1824,11806479192865823432736),(1825,15237433991081509568534),(1826,810733705035423879),(1827,140204444410049),(1828,1837528577726980174),(1830,8707894651362471149736),(1831,3062407236757427003399),(1832,711647912471830561),(1833,99516138307731),(1835,123709689569481),(1836,15436030025),(1837,10330415388002196004872),(1838,38388006882169101574660118),(1839,9445881522749001416924),(1840,38388006895679900456771609),(1841,1139532205316579349),(1842,136904701649089),(1843,123709152665801),(1844,124809670926537),(1845,421966752096624259329823143097241952206852),(1846,15385147558008279416877),(1847,13909236889828251287559),(1848,76776087812551869449257115),(1849,74357276821027540949966995),(1850,544953148775759880),(1851,136904097587350),(1852,4612235510914549817373),(1853,1040457422702567571),(1854,5172623584951930333804486771073181),(1855,14093884496544365289527),(1856,1135033013870600340),(1857,10330613552982870097937),(1858,1139536614974202029),(1859,125908511432852),(1860,96718751479049958212427805),(1861,619042261483807790925434208406),(1863,11474446838077608960055),(1864,14093884498193632993367),(1865,1148557008704340161),(1866,983009019209883096316450643986),(1867,4990064567660894311008860789604486),(1868,75264155684703896891342982),(1869,12986944728738600001553),(1870,103366625956788304536084501),(1871,1035953269224972318),(1872,14093884489946423107615),(1873,12986944727638752878617),(1874,77078356178959722744570049),(1875,17114800321),(1876,1067465825119142024),(1877,9335083945472898498761),(1878,9408979014206107541697),(1879,14093884498192760496175),(1880,138003474841748),(1882,62569327476838053121761413),(1883,1153045214430617760),(1884,12987503193234671394841),(1885,10537312390),(1886,106390158035981836829073433),(1887,1819515276245696551),(1888,8080394567646874599564),(1889,1031445275376517253),(1891,139103322169492),(1892,9224493560170953719986),(1893,1153060606586691772),(1894,1040455772226904199),(1895,1540278906014343187),(1896,1396149423549374502),(1897,2454332512987560175262018752946198),(1898,136904097628375),(1899,120960373399686),(1900,1396163716931960851),(1901,1144031963700273247),(1902,15302459513),(1903,4219246330294658315468693994274948),(1904,9408965504507206557855),(1905,14094852773211485429791),(1906,1139548160517578940),(1907,1040449724913066167),(1909,115465033918161135172050969),(1910,1139537714687090857),(1911,30830486416546749686530052),(1912,38386900045993434027507756),(1913,123709689569425),(1914,1148557008301383839),(1915,61964864567030738534408327),(1916,124809335308436),(1917,10330568530181138620424),(1918,1585320401457225760),(1919,110514207260805),(1920,3320765255821304053764),(1921,30829305680793252013326340),(1922,9076816019291618295955),(1923,10330505474288394600455),(1924,846776247694688403),(1925,1035911483957256216),(1926,11363649242107862130708),(1927,8154384229017440518280),(1928,945868635180155013),(1929,1062975421309206734),(1930,123324527485177723525644364),(1931,9445800424966601416864),(1932,940927526516756041472816939028),(1933,16644636840),(1934,9076838540038265684103),(1935,1783478785128718412),(1936,1648378493358686257),(1937,9408965508355497320620),(1938,19647258425752038611853334),(1939,120959769190533),(1940,990906280721301637),(1941,990907379897245829),(1942,11437373172956055117849),(1943,12618144951404268347417),(1944,8449626719135353905325),(1945,963883583378350217),(1947,123709890969806),(1948,1108016365720846471),(1949,15237433991081509568537),(1950,103367843486942513972305945),(1952,1026906485067948060),(1953,103374594950219900188172295),(1954,1148541614467727495),(1955,819750800968704151),(1956,1013431975908999325),(1957,38386973832966430800666646),(1958,8449433044007189790750),(1959,767611684168060962188527058950),(1960,139103322169540),(1961,14765711493),(1962,139103322169477),(1963,1842007985816510510),(1964,124826276812127629019258942),(1965,114859759342613973703311405),(1966,1040457422635384996),(1967,11806353092076257017881),(1968,13909417057452846129197),(1969,1711437685778645052),(1970,38387453493357689371549721),(1971,2576175538225075449395465706487852),(1972,1035953273653952553),(1973,1711436584253612092),(1974,76170591758966841065111705),(1975,38388006850631809420746777),(1976,38388006882169101775986713),(1977,11363649245956354228265),(1978,126457260597391),(1979,51509674068472335439780080278497861653),(1980,240188780772717484930513690649),(1982,1387177408666705956),(1983,14093884496543895789647),(1984,4021840609816753848364),(1985,19647184611749197334495236),(1986,1480737233094692327419541605974025),(1987,591805161882311353947127013526),(1988,76472859940697968619978892),(1989,1711436585125765173),(1990,96718677692073663508422681),(1991,30829748429675369062522886),(1992,1819524072808636460),(1993,968358042658816132),(1994,1396207697866973206),(1995,314473646274561299195126587417),(1996,9445881510652762874046),(1998,38388006895679900658098201),(1999,125356607742073),(2000,37781330218942360132517910),(2001,11843201538727830822919),(2002,10330568516986596392967),(2003,120960037585029),(2004,5172583969358076896419974768468118),(2005,440756830163169145189180882972),(2006,837770147548946567),(2007,14020088513049668362285),(2008,940872817863892763120085868576),(2009,12986944728737727979552),(2010,8523301086194899755143),(2011,517287690242321588260938783469957032673312),(2012,59847953106111429574983815),(2013,63145470000283397004500115044350296093),(2014,9408695262138332397718),(2015,1783461190794838047),(2016,1711436585126035507),(2017,1035923583082487951),(2018,6937277362004290026742704670760985),(2019,114860939934234693262360653),(2020,807160482324201356930176049158),(2021,1819489987813892140),(2022,88521356869660),(2024,13909236889828251312135),(2025,14020088505352482988085),(2026,1387176309222187044),(2027,435612606965040863805064487948814198652934),(2028,5756032705080064180249),(2029,12617996332615759814681),(2030,14351859657960319279148),(2031,5132068668660404439587100711616657),(2033,1148541613997547677),(2034,139104932913377),(2036,10330568523584068886553),(2037,1040449724912951432),(2038,2068961776641626276041733942878212),(2039,8523364151432485945476),(2040,9445872513898734067886),(2041,11363649248705133297709),(2042,123708816654469),(2043,93702598165064096694992915),(2044,11363685274753373192237),(2045,115464222261428487545389103),(2046,1040449725516685447),(2047,77380661434362018496241847),(2048,990905181209534621),(2051,16711688246),(2052,9445881518899636953303),(2053,9445872513899338244253),(2054,138554371514557),(2055,9298190461722317652132),(2056,29319956398883712532529156),(2057,1873531533537984534),(2058,123709890871453),(2059,14093884496541143916583),(2060,9408965512752537133215),(2061,15301664809),(2062,99517816225964),(2064,10330568534578782437383),(2066,127006881923183),(2067,27204041026120535947534340),(2068,77077839584549018143350918),(2070,135805055565988),(2075,10330568530181138620436),(2078,31133160660864922755940356),(2080,102266461036689),(2081,15435636777),(2085,125909249589285),(2092,1950091627557322772),(2093,130307094978766),(2094,12953395254),(2097,1026943868463743017),(2098,1026943871618064480),(2099,15302197369),(2102,9372054001961546399910),(2103,61662338081325388810788996),(2105,3468379716618840866835),(2107,38386863053417298511839264),(2108,8264843959344669401113),(2109,810742502202318983),(2114,12986944728737727643665),(2115,125909249785989),(2120,9445872502354197463197),(2122,1148544913941913775),(2126,1130507972356915350),(2127,77077544328550300773507217),(2128,10330469431197724491796),(2129,67103463518288104782012566),(2132,1148554809681158351),(2133,77379554490089513927573649),(2136,1026913084621398046),(2137,1035951070872805472),(2138,1035920283473485848),(2142,1040442028197036164),(2144,1026906485068455964),(2145,15436906617),(2153,13422600233),(2156,122113314269277611589206048),(2158,9445872501804106473676),(2161,105559626096665),(2164,8117414157133615865989),(2167,30831113605845255811284996),(2171,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c0c88d4702c9 0x2cc1038209066a 0x117c1108ac30aa6 0x102c2ff860713da) (w 0xdd423a893f07f6 0x70412089251386 0xbfc4c0420792fe 0x3f043aa8d6106fa)) (q (w 0x181c43a84f90e9e 0x2efc32881fb0c0a 0x24240e08207044a 0x4d4145897f136a) (w 0x287446a88371192 0x1ca44698a7f1196 0x270c02889eb124a 0x6144e7827f13d2))) (q (q (w 0xe844b641c183c6 0xa2c4bf81c11636 0x249439488d50fd6 0x273c13f89e91386) (w 0x1ffc49f41c1830a 0x3a8a103c0f5023e 0x81c0e089591066 0x235446987eb14fe)) (q (w 0x25fc49281350e52 0x270c02889eb0516 0x9fc4f48185139e 0x706145897f0746) (w 0x33041b88d911915 0x162c1d0896d01e6 0xa2c4bf83a3124a 0x6144e781c1136a)))) (q (q (q (w 0x416a0c2c27f13d2 0x1cec7528c770ec6 0x70623a8c8f14c2 0x25fa103c3a112fd) (w 0x6144c98221871a 0xfdc2ea8ca08517 0x13c4755433594ae 0x30040e08c931a0e)) (q (w 0x12ec64a8beb053a 0x19cc4f480511386 0x2e1c50741c18e46 0x129c25d89c30e52) (w 0x419c64581c109c2 0x6144c989b5124a 0x9fc4f48359139e 0x6144c983970516))) (q (q (w 0xa2e71590c28383 0x7060e0818520b9 0x146401a8fc51ddd 0x7ec507864f1dfa) (w 0x29fc4648a130c12 0x1fac009817711a6 0x35d201ac21911aa 0xe8e00683a19586)) (q (w 0x38e21e1ce730019 0x3c7c84243f98e4a 0x2ac419a43fb89d6 0x35f474143358e52) (w 0x3f3412080ff1212 0xe8a120c9e908ea 0x27ac19a893f070a 0x15b46638d931c72))))) (q (q (q (q (w 0x27a44e1872502b6 0xe344bf8397124a 0x264c4e781c112b2 0xff613f89b5030a) (w 0x802205c11d1131 0x112e0558ef71792 0x112c48488a11d05 0x23543f5896d136a)) (q (w 0xcd449f8ac30e52 0x32229c05113d6 0x90422b84530816 0x25641c2839512da) (w 0x27ac19a893f1586 0x27a4492805112fe 0x7041cb838d07fa 0x273c0c28993136a))) (q (q (w 0x2643ee440b84fe 0x3448490e900f6 0xe140928157172a 0x8243c3863c80f7) (w 0x12242008313062a 0x3422589088627 0x114e07a811d1d06 0x2840518fad0019)) (q (w 0xc4c5cd845303c2 0x1c3c2b7838b09e6 0x1ec20587010e0e 0x25b412084571586) (w 0x23543f5858b072a 0xcd449f83850e52 0x2494028897f13d6 0xe5c1c683fd13d2)))) (q (q (q (w 0x273c0c28993136a 0x1ee0e0895904fe 0x1e9424782e520dd 0x3405c82090c76) (w 0x159c2d940a389da 0x13ac2ff85cb0e66 0x33b405d8d4d0412 0x2424166822d172a)) (q (w 0x28c00790e9013e 0x1444f581830326 0x29fc46a87eb15a6 0x27a44e7872911a6) (w 0x14ec10040a38a2e 0xcbc5ff4201840a 0x242425c806f1f72 0x3d408e8e83001a))) (q (q (w 0x23543f580a303c2 0x8044f489cf0e52 0x172c00790268147 0x3f1c41e800d172a) (w 0x35c398829b1212 0x14e429689ed063a 0x2ec10485ff0c76 0x7241ed8401090a)) (q (w 0x23543f5839512da 0x234c53f88cb143a 0x27ac19a893f0e52 0x2494028838d12fe) (w 0x115c1008517072e 0x192c06f901081af 0x2e546768e830b32 0x318c48441c9845a)))))) (q (q (q (q (q (w 0x3a6a0e4c00f0392 0x343c10489090bfe 0x7140e4800d0172 0x35c05185c90396) (w 0x90422b82010326 0x23543f5839512da 0xe1439488d314fe 0x25fc4f58335127e)) (q (w 0xe344f4892500a2 0x2422051c9cf072e 0x55c5ca800d1d6a 0xe1403d80a3024a) (w 0x235419a87eb127e 0xff4028872913d6 0x25fc4b689250482 0x25641c68395072e))) (q (q (w 0x9fc4f489cf0382 0x1ee0c28993136a 0x98c3d785011a45 0x3e9478c8e3d1ec6) (w 0x25fc07f83f71ba2 0x126c2ae8b628147 0x1fac72d82208173 0x2424030872911aa)) (q (w 0x27a4614893f0172 0xd6c05189ec8173 0x25641a28261048a 0x27ac7f48a571ba2) (w 0x287446a87c70fd6 0x2f2051c97f1196 0x1c2c2f883510da2 0x13cc72b87010e1e)))) (q (q (q (w 0x17b461d84991aaa 0x340ab844b20ce 0xaa422b83851bfe 0x93c1ad85ed0b16) (w 0x264c2ef80a3127e 0x355480d814a817b 0xc1c2b282df152a 0x319c2c885951466)) (q (w 0x256409786171dd6 0x17b41ad89ed017a 0x25fc051893f049e 0x1f1c4c985df13d6) (w 0x23245248a1311aa 0x264c05c838d0e52 0x399c27940a393d2 0x15b447f8cdb1876))) (q (q (w 0x264c05189c30e4a 0x2e61ca896c8147 0xe5c49289930146 0x26d40c2899300f6) (w 0x12d4617407b84fe 0x2c847078cf28147 0x20f205ec72502aa 0xb6c1b240d78e62)) (q (w 0x6161fa8f6302ab 0x251c85886b71e99 0x74006419392fe 0x71602889c08383) (w 0x26fa0e4c0511379 0x17447b341cb80a2 0x1eec42184488403 0xb6e3cc86f08483))))) (q (q (q (q (w 0xb96339900f1bf9 0xf1469f431384f6 0xcbe6c8849906e2 0xd162638d9b1afd) (w 0xd4637882c71c99 0x13ca1c5c51709e5 0x224c4e1438d9666 0x144469f43958ce6)) (q (w 0x19cc8438b4f0946 0xe541e2c00d072f 0x2343bb87150f86 0x19145be87a90ce6) (w 0x39142e1439588ea 0x2f1c4ac81f90416 0x9b44b689b500ce 0x3514024804d094e))) (q (q (w 0xe5c3e1800d1d9a 0xe741cf8715072a 0x1ddc3bf877d07ae 0x1ea48548673011a) (w 0xe5623a864516fa 0x19cc38a87c30789 0x12ec24e8d0a878b 0xe5449243fd8ce6)) (q (w 0x1b647264395873e 0x1f0c843800c8817 0xb1c72687570eba 0x224c2b68cc50de2) (w 0x19cc1eb839d1826 0x10744e1444b8e2a 0x112a229c3d7072a 0x2341cf845318fe)))) (q (q (q (w 0xe564c983950ce6 0x2b8c1a985751d91 0x1a2a225c6731126 0x18cc85144538ade) (w 0xe641ca89a488af 0x1f7c13d43959326 0xf5c69f8dfd05da 0x117c2518b2688bf)) (q (w 0x230c70787a88907 0xe645be838303e2 0x288c352848308be 0x19cc38a86a30982) (w 0x25ac3bb8b348707 0x1a14726844b058e 0x112e5be83d70ce6 0x102c64982c71669))) (q (q (w 0x14344e7879d1b52 0xe0c5be8d850896 0x19cc38a845f0906 0xe0e4c9839507ae) (w 0x2cd45c08d450789 0x102c225c2c70592 0x2df41eb86730f3a 0x26f420e87a888bf)) (q (w 0x117e286845e8907 0x1e7422f844b1c99 0xe7c5be86730906 0x346a225c3d70732) (w 0x2834225445f8dea 0xe5c13d444b96fa 0x37f41eb8d3f05da 0x10743ce89bc8907))))))) (q (q (q (q (q (q (w 0xb243a383c4883b 0x132427684f10816 0x120c24c83d70ce6 0x1a943518a230542) (w 0x2df420e84830896 0xf5c3398715073e 0x3b241648746878b 0xe541c183c48897)) (q (w 0x16dc76443839326 0xe741c143958e8a 0x408442043839326 0x120e3478e94878b) (w 0x2c542cf870b1b35 0x35fa242c4c10c46 0xfbc40c415982b2 0x117e22f83608913))) (q (q (w 0x3b9c2b686530b01 0x22ba246cb7d18f6 0x2d9c2ae8243035e 0x3d41b28ac7109e) (w 0x3742268ce670b06 0x2da449f88e50f8e 0x13861f585c90bda 0x139c427855d16cd)) (q (w 0x16246e8801d158e 0x34614849b127e 0x134438585711d9a 0x270c7b7895909c2) (w 0x36a449289ed091a 0xe644d283eb073e 0x98c7f289eb16f2 0xe4c4b689d912fe)))) (q (q (q (w 0x12364c9844d0706 0x25b2268c8a51f75 0x2c9c7f744e18d7e 0x16d429c84f289f3) (w 0x12ec63d87f71e22 0x155e5bc856d1ace 0x19c0878bcf127d 0x13e42d889b519ba)) (q (w 0x27642b68557164e 0x3ed40064557934a 0x2d9c77d8959070a 0x16ce4d2884f0fc6) (w 0x160c006870b1d99 0xd942e480f51bee 0x24fc2d98ac7160e 0xfac4b68263179e))) (q (q (w 0x2a4c0fe45b3934a 0xacc37c816f08fe 0x35bc5638f7306ca 0x1741f5822f04c6) (w 0x24fc1c2800c82df 0xd0c4ac8af71f6a 0xc8c65e8fbf0e6a 0x5bc427847f1f1a)) (q (w 0x1842d287b51212 0x1a342d9805d00ae 0x1afc4da82631ade 0x25b44d2822f07d6) (w 0x19442e488c680af 0x12dc2a0855909e6 0x138c2738909113a 0x1a34029806102de))))) (q (q (q (q (w 0x18611786bf136a 0x35d43858d771585 0x1845e7893f050e 0x2df43d480570936) (w 0x273c4b686bf136a 0x270c03289a513d6 0xe7c1cc89250aae 0x27644b6839312fe)) (q (w 0x12344c9844d0706 0x186079897e80af 0x26c20b7c70b0b61 0x10140f041fd842e) (w 0xe0e1d4897e8567 0x359a226ce791261 0x1046e0448d9586 0xdd45768c9f062a))) (q (q (w 0x13722abc67300ae 0x3c222d9c4930a0e 0x4841da45b7869e 0x13522e0cf270b12) (w 0x184203bc18100ee 0x370c3c744d58c02 0x17c62468cdc8bdf 0x18462798ac31f4d)) (q (w 0xd7c23f82d100a9 0x285456387e9109a 0x3e4117882f106a 0x1d4a310c3eb0202) (w 0x332440c8d1b1c92 0xb443028a1d1426 0x74c50587e30fc2 0xcc01d81771752)))) (q (q (q (w 0x10a4310837d1e06 0x4d41f58aef085e 0x40407c8341045e 0x15c15489a513d6) (w 0x5ac1ac80650d1a 0x1b9c31d85ee8067 0x7e427945ef8e2a 0x20e44a184f50c43)) (q (w 0x356c302860114b6 0x201c7a7803b1412 0x25747e587bb0bde 0x19411782a90d1a) (w 0x1f8c563816b06b2 0xd041be8b3b1426 0x3cb4214842f084e 0x4d46b687e1142a))) (q (q (w 0xfac6e644f580ae 0x214c57c84f50bdf 0x35b43f187e9158e 0x27b402b81350066) (w 0x3e82019c9a5045e 0xcc1c144f58852 0x12b42ca463d875e 0x291c27244ad827a)) (q (w 0x1976271833b0cab 0x31c2212c2f90849 0xecc492466b8c72 0x1a9436d8e7e8cf3) (w 0x2c7c46d82831492 0x367a345c73116d2 0x2cfc70846a38862 0x168c2ff81250eea)))))) (q (q (q (q (q (w 0x1b6c35fc4330b3a 0x1cfc1aa8ec88dc7 0x12ec371833a8e07 0x247a371c0570e2a) (w 0x1d1e38a8c210762 0x1c5412f8b350aad 0x1d3e339805706ea 0x15c4f684331349)) (q (w 0x1d8c6de89ce8ec7 0x1c545c647638e8e 0xaae1a082aa8f27 0xb0419081a10d95) (w 0x149441c8a67116a 0x369c3b885ab0a02 0x342433641a18ea2 0x6845b442c18bd6))) (q (q (w 0x1cc415588e511e2 0x27b20d0c3eb0682 0x1a340d085ab9b7a 0x273c7f289eb00ae) (w 0x1d8e33c896d0ec6 0x7b23b8cf931865 0x1d1c4d289250ec6 0x42c7fe800c8e8f)) (q (w 0x1d8e2b68ab71ace 0x1ebe33983ab1c11 0xb241ab47c38932 0xeac368907a8fbb) (w 0x34fc6fe8b47165a 0xdd438a86732152 0x50c61946d180ae 0x1df41cb81438ee2)))) (q (q (q (w 0x1f7e0a48aca8ee3 0x1fde49283b11349 0xd5c5a284ef1b7d 0x18dc06347f98592) (w 0xb1c189480b8982 0x33141e181f09067 0x353c55b9087068a 0x15c1ba87150ada)) (q (w 0x38721e1c6730cf2 0x12dc84f48358ade 0x288c37385f09077 0x1aa2f8c70d0e1e) (w 0xb9c170406b847a 0xeac06d830d05c3 0x19cc6a58e97010a 0x19e402b83750e2a))) (q (q (w 0x2163fb84750e8e 0x27620d0c4330341 0x249411e806b010a 0xeac6fc88de80d7) (w 0x276433c80858ce6 0x1ae492874900d6 0xc4c3eec7dd1689 0x1c541d5872d0f52)) (q (w 0x191433c805706ea 0x352c33987f708ea 0x9ea421c00b0e8e 0x1d2442148478756) (w 0x1ba480e877a9087 0x3cc433c884690c7 0x211e27784ed0ce6 0x211c44cc8e31bf9))))) (q (q (q (q (w 0xdd438a8e971086 0x19cc492867900ae 0x2fd2423c7471a96 0x1dfc10548a19782) (w 0x13cc4f6819b0c66 0x34fc52484951b96 0x5041af82ed1046 0x12dc006825d04f6)) (q (w 0x22846598a251b22 0xeac4bf834107d6 0xdd438a884716fa 0x24943fb867900ae) (w 0x5063a38d4b0ce6 0x1c74b849d00fd 0x1c543398d4b0282 0x1d1c33c805706ea))) (q (q (w 0x3a5c511407f924a 0x50602b83750e2a 0x1ae035807f13b1 0x352c29787c306d5) (w 0x19e403589d90ce6 0x24943a487470c8a 0x33dc1238bfe80d7 0x1c545e084bf15da)) (q (w 0x23a40e3407f8ce6 0x66e42a883708fe 0x1fd40e3c43112b1 0x3f4c361868504ba) (w 0x1724728819b11ca 0x136426d885d01aa 0x1fc64f800d017e 0x125424e840b05c2)))) (q (q (q (w 0x1ddc1a083eb0f5e 0x4e44bf90a90efa 0x2df404283ab0f52 0x191433c805706ea) (w 0x24943fb874908ea 0x1fe3a38d4b0ce6 0x13b427786791b7d 0x3a5c00388430756)) (q (w 0x15c1ba871500fe 0x352c33989250cf2 0xeac492407f8e8e 0x4ec64481ec810b) (w 0x1fc4aa8431043e 0x1fdc3a3805700d6 0x354a035c9c3124a 0x92203fc34104c6))) (q (q (w 0x49449f837d055e 0x20ec58984731586 0x208c50a834121a6 0x213c46e8909047a) (w 0x2fe1f586d7158e 0xd7418f809301a1 0x2ac11485d50492 0x5fc08a8b11127e)) (q (w 0x98c1a080bf01ea 0x208c5248dcb13da 0x2374484823d1386 0x1ac36b8ac7109e) (w 0x1d1c33c896d00ae 0x1fdc1d5897f07d6 0x87c644406b924a 0xdd44ac8bef0862)))))))) (q (q (q (q (q (q (q (w 0x24c042897e8127 0x1d1c3fb89c300d6 0x1e4c522806b80ae 0x1d1c3a484750c8a) (w 0x21649289590fee 0x168c19d81251f29 0xdd40b78db48127 0x1dc43d440bf80ae)) (q (w 0x11d43228d4b16fa 0x24943a387f70e92 0x1fc0f6406b80d6 0x24944b6806b13b2) (w 0x19e40428431043e 0x1ae3fb874700ae 0x1fe0358a7313b9 0x352c5be8a730ee1))) (q (q (w 0x1f7203fc74700fe 0x504189849f0016 0x29cc3e183970da2 0x15c1ba87150756) (w 0x1d1c6a586730cf2 0x2145ce8b7c810b 0x1fe3b5806b00fe 0xcf41a6839509e5)) (q (w 0x3a145a48ff1059a 0x1cec3c886e9076a 0x24a43398d4b2152 0x15c1ba807f1242) (w 0x1fdc23a87470cf2 0xbac5db407f80d6 0xc7c5fb80d51dbe 0x181c3ef89c2810b)))) (q (q (q (w 0x25647c3820d17e6 0x10400380851a06 0x19cc5768d9b1966 0x14bc4f5896d13b2) (w 0x1c5436d853d0a6a 0x1ac33c847506ea 0x1fc4f680570866 0x13b449287470fee)) (q (w 0x2146a582b0810b 0xac2042c7470cf2 0x14447b641418cf2 0x7c4789856d0eba) (w 0x19cc3a386450786 0x504042892516fa 0x13cc1d58dbe82df 0x1c540b78b2d000e))) (q (q (w 0x249433c805706ea 0x2160a08673010a 0x5be33983ab06a1 0x14d42798b550f51) (w 0x19cc6a58b7d0aae 0x11d43a386450cf2 0x1fc04289d90fee 0x19e41d58452810b)) (q (w 0x27643398085124a 0xb2c1ab8ec882ff 0xdd439e86f10ade 0xeac3d484f100ae) (w 0x1fc23a864516fa 0x1d1c6a589250fee 0x19cc0bf8b2d0016 0x19e404284f113b2))))) (q (q (q (q (w 0x5fe38a805706ea 0x1fc0b7875d0ec5 0x1d1c6a5808509e2 0x24940bf8b7d0cf2) (w 0x1fc5be87a913b2 0x1fdc23a87470c8a 0x2163c88e5e80ff 0x50603f86770281)) (q (w 0xf6c38382471fbd 0x17e46ea811517ee 0x11b449f8cf9006e 0x1d1c4b68263015a) (w 0x27b421986770cf2 0xd043fb8b7d0f22 0x24941d5897f00ae 0x2fa03fc07f0282))) (q (q (w 0x249403f89c30776 0x1ac4f581410cf2 0x119420281d680d7 0x1fe3a081951dc2) (w 0x13ca0a0c55714dd 0x36d458b84851cd2 0x5be02b83750e2a 0x5c40bfc1351a09)) (q (w 0x1b6c68088f10fd6 0x14c02082150676 0x313427984e5035e 0x160c00680f5097e) (w 0x194c32b8659046a 0x65652a8e670bfe 0x66e219897b0841 0x8540bf81af934a)))) (q (q (q (w 0xa0c02084e50aba 0x67c16586f10676 0xf4a0ebc4bf0016 0xa7c02384e50cc2) (w 0x11e25f804b0082 0x215449f83f116cd 0x15744d28e7f11e2 0x39fc4d2420b8e62)) (q (w 0x8f639887e11492 0x9260b881351385 0x13941068053047a 0xcec36d820b0cca) (w 0x3d408f81d7008e 0x177438285830b8e 0xdd425f84f31926 0xea40b781951cce))) (q (q (w 0x3f944f58da913da 0x25fc5be8715074a 0x8d2023c05700d6 0x399c023800d1a3a) (w 0xa8a023c97f14aa 0x2d619d853f016a 0x24fc0cac3f11f2d 0x1b6c0ebc9a50e62)) (q (w 0x8d432985ed016a 0x15c1ba800d0116 0x2df41d4806b02d6 0x27b47f289eb074a) (w 0x12dc2a884e51b52 0x1b6c2f681d68117 0x3d41068248816b 0x8f405a85830cca)))))) (q (q (q (q (q (w 0x10419d86db0a72 0x12dc27280530116 0x1ac52a80470aa2 0x27b47f289eb074a) (w 0xea40b780571b52 0x329c409404792fe 0x15c438587151142 0x17a425b84f28117)) (q (w 0x395c450808b193e 0x1c54023870b0ade 0x25fc1d4805706ea 0x270c5e38958808f) (w 0x1df45128209139e 0x139c51180530efe 0xab428387a904b6 0x12dc30884f30bea))) (q (q (w 0x3464f8165094e 0x1ac0b5805706ea 0x1c2c1d28b7d0752 0x15ec2b8856d0ade) (w 0x2f04271408b8af2 0x88c15a40b5897e 0x27ac4cf893907e2 0x15e405a808a82df)) (q (w 0x1612045c7150e16 0x2fdc47c41d79556 0x194418f80c501b2 0x285c426889b08fa) (w 0x109c0fa81ff1722 0x1c547a589ed0f1e 0x2f2c092806b00ae 0x1ac0b581630752)))) (q (q (q (w 0x2eec4d2805706ea 0x394c4e783a500d6 0x16d42dc85bb0d36 0xd3c2798f050bca) (w 0x126426c84db001a 0x12ec25f81d70926 0x172438a84a7096e 0x52a062c08b14aa)) (q (w 0xbdc750842305a6 0xa8c478842120ee 0x27b419d88370506 0x145c62985390126) (w 0x16d44a384f30862 0x31ec09281530bfe 0x25944b4822f017e 0x15c1ba868d01e6))) (q (q (w 0x1c541d283a900d6 0x33ec24c84930016 0x75e219882a8127 0x18ec7708f470675) (w 0xfc449f41f58dce 0x4c77741ff93d6 0x3e8c3028b910fca 0x11ec5b8884d10a2)) (q (w 0x4d406e84cf03fe 0x32f423f420b845e 0x1d4c5d0423d92da 0x8f442f84b31992) (w 0x214c452864b0c0a 0x1fa43f58a1d1426 0x400987e30fc2 0x4d411781d70d1a))))) (q (q (q (q (w 0x1342000c05700d6 0x1f8c3f58605143a 0x393c2cc893f1ef2 0x4d411781d71742) (w 0x8f42d2805700d6 0x194211ec06b045e 0x1f9453f81771976 0x25b2124c85110a6)) (q (w 0x15c2148001047a 0x1794105824903fe 0x1e440fa84f30b52 0x1a3411781d713da) (w 0x3742e48b7d099e 0x327c3828cfb0926 0x58c09a83a90016 0x15c1ba806b02d6))) (q (q (w 0xe944d240018b16 0x2532000c00102c7 0x8bc10c8bbb0322 0x7d62d7897683af) (w 0xa8c2db82c717f9 0x1b9c65a833b039a 0x75c0fa89ed0f22 0x43de85c309e6)) (q (w 0x44424989cf0126 0x15c1ba800b19f6 0xe945be83a900d6 0x6062808b0b92) (w 0x19443c78bcd1149 0x10427285410a5a 0x1b9c382833b0506 0x150453640939aee)))) (q (q (q (w 0x10421384e506fe 0x75e19d878f0506 0xcfc2a08a6d06f9 0xa0c34e877b1142) (w 0x33dc7dc895883ff 0x22943f5817700a6 0xf410189588417 0x150462684e504b6)) (q (w 0x26946e4820b0ca2 0x16e42dd81d703fe 0x366427985e50b6a 0x7d44f6809302d6) (w 0x2df42e4806b026a 0x158a0ebc71500ae 0x1374271850700de 0x25b469d893e80df))) (q (q (w 0x194445287eb1ada 0xfc27289a50a82 0x15fc27981d70bca 0xbc049806f0926) (w 0x7d412489ed001a 0xea40358057026a 0x22c52a85c9074a 0x11c0008715018a)) (q (w 0x36e467a406f92fe 0x3419780f312d2 0x2df41d4806b0f22 0x3632049ca550e2a) (w 0xfc2da833b0caa 0x3405f8c7b1b72 0x24c0a080f312d2 0x1c5452a83a900d6))))))) (q (q (q (q (q (q (w 0x13cc2a98c4c8283 0x47c41a85f711fa 0x8bc5dd822d001a 0xe94035814100de) (w 0x4062808b14aa 0x11c4e7897f008e 0xfc025865c8003 0x1be24d85c08097)) (q (w 0x204a045c83509e5 0x47c80088fd0aa6 0x1ac1178bbb045a 0x17545d040c5874a) (w 0x16bc4528651127e 0x47c6b687e10fd6 0x1ac02b813501ea 0x1c2c2b788d68283))) (q (q (w 0x3ca0ebc5830b12 0x25ba0a0c06b0282 0x22944f686510f22 0x1ffc3f087eb0b5e) (w 0x6c20fac06b00ae 0x19344fa88f10ff6 0x1b6c0f9884d0eea 0xcec4f683f3175a)) (q (w 0x24c09285ff128e 0x2fc63d8a2d1b72 0x24b40fa89690ada 0xdc408f8d910282) (w 0x15040b181d701ea 0x2df41d4805706ea 0x24e38a80c5046a 0x74c49583f112b9)))) (q (q (q (w 0x1dfc59d8bf70412 0x27b43f087910efa 0x3cc09a8f6502e2 0xea4035805712da) (w 0xcec12d89a50db6 0xf402080f5023e 0x13944098053007e 0x5ac0498e1f189a)) (q (w 0x3141d28b7d00d6 0x1bc11a800d139e 0x15c1ba83a9074a 0x411a806f217a) (w 0x15c1ba83a5008e 0xa02000c97f0752 0x13242518535011a 0x484385856d0b12))) (q (q (w 0x8d41d4800d18ae 0x315c3858cb2807b 0xea402b83750e2a 0xf611a800d007a) (w 0x1ab4252877d0c81 0x31c6dc81591a9e 0x10600387150ada 0x1ea2023c3a90561)) (q (w 0x1dec76486850eae 0x2df42c1836906e2 0x1d7a037c673074a 0x37f2049c70f0afa) (w 0x1d9a05fc58906e2 0xb343d484070126 0x15f424f82f1168a 0x1bc383870f017e))))) (q (q (q (q (w 0x19cc5378aed053e 0x1c545be83a5008e 0x7c405f4093807a 0xf4262856f008e) (w 0x1bc35240c58126 0x13c06280470ce6 0xf638a803d0126 0xb1c2c1837105c9)) (q (w 0x13c0f88c270ade 0x8d43398af3098a 0xb92037cfe5017e 0x160c1b883690896) (w 0x24dc0ca899c8127 0x4d40d740c58e62 0x24ba057c0af018a 0x5fc0cd899d028a))) (q (q (w 0x2bc0d2823b049a 0x1c3c2be82f10672 0xa0c332820d0126 0x13c41e6852f0db6) (w 0x324c5378aed1b66 0xe944f589ed00de 0x2f9c5e08fe51b52 0x19cc57980bf093e)) (q (w 0x8d403580570e2a 0xcea01ec03d0752 0xf4158406f898e 0xf64bf80010752) (w 0x3b22049c52b119d 0x3a5c1a7825f15ea 0x15c1ba8715001a 0x85405740bf8ce6)))) (q (q (q (w 0x15c19c80a7061a 0x3ce436d8bc100d6 0x2532057c7150ce6 0x20dc0cd88f11686) (w 0x3140bf837d042a 0x1a1419f82f301a6 0x3e1c057827705e2 0x1b6c29e8d9b0506)) (q (w 0x3ce45e084c5184e 0x7c458a80bf079a 0xe5c5a385790afe 0x197c4f680470ce6) (w 0xdd438a87970cb6 0x17741d4806b00ae 0x17ac4f585ed0bd2 0x26f2057c3a516fa))) (q (q (w 0x2bc4e740bf9796 0x15e41b38d64818b 0x1d643ae8d3f0d0a 0x3c4a079c6730e2a) (w 0x218c5a2856f0a22 0x486339827706ce 0xfc409a8b8902ed 0x27ac49f89c300ce)) (q (w 0x26940358057136a 0x1c5409086850d86 0x352c07986730b92 0x3592090c06b1776) (w 0x36c42b6800d069e 0x352c3be87770242 0x1ea45948715018a 0x3cc1cb80af074a)))))) (q (q (q (q (q (w 0xea44b6804716fa 0x1ac0b78056808f 0x4023803c818b 0x42a40f8404792fe) (w 0x19cc5be8b470f52 0x26946e4895881e7 0xdcc2029019139e 0x16146ce802b017e)) (q (w 0x288c382870b19ba 0x2df43d485f10dce 0xea403580570e2a 0x17dc07984f3023e) (w 0xe9402385f90bca 0x25fc01e85c9015e 0x2642b040018002 0x3612015cbc903b2))) (q (q (w 0x226201ec4c11b36 0x18d455c40478ce6 0x2dc35240af8dce 0xa6403740b78d52) (w 0x47c4bf406f801a 0x1cc42198b2a817f 0x3ce4e38937133a 0x389a090cccf0c95)) (q (w 0x41ec151414187d2 0x14d43758aed056e 0x41ac805706ea 0x1c2278b2c82c7) (w 0x1cf46b2416f8ce6 0x2db478941958ade 0x6561ab81950337 0x13ca0d7c5710e05)))) (q (q (q (w 0x3c320d8c5e70bf6 0x131c81241d39822 0x17fc00687751b72 0x1c542b68ed51ace) (w 0x20dc47889c313da 0x1e444f684331646 0xd6403280570682 0x33c4035816b0002)) (q (w 0x75e5be89a50bf2 0x1940f9cd4f1385 0x4035816b06b2 0x106263804083eb) (w 0x270a0ffc3dd16e9 0x7d4252850b0082 0x5ac1ac8065001a 0x33c4322800100d6))) (q (q (w 0x10633b8b7d0bf2 0x359c385856d1d31 0x98c781420b800e 0x2dd43fa81290202) (w 0x8561a084331b3e 0x15b476a81590c81 0xbdc2528215133a 0xbc1ed8b5b03ea)) (q (w 0x1a34105800d0082 0x41ac806500ae 0x33c4322806b02d6 0x2df43c889ed0bf2) (w 0x19dc34f81d70506 0x341c1878abc8083 0x1d425f84e50676 0x1046ba83b5001a))))) (q (q (q (q (w 0x15c1ba81d70506 0x41ac806b02d6 0x2df43c885f919e2 0x1a7c87186770d3e) (w 0x2f74749404180d6 0x10cc0a0893e80cb 0x1045be879113da 0x269402b806b0002)) (q (w 0x1e744e740418d3e 0x106020898483af 0x353c006853303e1 0x2f746f4844f03eb) (w 0x15b43398cc5076a 0x2df43ce841d1396 0x1ac0b5805706ea 0x82e34f800106b2))) (q (q (w 0x13ca10ac5ff1ced 0x12645aa816311f6 0x58e77686731b22 0x1324165800b0329) (w 0x6563398c930de2 0xb3414c81af0019 0x1c540ca86eb20da 0x41ac805706ea)) (q (w 0x58c2278eed0ce6 0x37a45ee81f482c7 0x113c0b1856d198a 0x27643398d4b076a) (w 0x82c34f8b7d0f22 0x1ac0b5805706ea 0x106020800106b2 0x34fa0b1c6731a86)))) (q (q (q (w 0xaf40b184951d52 0x15c1ba8799076a 0x41ac806b02d6 0x25e413d416396fa) (w 0x393424a80470a12 0xebc3a782c70816 0x41ac81630f52 0x11e5be86730082)) (q (w 0x28220b1c3550719 0x3cc5dd81350c0e 0x65611185ce81e7 0x267c4a98c1d08a9) (w 0x1ac02b89eb137a 0x6be020800106b2 0x254449b8c1d06ed 0x6bc01989c7133a))) (q (q (w 0x32c064820302fe 0x3b441a81bf05ea 0x139467b80f101ce 0x1dac3cc877b1a32) (w 0xadc15d82b9113e 0x324c659877d0506 0xd641ba8d270d52 0x1ac02b80010682)) (q (w 0x2c5be87150082 0x18f44e740c98aee 0x1ea43b580cb9386 0xd640b58375076a) (w 0x10403580570002 0x1b4c06484bb033a 0x10403580570002 0x58c5be8047099e))))))))) (q (q (q (q (q (q (q (q (w 0x359a023c4f30e2a 0x15a064c56f160a 0x133c000806b033a 0x33c10281ae81cf) (w 0x270c15f876b0c7a 0x1ac35087a90ac6 0x3144f640cf8082 0x9c0678a23011a)) (q (w 0xf4414385c90b6a 0x16042c280f106ae 0x126c06484e70ade 0x594006808109e6) (w 0x2df402084bb097e 0xdd407383b5008e 0x1c54000835900ae 0x32013c06b02d6))) (q (q (w 0x1aa414c82bb1dfe 0x11c07383b5004e 0x1ac0b5805706ea 0x9e38a800106b2) (w 0xebc29788a11965 0x35dc25b87a91a4e 0xdd438a8b7d004e 0x339a013c04100ae)) (q (w 0x3441b8db911e2 0x359c6ca844501c6 0x16d44f6895d156e 0x1ac02b8d190c62) (w 0x16742ff80410002 0x9fc1da40478e2a 0x14b419d84e50576 0x11c279808d8a72)))) (q (q (q (w 0x41ac816b06ea 0x16c4267806b00ae 0x11e38a84bb0b3a 0xd640b583750119) (w 0x133c03580570002 0x23638a84bb0b3a 0x36e4371827f1299 0x359c18080e3001a)) (q (w 0x18c42da89ed156e 0x11c04684f31a32 0x12ec2d8859d0bfe 0x1ac02b80010e2a) (w 0x1ea2023c70b099e 0xcc4e140c584fe 0x1e6406583b48067 0x2df402b83750ed6))) (q (q (w 0xd64035816b008e 0x10406280270002 0x1aa013cb7d099e 0x3942c140478196) (w 0x32602089ea818b 0x124c6a785070a51 0x2fa415d8da28197 0x1ea43b58032819f)) (q (w 0x1040358001019e 0xce5be83af004e 0x17dc25380f3008d 0x36642c080f50b66) (w 0x1ac02b84930196 0x1c2c1d780270082 0x3a3c70840278066 0x9c4e740338e62))))) (q (q (q (q (w 0x5ac2088056804f 0x9c000835900d6 0x32013c4cf04fe 0x37dc07a85830eda) (w 0x24fc18885ed1852 0xfac21981411386 0x36a41da89ed134a 0x1ac0b5805706ea)) (q (w 0x10401389eb06b2 0x23427940478002 0x9c58b80cb0ada 0x9e0138e65008e) (w 0x2bda023d0ef0b21 0x4400287ef031e 0x6f409681290262 0x2a8c0bc817315d2))) (q (q (w 0xfdc2ea88290fd2 0x3fc02b834114ae 0x1603582250002 0x15b458a8d1f1da9) (w 0x27b46ca8958811b 0x15c04686270c4a 0x2672065c00100d6 0x32c5be87a3032a)) (q (w 0xd0452b8823142a 0x16ac000806b00ae 0x32e02089eb139e 0x104065800513d5) (w 0x3374087806e800b 0x57a037c56d004e 0x1c2468d931016 0x15c1ba87150012)))) (q (q (q (w 0x32e2b6806b02d6 0x2594037877d1825 0xc0410c89ed17a2 0x17fc0068159129a) (w 0x337432180f5021e 0x15c00083411342 0x9c4cd80cb0ada 0x2b046fb406f80d6)) (q (w 0x37a4067c00d0a66 0x1bc3398cc5076a 0xdd4499856d0196 0xd64035816b00ae) (w 0x353a037c0c90002 0x7c42798f130a22 0x113c662800d0a66 0x39e6f486730ada))) (q (q (w 0xd640b58375076a 0x3b603580570002 0x24fc4ac80cb0cd5 0x15c219843113da) (w 0x3374065893e81e7 0x15b40798b7501ea 0x1bc11783eb01da 0x9c03580570682)) (q (w 0x1be00080050192 0x74c00681251afd 0x19c66e80f5021e 0x6744ec896d0196) (w 0x15c0008341127e 0xebc2b6802700d6 0xf441982da81db 0x19cc6a58b7d072e)))))) (q (q (q (q (q (w 0xd6402b83750e2a 0x3b41d780410002 0x33a01ec00500de 0x32c1d78345198a) (w 0x19cc73289390ada 0x1be02b83750e2a 0x1bc01383af0561 0x24ac18089ec80df)) (q (w 0x2342ff86270c4a 0x3b6000806b00ae 0x18944f6830112b1 0x404685ff0c4e) (w 0x1044f5806b00ae 0x2a444738dcc811b 0x190c66e85ff01ea 0x9c02b856d0196))) (q (q (w 0x27b4398800107d6 0x3ce02089eb133e 0x3d44a9821715bd 0x15b40658cdd0cd6) (w 0x24e44cf83eb01e6 0x1ac02b8341011a 0x402089eb004e 0xd14067408d80de)) (q (w 0x1c542b680cb01ce 0x42a4339805706ea 0x32067c939011a 0x32c6fb83b51bd2) (w 0x33c4f6868b0b92 0x1c5449c899f07d6 0xd041ac816b06ea 0x1044f5806b00ae)))) (q (q (q (w 0x234339806f0002 0x113c6fb800c8197 0x17245f380ed019f 0x27b433983eb0d16) (w 0x15c00083411b52 0x17b406740e78e2a 0x2f9c1da80e71266 0x1bc04686730196)) (q (w 0x15c1ba803d13d6 0x41ac806b02d6 0x164e180050082 0x5da01ec4311911) (w 0x2c3fc406f9c2a 0x42a40b78b2d0626 0x6e45b088d8811b 0x31440808135101a))) (q (q (w 0x14000827f0197 0x266a067c06b00ae 0x208c54a80cf0196 0x9c00083410fc2) (w 0x324035800500ae 0x10f43038f9d0b5e 0x3240028e610886 0x25b2065c05700d6)) (q (w 0x39e4d280cf875e 0x3b61fa8ff90ea1 0x15c7ce80cb01cd 0x32e064800500d6) (w 0x2a546e681b91019 0x30844d240f38682 0x438a868d0342 0x4a64e780c900ae))))) (q (q (q (q (w 0x287445f80ed1041 0xbf4790822b158e 0xcc644882f0c2a 0x31242198e131ee2) (w 0x4a473289a507d6 0x41a0868d139e 0x3243988057026a 0x1ac00289ed0196)) (q (w 0x1dac31e84e08193 0x32e002806b0192 0x2764339808d1a95 0xd641ba87150196) (w 0x42c580270082 0x1dac035863d00ae 0x273a000c0050192 0x32438a80011b76))) (q (q (w 0x3812000c027136a 0x36a44f6400581ea 0x1062f68df6804f 0x15e2ba81530b41) (w 0x264a035c4331911 0x88c7ec408d856a 0xd042198b748193 0x1aaa094c9930197)) (q (w 0x363a0a0c4991876 0x3f720a9c4f31cae 0x17e46ba41598852 0xb8c80a81e082c7) (w 0x77406d80b10166 0x26411b80290042 0x1cf42f180c48053 0x3160f885808167)))) (q (q (q (w 0x34ac4be8b5f09e5 0x28e38b80a282cb 0x2d620b7c4ef21b9 0x178c0b7418f906e) (w 0x223c362886a82df 0x3ec0818e6f0f6a 0x37343aa86f30e66 0xd041fb8e6d107a)) (q (w 0x232c50e88d50f8e 0x20f428c8914832b 0x232450983f7032a 0x68608a8b08833b) (w 0x1a3c394812f0069 0xd639488c91426 0x16120d7c63b21ed 0x4040ba41b98e0e))) (q (q (w 0x12442cf405f80be 0x77625a8e2283a7 0x3e420fac60d18e9 0x3dac641420b9f62) (w 0xd63048034847b 0x366478886a70019 0xfc78742498ada 0x2c9424982490b02)) (q (w 0x15b4629871d09e6 0x310c4bf42499a32 0x96e21884fe849b 0x3eca12fc5cb14f5) (w 0xbec4fc42778c0a 0x3e3423f86f90686 0x214c1b08af90b96 0x1fa45638b1d1426))))))) (q (q (q (q (q (q (w 0x8bc1f587e30fc2 0xa1e1c9897e8503 0xa7e278862f0995 0x5e2151c34f12fd) (w 0x2d32140c22f0502 0x2daa156c7330b96 0xaca157c6c50a96 0x1bd45ba411f823e)) (q (w 0xac61f48b2b0452 0xace11180ff15f1 0x11fc68d82d11fa9 0x25fa15bc3e705ba) (w 0x9d44bf42b9882a 0xaee1b9897e84eb 0x48a15eca4b12fd 0x46c4bf412386b2))) (q (q (w 0x446088897e8237 0x25fa165c36f12fd 0xe3c4bf42db874e 0xb861a5897e85bb) (w 0x25fa138c27112fd 0xd641df427984f2 0xb961ac83b485c7 0x9ea175c3590771)) (q (w 0xd640df427b86b2 0xbc61ac841e837f 0x25fa179c36d12fd 0x10144bf42f58832) (w 0x3c61ac80f08603 0x25fa186cbd912fd 0x30d44bf431397c2 0xcf663c897e865f)))) (q (q (q (w 0x25fa1a2c83112fd 0x2aac4bf434b94d6 0x9f613e897e869b 0x25fa1a7caaf12fd) (w 0x4644bf41ad835a 0xd4676b897e8233 0x25fa1aacf2b12fd 0x11944bf410d821a)) (q (w 0xd761ac8b7286af 0x25fa1b3c359195d 0x33ec4bf4235846a 0xdae1eb897e86d3) (w 0x25fa1b6caf312fd 0xd64722436f882e 0xdce1ac888886e3 0x25fa1bbcf8912fd))) (q (q (w 0x1dbc4bf438d9952 0x20e1ac8082871f 0x25fa1acc5b712fd 0x311c4bf407f80fe) (w 0x47e08f897e8727 0x9fa01ec13b0079 0xe5600089c10d72 0xe561ca83af12d1)) (q (w 0xe5e3d08be312c5 0x6562ea81950e51 0x654302819d0c91 0x175439488d314fe) (w 0xc045878356832b 0xe962b680c4833b 0xd341b6870b1b11 0xda426e84e70086))))) (q (q (q (q (w 0xea61f08488874f 0x1c842ce870b1aed 0x287c57f43ab8976 0x35d451a43b58baa) (w 0xeee2b68c528773 0x214450987e50905 0xfb47c843bf909a 0x20e443583bf1c42)) (q (w 0x174c2e686070452 0x1ed407e9072877f 0x10b47c8880d0b32 0x38841f68d7108b6) (w 0x8a41df8da11c16 0x3dc83940fd8c0e 0x2b1c50e845e877f 0x15c41b881c08787))) (q (q (w 0x5066aa81411be6 0x2f41e6c56d1515 0x331c7a9800c817b 0x278a05ec0bd0ada) (w 0x2c5c30e8ed50516 0x3454d84e48517 0x12d4794858301c6 0x15b452885510c46)) (q (w 0xf4414584f287a3 0x2c92145c56d1cce 0x1abc4f443d199d6 0x294407284f287a7) (w 0x15b437e8d6706ce 0x430c4f440e5879a 0x57c7078e3687af 0x2f94279415f8ae6)))) (q (q (q (w 0x9621f9c4bd14a2 0x1e9c33186670aba 0x101634690c284b3 0x964203c4cf00f5) (w 0xb241e78daf0ece 0x171c0a9419f833e 0xfcc2cd803f033e 0x1c746b38581001a)) (q (w 0x15b40af86fd0e2e 0x2f61e680bd1c56 0x13cc30e80e51c59 0x2c11a80e314a2) (w 0x6b400640e5879a 0x359c09141539bce 0x15b407280bd02a6 0x340a683f2817b))) (q (q (w 0x3961e68f270216 0xa2c38b840513d1 0x15cc006410b9c56 0x35d4087810b02a7) (w 0xf342b680e5017a 0xf5a05ec56d0b06 0x294458a80e31d0e 0x17742b684f30146)) (q (w 0x702071c0bd0bd2 0x12646c484df1536 0x1ec4d240e58ada 0x2c5407283d68217) (w 0x395c67980a30c46 0x17a42ee856d09e6 0x32051c0e3017a 0x152c00b40bd8322)))))) (q (q (q (q (q (w 0xd1200bc3290152 0x17e41c782510e0e 0x367a054c2f5017e 0x1a0a071c34107d2) (w 0x1b2a072c4e312ea 0x1d4c68d815f8a02 0x326c554419f87d6 0x94610983b48383)) (q (w 0x1ca212cc2a3059d 0x98c0af41f583ea 0x1f1c1618f7d1f16 0x57e4658a1d11aa) (w 0x1d42145c1151b11 0x281444542c38dea 0x141c2fe42c99c62 0xfdc2ea8b1c859f))) (q (q (w 0x1c2c24c80e4868b 0xb247188a050ade 0x395c62784f281cb 0x355424c8c3b0bd2) (w 0x45c718800d00e6 0x16d416742c981ca 0x7742cf84df17ba 0x536039814d097a)) (q (w 0xafc068826f014d 0x80c23883d92082 0x1eb40df8b9902fa 0x16ec2dc870d075a) (w 0x158c1e58b470b6a 0xb3c026804f0092 0x186c2718b290a0e 0x1c9c645839b0212)))) (q (q (q (w 0x1cc6ee8d89061a 0x45c718800d0592 0x1264072828b1aaa 0x27c476d8250809f) (w 0x27444a089ef12b6 0xf22053c72d1732 0x256c1a282130c12 0x3464e8894113de)) (q (w 0x29c06881390215 0x3d4267817d0406 0xf2c2da85bb1386 0x1340248bdd09e6) (w 0x17246c4830d0a56 0xb240a680731bba 0xa2c08b8e31001a 0x141c2a0804f0932))) (q (q (w 0x1cc27180e51aaa 0x39408b8e31001a 0x3403984e70932 0x39408b84991c62) (w 0x13e45686988093 0x1ce03c817f1315 0x79203cc36b2165 0x4d479d8f3d19d2)) (q (w 0x4045248a130c0e 0x18ec37f8844814f 0x27c40a2895a81a3 0x5cc1418af081cb) (w 0x43e0878dfa8213 0x3a1c0d681110019 0x30ec72b83a6822f 0x166452641398932))))) (q (q (q (q (w 0x181c543414d86f2 0x3ffa0beca491426 0x2fa0bfc73b0f02 0x6fe3838d9905c6) (w 0x11ec4658a1d0415 0x77639488d510aa 0x21242c881350891 0x7965338f150ace)) (q (w 0x69a101c2750575 0x1ad453341a78a9a 0xb5c64e81c08417 0x3fec56a85d10b96) (w 0xfac5b48d1b045e 0x292446a88550e62 0x1ca44698a7f1192 0x180c2e5864a8383))) (q (q (w 0x9462fb883e8427 0x12f4679862f0165 0x3092124cc550492 0x212145cc070872) (w 0xf741e040858e26 0x26408d81e085af 0xc361688b5085c7 0xde65ac80391479)) (q (w 0x8f628d83eb0479 0x42a004c00912e1 0xf6c4c3438f899e 0x9141ba8073041a) (w 0xc741958f1a875b 0x109c50a837d0506 0xb340b98a190fc2 0x1d9465c86cf0e7e)))) (q (q (q (w 0x1cc1d6832b9756 0xdd4311853b0a72 0x9141068341080e 0xed63d085eb1d6e) (w 0xd0420387a10655 0x42418e432b8bd6 0xcac240848b1802 0x8341a0837500e6)) (q (w 0xd9c2cf4073848a 0x14ac0398f550213 0xed433185310a5e 0x17ac75b824f1956) (w 0x1d92039c0f50f42 0x5a4383856d075a 0x13b420380f500e6 0x1ce3d085eb1d6e))) (q (q (w 0x1cc2c187071189 0x1ce3d085eb1d6e 0x32e20b4c62b2155 0x17ac3d08eb7090e) (w 0x160c29581088657 0x3d542b683e30cc6 0x249c028891d0c46 0x17ac65580730656)) (q (w 0x2a1476e40738f42 0x1e84451856d0fae 0x34c2039c073080e 0x4262038001075e) (w 0x2712039c07313d2 0x10341cb432b872a 0x1e842f5834f0e7a 0x81a122c073048a)))))))) (q (q (q (q (q (w 0x1b04195439580e6 0x392195c407135a 0x25b419580511972 0x1cc2068add072a) (w 0x8d40a940e5848a 0x3947a88f551d96 0x17ac1a786fd0e0e 0x1ce039840d0f42)) (q (w 0x3e3a072c1351411 0x10bc436415386f2 0x37c7a78a3d100e 0x3342001c3410006) (w 0x17ac66987651d96 0x292480b8b5881bf 0x25b211ac443142a 0x8bc4b942459a26))) (q (q (w 0x269449289cf13d6 0x1b7430a85228657 0xd3e5248a130812 0x249a1cacfaf1f21) (w 0x2f6c3a943979226 0xebe2198772875b 0x31021dac34114b1 0x1aa21e4c4430b7a)) (q (w 0x2e0a1e5c6a52052 0x3eda1e6c10100ba 0x232c50e88d510aa 0x32fa1e7c8d314fe) (w 0x13ac0ee83a918e6 0x8c467682131072 0x292446a88550e62 0x1ca44698a7f1192)))) (q (q (q (w 0xd2c2888c7683bb 0x9c44b643a9881a 0x1c6038896c84e3 0x37321ebcc1f0ec1) (w 0xeb65638a1d075a 0x1d521ecc00113c1 0x430a1f1c3f70baa 0x4ec72143f38092)) (q (w 0x20dc2128b588277 0x102e35d89ae8813 0x33ca206c34d0575 0x12f42b68dd30166) (w 0x39fc292814a8167 0x21fa208c6f5177a 0x1f1c23d82b305f6 0x2b5446a803110aa))) (q (q (w 0xfa43948e750fb6 0x64269403181fe 0x10566b183790567 0x82416380ab0549) (w 0x2ae235863912c2 0x47c18a87ad0f0d 0x18420dfc5f7037e 0xa960fc88590dda)) (q (w 0x7de31d8ac303ed 0x2cf406c85550115 0xc3c2e28f228117 0x7640d188a9058e) (w 0x2c066855b023e 0x13ca066c0bf0bda 0xc3c29f8f230e82 0x26c04e88a90672))))) (q (q (q (q (w 0x2fc04580cd01a6 0x116022804d007e 0x3f0a026c3911249 0x11ac10482dd0162) (w 0x3244958fab0c5a 0x1dac10682e106ea 0x22e0268223042e 0x25b414386b712b5)) (q (w 0x22c1708fa912ae 0x47a045c04d042e 0x118c234809b0bda 0x22e16e808a8163) (w 0x13cc0e4809d037d 0x6bc16e80ab13a2 0x11ac71f8457050e 0x22c49c890312a6))) (q (q (w 0x1c7c106847505c2 0x85c117822b02d6 0x1e2a045c04d0446 0x46c152830f0f5a) (w 0x80a055c46b050e 0x2ac064c3570602 0xa1c4e881c903ee 0x26408d82e10712)) (q (w 0x240c4a9815b1a82 0x14141aa40ab9272 0x33627990150cd2 0x1c1c06686ed0191) (w 0x46c316840f1b16 0xc7404380908193 0x9e41ab827d0176 0x46c15d8275003e)))) (q (w 0x2440e681b4803f 0xc0405d831d1592 0x2f4a00fc777003e 0x40641ab8301013e) (w 0x32423a811b003e 0x7e106862d1cfa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,6287799536547105998300531650633747),(2,1031448023216136213),(4,819742003801809029),(9,1261025489527685125),(11,15267628019025405356243147235402071364459498959358267163197445),(13,693269394247027544480156811270),(15,12806795687928028280109500732281691064839342766021762668199969),(19,16711950462),(20,4564057203424649486019440007061637),(21,36558009417785308485768611325489086597),(24,36572404358780489159614468),(25,38388006954214600514904086),(26,37783396411919996863897625),(27,4685909879624235917343),(30,37782141889190203077427231),(32,15100780691),(34,2843651298848067290954586384838939466785677364),(35,56826565841011078508630176460699648004),(36,15369576601),(37,8523377657286786998407),(38,12281348120),(39,15237506057474526461990),(40,16979533911),(42,3568500362472524113080327141714204949563457540),(43,1108007568553533587),(47,10330505473188882989061),(48,8412152194057900466201),(50,1148557008704225473),(52,1026926275069476905),(53,38388006751547119590703126),(55,119996218102213589600485394),(56,84121834545192),(57,139103321989175),(59,48362825751357528080531601),(60,69219268138533641037545524),(61,1581128),(63,42373828151974209019683787113413877812),(65,5030513005692728290866910381350965),(66,1148557009912316124),(69,77077507326947715824648225),(70,55010810828460884993998880),(71,900812294652559497),(73,1108012517094465743),(75,1207024624592855044),(81,15101255881),(83,8376949632397779478530741355356181),(84,1139536060789006388),(85,42373686100819700436166293490558533648),(86,29318849481636657039179805),(87,77380661434359820211380431),(88,631417429160377745949955596340),(89,1139532765945471175),(90,9076838540037326405767),(91,42207978910930187999379304043924160671),(92,12953509928),(94,716158662817661060),(95,10537312308),(98,1031445275578351822),(99,136904097587398),(101,38385793119740276307656724),(103,16711688232),(104,9408911459111648346271),(107,572025880273715260),(111,9445872501804441862332),(112,15827698258648691277843),(113,19647332212729982784610326),(114,28412966809694823700963348),(115,16710631464),(118,114859316620756203868667949),(120,100067571884085),(121,51513832128326560638222427171619938329),(126,2576106208142118839890548996939801),(131,1918587496001439842308),(132,2040001),(133,589888),(134,5608481308422950846488),(135,125907571548307),(136,10000425012),(137,2140043014223769698320),(139,1031442525657808948),(140,120960708714548),(141,86321663090740),(143,8117351106738832638004),(144,38387453493361539474243616),(145,5756068780064155664437),(148,55010810558227314360188948),(156,125909182521396),(157,15237433991081509568543),(159,465557787439442404442638990741024547184644),(160,69219305198673118960484405),(161,1040453574142926980),(162,69824827285535),(165,4095636594410358423596),(166,123622995624119417853706265),(167,122060220588185),(169,51509653795967158870557896596041039911),(170,11363685274753373151252),(172,1751935993403334700),(174,127008022913159),(175,113954688291365544941494313),(176,7895918115861831000198),(177,139101711081605),(178,1153045213155164319),(179,1139537164662710374),(180,77379554481075164693127313),(183,140754468765915),(190,15237582622516415488022),(191,9408979010907908071607),(194,114859316629765052390809620),(195,1108003716974190633),(198,4575211414528572620828),(199,1950092727203307558),(201,6752265022584633327646),(202,309521583406448604964677025821),(204,631415919036265033522105000068),(205,1139536614974505166),(206,5172559195142638352926123196817460),(207,940944446718709452740103675948),(208,112713432015001),(211,12986944728737325260817),(212,299612320325443395514253123604),(213,17114800224),(214,118210989957172),(215,77076658808251026444042385),(216,139103053660317),(217,12953264180),(219,19647295278696244109811718),(220,16845930644),(224,940872817863892780712607522841),(225,85766269313049),(226,1139537163924217958),(227,86865781186615),(229,1139536064412590180),(233,8191322751509248131204),(234,38387195238940657437827097),(235,141304224751712),(238,38388007003771790145626129),(242,2341909112827688442519529655796866966980281113160536277017),(246,16711360564),(247,69820152100728444130148407),(248,125908712800453),(249,14765555798),(250,572023679639625759),(252,140202430685341),(253,4612122917624860639254),(254,314465182133594508309005803540),(255,19647332230744382502076436),(256,314474553005990655443782287404),(257,6936777507566152359988),(259,12953395252),(261,36574101625893748573020206),(263,15052980062794308763721),(265,12987079853770187431968),(266,136903627292767),(270,12986944728737324982289),(272,12953509940),(282,15237582629110666403887),(286,7708107968795214563182757754085408),(288,19345137664825822487609374),(290,80274080735272),(292,1148557007630516425),(294,123709487816756),(296,7564011834922329342097),(297,8302034753246343667857),(299,38083487868852574695555102),(300,5866771763054439981108),(301,4612230989720118878233),(303,4612122917624860950560),(309,38385793119740276307689504),(310,5172586446448372684998147017162884),(312,125905154768936),(315,12986944724889437282336),(317,774711505958502453),(319,16711688264),(320,20771276762515151198313905717109751816),(322,15435866153),(323,16711606324),(325,38388006850631809420754975),(329,114362699776135),(330,77379554481081214960214046),(335,9408947489558740263112),(337,12013690932),(341,130868618329269356340879401),(342,4612122919274396745760),(343,309515538777373061912037949457),(344,37782510824075525559132180),(345,1365185175439756402694),(346,38388006873149807557795872),(347,7708108024104677745792057365340192),(348,103915459944500),(349,846774597487591476),(350,56825417196149820548546612),(352,9445872501804441862304),(353,1711436585125773363),(354,220455974060076),(356,125909182521497),(357,12684795956),(359,9298167940976811319452),(363,1387144423317872660),(364,12953264168),(365,11342651444),(366,12282306612),(367,1720444885033148487),(368,12282388532),(369,66497856775238581174181940),(370,864791195288797237),(372,3468379739159299039239),(373,1116998272919207989),(376,9298023808194401632309),(377,12684927028),(378,139100905775156),(384,103915527053364),(386,123708817088660),(387,1720444885033271343),(388,1139528906781696021),(389,84629271732816998652125189),(390,11363464595622852960301),(392,26296424243129542303227924),(393,118210654576692),(395,10330505479785952755729),(397,2576106208444534829790038247866390),(402,14905261980171404451857),(403,11806479192864413949969),(405,96723363737095363438747696),(407,968361341596360756),(410,4612231007312170688537),(413,130857387475110),(414,614076294861622585172696399924),(418,15385147560757058314260),(421,1148557007965921332),(422,10000318516),(423,124826276911211768623784006),(424,120960373014580),(427,9408623198495705374772),(428,103365100068916),(429,1148541613528064160),(430,5071211535724672334564730135298101),(435,5756068781163868618805),(436,13154541620),(437,127008962437172),(438,1031448569280774196),(439,9335083923479846879284),(440,702645114753835061),(441,623993416772075996859885322293),(443,76472859846120726573711412),(444,1396149973036736519),(448,2089328375840462830992616904319001),(449,16711491636),(450,100615985537171),(451,8523251546600273862791),(453,14631403599),(454,1139528916379344948),(455,1646656),(456,12282175540),(457,120960373202996),(458,1000370404381486663642724704319),(459,1117018063188983832),(464,113263187828869),(465,927852034694201478),(466,1031445275578392782),(467,1031438677367619636),(468,1148557006959288372),(469,9408879931166014693577),(470,126038264890353077132386357),(471,113945944534679554819022901),(474,11363487113620989648921),(475,421966752096641590490151750466759366475797),(476,990902429477412998),(477,140202162643145),(479,3468379716619109343251),(480,1387141674538803220),(481,126035128867268016761905172),(482,419274401075187452643378073531235543752724),(483,15237452002731642806327),(484,122106193817088746974535733),(485,631423777496863933123563667590),(486,18135842833758628912242693),(487,7646777934906346826828010339401760),(488,74356870943110626052440199),(489,16643842149),(490,1148536115969646727),(491,9445872513899271258322),(492,2039910),(497,14020088505352818434077),(502,11806208965891655467037),(505,126457327329401),(508,1139528916715102367),(509,8276203673190046753957665977925649),(510,9298199470572048031877),(511,37478951172067865758367772),(512,106115557081245),(514,15301812327),(515,1646785),(516,71946534327728328561881216470743392296),(517,1008916275814768736),(518,846774597487476788),(520,63473212917308812039744446391174676524),(522,6287846577361904478036156840345621),(525,299611715862578624195939508249),(529,1720444882952609847),(533,1751935993403244575),(538,1153045213155139729),(541,1387199404939075637),(550,450657327019078901515644575798),(552,140202699579596),(555,77077101530108795473338518),(556,1148557007093506231),(558,1026930676404789272),(560,105015642783903),(563,8523220018653901873302),(567,224851335888900),(587,37783433323410446352719904),(596,3579060206902842753046),(598,12617996332615961337863),(609,999917328669073543),(614,8486466154740724072582),(618,1540284404982276118),(629,224306412503116),(634,4611978784842451255318),(635,4575211414528773963804),(636,8523364151434700537988),(637,24483625863555102978187268),(638,1711436586065436741),(641,711647910324084761),(647,7564052382712339865754),(649,8117414157133750182035),(659,38083524784860919274766366),(679,10330415394599735599109),(687,51509674140275880401838574466934915076),(693,1751949738842415122),(707,124834577955048838641868832),(710,520014102812356786808349774545902649942038),(715,8080520668986331078804),(716,10330568516987066195975),(722,222652312633348),(726,1801492083522560018),(728,1040449725517078678),(735,9076816020391130185906),(743,38388006751547119590703133),(747,1108003719121936531),(751,139103321989303),(752,9224385467181551575197),(759,11363757335096324431892),(783,139104932864148),(784,1148531168368648349),(799,115465919361883271307444302),(824,224307217989731),(830,115465919361872275654205518),(831,12618036868861837647879),(836,7895909108658213396501),(839,1540282755445891091),(841,762601289743627086167227383814),(843,6936898554770341732061924385153049),(849,19647258425752038678978582),(863,4990005140191114650248081272397877),(887,5172633493308243056721180897829014),(893,1878068121400131634),(900,1540300897656692758),(917,255044061059598031454329839623),(933,11806479192865621934111),(948,9445872502353861918877),(953,113945944534679554819080245),(956,1002816059321899812604786917382),(962,77380661420849021262217422),(965,1153061708313116862),(966,14093884498192089202719),(975,38388006895662307666550809),(984,38388006895683750760792096),(985,1769943792292634630),(986,218254266122244),(987,1873515038850056200),(988,213858904293420),(989,216057927548972),(991,77077544414123640489361580),(992,113944468511401040792485913),(994,314467903397401870129397424169),(995,3547445),(996,8191075032088595030158),(997,21762140573662811898560516),(998,30830486416546752706707495),(1000,1720444884026351671),(1001,3350799),(1002,3547409),(1005,544953148775776276),(1011,4686017983607143129113),(1012,3514649),(1013,3547417),(1014,3219739),(1016,3318043),(1017,9076766473647598149791),(1019,16710631448),(1022,3318049),(1024,3219749),(1025,3252517),(1026,4464548950739721256985),(1028,3252519),(1030,217707194990636),(1031,126035017979635242799349786),(1032,4021822604766240948252),(1034,216060075294796),(1035,222105241501740),(1036,224854020571180),(1037,220458121805900),(1042,29319919505397767626555414),(1043,15790975927630359339028),(1046,1013428127618293917),(1050,14698127508),(1051,3547447),(1055,66498484090639526938181777),(1056,762601591975086493424551100422),(1061,114856402354971227422957628),(1066,3547457),(1067,3252551),(1069,218259904036963),(1074,3514697),(1075,1837518131762454546),(1076,124826092304153396034289690),(1077,217709342736460),(1079,67299104185161602566683815973759426581),(1080,38386973832963681350492182),(1081,1540282755446136851),(1082,3320778767723590647824),(1083,13909408048607880814645),(1084,11437229051169768464409),(1085,1134992872366907445),(1086,125357748330537),(1088,762589200042650530363560067078),(1089,1108009217820975254),(1090,3449175),(1091,38388006895661207014055961),(1094,11437274089915827871769),(1096,76472675441731484377055377),(1097,1040455773166428295),(1099,255041944922882352690147565590),(1105,16980295801),(1107,4686035992508094652447),(1108,140202833862860),(1109,3416421),(1112,12953510008),(1118,1153060609539670217),(1120,9445872513899271258316),(1126,3121529),(1136,16711360566),(1140,11437373174605322559519),(1146,1153060605781057684),(1149,16980336836),(1154,980554901272057160655507292189),(1159,702645111263600673),(1160,711652310518341665),(1161,1026913084218744856),(1217,14430011540),(1243,1117002666804568105),(1259,126459139653753),(1273,9298163434072474353694),(1275,12618036868861838114889),(1277,29319845686869884097708052),(1278,1720444885033271358),(1281,16980574295),(1288,1148536116574019782),(1289,3383639),(1290,3383607),(1292,18740379584583234373206036),(1294,3416445),(1296,37783433323428041827393568),(1299,130857387319462),(1300,37782510923150869070585881),(1302,9076766473647195152519),(1303,1148544913740849359),(1304,11363757329598631878681),(1305,1540282755446104086),(1307,11806479192864883712025),(1308,16846127252),(1309,139102314987548),(1310,1396149973036736534),(1311,11437373172956055117855),(1312,1153061709319864540),(1313,1148539965200285846),(1316,3383679),(1318,1842001386330562566),(1319,87421443301508),(1323,11363757328498918924313),(1325,11363568183911840456729),(1326,1153060609405583580),(1327,11437553349376742924335),(1329,980563370873363775201135149088),(1331,4095636601008770613294),(1332,1148557009912299708),(1336,38387453493361538668937248),(1337,17114833145),(1338,3121461),(1339,14093884496542821785631),(1342,9445746396066401747101),(1343,3514721),(1344,29319919527907518755242016),(1345,1445708813008764960),(1348,232759023736076107084845989908),(1351,999917328266420359),(1354,11363757328498919055401),(1355,86321931657268),(1359,1116976830227611700),(1360,38385793097219529056239648),(1361,3514653),(1362,10268876852),(1364,3320765255823988736044),(1366,968384434159108228),(1369,2531449),(1371,14765711508),(1373,11400231966485950660616),(1375,139102315061396),(1376,121510666289309),(1377,14832746653),(1378,112713432350856),(1379,3416373),(1382,112713432014995),(1383,100617327526020),(1384,14130777953351474946080),(1386,544971293066657824),(1387,13758783636),(1388,1720444883154198590),(1389,9335052421375286984858),(1392,119860861976724),(1393,108312969494662),(1394,15053106167432971141196),(1395,4464404830053214715926),(1396,703187724824897537175839735820),(1397,1040445326731427912),(1399,215421214167891416914290016281),(1404,96725429056282854917668884),(1405,11806479192864682352657),(1406,1391681012522254396),(1409,232759023736076107085114449942),(1412,112713432014996),(1413,86321663197318),(1414,963857191877664901),(1416,10268876934),(1418,1040455223410835663),(1420,135254830145686),(1422,15385147558008749203476),(1424,118210789040275),(1425,11437553318590417354790),(1426,135254360244374),(1427,118209782145156),(1428,1135030266232430748),(1429,4612235510912603635741),(1432,14161658060),(1435,314474552489409746191140593681),(1436,38387490413869084560539692),(1437,15237447501881062907935),(1440,299601136839274751560570314774),(1443,1135033015347019972),(1445,4464548950739855474713),(1448,1387141674270367780),(1449,4685909879623765975069),(1451,11806488200064608370720),(1452,1396149973036736550),(1458,11437553318590417379366),(1460,1711437685778513980),(1461,37782916796576829731733536),(1462,1139541013222342862),(1463,1589806406750928928),(1464,29319919527907518889558048),(1467,4686035998006323879967),(1469,125909249327237),(1471,140204578291884),(1477,1697904891965546503),(1479,1585381974309830688),(1481,549700692219197856098387468438),(1483,945824577910268267328631742508),(1487,141304358969468),(1488,141303955308668),(1489,1126021967331451037),(1490,4612230989719984816164),(1491,1031448573240516772),(1495,626464157218722868461999202452),(1496,15237582613718174720038),(1497,126457259958313),(1498,117661166788679),(1500,8302034753246746378385),(1505,124830114095222515898785879),(1506,10330424401798990340103),(1514,139644487065687),(1515,1396146124611698710),(1518,16980353230),(1519,139102315462804),(1526,15301812265),(1527,100066162040855),(1528,12987079838376689000521),(1529,38387453479834795660148768),(1533,1035942826683719814),(1537,139104932782273),(1538,1720444885033402430),(1540,544971293200875552),(1542,767600205018338591858888204310),(1543,13422764073),(1545,17181909207),(1546,11437801028665221750815),(1547,19647332235249081842401300),(1548,1026930678418055222),(1553,1135032463845720185),(1558,1787959290313760772),(1560,139104932864183),(1563,1396163717401862163),(1564,1396149973036507155),(1565,125909182669001),(1570,1117018066947211360),(1572,38385793119740276307787798),(1573,53198639737299335484866695),(1576,84628017435285879810891796),(1578,139102315454665),(1580,1004420928229703839),(1581,122609976574111),(1582,11363649242107861958661),(1583,14094708658021262041135),(1584,26296350433634148407255060),(1588,3006759),(1589,11437260579116744433689),(1590,123709488029855),(1591,1711436584052031547),(1592,1040453574142976132),(1593,1720444884831576111),(1597,127008492937417),(1599,140204713124055),(1600,1711436584051941421),(1602,15436677241),(1603,9887819639268466335748),(1606,1720444882952659003),(1611,120960709066900),(1612,123709152592029),(1613,115465402853049207104331808),(1614,11806488233050628382752),(1617,127008023060630),(1618,140202162446495),(1622,7932955736241568268447),(1624,14093884496543492988990),(1626,9298167939327006572692),(1628,139104932864188),(1630,1819489987478298665),(1633,38387896201692564689485856),(1634,1040455773166649551),(1635,968389382095954055),(1636,1540298698364862486),(1637,7748194933777994114737284432904236),(1638,1117002666804551721),(1642,1117019159478968361),(1643,1135033015347060932),(1646,1026936177184374916),(1647,1783495277937418316),(1648,14429167637),(1649,8228216240753963761694),(1650,38387195225417763256680495),(1654,12987070831176427241489),(1655,12987070831177568362525),(1656,16979828883),(1657,981902929958609095),(1663,8301958157414907936913),(1670,11437445232199360462895),(1672,51509674068472335329081600336944357380),(1674,1040455223410417811),(1675,1026930676673224732),(1676,140202431144134),(1677,14020088513050138124341),(1680,140754200264852),(1682,12986944728737324933137),(1686,12987070831176427577376),(1687,15436677161),(1690,17181909175),(1691,8486204919017993150497),(1692,74357424376962982666748038),(1694,129757876101284),(1700,11437445226701668032534),(1703,14765711556),(1704,1108005919286091926),(1707,114859759342597481028755488),(1708,572025880273862718),(1709,12617964804669589348377),(1710,4686017978110256078873),(1711,93394131737687874263891990),(1713,544969643463712790),(1714,9224480049372071608498),(1715,14765670533),(1716,12987070831176628543513),(1718,10330613566177009647636),(1721,31132533327436932286980103),(1722,120959769223301),(1723,1148544913740783817),(1724,136903627776207),(1725,68009715161149554038136982),(1726,2302073),(1731,10330505465492771381255),(1732,125908175888532),(1737,1108003719927685270),(1738,11437553313092724842521),(1739,139102650605716),(1740,14094540948),(1744,11843381705806361255968),(1747,14093884498192558989367),(1748,17114800353),(1749,135254830145734),(1750,1108007568553951367),(1752,136904097587335),(1755,74357461301979076927676551),(1762,1040457421293019302),(1766,1387141674270367764),(1767,940927525594490895379229745202),(1769,139102650998985),(1771,139102650605721),(1772,1153060607593439420),(1773,12987079838376688607257),(1776,628949711434207393823413764256),(1777,125908511432725),(1778,11806479192865823236121),(1781,544953148775776264),(1782,11806488200064943775769),(1783,8322490455),(1784,38388007003771790749605943),(1785,125908846977172),(1786,4612230989720119058468),(1788,16913375373),(1791,8302025738900263403679),(1792,11806488200064943972400),(1793,9408852908469007302810),(1797,10367642179909597126688),(1798,15436029993),(1800,11437553318590417379350),(1801,93696436884977388666396697),(1802,1787969185918369801),(1803,8449613206687204286623),(1805,120960708747417),(1807,125908041670854),(1810,125907571605652),(1812,9187514498681872695496),(1813,125908847091913),(1815,14130777965446639697951),(1817,7932955736241568268438),(1818,9445868009749955223753),(1821,139104932864201),(1824,11806479192865823432736),(1825,15237433991081509568534),(1827,140204444410049),(1835,123709689569481),(1836,15436030025),(1838,38388006882169101574660118),(1840,38388006895679900456771609),(1841,1139532205316579349),(1845,421966752096624259329823143097241952206852),(1846,15385147558008279416877),(1848,76776087812551869449257115),(1849,74357276821027540949966995),(1850,544953148775759880),(1852,4612235510914549817373),(1853,1040457422702567571),(1854,5172623584951930333804486771073181),(1855,14093884496544365289527),(1856,1135033013870600340),(1859,125908511432852),(1860,96718751479049958212427805),(1861,619042261483807790925434208406),(1864,14093884498193632993367),(1870,103366625956788304536084501),(1871,1035953269224972318),(1874,77078356178959722744570049),(1875,17114800321),(1877,9335083945472898498761),(1878,9408979014206107541697),(1879,14093884498192760496175),(1880,138003474841748),(1883,1153045214430617760),(1884,12987503193234671394841),(1885,10537312390),(1886,106390158035981836829073433),(1887,1819515276245696551),(1888,8080394567646874599564),(1889,1031445275376517253),(1891,139103322169492),(1893,1153060606586691772),(1895,1540278906014343187),(1896,1396149423549374502),(1897,2454332512987560175262018752946198),(1898,136904097628375),(1900,1396163716931960851),(1901,1144031963700273247),(1902,15302459513),(1904,9408965504507206557855),(1905,14094852773211485429791),(1906,1139548160517578940),(1907,1040449724913066167),(1912,38386900045993434027507756),(1913,123709689569425),(1914,1148557008301383839),(1916,124809335308436),(1918,1585320401457225760),(1920,3320765255821304053764),(1921,30829305680793252013326340),(1922,9076816019291618295955),(1923,10330505474288394600455),(1925,1035911483957256216),(1931,9445800424966601416864),(1933,16644636840),(1934,9076838540038265684103),(1935,1783478785128718412),(1936,1648378493358686257),(1937,9408965508355497320620),(1938,19647258425752038611853334),(1939,120959769190533),(1942,11437373172956055117849),(1943,12618144951404268347417),(1945,963883583378350217),(1947,123709890969806),(1950,103367843486942513972305945),(1952,1026906485067948060),(1953,103374594950219900188172295),(1954,1148541614467727495),(1956,1013431975908999325),(1962,139103322169477),(1963,1842007985816510510),(1964,124826276812127629019258942),(1965,114859759342613973703311405),(1966,1040457422635384996),(1967,11806353092076257017881),(1968,13909417057452846129197),(1969,1711437685778645052),(1972,1035953273653952553),(1973,1711436584253612092),(1975,38388006850631809420746777),(1976,38388006882169101775986713),(1978,126457260597391),(1979,51509674068472335439780080278497861653),(1982,1387177408666705956),(1983,14093884496543895789647),(1984,4021840609816753848364),(1985,19647184611749197334495236),(1986,1480737233094692327419541605974025),(1990,96718677692073663508422681),(1991,30829748429675369062522886),(1992,1819524072808636460),(1996,9445881510652762874046),(1998,38388006895679900658098201),(1999,125356607742073),(2002,10330568516986596392967),(2007,14020088513049668362285),(2010,8523301086194899755143),(2012,59847953106111429574983815),(2014,9408695262138332397718),(2015,1783461190794838047),(2019,114860939934234693262360653),(2020,807160482324201356930176049158),(2022,88521356869660),(2024,13909236889828251312135),(2025,14020088505352482988085),(2027,435612606965040863805064487948814198652934),(2029,12617996332615759814681),(2033,1148541613997547677),(2036,10330568523584068886553),(2037,1040449724912951432),(2038,2068961776641626276041733942878212),(2041,11363649248705133297709),(2042,123708816654469),(2043,93702598165064096694992915),(2045,115464222261428487545389103),(2046,1040449725516685447),(2051,16711688246),(2052,9445881518899636953303),(2053,9445872513899338244253),(2054,138554371514557),(2057,1873531533537984534),(2058,123709890871453),(2061,15301664809),(2070,135805055565988),(2075,10330568530181138620436),(2078,31133160660864922755940356),(2081,15435636777),(2085,125909249589285),(2092,1950091627557322772),(2097,1026943868463743017),(2098,1026943871618064480),(2102,9372054001961546399910),(2107,38386863053417298511839264),(2108,8264843959344669401113),(2120,9445872502354197463197),(2122,1148544913941913775),(2126,1130507972356915350),(2128,10330469431197724491796),(2138,1035920283473485848),(2144,1026906485068455964),(2145,15436906617),(2156,122113314269277611589206048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be428a836d0da9 0x21e050811b0942 0x156c282808f0059 0xb6050811b010e) (w 0xbcc0168e571e91 0x405405081e10572 0xb841c4801f09e6 0x39f408d82dd1dea)) (q (w 0x1c7c0ab8151001a 0x88c04580ab0c5a 0x5ac115822f042e 0x11ac23a820d009a) (w 0x13cc3148bb8803f 0x3ac0778cff1c06 0x114586800d02c2 0x93423a85ed05ba))) (q (q (w 0x22c055801f0a06 0x8ac11782170446 0x11d4106804d02d6 0x7e0268223127e) (w 0x3b82016c1c31249 0xa42f6811f1d62 0x242403f80991de6 0xb841c38ebb0c5a)) (q (w 0x8ac23a846b05ba 0x544006802d124a 0xb840a3846b070e 0x2562014c01f041a) (w 0xe444928029042e 0x254c10b891e8053 0x8bc622402d9222 0xa416e836b0002)))) (q (q (q (w 0x416e8397003e 0xa61c8801f06d6 0x1164879079123d 0x250203fc2231249) (w 0x25b41b5800117da 0x1fe03f801f05ba 0x3aec0c882030019 0x18b41028b930602)) (q (w 0xb84235838708ce 0xb8c0cb800c810f 0x76c0f0809b059a 0xa7475d83010bda) (w 0x2c47de408b8542 0x21c28182e10116 0x249400f820d0052 0x2b040ce408780fe))) (q (q (w 0x43411888f3035e 0x83422b81a5123e 0x46c128408b805a 0x26c27982bd001a) (w 0x8ac1178903035e 0x115c1ab83010116 0xb4235838708ce 0x834170807f010e)) (q (w 0x7e1c8801f0052 0xa64ad8217124d 0x1fe4a08223124d 0x24da043c36b1e81) (w 0x21c49e408b80a2 0x1fc11182dd12da 0x25b435b8391050e 0xe44143807f05ba))))) (q (q (q (q (w 0x21e1b5891280ff 0x1fe1c8807f1249 0xb8405f836f0151 0x3b92047c07f041a) (w 0xa6c279909d0d9a 0x2fc2cb8baf1af6 0x11840ab85f305ea 0x8c05e40918152)) (q (w 0x3aec1bb833d03b6 0x23c04885f305ea 0xb741c8820d08ea 0x3c6a011c07f050e) (w 0x8c3d3807f086a 0xb741438475003e 0x7e026822b1212 0x7c4e8807920c9))) (q (q (w 0xa1c16e804d045e 0x85c04390b4803f 0x7c01482dd0326 0x25b200fc391050e) (w 0x3d544d74023873a 0x36b42ce800d0166 0x3dac15640298ada 0x326c1098cca809b)) (q (w 0x1fe31b84c280f3 0x4022043c0011c51 0x1c6c057408f8e3a 0x26638e829e8123) (w 0x5a204dc6350755 0x1cec752409f8486 0x2a60748e728143 0xf2a055c3eb0785)))) (q (q (q (w 0x1cc47fd40af8e36 0x2ce257834e8163 0x25b205dc3b312d9 0xccc4b640bd8662) (w 0x33619b896c8193 0x25b206cc20712d9 0x2244b640e9865a 0x1f603e896c8113)) (q (w 0x25b2036c06d12d9 0xe6c4b6407580ea 0x3be16e896c81d7 0x25b2086c29112d9) (w 0xa5c4b6411b8532 0x51e137896c823f 0x25b20a8c27312d9 0xb6c4b640818102))) (q (q (w 0x56e1c1896c82af 0xa9a0b0c2bf12d9 0xaa413d41698552 0x65e15483bc8327) (w 0x11ea0cec2a905c9 0x1a1a0d1cc091da6 0xbb40c941af84e2 0x21da0c9c6870d06)) (q (w 0x6d65d287290dea 0x7020dfc3eb0569 0x43620e1c729119a 0x9020e4c22b15f6) (w 0x1b245b54185830a 0x298a0e6c5470ba2 0x16943da8cbd02be 0x153c45b888101f2)))))) (q (q (q (q (q (w 0x21541f5814d0b32 0x287446a87c70fd6 0x17441fd414d9196 0x11bc40f8a630652) (w 0x40407c87b30f6a 0x8bc1f5804d1082 0x44a0afcf8d05f6 0xc0c20841d998e6)) (q (w 0x7861bd837f068e 0x232c50e8f6b079d 0x234c53f86510a36 0x108c29081e483ef) (w 0x3abc7488f3d1f8e 0x1cc43038f9d1cc2 0x3ebc0f041e59dc6 0x78639884331cfe))) (q (q (w 0x3c0a101c6bd13b9 0x81e01d84ab00be 0x4040ba801506c5 0x8260a3816082eb) (w 0x39d446a801520b1 0x3fc1f487290062 0x2c62018c223002b 0x331c1dc420d8e42)) (q (w 0x84e2b685f9157e 0x7ce2f4849f03e5 0x3df41b0801904d1 0x20043dd83e50686) (w 0x6b41b4800c8483 0xd4c2df8cf2849b 0x16840068b250cea 0x126c2498b271dce)))) (q (q (q (w 0x9462b68cc70e4a 0x13cc58485f70771 0x9be1dd81f907aa 0xe8468c85e50331) (w 0x10c460b41998776 0x20403a800c84e7 0x12fc08d833a84eb 0x19cc0a88b7a84f3)) (q (w 0x12f401f8b2482a3 0x9f6251898284f7 0xc4a126c2510499 0x29240f042518946) (w 0x232c4648837143a 0x45c12641e191aa 0x64a126c56d198e 0x33c458542918e16))) (q (q (w 0x15b469c42979b2e 0xfc0218b248533 0x34342048fd6807f 0xaac1bc8479186e) (w 0x20dc42a842f0682 0xf941e040438f8e 0x164c28f85908537 0xa7e08f8dc4853b)) (q (w 0x3012036c06d1895 0x1602150c4370dbe 0x19fa148c4990522 0x2db452042a58c0e) (w 0x3ab40508bdd0c5e 0x11645ee83d68143 0xa9e050856d0e76 0x1d94286840306b9))))) (q (q (q (q (w 0x1cec1a588c11482 0x19604880648553 0xb32048c5df1321 0x123c3a186e9017a) (w 0x2e9a05ec7890f16 0x13cc37482cd028e 0x1e247cc878b0e86 0x48c56b42ad8ce6)) (q (w 0x1f400642b586a6 0x14c6f5407180e2 0x10c409681a280a7 0x9a440188b280fb) (w 0xaf657c8d108573 0x67a03ec21700f9 0xd1c407419f8572 0x1fb43dd818b0e6a))) (q (q (w 0x1bba0c5c329103e 0x3e0405542b9824a 0x9a40da42bf8536 0x1d2c7df8f811006) (w 0x232c50e87c7056e 0x6d639488d510aa 0x95c39a819f1ef9 0x33b415f8101036a)) (q (w 0xbec120881f0652 0x234c53f880508f6 0x28743e3822f056e 0x1ca446a88551196) (w 0x191c736419f87d6 0x23543e38855056e 0xedc09f88cb143a 0xd044648a13106e)))) (q (q (q (w 0x1f1c2f78df50032 0x13ca09fc72911aa 0x22468c809b158a 0x5643ec409b8976) (w 0x235441b8105082a 0x99400180190e52 0x12b44398f028007 0x28fc304813b0882)) (q (w 0x3fdc3da41059426 0x3e47f6413b9012 0x906123883e836b 0x31ba134c1b31241) (w 0x9a44d042c787ca 0xc8c1f78ad484d3 0x20dc1f580f2859b 0x3ce21784290f8e))) (q (q (w 0xaaa0a6c3210299 0x10546fa42ab87d6 0xb761f98c8485b7 0xd0468682bd1ad9) (w 0x18c7c242bd845e 0x249403e895880c7 0xb6e16d85ee85c7 0x1f6a124c56d0491)) (q (w 0x1e1409281b901ea 0x13cc249871d1632 0x137a0dcc3bb011e 0xb3c556800d00ea) (w 0x6b42c083691586 0xb9627984930ada 0x6e403e863912b1 0x235442a822f1326))))))) (q (q (q (q (q (q (w 0x9bc49c41b98e52 0x263403e83b512a6 0x21543e389250372 0x9243d6872911aa) (w 0x23c17289a50e4e 0x32141dd82490f5a 0x24fa03ec72705ba 0xcd471581b99586)) (q (w 0x2494137c9eb2186 0x1eb404782e501d6 0x321412483bb0e4e 0x7da03ec9cf00fa) (w 0x29fc1f88cef0baa 0xf7415e408f91a6 0x7de117830b1b9a 0x3214051840700f9))) (q (q (w 0x23e114808e857b 0x35940788adb0335 0x66e339873b17ba 0x20dc51e81251485) (w 0x1ca4213856d11aa 0x28bc0cd87ad055a 0x1c9c4c98edd0ce6 0xaf463d856d0e3a)) (q (w 0x1963ca80648337 0x7c464b843b0d0d 0x171c0788d64855b 0x15b438e82ad0e82) (w 0x28c40dc42ad8ce6 0x66c03289eb055a 0x24943398a2f1326 0x31ec76e81510286)))) (q (q (q (w 0x320cdcab3057a 0x7cc0a884f31cf6 0x66c7a28b151dba 0xaf463d856d0b16) (w 0x3ef42638ace8337 0x47c38e8b270b4e 0x1e0c1a98e8a8373 0x6e444986a5001a)) (q (w 0x3b740a88673164e 0x15b438e819b023e 0x26e20cdc2bd18f6 0x6e64c4894f04b6) (w 0x340f9c11b1e39 0x7c43a08d650546 0x9c43398a2f0d0e 0x31ec0cd8edd02a2))) (q (q (w 0x66e2b6871d057a 0x6645568acd19e5 0x2f5a0ccc3bb0742 0x3c1465a425b985a) (w 0x36b40b48186855b 0x5a60cd856d0e3a 0x303a079c0f30555 0x5a60cd816918f6)) (q (w 0x66c607824913d5 0x66e607819a830f 0x2494124c335127d 0x1c740cd859d0332) (w 0x61c0b4814f0ada 0x19d4156414f939e 0x6641a683510546 0x36b42ce8aad022e))))) (q (q (q (q (w 0x15b438e8c7b035a 0x53c0c387490336 0x53c051819a829f 0x5a605083d6829f) (w 0x17d42c0849f1db9 0x24a408a8240830f 0xf6c43d890d0b92 0x29fc23d821d0c96)) (q (w 0x1ca446a88d310aa 0x27cc4d48431043e 0x1dac4c9818713a6 0x13cc31285ff0ada) (w 0x133c0a786350c5e 0x17d43ca81688337 0x24a20b4c56d0e76 0x13cc0cd816905b2))) (q (q (w 0x5a60a786350c5e 0x235441b888d12b1 0x53c31c89a50e52 0x5a60b489930337) (w 0x19405086750551 0x15b438e85f50f2a 0x18bc279816913d6 0xa9a032c14f0c6a)) (q (w 0xad471940a18f2a 0x359c0ae8ebb164e 0x3ac03e811f0b06 0x15b42fa80a102fe) (w 0x18d431784f30c4a 0x7c464b40a1829e 0x19405089ea82bb 0x3d40ae8edc80cb)))) (q (q (q (w 0x17d40968d7d02e6 0x53c31a862f09e6 0x189401689590143 0x26940a784cf0c72) (w 0x17d408c8993124a 0x18d431784f30752 0x3bc03289eb029e 0x71c16d406580ca)) (q (w 0x235404788370f8e 0x1944c989cf0e52 0x26940a786250c72 0x24920aec9930336) (w 0x36a0b4c15d05b2 0x33404e824b00a6 0x25644848541025a 0x2562029cd250c9e))) (q (q (w 0x13cc31c80530432 0x29fc0ae86350c5e 0x17fc4c9872911a6 0x295c49f8169029e) (w 0xd0439488d50f8e 0x273c03281691326 0x2492029c14f0c4a 0x51c3df406581d6)) (q (w 0x425433981f10d0e 0x15b403e809d9dba 0x14c26786350c5e 0x14c05c814f0c4a) (w 0x15b45528d9880a7 0x36e17189a4819b 0x264c39488d510aa 0x14c066863901de)))))) (q (q (q (q (q (w 0x53c31a862f09e6 0x51c02980d8828f 0x374c48d40538d82 0x61c4dc41479252) (w 0x18d431784f30ada 0x51c04d8053029e 0x53c31a862f09e6 0x412c6fa414780a6)) (q (w 0x3b744c981f10ce6 0x18bc31a899b00ca 0x189403e814700a6 0x26c4924065829e) (w 0x53c312807d00ca 0x194029807a80cb 0x1f602989b480cb 0x249403e804917d9))) (q (q (w 0xb3c1e8406580ca 0x160405f834d155a 0x374c2498d9906d2 0x33448d809b835a) (w 0x18942b6871d00ca 0x53c31a862f09e6 0x2840dc406580a6 0x15b4642809d1312)) (q (w 0x338c31c862f0c6a 0x266c029814f0ed6 0xd9a04ec06500a6 0x20428385830772) (w 0x328c27184dd0096 0x12e249856d0976 0x13cc04e8dd304de 0x5ac0a786350c5e)))) (q (q (q (w 0xff40c9408180ca 0x1945f6826f0ce6 0x18bc27984931ba6 0x20403e814f0c6a) (w 0xf4203ec05300f6 0x66458483b90ab2 0x24ac47b84930bee 0x894116821919c6)) (q (w 0x13cc31c871d0ed6 0x3d72040c6350c5e 0x18bc6428edd04e2 0x194040807d0c6a) (w 0x26c607814f00a6 0x1c74032808100fa 0x18bc27986250ada 0x273c029814f0c6a))) (q (q (w 0x762029c14f0c4a 0x7fa032cc9d03ba 0x1f1c57c407d8686 0xbe40c7408190aa) (w 0x1b843ba8bf311e2 0x29c204dc4330c16 0x27630585430dba 0x2dba050c3e70225)) (q (w 0x26c44a864f1eae 0x6342ed860b0a86 0xf74089409b8866 0x11ec23e81a707ce) (w 0x23c4477885514fe 0x2ec2089c60315b2 0x3bf4538889b0d22 0xf5a0a3c433045e))))) (q (q (q (q (w 0x2e8439d84512016 0x3b542b6874913da 0x13dc0a3809a829f 0x10cc117809d0226) (w 0x28204dc34119ca 0xdc03e8aa10182 0x2564348852d0ac6 0x12f451686bf09ca)) (q (w 0x339404d89b51ba6 0x264c11783410866 0x19144f08925029e 0x15b400081a50e92) (w 0x3d476a85ff1bae 0x1c5c01f85c9156e 0xfe4f482970046 0x2a203ec3e90195))) (q (q (w 0x38ac04dc4f30cea 0x48c14c8d931ba6 0x2762b6836706e2 0x15b455b8d670176) (w 0xfc4f480010e2e 0x4b4351403f8b92 0x2a601189928143 0xb41f5827312b1)) (q (w 0x45407a80a90c8a 0x1ea4609402d956e 0x191401686390183 0xb649f8ed508ea) (w 0x1cb424984510f51 0x175401640cb8e2e 0x282016c9eb0b92 0xfc01640a18682)))) (q (q (q (w 0x18dc70b402d93d2 0x44e1ec89e8807f 0x1ae44da8e2b2035 0xb6089802d0b92) (w 0x304a089c1671399 0x53e016814783ae 0xfac49281fd12b1 0x189431389ed0bfe)) (q (w 0x3b5455b80f5139e 0x17240a78e1b13d6 0x124c04d414f805a 0x48c14c8d931c56) (w 0x2adc6b3837106ce 0x1c5c000856d1a9e 0x53e0a7809b8b92 0x188c30e81f12035))) (q (q (w 0x44f08ed51a9e 0x17240a780bb139e 0x2692016c9e9005a 0x34a0a7c02d1806) (w 0x302069cf7517f6 0x1e7c4ac40c18ed6 0x57601f89eb1326 0x5740b3d01b13c1)) (q (w 0x353c76a80010732 0x53c06089250b92 0x53c06080cf139e 0x124c358899a8183) (w 0x18d40f884f31342 0x268c76a8d4f0c5e 0x53e00085c91356 0xb40a78e4713d9)))))))) (q (q (q (q (q (q (q (w 0x3b9c04e40c18182 0x15b455b85811ace 0x3b0c006409d8e4a 0x3044f4414f9d76) (w 0x19cc449814e8183 0x36dc0a8800c829f 0x36da0aec56d0e42 0x188c1d241698e42)) (q (w 0x33c4f4417f8c3a 0x63601689a5030f 0x353a04dc09b13d1 0x19b453e84f30a0a) (w 0x1e8c04d824f1d6e 0x26e06085c913d2 0x268c76a817f00d1 0xb40c6809b0002))) (q (q (w 0x1a62e480c113d2 0x269204dc0bb13d1 0x1a44f483b1005a 0x1a657e8dcc805b) (w 0x3061f283f51019 0x2294325823d0ca1 0x1fa43f58a1d10a6 0x49c031418d8fc6)) (q (w 0x11f40b9817905fa 0x48445288550fd6 0x10e43068ddb07ce 0xe8a01bc22f006e) (w 0x1c941c28cc70fe6 0x2aec6e640638ada 0x139a090c3f701fe 0x2f7406241278cb6)))) (q (q (q (w 0x3162b68d931aa2 0xc6a0c7c0f51639 0xb1c29341938c1a 0x264c2198a188337) (w 0x1c5c0628023024a 0x31435889d8818b 0x27a4016803712b2 0x27b44d28309045e)) (q (w 0xde4f4818707b2 0xfac11780230119 0xdc4f689eb134a 0x24940c389e9005a) (w 0xdc63f89e8806f 0x2ca408e827c811b 0x3b546d88087001a 0x2844ac863900ae))) (q (q (w 0x26944c9822f07d6 0x191438b80cf0046 0x854325408793d6 0x2c740b9889d024a) (w 0x245bf8f22818b 0x35411b80c901d2 0x49418b890901a6 0x364c6bc8f750a6a)) (q (w 0x9422880071422 0x337465a8ae10042 0x31407a85851b32 0x15b411783eb031a) (w 0x27ac04380cf134a 0x191438b802d011a 0x27a400080370132 0x1fc0064007924a))))) (q (q (q (q (w 0x860008d2e8013 0x1a012c00102cd 0x1e4da89e90042 0xde003814713d1) (w 0x1a41d6816d2025 0xd0439881bf0866 0x37b44ac406987d6 0x264c4728c6d10aa)) (q (w 0x26941f5806916d2 0x24944e789ed019e 0xdc0d5856d13d6 0x1e4f4802d000e) (w 0xde3118f3702fd 0x27a40008d2f000d 0xdd4039819c800f 0x21e222819280d3))) (q (q (w 0x27a4010809b000d 0x2361f48e88800f 0x26649f8b5312b1 0x3aac679852d018d) (w 0x126471588fb17ba 0x21a04dc56d18aa 0x13944ac81250a82 0x12f403a8a2d164a)) (q (w 0x4a41f4893f052e 0x27a438b856d0612 0x8bc0df89eb06ea 0xb400384cf0216) (w 0x2a449289cf13da 0x21e00380a313d2 0x31652b8a7507c5 0x2b0c06380cb0b01)))) (q (q (q (w 0x33c5398da90332 0x25a063c56d0776 0x48400787cf0186 0x3204092800d02b2) (w 0x239458c805715d2 0x18e41ea8aa30656 0x2564413884f0f8e 0xac41a28a57018a)) (q (w 0x24fc1a080a101fe 0xfac01180c71326 0x24944e789eb045e 0x36a453980cf134a) (w 0x1c38b802d010e 0x35e4149405793d2 0x1a043cac31d76 0x21c7434097871e))) (q (q (w 0x672043ce2b0932 0x1ea2062c47506ea 0x191438b872d0136 0xa5c04c409b88ea) (w 0x1c2b68cc707f2 0x2564031893e8133 0x2644f58b77110e 0x26c4ec8263000e)) (q (w 0x15c0628993124a 0x27b404b89e9000e 0x26605189ce812f 0x321a04bc097000e) (w 0x5c432687cf00ba 0xc9c0f481eb0856 0xac457481bd07da 0x1fa45518a7f109e)))))) (q (q (q (q (q (w 0x209c58e893f12b2 0x329407a887b13d6 0x1cb43c88e87010e 0x11d40ce822f0e2e) (w 0x24940d58025071e 0x1c0168057012e 0x1c024802d93d2 0x276435980ba800f)) (q (w 0xb400383d900af 0x3c4738400793d2 0x1e2c3748400805b 0x1c6c3cd824f017a) (w 0x191c0378f1e810f 0x3854526828080df 0x97c3028f1f09d6 0x2c0a04bc4ab045e))) (q (q (w 0x3f8a04dc22f07d2 0x47c35240bd9cae 0x296c4fb40c58ce6 0x1f8c3f08ac71426) (w 0x2047c88f58818f 0x385448288a51136 0x181c06381790ef2 0x4ac09980ff045e)) (q (w 0xbbc1784081912e 0x2e8c76085970e8a 0x3e4076818a818f 0xc4417e8ac7143a) (w 0x10cc6248033105e 0xfac1a081351c26 0x20443a840338e62 0x3e0a065c73116d2)))) (q (q (q (w 0x1b3c05240d3885a 0x2a0c04640a58d9a 0x1cdc78040d58452 0x330c6d085470206) (w 0xfa404680d500fa 0x4dc21986070452 0x1dd206ac871027a 0x1ce452485a51d7e)) (q (w 0x99c13280fb0072 0x41dc0718cc3109a 0xfa404680ad00fa 0xe621983410452) (w 0x11fa056c5f91121 0x38e1f58e41064a 0xd6a07dc2110515 0x4d444b410384aa))) (q (q (w 0x269406a88e0823b 0x39480340d58762 0x2ed407f8081134a 0x181c00089e1124a) (w 0x2064f480071386 0x24fc04082251249 0x2064e789ed136a 0x1c4e180d513d1)) (q (w 0x273c4da893f13da 0x29cc4f440818102 0x1c4e140818102 0x48605d892481ab) (w 0x3544f58d2f1452 0x264c4f480010102 0x19c1a287b68253 0x27a4011822501fe))))) (q (q (q (q (w 0x20409489eb124a 0x24fc4f48129073e 0xf32040c9cf136a 0x38944ec412984c2) (w 0x1f401c825d01ea 0x27b44c983e904d6 0x2042678bd50216 0x8a4085403981aa)) (q (w 0x204267803900fb 0x27a453989ea8073 0x8c4f440398072 0x2a0409980d2826f) (w 0x3f404d83bf16e2 0x4dc09489ed0c0e 0x249204dc38f07d2 0x27a404d80d3873e))) (q (q (w 0x1c645cf872c8137 0x246204dc9e90136 0x8941148399073e 0x2044f480390136) (w 0x28a44c9403981aa 0x3f609089e88137 0x1244ec41298136 0x278449281378d66)) (q (w 0xe4040809b0252 0x26e4f4800101aa 0xb54008860509f5 0x192c6b48ae90186) (w 0x22745518a3702f2 0xd14413884f0fc6 0xfdc26780ff071e 0x2044f480d30baa)))) (q (q (q (w 0x1f404d803901aa 0x273c49f8081099e 0x264c03989a48023 0x26ca01cc01113d6) (w 0x28543f48d4918a2 0x4d46e688231052 0x262435c899080fb 0x406a80ff00fa)) (q (w 0xe407383f713d2 0x22c44d2403993d2 0xe64f487f70072 0x270c4da811d1325) (w 0x27a4000800713c2 0x34bc01140398072 0xe64f480010072 0x27a203ecd2f0175))) (q (q (w 0x403e40818042 0xe601c892513d2 0x444f48e3b13d5 0xe3c01c407d8072) (w 0x173c11181208137 0x444c98da913da 0x8c4f4809b00fa 0xb240ce40c393d2)) (q (w 0x444f4800102ce 0x30c04d84750072 0x743e4812281a7 0x139c74084f30a6e) (w 0x194c32f85e91c3e 0x126471a81411cae 0x3ec4ac901b1876 0x27841fb874913da))))))) (q (q (q (q (q (q (w 0x270c1cf8da90002 0x1f404d80c301a6 0x444f480070072 0x1ae40674011927e) (w 0x2784085801d934a 0x1f64f480398002 0x26e3b480e902c1 0x139c2c0870b19ad)) (q (w 0x150414940c38932 0x3a0407a8ebb13f6 0x35d414840cf8932 0x2a2407a8d2081a7) (w 0x29a404283db0bfe 0x75409a89ed1742 0x8bc4f5800113c2 0x444f585f90152))) (q (q (w 0x1c4e1807d139e 0x34c80d408593d2 0x278435c89b501ab 0x444f585f90002) (w 0x26d2042c08513d2 0xe7c4c987c5026e 0x4546908ba10176 0x27ac2fc8085124a)) (q (w 0x403e89e1139e 0x1c4f489c30022 0x37c0e782c080fb 0x1a04122809a810b) (w 0x19b48058c990ac2 0x1bf43808a5d1d6e 0x424439681cf021a 0x17cc45e80851972)))) (q (q (q (w 0x187c75d8cf10f3a 0x1a46188992810b 0x27a44f58011010a 0x2492034c16b00fa) (w 0x1a44f5861f022a 0x1a600889e900fa 0x3cf40ba84d52079 0x181c3478341026a)) (q (w 0x133425c8ac280fb 0x43c13a80c309c6 0x5da042c0010932 0x2934107409b8f96) (w 0x3946b984a9104a 0x2032061c341026a 0x3e43da8097039a 0x35cc1c084f50202))) (q (q (w 0xfac1a0813518c2 0x2ed407380a9045e 0x27a400089e100d2 0x25e4da80071386) (w 0x97c04b80c30151 0x2ed44da80e7045e 0x27a400089e100d2 0x25e4e780071386)) (q (w 0x1744157818d0135 0x7ec1f584b1207a 0x13c411409b845e 0x22e47f9828d0dca) (w 0x3c7c40a8aa90f6a 0x157a027c66f0682 0x3f4c7f988e5106e 0xd042e886c51abe))))) (q (q (q (q (w 0x13c395846e8187 0x145c04d80c309d6 0x10bc0fc8b0909e6 0x256407a810101f2) (w 0x2bbc4f681fb09ea 0x75409a80a118c2 0x264c4ec83eb045e 0x133c01180850216)) (q (w 0x27844e189cf012e 0x444f48001000e 0xae2027c0690e92 0x33c382846b03a2) (w 0x17dc5a3819d1d02 0x424c80d30b92 0x27b480d871302d6 0x17fc304860712b2))) (q (q (w 0x44f087490022 0x27a413f80071386 0x133c085822f00d2 0x63c44e40858102) (w 0x17242fb864b1d02 0x21480d874901a6 0x133c08583eb045e 0x13c4f089cf0102)) (q (w 0x1a400889e90002 0x469780fd009f 0x12402b408193d2 0x13c4f089250102) (w 0x2782027c9e90002 0x764da8001003a 0x1ac307822b0065 0x4d41f58f6f1ee2)))) (q (q (q (w 0x24940d280270067 0x270c054801d0176 0x27a4008804f000e 0x27a40008d2f00d2) (w 0x249401989ec803b 0x8c05d8da91326 0x354267810b034a 0x17b44f089c3003a)) (q (w 0x27a40008007009e 0x390a003c0690022 0x181c509817d0d2e 0x7605888808023) (w 0x28ea011ce59000d 0x9e07a89eb0ada 0x267434488f5138d 0x3fc013403381ea))) (q (q (w 0x19cc6628bde804f 0x9c49189211252 0xd8407a80330ada 0xd0439488d50f8e) (w 0x92c0524027800e 0x1c4407881df03b6 0x1c8433986850eae 0x104c2fc8ec30046)) (q (w 0x1eac07a8375127e 0x15b400387270f4a 0x144c0ae403381fe 0xcc76e404f807e) (w 0xd844928007099e 0x1f1c5a8825d0682 0xce003872911aa 0x1c0411c811b016d)))))) (q (q (q (q (q (w 0x33c455f8951001a 0x1a243f381510ce6 0x26f44e489c10396 0x1eac3d28033123a) (w 0xd8407a84cf0e4e 0xd0439488d50f8e 0x19cc6624033800e 0x7c44e1856d0046)) (q (w 0x2874425893f106a 0xd041b080f51196 0x2d4412e89251462 0x1c39488d50f8e) (w 0x133c76e8033004e 0xeb44f54023800e 0xec7e88cc90aca 0x3cb41be82ff1e06))) (q (q (w 0x19dc0118051026a 0x232450988371196 0xd8407c8b510032 0xd0439488d50f8e) (w 0x1c2678edd000e 0xfc6384023924a 0x270c0a886730d0e 0xd8c12e8c8512b2)) (q (w 0x23543e38341099e 0x9e00387e70e52 0x24fc64b8fcd009d 0x27844e18e6312b2) (w 0xf6c01380ff01ea 0x27ac013c0070fce 0x232405381a88067 0x3c5a01dc0070e52)))) (q (q (q (w 0x2d6428786d9084e 0x1c8401686850d0e 0x19cc7e68f8f0ada 0x256449f89c3134a) (w 0x3c1c1b1825d190a 0x20dc1a08375099e 0x28c401d87e70fd6 0x8d47b088d50f8e)) (q (w 0x1c39488c90e62 0x16b45f8867c809f 0x22fc0ed86fb0b92 0x15b4390802d10b6) (w 0x3f3440682c51032 0x256449f89c30ce6 0x13c07a80f9190a 0x1cc41f287a5046a))) (q (q (w 0xcc0138a311ec2 0x1c9c4f687e70076 0x232c1a08375099e 0x232452488d50f8e) (w 0x1c39488d314fe 0x1c2678edd07b6 0x3e3c12d4027939e 0x1aec013402d901a)) (q (w 0x8e0118925000e 0x215423d843313d9 0x9e003872911aa 0x2d945ab8c5f02a5) (w 0x235441b88550866 0x1c39488c91492 0xf9c1ee89ed045e 0x24944e7822f004e))))) (q (q (q (q (w 0x8e00386b50046 0x264c013c0b91349 0x53a01dc0230067 0x270c65681b106a6) (w 0x14d44f58959127e 0x548368bc30632 0x31414f81c103ea 0x264c391811f0ce6)) (q (w 0xec1178c851dba 0x1ca446588c9143a 0x27b40038023099e 0x1a00ac925139e) (w 0x1b0400a40238d82 0x3b40cd4015800e 0x361c6648647045e 0x3c0c0828207095a))) (q (q (w 0xdf408080f905fe 0xd040d481351e5a 0xba201dca13000e 0x57c07c813300de) (w 0xbec02683cf078a 0xfac7c682b7033e 0x9dc05c89a50656 0x1fac42a876b1a5a)) (q (w 0x232c50e88d50f8e 0x270c39488d314fe 0x1c4f5801500a6 0x8bc013404d9326) (w 0x287401d8993009a 0x232441b87eb0f8e 0x1ca44f588d51196 0x14c3b589c300a2)))) (q (q (q (w 0x279200ac007002a 0x22c4a14027838a 0x1c36080148077 0x24944e780070d6a) (w 0xae7fa802a802b 0x15bc3df80c90411 0x1b9c799800b04da 0x31414f80af212a)) (q (w 0x47c38d867302a2 0x13616183608017 0x13e03985df1325 0x220a018c031000d) (w 0x5470880db024a 0x20dc42a89e10e42 0x27b439488d5134a 0x256202bc00700a6))) (q (q (w 0x33c427c406998da 0x15c4c9856d1eaa 0x2694018893f13c2 0x13e00a89eb009e) (w 0x28c402bc0b91325 0x1c39488d50f8e 0x6440b4800c80d7 0x1bec21382050aca)) (q (w 0x31743388b59024a 0x3e3c313800f00be 0x8d44ac802d1032 0x27841a08d951e0e) (w 0x1fac41b88c91196 0x27b439488d50f8e 0x1f1c14d800700a6 0x24fc127873111aa))))))))) (q (q (q (q (q (q (q (q (w 0x1ca402b8f6100d6 0xb6003805313da 0x20b458a802b18e1 0xb407a856d0bda) (w 0x15c6ca89590c4e 0x133c035893f049e 0x1ca446a883713c2 0xae003805313da)) (q (w 0xebc6f680691325 0x13c01589a507d6 0x1ca446a8855002a 0x8c003805313da) (w 0x1c0d480328047 0x152426b402b88ea 0x3bc43fe84fd0466 0x21c4f683c9087a))) (q (q (w 0x361c2ff81e701da 0x3c0c2ca8cc900b2 0x2f5c21382ff040e 0x19141a081351e5a) (w 0x20dc02889eb13c2 0x287446a87c70fd6 0x21944648a131196 0x11d4003872911a6)) (q (w 0x3fc49f80f90202 0x3b72015c0570056 0x1b0c12e802d9a7a 0x278426780ab06ca) (w 0x1ca446588d50f8e 0x1c02889eb07d6 0x8ec1b9802c8067 0x133c6fa80db04ba)))) (q (q (q (w 0x1ca446a885513c2 0x24fc2f6805113d6 0x269401980f50062 0x8c4e180070056) (w 0xe1c264402d802a 0x276419f809f053e 0x72436380ed1212 0x109c280886f1f22)) (q (w 0x35c7b187a712b2 0x1dac3988d5d0ee6 0x21544f086450e4e 0x232c50e88d50f8e) (w 0xfac39488c91426 0x24fc2f6805113d6 0x1c4e189a50062 0x2bec3498054809f))) (q (q (w 0x2bc484802f0456 0x21544ec86730016 0x1ca446a87c70fd6 0x270c02889eb07d6) (w 0x27b435d811f000e 0x3e40168993009e 0xac4d280330202 0x270c00a89e1099e)) (q (w 0x1c36080070046 0x2e49280070d6a 0x564c580531331 0x8e4f380531381) (w 0xae3138d1502b9 0xb645d8cdf0c7d 0x2632019c6bb1f01 0x1ca44658a1d0382))))) (q (q (q (q (w 0x14c4af404f800e 0x14c4ce405792a2 0x14c4ea405f9356 0xd047bb4069937a) (w 0xd046868d1080d7 0xfd40aa804c80df 0xf9c1868e00809b 0x2794089893c8103)) (q (w 0x27246cb8944810b 0x10cc0a98b64810f 0x277c02989be8117 0x26e670864a812f) (w 0x27e4e1805313d9 0x3faa050c0a31369 0x29625d8b2104ea 0x178c69b8b8f1d55))) (q (q (w 0x29fc71585c90bf2 0x26cc003872911a6 0x1cc04840a78016 0x1c05390c280e7) (w 0x268c03989cd0123 0x244042407393ca 0x1ce4f280730062 0x13ca042c09b02e5)) (q (w 0x31ec31b86310096 0x246005810a8097 0x31ec09285ff0109 0x24411789b51946) (w 0x29fc46a87eb0016 0x1cc003872911a6 0x21604c89b480e7 0x1ce4e1800b00e6)))) (q (q (q (w 0x26e6bb86e701a1 0x1ca053c1f90179 0x24aa039c0071bde 0x24c41fc809d1d72) (w 0x11ec1ee806e813b 0x1be2198e110102 0x1bc0fb80f5010d 0x20dc42a83b50616)) (q (w 0x1ca446a87c70fd6 0x1c029858b045e 0x34663898e80df 0x17e40b18cf11c56) (w 0x1abc4da856d013a 0x1ca44698a7f0062 0x244005806f000e 0x84c4a2408780e6))) (q (q (w 0x21c4dd80150062 0x2c2c5805300de 0x1be048800700e6 0x1be03788a3000d) (w 0x34341f383dd00d5 0x10a403540738682 0x2b5423d8b5105a2 0x1fac42a81f700e6)) (q (w 0xd04686822f0f8e 0x1c39488d5106e 0x26bc6f189ca80d7 0x2c037808480e7) (w 0x1be4f580071146 0x161a042c29b0309 0x292450982df1d3a 0x70c04840878c0e)))))) (q (q (q (q (q (w 0x26ea04ec00700de 0x24da054c9ad00a6 0x270a029c94500a6 0x2c05480230096) (w 0x15e003809d00ae 0xc2c3ed81b502ed 0x864096887918d6 0x235441b87eb00ae)) (q (w 0x15e00383410e52 0x17c02b80b90029 0xbaa02bc007013a 0x11d4003872706ea) (w 0x5405289c280bf 0x8c054805700be 0x5604e80070016 0xc2c21480f900a9))) (q (q (w 0x3e341f587eb0352 0x232c50e822f056e 0x1ca446a88550f8e 0x9d40b04023800e) (w 0x257c4cc811f070a 0x9240034057928a 0x26c310405f80de 0x15c02f8b0912b2)) (q (w 0x3d412e89b513c2 0x8c12b829b1efa 0x109c17d8035063e 0x8bc7c68805056e) (w 0x1f1c50e809107d6 0x1ca446a88cb10aa 0xcd4005809d002a 0x1a00ac00700de)))) (q (q (q (w 0x1abc04b40238382 0x8c357819e80af 0x2874037809100d6 0x1c00a87291196) (w 0x3042e580d6802b 0x40452687b509d6 0x27f47e3807d010a 0x181c0e180350d1e)) (q (w 0x1cc41528f7f1d5e 0x287446a87c70fd6 0x23245248a131196 0x1c39488d314fe) (w 0x17e2e88ae4806b 0x1ccc434868f0311 0x1ae50986010ace 0x287446a87c70099))) (q (q (w 0x28cc0ba404d9196 0x254c02589bc80fb 0x1784279404b939a 0xc146ff8a391662) (w 0x4ac3da40858bda 0x26e3d38164812f 0x2a404ec0a31385 0x1c00a80690016)) (q (w 0x163c09984b2814b 0x13a430785670e12 0x212057c5d90157 0x21bc1ca40858476) (w 0x284c4aa80b78ee6 0x14047b787311192 0x1ca44658a1d1ec6 0x2e600383eb01ae))))) (q (q (q (q (w 0x2e404280b71275 0x1cc44648a131be6 0x28747b185010b92 0xfac06b87291196) (w 0x26d405bc0f5000e 0x218444a80ae8173 0x2e416b804d1032 0x29240588a130f8e)) (q (w 0x140446a88551192 0x1ca44658a1d1ec6 0xc400383eb01ae 0xadc02a40af939e) (w 0x21541f582170e96 0x287446a87c70fd6 0x40400387291196 0x2144ac405581f2))) (q (q (w 0x3fc02a89b5127e 0x29c4ac405581ea 0xc405cc93f13da 0x15481b89b50177) (w 0x1c39488d50fd6 0x5404880af139e 0x1a057c00b00de 0x430205ec68d1d3e)) (q (w 0x1c6f980bd010a 0x3e4205ec0f50b92 0x1c244fe816d056e 0x3fc065886f0c1e) (w 0x284c46a87c710aa 0x140446480b31492 0x1ca44658a1d1ec6 0x2ce00383eb01ae)))) (q (q (q (w 0xb5c02686af1f01 0x235452482a10f8e 0x28747b185011192 0xfac06b87291196) (w 0x26d2059c0b3000e 0x1abc20d40b98172 0x1fac02a90370172 0x273c003872911aa)) (q (w 0x5400580af0166 0x1a2202ac06f0122 0x3d40518951010a 0x184c30c80ca815f) (w 0x213c66180b3943a 0xfac10b8ded0872 0x13ca05cc73101fe 0x8ec0638ff515d6))) (q (q (w 0x189c63887211b56 0x26b44d9894f126a 0x30607a800b015e 0x1c06080b9013d) (w 0x11d400a806f0e92 0x30607f80550122 0x24402a80b9015d 0x3782057c06f002a)) (q (w 0x24d4313823b0bda 0x2bc061c9ad129e 0x1c393876b0172 0x11d400a806f0e92) (w 0x2c02a80ff0122 0x17b46f98056815f 0x30405780a900a6 0x3d402a80070016))))))) (q (q (q (q (q (q (w 0x1abc025405381fe 0x26f403480730172 0x1c0058053135e 0x154048801500de) (w 0x7f4059884e8097 0x26a029c3eb1bda 0x28c49b89510476 0x1dac23a87490e4e)) (q (w 0x1c39380530186 0xc43b584750e92 0x12c0058055002a 0x2632029c06f0122) (w 0x37b42f7895300c6 0x235449c88550f8e 0x26bc4de87290062 0x54003800b00a6))) (q (q (w 0x154037809107d6 0x5602a80a50096 0x5404e8c0f000d 0xc403189388097) (w 0x13c01189bd12a6 0x21541f58ded01e6 0x1ca44658a1d11aa 0x1a011c10b000e)) (q (w 0x2c011404f8d7a 0x8e037804b002a 0x28744d781c10215 0x8c00387291196) (w 0x8e037800b0096 0xafa00ec3eb0039 0x23543e388cb009a 0x12c05e80b68097)))) (q (q (q (w 0x346c05880310a02 0x13c08583eb16d2 0x287446a88550e62 0x1ca44648a491196) (w 0x18fa018c0070c8a 0xb7c2d288bf0962 0x3f6c54a88171032 0x28cc2b4843f088e)) (q (w 0x3cbc3c6861700fa 0x1fac3988031025e 0x292450988d50f8e 0xc600387291192) (w 0x21547d2804d0039 0x292446a87c70fd6 0x7600387291192 0x5401180311369))) (q (q (w 0x42a018c00b00de 0x215c055401d803a 0x21c7e3802d14ce 0x3abc7488607006a) (w 0x284c4658a1d0e62 0x234c53f88c91492 0x744e780070e52 0x1bc00580230062)) (q (w 0x1c04f801d802a 0xb605d810a8047 0x42c49f8005206d 0x23543f58fe913b2) (w 0x13c01680070e52 0x8c00a800b136a 0xc8c0a64005803a 0x11d44e7832b045e))))) (q (q (q (q (w 0x215400a806f0e92 0x1c011872911aa 0x2494005810b000a 0x18dc03f81d2800b) (w 0x178c5ee849b19e6 0x2e2b68ab70b0a 0x1ca200acedd000d 0x2644e1401d875e)) (q (w 0x187401b4015802a 0x273c00281510286 0x564f089c3002a 0x8e00280eb1325) (w 0x3b7200ec01d000d 0x1c9c23a87a702ca 0x1411f80070ed6 0xc635d810a805b))) (q (q (w 0x27ac4538959005a 0x544e7805113b2 0x1a016c0070046 0xd64c980051f3e) (w 0x6ec07180950b49 0x24240c1822701c2 0x3ee4551884f040a 0x12fc4148ac70efe)) (q (w 0x3734017811b04f2 0xfac07a8b1102f6 0x224003805113d6 0x126c093402f800a) (w 0xbc0c040379e4e 0x59449f8037149e 0x273c11f862d014e 0x1404489ed002a)))) (q (q (q (w 0x24244548252805f 0x24fc10d85ed0342 0x2fbc4ac8f25007a 0xd041ba8edd005e) (w 0x27ac1f589ed006a 0x144e7802d00a2 0x2692017c007002a 0x1c4f68edd0206)) (q (w 0x273c016802f000a 0x264c00e89ea805b 0x54003805101d6 0xb644d2401d800a) (w 0x7600e8005005f 0x199404180930ac1 0x22a411f8a4f0b92 0x127c4ac80f50eaa))) (q (q (w 0x1a1c60a85ef0d86 0x20dc3e38a1d1a7a 0x37d446a88cb04ba 0x27ac38d83eb0e52) (w 0x144339872713da 0x3ac003847502a2 0x7401180050092 0xbc00a89cf005a)) (q (w 0x1c861801d800a 0xbe0758004805b 0x1cd41138d571cd5 0x160c1d6893d0b92) (w 0x241c06e85710082 0x293c0c0808300e2 0x255c07a84a3047e 0x23a42f78dcf0032)))))) (q (q (q (q (q (w 0x26441a08df50086 0x20dc3e38a1d005e 0x1ca446a88cb10aa 0x11d41f5802d0cee) (w 0x1c00e80270e4e 0x1400a89cf0b16 0x5416c89a2802b 0x4fa00ac005003a)) (q (w 0x2cec002816b032a 0xc00387291192 0x5ac6fa81950bde 0x23543e38837000a) (w 0xe00380150e52 0xd8200cc09f000d 0x140b5835f0566 0x240408a80ac803b))) (q (q (w 0x3b6c00280070076 0x8c42ff820d138e 0xbe4181847d0eea 0x741ee808b05ee) (w 0x2340408b2306f2 0x215441b87c71492 0x358c46a88c9024a 0xd0434680150e52)) (q (w 0x8c219876b000e 0x8c3468729075e 0xc4f5401d800e 0x6402880230d1a) (w 0x7bc00e8003800e 0x1c01180030866 0xb644d2868d002a 0x1c6428003800a)))) (q (q (q (w 0x12400190c2802b 0xe0038005002a 0x303a005cdd30015 0xc00380158092) (w 0xc0038bed000a 0x32002c1570007 0x1c847fe84c10bae 0x140248bb2800f)) (q (w 0x27ac08c8bdd000e 0x66001856d04a2 0x26da00ec00303d9 0x1c4f180050092) (w 0x15b408c8bdd04a2 0x27ac00c8003003a 0x1c45189ea800f 0x1c00e89e8800f))) (q (q (w 0x6600180d8800f 0x45c25e807509c5 0x2492011c0030932 0x1d6c6b24007800e) (w 0x574013c2a306b2 0x19cc69e8687007e 0x1f9c4a78c850e42 0x2a42b68271135e)) (q (w 0xb6001802300a2 0x5fc01487211909 0x191476385eb0222 0x27ac0018023005a) (w 0xc0134023800e 0x9c0f9836c804f 0x396439086731a7a 0x8c001856d04e2))))) (q (q (q (q (w 0xc077402393d6 0x8c014c993004f 0x2d2011c9eb1146 0x126408b87210ce6) (w 0xc35b8c0f13c2 0x1444e18023005b 0xc0ad402393d6 0x12f413d84e2805f)) (q (w 0xc38b8499022e 0xde01789e8806b 0x8c4f4403b8046 0x401a8d2e8047) (w 0x32e201ec03b0046 0xfe001861f0596 0x264a020c1d50215 0x27840018041050e))) (q (q (w 0xfe01f89cf0002 0xec01f80012085 0x8c01e89c3000e 0x29cc4f6400793d6) (w 0x1e01189eb000e 0x962011c0030271 0x4034343403b8006 0x9c400387491a7a)) (q (w 0x54002403d8006 0x269200ac92513d2 0x1947af403f8032 0x10cc1178f5b1962) (w 0x232c50e88d510aa 0x1cc439488c91492 0x273c003803f0083 0x79201fc09f002a)))) (q (q (q (w 0x284c4658a1d0022 0x234c53f88c91492 0x273c008c1350e52 0x40b46064043800e) (w 0x26d44f687ad0932 0x17fc3e686950df6 0x3b643478ecf053a 0x3d0c08383490ad2)) (q (w 0x35b46f580130f82 0x9c43a4822f011e 0x23543f588371196 0x1c39488c91426) (w 0x5401f8043026a 0x10e03d810b0006 0x4c02c813b10d5 0x8bc69682771bd6))) (q (q (w 0x23543f588370d6a 0x284c26a88d314fe 0x269409a87291192 0xfc02180d9000e) (w 0xfe4e78003002a 0x32021c0a11385 0xac642404b80da 0x133c0b589c301b6)) (q (w 0x10c39488d510aa 0xae00c8015007e 0x12a021c0231369 0x37e436c835905ce) (w 0x54401e81af0a1a 0x90c4f086731a7a 0xc5c17189090d6a 0x4d4138816b0e92)))))))) (q (q (q (q (q (w 0x1ca446a87eb10aa 0xf60018043000e 0xac01e80d91349 0x27a4001803f002a) (w 0xb601689c28057 0xaa01ec0bf0109 0xa747e4402d805a 0x1ed42b48ed91d9e)) (q (w 0x203401fc13510ae 0x4c2cc82cd00ce 0x4d46f58ae709ea 0x284c46a87eb106e) (w 0x10e00387291192 0x26d449f803d139d 0x5ac01ec00301b6 0x1ca446a885508ea))) (q (q (w 0x1b040218223045e 0x560158015005a 0x5401586c10215 0x172c105401593d2) (w 0x3f1c32582771d5e 0x232c50e86071d22 0x234c53f88c91492 0xc1c8402b8e62)) (q (w 0x5600a8992805b 0x9a021c0030499 0xc00a836b1c1a 0x24561401593d2) (w 0xc2b68393065e 0xd4010802e8013 0x56c00a4021802a 0x844e140358006)))) (q (q (q (w 0x12602489248043 0x8e4e780231a5d 0x5400080491a5d 0x17244fd4049806a) (w 0x1c2c6c4858101ea 0x12641d3854119ae 0x34bc00180070e92 0x4d400a8001045e)) (q (w 0x8c01080350092 0x264c01a80150002 0x1c35c810a800f 0x5400089e1006a) (w 0x1c1438014800f 0xc05f40078006 0x860018110802b 0xb82011c0030595))) (q (q (w 0xc17a40358006 0x12e0018a9e8093 0xcba026c0031549 0xc1ff404f8006) (w 0x14e001810680a3 0x6b202ac00300c1 0xc1a640578006 0x186001838c80b3)) (q (w 0xa1a031c0030441 0xc54b40658006 0x1a600181b280cf 0x7a036c0030819) (w 0xc15d401f8006 0x1c6001826880df 0x1da001c0030199 0x38bc3c6406780ce))))) (q (q (q (q (w 0x27a40fa895880e7 0x3203ac9cf134a 0x249203bc057151e 0x2449e407b800a) (w 0x5242b680570b62 0x1ec0cb86b710fa 0x10cc4f587311656 0x2c43e407d800e)) (q (w 0x136003804d000a 0x16403b807f18b1 0x2e0058dd30042 0x1c03e804d08ba) (w 0x2602b80088043 0x245c026c6bd0009 0x860038021131e 0x316c002820d19a9))) (q (q (w 0x276c49380030292 0xe4e180070042 0x26844d3804d1231 0x27aa001c0070006) (w 0x2c00380550082 0x1540208c228043 0x2b8c0364057800e 0x1b6c4eb8a2702d2)) (q (w 0x108c3e882830bfe 0x317c16980511da2 0x20dc5248b5708f6 0x8bc46a88c910aa) (w 0x1c01084330ada 0x13c02480610e52 0x5e2024c749034a 0x20740db832900b6)))) (q (q (w 0x20343dc8131185a 0x317c16983df1682 0x1fac5248b5708f6 0x23544648855106e) (w 0x345c394804f8866 0x15401080570092 0x265a010c007045e 0x240058931011e)) (q (w 0x1c01087291832 0x8603a800313d2 0x1f4c23780171035 0x15ac43385ad103a) (w 0x5e003822f00aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,614076294640221103546878836760),(2,1253416),(3,229),(4,118210990170269),(5,139102650966175),(8,38388007003771790749523993),(9,1261025489527685125),(10,1286293),(11,14062375315007322984094281815716839584318666694929349536268294),(12,1581096),(13,693269394247027544480156811270),(14,2039961),(15,12281454625),(16,5030592243830061289237653414920257),(17,1548437),(18,16711974953),(19,1499176),(20,442408),(21,933445177628180499064689336352),(22,1499289),(23,2039848),(24,8121000000),(25,36574027775864308964376620),(26,1499315),(27,983080),(28,2039872),(29,716158662482231443),(30,792339659190340064879831343132),(31,65969876642460020214227671083705745412),(32,314474553374898497725472768025),(33,14430052535),(34,1008892088639037473),(35,56826565841011078508630176460699648004),(37,136349710721144),(38,10268647525),(39,7646782893919062604210024774606873),(40,4575067281746162974748),(41,126112335646474244),(42,1026874047126118425),(47,1837537373954220110),(49,1581239),(50,2039991),(51,5903665252851260735633),(52,1581209),(53,562193327975783148558746427845834396893209),(55,103366039732372),(56,125351036977176),(57,38388006850630159817818143),(58,1117015865776390271),(60,4259921471596003737762564067762668464809279520),(61,327704),(66,1013420427748548756),(75,14647106621438404116484),(78,15101141078),(79,8456708182),(111,9445872501804441862332),(132,2040001),(133,589888),(162,69824827285535),(165,4095636594410358423596),(183,140754468765915),(208,112713432015001),(209,792318197547042701465830498326),(238,38388007003771790145626129),(240,933445177628094932869316010006),(256,314474553005990655443782287404),(257,1135032458745421865),(322,15435866153),(330,77379554481081214960214046),(334,1540278906820091926),(358,4612230989719447871520),(387,1720444885033271343),(450,100615985537171),(451,8523251546600273862791),(453,14631403599),(483,15237452002731642806327),(489,16643842149),(514,15301812327),(515,1646785),(517,1008916275814768736),(529,1720444882952609847),(550,450657327019078901515644575798),(587,37783433323410446352719904),(710,520014102812356786808349774545902649942038),(716,10330568516987066195975),(722,222652312633348),(783,139104932864148),(839,1540282755445891091),(984,38388006895683750760792096),(986,218254266122244),(992,113944468511401040792485913),(998,30830486416546752706707495),(1000,1720444884026351671),(1002,3547409),(1013,3547417),(1016,3318043),(1030,217707194990636),(1036,224854020571180),(1042,29319919505397767626555414),(1050,14698127508),(1051,3547447),(1066,3547457),(1082,3320778767723590647824),(1086,125357748330537),(1090,3449175),(1109,3416421),(1278,1720444885033271358),(1281,16980574295),(1289,3383639),(1290,3383607),(1294,3416445),(1296,37783433323428041827393568),(1316,3383679),(1327,11437553349376742924335),(1339,14093884496542821785631),(1343,3514721),(1364,3320765255823988736044),(1384,14130777953351474946080),(1388,1720444883154198590),(1395,4464404830053214715926),(1435,314474552489409746191140593681),(1436,38387490413869084560539692),(1445,4464548950739855474713),(1477,1697904891965546503),(1483,945824577910268267328631742508),(1506,10330424401798990340103),(1526,15301812265),(1540,544971293200875552),(1564,1396149973036507155),(1588,3006759),(1606,1720444882952659003),(1613,115465402853049207104331808),(1614,11806488233050628382752),(1633,38387896201692564689485856),(1638,1117002666804551721),(1690,17181909175),(1708,572025880273862718),(1709,12617964804669589348377),(1718,10330613566177009647636),(1747,14093884498192558989367),(1748,17114800353),(1772,1153060607593439420),(1778,11806479192865823236121),(1783,8322490455),(1784,38388007003771790749605943),(1797,10367642179909597126688),(1838,38388006882169101574660118),(1852,4612235510914549817373),(1864,14093884498193632993367),(1875,17114800321),(1879,14093884498192760496175),(1886,106390158035981836829073433),(1893,1153060606586691772),(1895,1540278906014343187),(1896,1396149423549374502),(1900,1396163716931960851),(1902,15302459513),(1921,30829305680793252013326340),(1925,1035911483957256216),(1936,1648378493358686257),(1969,1711437685778645052),(1972,1035953273653952553),(1992,1819524072808636460),(1998,38388006895679900658098201),(2007,14020088513049668362285),(2010,8523301086194899755143),(2019,114860939934234693262360653),(2097,1026943868463743017),(2128,10330469431197724491796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x19bc1478c691e41 0x108c64d8017078e 0x14439c8ed10fa2 0x297c56c813105a6) (w 0x29fc0d1847b1872 0x20dc3f587d51492 0x2324469804f10aa 0x1043948b4b11aa)) (q (w 0x262c4e289bf0866 0x78c02a822f0042 0x269400380750006 0x1c02689ca8007) (w 0x274c005840a802f 0x52a005c0071396 0x369c6ac85250d5e 0x297c169800b193a))) (q (q (w 0x292442a8c0908f6 0x235441b84331192 0x2e00389cb0e52 0x2c02280090815) (w 0x27444de899f002e 0x1d400189cb131a 0x1af40134003800e 0x26003802d1242)) (q (w 0x24005c055004d 0x2c4934009800e 0x1c0018009005a 0x26f4021840a8013) (w 0xc00489cb13a2 0x1a44924003800e 0x2e00c80028013 0x11d402a86bd00e1)))) (q (q (q (w 0x418c00580070006 0xe4f480070016 0x3c2c490400b805e 0xc000801d00aa) (w 0x47b480070016 0xe003800b0006 0xc005cdef13d1 0x7742e58874802f)) (q (w 0x326c75e864f0056 0x28745248a7f1f8e 0x1ca446588c911a6 0x1cc40018607045e) (w 0x27a400b807b134a 0x744924021805e 0x1c10189ee8057 0x10601080031406))) (q (q (w 0x20d40d0838b172d 0x263c48b86af1f5e 0x546f887310c0e 0xb3403c4043800e) (w 0x3f1c4648a491d5e 0x287439888d314fe 0x11630387291196 0xcc22680431311)) (q (w 0x11dc4c78f631f5e 0x32347e38045003e 0x292453f8eaf13fa 0x232c46488d3143a) (w 0xc3038df10e52 0x19a00fc0070e62 0x91c092895b0076 0x10cc4858e5d028a))))) (q (q (q (q (w 0x2504493804b166e 0xce39886071cf2 0x249c019802d1329 0x269a00fc003003e) (w 0x7c016c9a10d7a 0x7e00380410042 0x19ea019c0450005 0x163c02e86f70036)) (q (w 0x193c28c825d0f6a 0x1bc40685990d1e 0x22ac4428a7f1552 0xf6c1f0874d0fd6) (w 0x23ac47688ef0b96 0x27f43d88cc311e2 0x8bc24b86071442 0x1ac44d401b8e62))) (q (q (w 0x181c59c82010c96 0x209400780968077 0x148428e800d0b32 0x278c5cb83871c16) (w 0x125c5108e910076 0x3e744ca8035045e 0x1cc430389db1cf2 0x278a01dc00712b6)) (q (w 0x1acc485800d1f6a 0x169402f8545001e 0x1664347864b0c9e 0x23bc3f5888514fe) (w 0xe1401d88f111da 0x256c40688190fe2 0x109c21c842d1f22 0xd411784970036)))) (q (q (q (w 0x250400a8f9d132a 0x1cc430389db1cf2 0xc1a006c007099e 0x34666400f95a2) (w 0x8bc01989db001e 0xb400380030c0e 0x1c0208021003e 0x3e00389d8801b)) (q (w 0x8400780010509 0x444f4400d801a 0x3400b80030012 0x2600c800c8007) (w 0x34004840710f9 0x18c4ca4009800e 0xe00680030012 0x1c4ec86b113c1))) (q (q (w 0x42400140098002 0xfa001c9cf001a 0x3609a8bc50026 0xa008c0150109) (w 0x560038edd013a 0x278400786b3006e 0x5600a89e90002 0x4d4219858d03c1)) (q (w 0x232452488d5106e 0x5e00780150e52 0x1400cc6bd001d 0x5c014400593d2) (w 0x2c00289250032 0x27a4018801513d2 0x5e00e8005801e 0xa5441b88f114ed)))))) (q (q (q (q (w 0x1cbc09a843306fe 0x264c1448ecb01be 0x8c6ec87650b02 0x17ac0b78d35005e) (w 0x278400a879d0c3e 0x249400180050002 0x24fa00cc007002e 0x2854008884d1bca)) (q (w 0x1cc1bf89b512b2 0x44f082890d72 0x14001801913d6 0x5400b8925026a) (w 0x6002802f0866 0x1400080651325 0x276a000c0050072 0xe1e98007080a))) (q (q (w 0x161f0842908f5 0x27a008c00113d9 0xa743e640158002 0x14c2b48ecf1db2) (w 0x5dc00987c11716 0x1fac41b822f1ada 0x4d44648a1311aa 0x21540b58475007a)) (q (w 0x5e267872911aa 0xdf437c80471ab5 0x4c07b8b8b1e06 0x88c850817715ce) (w 0x1fac41b8135002e 0x1ca44648a1311aa 0x540018993099e 0x27a40038edd00f6)))) (q (q (q (w 0x42c001c02f004e 0x5635d800e8027 0x2692009c01313d2 0x3a9c4f640038006) (w 0xe00080130006 0xc00786bd13d1 0x2fb4001400f8056 0x36a44f44013800e)) (q (w 0xb3440640178026 0x8bc0028ae7001a 0x1c0018055026a 0x215441b87eb1426) (w 0x1ca400588d51192 0x273c0858993013e 0x6000800f0e4e 0xc000802513d1))) (q (w 0x1944f44001800e 0x42000c0010026 0x27a2000c001002e 0x80150012) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h64 h92 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,Z771,Z1529,Z2383⟩,⟨⟨Z183,Z3706,Z183,Z183⟩,(R Z934 u81 81),Z1635,Z2586⟩,⟨⟨Z473,Z3908,Z473,Z473⟩,(R u21 Z1141 21),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨⟨(R Z613 u108 108),Z4047,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1367 u59 59),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3247⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,Z788,Z1549,Z2412⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,Z982,(R u106 Z1756 106),Z2639⟩,⟨⟨(R u106 Z505 106),Z3932,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1187,(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨⟨(R Z669 u69 69),Z4071,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1431 92),(R Z2219 u108 108),Z3306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R u65 Z117 65),(R u65 Z117 65)⟩,Z811,Z1570,Z2432⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,(R u21 Z1044 21),Z1808,(R u52 Z2667 52)⟩,⟨⟨Z539,Z3958,Z539,Z539⟩,(R u57 Z1239 57),Z2011,(R u121 Z3143 121)⟩,⟨⟨Z698,Z4126,Z698,Z698⟩,Z1447,(R u101 Z2317 101),Z3331⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,Z897,Z1591,Z2481⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,(R u85 Z1103 85),(R Z1867 u116 116),Z2826⟩,⟨⟨Z560,Z4017,Z560,Z560⟩,(R (R Z1311 u28 28) u58 58),(R Z2060 u120 120),(R Z3205 u122 122)⟩,⟨⟨Z723,(R (R Z4150 u56 56) u120 120),Z723,Z723⟩,Z1504,Z2359,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,Z775,Z1536,Z2389⟩,⟨⟨Z187,Z3724,Z187,Z187⟩,Z945,(R u92 Z1645 92),(R Z2592 u122 122)⟩,⟨⟨Z486,(R (R Z3914 u56 56) u120 120),Z486,Z486⟩,Z1154,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R Z639 u5 5),Z4053,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u92 Z1375 92),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,Z793,Z1554,Z2416⟩,⟨⟨(R Z326 u5 5),Z3774,(R Z326 u5 5),(R Z326 u5 5)⟩,Z989,Z1770,(R Z2644 u116 116)⟩,⟨⟨Z515,Z3938,Z515,Z515⟩,(R Z1205 u56 56),Z1983,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z674,Z4077,Z674,Z674⟩,(R u92 Z1435 92),Z2276,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3612,(R u65 Z127 65),(R u65 Z127 65)⟩,Z816,Z1574,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z383,Z3858,Z383,Z383⟩,(R u85 Z1062 85),(R Z1813 u97 97),Z2773⟩,⟨⟨Z545,Z3964,Z545,Z545⟩,(R u57 Z1251 57),Z2024,Z3158⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,(R u21 Z1467 21),Z2329,Z3341⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,(R Z906 u17 17),Z1597,Z2485⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1107 85),(R u37 Z1879 37),Z2850⟩,⟨⟨Z564,Z4024,Z564,Z564⟩,(R u92 Z1317 92),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨⟨Z736,(R (R Z4162 u56 56) u120 120),Z736,Z736⟩,Z1512,(R u106 Z2366 106),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,Z780,Z1541,Z2395⟩,⟨⟨Z193,Z3746,Z193,Z193⟩,Z968,(R (R Z1734 u33 33) u42 42),(R u52 Z2601 52)⟩,⟨⟨(R u106 Z495 106),Z3919,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z645,Z4058,Z645,Z645⟩,(R u92 Z1423 92),(R (R Z2193 u44 44) u59 59),Z3291⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,Z797,Z1559,Z2421⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,Z1001,Z1785,(R u52 Z2650 52)⟩,⟨⟨Z520,Z3945,Z520,Z520⟩,Z1219,(R u101 Z1988 101),(R u57 Z3106 57)⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,(R u92 Z1439 92),(R u37 Z2296 37),Z3318⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,Z820,Z1582,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,(R u21 Z1077 21),(R u52 Z1824 52),Z2798⟩,⟨⟨Z550,Z3971,Z550,Z550⟩,(R u121 Z1274 121),Z2042,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z710,Z4138,Z710,Z710⟩,(R u85 Z1484 85),Z2343,Z3380⟩⟩,⟨⟨⟨Z175,Z3670,Z175,Z175⟩,Z924,Z1602,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1111 85),(R u101 Z1895 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z586 u28 28),Z4033,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1328 92),(R u121 (R u106 Z2100 106) 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z748,Z4166,Z748,Z748⟩,Z1516,Z2370,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,Z784,Z1545,Z2402⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,Z972,(R u106 Z1752 106),(R Z2620 u59 59)⟩,⟨⟨(R u106 Z501 106),Z3925,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u121 Z3029 121)⟩,⟨⟨Z651,Z4064,Z651,Z651⟩,(R u92 Z1427 92),Z2214,Z3297⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,Z806,Z1563,Z2427⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,(R u92 Z1020 92),Z1798,(R u52 Z2657 52)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,(R Z1230 u120 120),(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨⟨Z690,Z4112,Z690,Z690⟩,(R u92 Z1443 92),(R u101 Z2310 101),Z3323⟩⟩,⟨⟨⟨Z150,Z3641,Z150,Z150⟩,Z824,Z1586,Z2471⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,(R u21 Z1081 21),Z1845,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z556,(R (R Z3977 u56 56) u120 120),Z556,Z556⟩,Z1288,Z2050,Z3187⟩,⟨⟨Z719,(R (R Z4144 u56 56) u120 120),Z719,Z719⟩,Z1496,(R Z2351 u42 42),Z3412⟩⟩,⟨⟨⟨Z179,Z3696,Z179,Z179⟩,Z929,(R (R Z1628 u28 28) u64 64),Z2548⟩,⟨⟨Z462,Z3900,Z462,Z462⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4040,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2148 106),Z3240⟩,⟨Z761,Z1520,(R u106 Z2374 106),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,Z772,Z1530,Z2385⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,Z936,(R u92 Z1638 92),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z476,Z3909,Z476,Z476⟩,(R u21 Z1142 21),(R u37 Z1915 37),(R u121 Z2938 121)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u92 Z1369 92),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,Z789,Z1550,Z2413⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,(R Z983 u81 81),(R u106 Z1758 106),(R Z2641 u116 116)⟩,⟨⟨Z506,Z3933,Z506,Z506⟩,Z1193,(R u37 Z1971 37),(R u121 Z3040 121)⟩,⟨⟨(R Z670 u69 69),Z4072,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1432 92),(R Z2220 u108 108),Z3309⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3608,(R u65 Z118 65),(R u65 Z118 65)⟩,Z812,Z1571,Z2434⟩,⟨⟨Z365,Z3833,Z365,Z365⟩,(R u21 Z1046 21),Z1809,Z2753⟩,⟨⟨Z542,Z3959,Z542,Z542⟩,(R u57 Z1242 57),Z2016,(R u121 Z3144 121)⟩,⟨⟨Z700,(R (R Z4129 u56 56) u120 120),Z700,Z700⟩,(R u21 Z1449 21),(R u101 Z2320 101),Z3333⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,Z898,Z1592,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),(R (R Z1868 u108 108) u116 116),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,(R (R Z1312 u28 28) u58 58),(R Z2061 u120 120),(R Z3206 u122 122)⟩,⟨⟨Z724,Z4151,Z724,Z724⟩,Z1506,(R u106 Z2361 106),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,Z776,Z1538,Z2390⟩,⟨⟨Z188,Z3733,Z188,Z188⟩,Z954,Z1646,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u106 Z489 106),Z3915,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1156 85),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨(R Z640 u5 5),Z4055,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1393,Z2170,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,Z794,Z1556,Z2417⟩,⟨⟨Z331,Z3776,Z331,Z331⟩,Z990,Z1773,(R Z2645 u116 116)⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,Z1213,(R u101 Z1985 101),(R u92 Z3085 92)⟩,⟨⟨Z675,Z4078,Z675,Z675⟩,(R u92 Z1436 92),(R u37 Z2278 37),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,Z817,Z1577,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z394,Z3859,Z394,Z394⟩,(R u85 Z1066 85),(R Z1814 u97 97),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z546,Z3965,Z546,Z546⟩,(R u121 Z1265 121),Z2026,Z3166⟩,⟨⟨Z706,Z4133,Z706,Z706⟩,Z1470,Z2332,Z3351⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,Z920,Z1598,(R Z2486 u108 108)⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,Z1322,(R (R Z2086 u33 33) u42 42),Z3211⟩,⟨⟨Z740,(R (R Z4163 u56 56) u120 120),Z740,Z740⟩,Z1513,(R u106 Z2367 106),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,Z781,Z1542,Z2398⟩,⟨⟨Z247,Z3747,Z247,Z247⟩,Z969,(R u106 Z1749 106),(R u52 Z2604 52)⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u121 Z3026 121)⟩,⟨⟨Z647,(R (R Z4061 u56 56) u120 120),Z647,Z647⟩,(R u92 Z1424 92),(R (R Z2194 u44 44) u59 59),Z3293⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,Z801,Z1560,Z2424⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,(R u52 Z1008 52),(R Z1788 u33 33),(R u52 Z2651 52)⟩,⟨⟨Z521,Z3946,Z521,Z521⟩,Z1220,(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨⟨Z683,Z4107,Z683,Z683⟩,(R u92 Z1440 92),Z2299,Z3319⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,Z821,Z1583,Z2464⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,(R u21 Z1078 21),Z1825,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,(R u121 Z1277 121),Z2044,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z712,Z4139,Z712,Z712⟩,(R u85 Z1487 85),Z2344,Z3390⟩⟩,⟨⟨⟨Z176,Z3680,Z176,Z176⟩,Z925,Z1604,(R u121 Z2516 121)⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R u85 Z1112 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4034,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1339 u122 122),(R u121 Z2102 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z749,Z4167,Z749,Z749⟩,Z1517,Z2371,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,Z785,Z1546,Z2406⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,Z979,(R u106 Z1753 106),Z2632⟩,⟨⟨Z502,Z3928,Z502,Z502⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u121 Z3036 121)⟩,⟨⟨Z657,Z4067,Z657,Z657⟩,(R u92 Z1428 92),Z2215,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R u1 Z104 1),(R u1 Z104 1)⟩,Z807,Z1565,Z2428⟩,⟨⟨Z346,Z3821,Z346,Z346⟩,(R u92 Z1023 92),Z1799,(R u52 Z2661 52)⟩,⟨⟨Z531,Z3953,Z531,Z531⟩,(R Z1233 u120 120),(R u101 Z1999 101),(R u121 Z3132 121)⟩,⟨⟨Z692,Z4113,Z692,Z692⟩,(R u92 Z1444 92),(R u101 Z2311 101),Z3325⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,Z829,Z1587,Z2475⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,(R u21 Z1083 21),Z1848,Z2806⟩,⟨⟨Z557,Z3978,Z557,Z557⟩,Z1305,Z2052,Z3193⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,Z1500,(R Z2354 u42 42),Z3417⟩⟩,⟨⟨⟨Z180,Z3697,Z180,Z180⟩,(R Z930 u81 81),(R (R Z1629 u28 28) u64 64),(R Z2566 u58 58)⟩,⟨⟨Z465,Z3901,Z465,Z465⟩,(R u21 Z1131 21),(R u37 Z1909 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 Z594 92),Z4041,(R u92 Z594 92),(R u92 Z594 92)⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2150 106),Z3242⟩,⟨Z763,Z1521,Z2375,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3495,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z773,Z1532,Z2387⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,Z941,(R u92 Z1643 92),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z481 u42 42),Z3910,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1143 21),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z621,Z4049,Z621,Z621⟩,(R u92 Z1372 92),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,Z790,Z1552,Z2414⟩,⟨⟨(R Z296 u69 69),Z3764,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z985 u81 81),(R Z1761 u97 97),(R Z2642 u116 116)⟩,⟨⟨Z512,(R (R Z3936 u56 56) u120 120),Z512,Z512⟩,Z1196,(R u37 Z1972 37),(R u121 Z3041 121)⟩,⟨⟨Z671,(R (R Z4075 u56 56) u120 120),Z671,Z671⟩,(R u92 Z1433 92),(R Z2221 u108 108),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3610,(R u65 Z125 65),(R u65 Z125 65)⟩,Z813,Z1572,Z2435⟩,⟨⟨Z372,Z3835,Z372,Z372⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1810,Z2770⟩,⟨⟨Z543,Z3960,Z543,Z543⟩,(R u57 Z1245 57),Z2020,(R u121 Z3150 121)⟩,⟨⟨Z701,Z4130,Z701,Z701⟩,(R u21 Z1452 21),(R u101 Z2322 101),Z3337⟩⟩,⟨⟨⟨Z160,Z3658,Z160,Z160⟩,Z901,Z1595,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1105 85),(R (R Z1869 u108 108) u116 116),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z562,Z4019,Z562,Z562⟩,(R (R Z1314 u28 28) u58 58),Z2064,(R Z3207 u122 122)⟩,⟨⟨Z727,Z4152,Z727,Z727⟩,Z1507,(R u106 Z2362 106),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3510,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z777,Z1539,Z2392⟩,⟨⟨Z191,Z3737,Z191,Z191⟩,Z956,(R u92 Z1651 92),Z2594⟩,⟨⟨Z491,Z3916,Z491,Z491⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨(R Z642 u5 5),Z4056,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1421 92),Z2188,Z3262⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,Z795,Z1557,Z2418⟩,⟨⟨Z332,Z3784,Z332,Z332⟩,Z995,Z1774,Z2646⟩,⟨⟨Z518,Z3943,Z518,Z518⟩,Z1214,(R u101 Z1986 101),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,(R u92 Z1437 92),(R u37 Z2287 37),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,Z818,Z1579,(R Z2459 u64 64)⟩,⟨⟨Z395,Z3860,Z395,Z395⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),Z2796⟩,⟨⟨Z547,Z3966,Z547,Z547⟩,(R u121 Z1268 121),Z2029,Z3178⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,(R u85 Z1475 85),Z2333,Z3352⟩⟩,⟨⟨⟨Z173,Z3666,Z173,Z173⟩,Z921,Z1599,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1109 85),(R u101 Z1889 101),Z2852⟩,⟨⟨Z566,(R (R Z4030 u56 56) u120 120),Z566,Z566⟩,(R u92 Z1325 92),(R u121 (R u106 Z2093 106) 121),Z3227⟩,⟨⟨Z743,(R (R Z4164 u56 56) u120 120),Z743,Z743⟩,Z1514,(R u106 Z2368 106),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3522,(R u1 Z38 1),(R u1 Z38 1)⟩,Z782,Z1543,Z2399⟩,⟨⟨Z258,Z3749,Z258,Z258⟩,Z970,Z1750,Z2610⟩,⟨⟨(R u106 Z498 106),Z3923,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1168 85),Z1957,(R u121 Z3027 121)⟩,⟨⟨Z648,Z4062,Z648,Z648⟩,(R u92 Z1425 92),(R (R Z2195 u44 44) u59 59),Z3294⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,Z804,Z1561,Z2425⟩,⟨⟨Z336,Z3816,Z336,Z336⟩,(R Z1010 u28 28),Z1796,(R u52 Z2655 52)⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,Z1222,(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨Z684,(R (R Z4110 u56 56) u120 120),Z684,Z684⟩,(R u92 Z1441 92),(R u101 Z2304 101),Z3321⟩⟩,⟨⟨⟨Z146,Z3619,Z146,Z146⟩,Z822,Z1584,Z2465⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,(R u21 Z1079 21),(R u52 Z1828 52),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R u121 Z1280 121),Z2046,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z713,Z4140,Z713,Z713⟩,(R u85 Z1490 85),Z2345,Z3399⟩⟩,⟨⟨⟨Z177,Z3689,Z177,Z177⟩,Z926,Z1606,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,Z1128,Z1905,(R u57 Z2925 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4035,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1341,(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z756,Z1518,(R u106 Z2372 106),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,Z786,Z1547,Z2409⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,Z980,Z1754,Z2633⟩,⟨⟨(R u106 Z503 106),Z3930,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1180,(R u37 Z1961 37),(R u121 Z3037 121)⟩,⟨⟨Z660,Z4069,Z660,Z660⟩,(R u92 Z1429 92),(R Z2217 u108 108),Z3302⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,Z1566,Z2429⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1029 92),Z1800,(R u52 Z2662 52)⟩,⟨⟨Z532,Z3954,Z532,Z532⟩,(R Z1234 u120 120),(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨⟨Z694,Z4124,Z694,Z694⟩,(R u92 Z1445 92),(R u101 Z2313 101),Z3327⟩⟩,⟨⟨⟨Z155,Z3647,Z155,Z155⟩,Z883,Z1588,Z2476⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,(R u21 Z1085 21),(R (R Z1865 u108 108) u116 116),Z2823⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,(R Z1309 u28 28),Z2055,Z3198⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,Z1501,(R u106 Z2356 106),Z3418⟩⟩,⟨⟨⟨Z181,Z3703,Z181,Z181⟩,(R Z932 u81 81),(R (R Z1631 u28 28) u64 64),Z2573⟩,⟨⟨Z470,Z3903,Z470,Z470⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨⟨(R u92 Z603 92),Z4043,(R u92 Z603 92),(R u92 Z603 92)⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2152 106),Z3245⟩,⟨Z766,Z1524,Z2379,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,Z774,Z1533,Z2388⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,Z944,(R u92 Z1644 92),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z484 u42 42),Z3911,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z622,Z4050,Z622,Z622⟩,(R u92 Z1373 92),(R (R u106 Z2168 106) u122 122),Z3259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,Z791,Z1553,Z2415⟩,⟨⟨(R Z298 u69 69),Z3769,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z986 u81 81),Z1765,(R Z2643 u116 116)⟩,⟨⟨Z513,Z3937,Z513,Z513⟩,Z1199,(R u37 Z1974 37),Z3052⟩,⟨⟨Z672,Z4076,Z672,Z672⟩,(R u92 Z1434 92),Z2222,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3611,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,Z1573,Z2439⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,(R u85 Z1060 85),Z1811,Z2771⟩,⟨⟨Z544,Z3963,Z544,Z544⟩,(R u57 Z1248 57),Z2022,(R Z3155 u117 117)⟩,⟨⟨Z703,Z4131,Z703,Z703⟩,(R u21 Z1456 21),Z2325,Z3339⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,Z903,Z1596,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1106 85),(R (R Z1870 u108 108) u116 116),Z2849⟩,⟨⟨Z563,Z4022,Z563,Z563⟩,(R u92 Z1316 92),(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨⟨Z734,Z4153,Z734,Z734⟩,Z1511,Z2365,Z3436⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,Z778,Z1540,Z2394⟩,⟨⟨Z192,Z3742,Z192,Z192⟩,(R Z959 u17 17),Z1656,(R u52 Z2600 52)⟩,⟨⟨(R u106 Z492 106),Z3918,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨(R Z644 u5 5),Z4057,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1422 92),(R (R Z2191 u44 44) u59 59),Z3263⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,Z796,Z1558,Z2420⟩,⟨⟨Z333,Z3789,Z333,Z333⟩,(R u52 Z996 52),Z1782,(R u52 Z2649 52)⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,Z1216,(R u101 Z1987 101),Z3105⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,(R u92 Z1438 92),(R u37 Z2291 37),Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,Z819,Z1580,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,Z1076,Z1818,Z2797⟩,⟨⟨Z548,Z3969,Z548,Z548⟩,(R u121 Z1271 121),(R Z2034 u56 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z709,(R (R Z4137 u56 56) u120 120),Z709,Z709⟩,(R u85 Z1481 85),Z2339,Z3372⟩⟩,⟨⟨⟨Z174,Z3668,Z174,Z174⟩,Z922,Z1601,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1110 85),(R u101 Z1891 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z567,Z4032,Z567,Z567⟩,(R u92 Z1326 92),(R u121 (R u106 Z2096 106) 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z747,Z4165,Z747,Z747⟩,Z1515,Z2369,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,Z783,Z1544,Z2401⟩,⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,Z971,Z1751,Z2613⟩,⟨⟨(R u106 Z500 106),Z3924,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1169 85),Z1958,(R u121 Z3028 121)⟩,⟨⟨Z650,Z4063,Z650,Z650⟩,(R u92 Z1426 92),Z2207,Z3296⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,Z805,Z1562,Z2426⟩,⟨⟨Z343,Z3817,Z343,Z343⟩,(R u92 Z1017 92),Z1797,(R u52 Z2656 52)⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,Z1225,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨⟨Z687,Z4111,Z687,Z687⟩,(R u92 Z1442 92),(R u101 Z2307 101),Z3322⟩⟩,⟨⟨⟨Z149,Z3620,Z149,Z149⟩,Z823,Z1585,Z2469⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,(R u21 Z1080 21),(R Z1840 u44 44),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,(R Z1282 u81 81),Z2048,Z3186⟩,⟨⟨Z718,Z4141,Z718,Z718⟩,(R u85 Z1493 85),Z2349,Z3408⟩⟩,⟨⟨⟨Z178,Z3694,Z178,Z178⟩,Z927,Z1609,Z2541⟩,⟨⟨Z460,Z3897,Z460,Z460⟩,Z1129,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4038,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1362 u28 28),(R u121 Z2109 121),Z3239⟩,⟨Z757,Z1519,(R u106 Z2373 106),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,Z787,Z1548,Z2411⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,Z981,(R u106 Z1755 106),Z2636⟩,⟨⟨(R u106 Z504 106),Z3931,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1182,(R u37 Z1969 37),(R u121 Z3038 121)⟩,⟨⟨(R Z665 u69 69),Z4070,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1430 92),(R Z2218 u108 108),Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R u65 Z116 65),(R u65 Z116 65)⟩,Z810,Z1569,Z2430⟩,⟨⟨(R Z352 u69 69),Z3825,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1038 u116 116),Z1801,(R u52 Z2663 52)⟩,⟨⟨Z533,(R (R Z3957 u56 56) u120 120),Z533,Z533⟩,Z1235,Z2009,(R u121 Z3138 121)⟩,⟨⟨Z697,Z4125,Z697,Z697⟩,(R u92 Z1446 92),(R u101 Z2316 101),Z3328⟩⟩,⟨⟨⟨Z156,Z3649,Z156,Z156⟩,Z894,Z1589,Z2477⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1086 21),(R Z1866 u108 108),Z2824⟩,⟨⟨Z559,Z3980,Z559,Z559⟩,(R (R Z1310 u28 28) u58 58),(R Z2058 u120 120),Z3199⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,Z1503,Z2358,Z3424⟩⟩,⟨⟨⟨Z182,Z3704,Z182,Z182⟩,(R Z933 u81 81),(R (R Z1632 u28 28) u64 64),Z2574⟩,⟨⟨Z471,Z3906,Z471,Z471⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨(R u92 Z605 92),(R (R Z4046 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2161 106),Z3246⟩,⟨Z767,Z1525,Z2382,Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
