import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2496666 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 52232641372183) (lf 136350717116456) (lf 9518817198302440767492)) (node (lf 87971199090824) (lf 139104127590573) (lf 15301853284) (lf 87971199090824)) (node (lf 3288719399) (lf 3522841) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956091) (lf 105562780467216) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 22541666164741) (lf 15034212558) (lf 123157516910646) (lf 22541666164741)) (node (lf 53330676293661) (lf 1040505) (lf 53330676293661) (lf 53330676293661)) (node (lf 106114751783057) (lf 3375425) (lf 106114751783057) (lf 106114751783057)) (node (lf 141300197728417) (lf 10201251864) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 7674638256168252833928) (lf 129757943210148) (lf 15033172035) (lf 7674638256168252833928)) (node (lf 1351843) (lf 208915598639164) (lf 1351843) (lf 1351843)) (node (lf 12752183446) (lf 3375457) (lf 12752183446) (lf 12752183446)) (node (lf 47833655336967) (lf 10470015004) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 47832447000599) (lf 132506789404873) (lf 876630) (lf 47832447000599)) (node (lf 89464347790445215167578120) (lf 1157563658807279808) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 139101174472891) (lf 3449251) (lf 139101174472891) (lf 139101174472891)) (node (lf 8707854109071898083468) (lf 704547) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 1105927) (lf 68725987057693) (lf 105565196386356) (lf 1105927)) (node (lf 8191210140627843072142) (lf 69826572574799) (lf 16643981419) (lf 8191210140627843072142)) (node (lf 16040452263) (lf 3408169) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405495) (lf 125353990062096) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 40134926082057) (lf 1585320401323032608) (lf 12214845494) (lf 40134926082057)) (node (lf 88521357631641) (lf 1040439) (lf 88521357631641) (lf 88521357631641)) (node (lf 1482805) (lf 3506497) (lf 1482805) (lf 1482805)) (node (lf 1153027620096835744) (lf 131951596797976) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 29138736029715) (lf 130857454854342) (lf 1032259) (lf 29138736029715)) (node (lf 55528088969221) (lf 140754468700348) (lf 55528088969221) (lf 55528088969221)) (node (lf 104466222637210) (lf 3490145) (lf 104466222637210) (lf 104466222637210)) (node (lf 12101532530700077023300) (lf 109961766567966) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 100615582834823) (lf 136904835899593) (lf 16912449622) (lf 100615582834823)) (node (lf 128104447385737) (lf 3326211) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557138605) (lf 3441021) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040845519) (lf 1925283) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 10134560903) (lf 139103322218653) (lf 125356405981236) (lf 10134560903)) (node (lf 35736342749209) (lf 131407143362735) (lf 136355548954736) (lf 35736342749209)) (node (lf 1450033) (lf 3522857) (lf 1450033) (lf 1450033)) (node (lf 106115691307167) (lf 85772107743256) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 87420906365063) (lf 1153045214430625952) (lf 123158187999296) (lf 87420906365063)) (node (lf 88521357598865) (lf 17181909224) (lf 88521357598865) (lf 88521357598865)) (node (lf 169328347742228) (lf 3424585) (lf 169328347742228) (lf 169328347742228)) (node (lf 55530505183301) (lf 105563585773596) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 10182836931262867980292) (lf 130857387475110) (lf 13422649416) (lf 10182836931262867980292)) (node (lf 1026919682362613922) (lf 1720444884026638398) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 35738221977645) (lf 3211631) (lf 35738221977645) (lf 35738221977645)) (node (lf 110514274869385) (lf 131951999451166) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 18143619768341) (lf 9150666052578913616040) (lf 131956428636256) (lf 18143619768341)) (node (lf 1532067) (lf 3383707) (lf 1532067) (lf 1532067)) (node (lf 139101174472877) (lf 3359103) (lf 139101174472877) (lf 139101174472877)) (node (lf 53331750363153) (lf 98967321215016) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 11208351879) (lf 69825498701911) (lf 105565330604086) (lf 11208351879)) (node (lf 18143888220177) (lf 13577312605488242360368) (lf 18143888220177) (lf 18143888220177)) (node (lf 35737416572945) (lf 3391797) (lf 35737416572945) (lf 35737416572945)) (node (lf 1581121) (lf 98966247473176) (lf 1581121) (lf 1581121))) (node (node (lf 7674566190327676371080) (lf 1603340847951945764) (lf 138551351017536) (lf 7674566190327676371080)) (node (lf 123705863938193) (lf 17181909224) (lf 123705863938193) (lf 123705863938193)) (node (lf 12617949332) (lf 3293515) (lf 12617949332) (lf 12617949332)) (node (lf 15369609413) (lf 125354795368476) (lf 15369609413) (lf 15369609413))) (node (node (lf 1237015) (lf 57731139051561) (lf 13422805064) (lf 1237015)) (node (lf 127005875364007) (lf 141304224686305) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570810925) (lf 3457393) (lf 68723570810925) (lf 68723570810925)) (node (lf 15705161932) (lf 11275624488) (lf 15705161932) (lf 15705161932))) (node (node (lf 1261025489527668744) (lf 1958123) (lf 15772450916) (lf 1261025489527668744)) (node (lf 12684992677) (lf 3408153) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971869) (lf 85771570872336) (lf 139100905971869) (lf 139100905971869)) (node (lf 114912724066449) (lf 11274993704) (lf 114912724066449) (lf 114912724066449))))) (node (node (node (node (lf 1335431) (lf 1540282755446259734) (lf 138549740404776) (lf 1335431)) (node (lf 102815008792731) (lf 139104127393965) (lf 15436071014) (lf 102815008792731)) (node (lf 4228243495) (lf 3211559) (lf 4228243495) (lf 4228243495)) (node (lf 69823350956087) (lf 109960827043856) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 22541666230281) (lf 1585320401457348688) (lf 125356540198966) (lf 22541666230281)) (node (lf 35736342700049) (lf 991319) (lf 35736342700049) (lf 35736342700049)) (node (lf 132503030849681) (lf 3408193) (lf 132503030849681) (lf 132503030849681)) (node (lf 869299194305052832) (lf 123155503644696) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1543675923) (lf 127558718357668) (lf 15301640259) (lf 1543675923)) (node (lf 1368227) (lf 1711436585126035516) (lf 1368227) (lf 1368227)) (node (lf 12282282134) (lf 3408225) (lf 12282282134) (lf 12282282134)) (node (lf 127007486189767) (lf 92369580261406) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 84023517546408279781031942) (lf 136904835915977) (lf 1925206) (lf 84023517546408279781031942)) (node (lf 10920940888539839889416) (lf 3195139) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 103916399665309) (lf 3219847) (lf 103916399665309) (lf 103916399665309)) (node (lf 14966989007) (lf 1335382) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 2617319431) (lf 16980386013) (lf 109963242962996) (lf 2617319431)) (node (lf 1318945) (lf 69826572574767) (lf 16644923512) (lf 1318945)) (node (lf 16040583343) (lf 3424553) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405471) (lf 136349106503696) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 110510650499207) (lf 141302345474209) (lf 12885450816) (lf 110510650499207)) (node (lf 88521357631633) (lf 843863) (lf 88521357631633) (lf 88521357631633)) (node (lf 33538661720085) (lf 3522881) (lf 33538661720085) (lf 33538661720085)) (node (lf 565315) (lf 10201579544) (lf 565315) (lf 565315))) (node (node (lf 15944596496389) (lf 130857454854310) (lf 13422477384) (lf 15944596496389)) (node (lf 125906229469349) (lf 139104060407996) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349)) (node (lf 12101532530700077023240) (lf 10603905054) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 100615985488007) (lf 136905372803273) (lf 1032278) (lf 100615985488007)) (node (lf 10994736881380318609442) (lf 3350935) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 106115557138589) (lf 3473789) (lf 106115557138589) (lf 106115557138589)) (node (lf 1712209) (lf 16644333688) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11208302727) (lf 16980353181) (lf 131953475846196) (lf 11208302727)) (node (lf 53328528793625) (lf 1080995317913600174) (lf 16107159664) (lf 53328528793625)) (node (lf 62125695688745) (lf 3195179) (lf 62125695688745) (lf 62125695688745)) (node (lf 105015911309471) (lf 86871619387416) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 96217938927759) (lf 1876069) (lf 125357211287616) (lf 96217938927759)) (node (lf 106113677910161) (lf 17181909224) (lf 106113677910161) (lf 106113677910161)) (node (lf 1387141674136010772) (lf 3457353) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 55530236715013) (lf 109961632350236) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 10537345173) (lf 1908841) (lf 131954818023496) (lf 10537345173)) (node (lf 1368103) (lf 141304224751857) (lf 1368103) (lf 1368103)) (node (lf 35738221977629) (lf 3285391) (lf 35738221977629) (lf 35738221977629)) (node (lf 1044949476249747592) (lf 136350046027806) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 1261025489527685140) (lf 893035) (lf 136354475212896) (lf 1261025489527685140)) (node (lf 1053944579064430754) (lf 3277077) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 139101174472861) (lf 3383707) (lf 139101174472861) (lf 139101174472861)) (node (lf 62127843385361) (lf 100066832859176) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 11208417415) (lf 53332690001951) (lf 12214362166) (lf 11208417415)) (node (lf 35736342732825) (lf 13577312604388730732592) (lf 35736342732825) (lf 35736342732825)) (node (lf 62126769446953) (lf 3424565) (lf 62126769446953) (lf 62126769446953)) (node (lf 1441187619047702560) (lf 100065759117336) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 7674638247921714299016) (lf 13134568226422339960868) (lf 12885934144) (lf 7674638247921714299016)) (node (lf 123705863905425) (lf 2072701) (lf 123705863905425) (lf 123705863905425)) (node (lf 12148048020) (lf 3342667) (lf 12148048020) (lf 12148048020)) (node (lf 1630279) (lf 131951865233436) (lf 1630279) (lf 1630279))) (node (node (lf 47830433718291) (lf 62129453998121) (lf 15033172054) (lf 47830433718291)) (node (lf 127005875298439) (lf 141303956250849) (lf 127005875298439) (lf 127005875298439)) (node (lf 68723570810909) (lf 3482023) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832771277) (lf 12080930868) (lf 14832771277) (lf 14832771277))) (node (node (lf 87971199107220) (lf 1941613) (lf 131956697071716) (lf 87971199107220)) (node (lf 11611185293) (lf 3424537) (lf 11611185293) (lf 11611185293)) (node (lf 139100905906333) (lf 86871082516496) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709085556881) (lf 123156577386536) (lf 123709085556881) (lf 123709085556881))))) (node (node (node (node (lf 1327238) (lf 68725987057755) (lf 11275321384) (lf 1327238)) (node (lf 8117414157133615890572) (lf 8855504637150434525356) (lf 16107044971) (lf 8117414157133615890572)) (node (lf 11879702671) (lf 3227943) (lf 11879702671) (lf 11879702671)) (node (lf 69823350956079) (lf 9664380944) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 40133852274697) (lf 1585320401457348640) (lf 131953610063926) (lf 40133852274697)) (node (lf 53328528744465) (lf 1040487) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751766673) (lf 3440961) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153027620231151776) (lf 125354526933016) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 1220629) (lf 1892455) (lf 16643981379) (lf 1220629)) (node (lf 1351717) (lf 141304224522429) (lf 1351717) (lf 1351717)) (node (lf 104465886920854) (lf 3440993) (lf 104465886920854) (lf 104465886920854)) (node (lf 127007083520135) (lf 98966650126366) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 87421443301511) (lf 136904835915945) (lf 16107044950) (lf 87421443301511)) (node (lf 10920940892388331929608) (lf 3260675) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 139100906021045) (lf 3391869) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040730831) (lf 15033720928) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 2617434119) (lf 15101304989) (lf 12080300084) (lf 2617434119)) (node (lf 18144022470681) (lf 110621361574202983892762670) (lf 16912449643) (lf 18144022470681)) (node (lf 16040452239) (lf 3457321) (lf 16040452239) (lf 16040452239)) (node (lf 106115691372719) (lf 138548129792016) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 95118293082253) (lf 1013431976714698912) (lf 109964048269376) (lf 95118293082253)) (node (lf 106113677910173) (lf 712759) (lf 106113677910173) (lf 106113677910173)) (node (lf 169328817643556) (lf 3547567) (lf 169328817643556) (lf 169328817643556)) (node (lf 581699) (lf 86871887822876) (lf 581699) (lf 581699))) (node (node (lf 29139004497941) (lf 127558852591782) (lf 123158724870216) (lf 29139004497941)) (node (lf 810742502202319010) (lf 1153060608667254972) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 35738222026805) (lf 3539297) (lf 35738222026805) (lf 35738222026805)) (node (lf 12101532530700077006856) (lf 123155906297886) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 86871620378758) (lf 136905372803241) (lf 125359358771296) (lf 86871620378758)) (node (lf 1433773) (lf 3416479) (lf 1433773) (lf 1433773)) (node (lf 139101174472885) (lf 3506557) (lf 139101174472885) (lf 139101174472885)) (node (lf 53331750412361) (lf 1032227) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 13355786375) (lf 1826911) (lf 136351522422836) (lf 13355786375)) (node (lf 53328528793617) (lf 1974385) (lf 16644030584) (lf 53328528793617)) (node (lf 62126769446959) (lf 3244331) (lf 62126769446959) (lf 62126769446959)) (node (lf 105015642808479) (lf 10939990040) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 113810124972175) (lf 59930162274341) (lf 12885778496) (lf 113810124972175)) (node (lf 88521223381137) (lf 2097401) (lf 88521223381137) (lf 88521223381137)) (node (lf 103915996881045) (lf 3539273) (lf 103915996881045) (lf 103915996881045)) (node (lf 13758963909) (lf 10469687324) (lf 13758963909) (lf 13758963909))) (node (node (lf 12147957909) (lf 62129454227529) (lf 136352864600136) (lf 12147957909)) (node (lf 56628540153895) (lf 141304224751841) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723839311925) (lf 3408241) (lf 68723839311925) (lf 68723839311925)) (node (lf 1044949476249731208) (lf 138549069316126) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 1261021641035644936) (lf 909419) (lf 138553498501216) (lf 1261021641035644936)) (node (lf 11879686309) (lf 3277079) (lf 11879686309) (lf 11879686309)) (node (lf 103915996946589) (lf 3539327) (lf 103915996946589) (lf 103915996946589)) (node (lf 62128917192721) (lf 105564391079976) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1122313) (lf 69825498701855) (lf 109963377180726) (lf 1122313)) (node (lf 53328528777241) (lf 141303419314385) (lf 53328528777241) (lf 53328528777241)) (node (lf 62125695639569) (lf 3473717) (lf 62125695639569) (lf 62125695639569)) (node (lf 1441187619047604256) (lf 105563317338136) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 7674638256168252850316) (lf 128108474179749) (lf 13422362691) (lf 7674638256168252850316)) (node (lf 303139) (lf 208915598770268) (lf 303139) (lf 303139)) (node (lf 103366241058964) (lf 3359063) (lf 103366241058964) (lf 103366241058964)) (node (lf 47834058006599) (lf 136349911810076) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 47830836387863) (lf 136904835916005) (lf 15301640278) (lf 47830836387863)) (node (lf 1384489) (lf 141303956250817) (lf 1384489) (lf 1384489)) (node (lf 106115557187765) (lf 3539313) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906513101) (lf 12886237248) (lf 15906513101) (lf 15906513101))) (node (node (lf 84122707067016) (lf 68727060930661) (lf 136354743648356) (lf 84122707067016)) (node (lf 15906218149) (lf 3473689) (lf 15906218149) (lf 15906218149)) (node (lf 9298023808194401632412) (lf 92368640737296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709085524113) (lf 125355600674856) (lf 123709085524113) (lf 123709085524113))))) (node (node (node (node (lf 4630683653) (lf 68725987057741) (lf 100067638165556) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 1957999) (lf 16108052592) (lf 8191210140627843104918)) (node (lf 12819226791) (lf 3309863) (lf 12819226791) (lf 12819226791)) (node (lf 69823350956063) (lf 123154966773776) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 40134926016521) (lf 1585320401457250336) (lf 136351656640566) (lf 40134926016521)) (node (lf 53330676293657) (lf 1040471) (lf 53330676293657) (lf 53330676293657)) (node (lf 8855301943827497320616) (lf 3473729) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1153027620231053472) (lf 126454038577176) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 15944596496403) (lf 128108608413863) (lf 16912449603) (lf 15944596496403)) (node (lf 55528894308389) (lf 140754468831452) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341499) (lf 3473761) (lf 12819341499) (lf 12819341499)) (node (lf 113263121064070) (lf 105563719991326) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 100615985504407) (lf 136905372803301) (lf 16643981398) (lf 100615985504407)) (node (lf 10920940892388331913224) (lf 3293443) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 139100906021021) (lf 3416479) (lf 139100906021021) (lf 139100906021021)) (node (lf 14966972615) (lf 15302156388) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 4765048839) (lf 139103322218701) (lf 123157382692916) (lf 4765048839)) (node (lf 53328528793629) (lf 132507192058031) (lf 1925246) (lf 53328528793629)) (node (lf 8781505959783715618958) (lf 3506473) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115691372703) (lf 9664708624) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 112710479126669) (lf 1153045214564941984) (lf 12885606464) (lf 112710479126669)) (node (lf 123705863954589) (lf 2039929) (lf 123705863954589) (lf 123705863954589)) (node (lf 169328817643540) (lf 3408201) (lf 169328817643540) (lf 169328817643540)) (node (lf 1613893) (lf 92369446043676) (lf 1613893) (lf 1613893))) (node (node (lf 29138736029701) (lf 1071984270166769830) (lf 125357748158536) (lf 29138736029701)) (node (lf 1026915284316102818) (lf 69826438225983) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 68723570860085) (lf 3391845) (lf 68723570860085) (lf 68723570860085)) (node (lf 114912455614661) (lf 125354929586206) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 1253401) (lf 136904835670185) (lf 15033262176) (lf 1253401)) (node (lf 1532077) (lf 3547567) (lf 1532077) (lf 1532077)) (node (lf 106115557073053) (lf 3539325) (lf 106115557073053) (lf 106115557073053)) (node (lf 62128917192777) (lf 1335422) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 10134610055) (lf 53332690034775) (lf 12080627764) (lf 10134610055)) (node (lf 53330676293663) (lf 13577312605488510992464) (lf 16912466044) (lf 53330676293663)) (node (lf 62125695672361) (lf 3309867) (lf 62125695672361) (lf 62125695672361)) (node (lf 864796144299262110) (lf 92369177608216) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 6493974569610265067656) (lf 1603340847951945796) (lf 131954281152576) (lf 6493974569610265067656)) (node (lf 123705863938201) (lf 2040040) (lf 123705863938201) (lf 123705863938201)) (node (lf 12617949348) (lf 3195211) (lf 12617949348) (lf 12617949348)) (node (lf 15369576645) (lf 123155772080156) (lf 15369576645) (lf 15369576645))) (node (node (lf 12147990677) (lf 62129454227497) (lf 138551887888456) (lf 12147990677)) (node (lf 88859811120685952352403462) (lf 141304224751809) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723839311901) (lf 3441009) (lf 68723839311901) (lf 68723839311901)) (node (lf 12175328519692063703106) (lf 10604232734) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 1261025489527685128) (lf 1941739) (lf 15033417824) (lf 1261025489527685128)) (node (lf 15906250925) (lf 3375385) (lf 15906250925) (lf 15906250925)) (node (lf 139100905971885) (lf 83572547584016) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709085573265) (lf 109962437656616) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 22541666164743) (lf 123710025097375) (lf 12214517814) (lf 22541666164743)) (node (lf 53328528777233) (lf 141303419314353) (lf 53328528777233) (lf 53328528777233)) (node (lf 62126769446929) (lf 3522869) (lf 62126769446929) (lf 62126769446929)) (node (lf 1441187618913386528) (lf 109961363914776) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 7674638256168252850312) (lf 129757943210180) (lf 704579) (lf 7674638256168252850312)) (node (lf 319523) (lf 208915598770236) (lf 319523) (lf 319523)) (node (lf 12752183462) (lf 3318163) (lf 12752183462) (lf 12752183462)) (node (lf 56630687899719) (lf 138548935098396) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 47830433718279) (lf 136905372803303) (lf 15435874390) (lf 47830433718279)) (node (lf 10920940892388331929636) (lf 141303956119745) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115557187741) (lf 3252619) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906480325) (lf 13423108168) (lf 15906480325) (lf 15906480325))) (node (node (lf 87971199107208) (lf 68726792429645) (lf 138553766936676) (lf 87971199107208)) (node (lf 15906349229) (lf 3490073) (lf 15906349229) (lf 15906349229)) (node (lf 1564735) (lf 98965710602256) (lf 1564735) (lf 1564735)) (node (lf 14765555860) (lf 131952670539816) (lf 14765555860) (lf 14765555860))))))
set_option maxRecDepth 65536 in
private def p2496666 : Prog := (q (q (q (q (q (q (q (q (w 0x126617d83610689 0xd541a7c367069d 0xbc419e82028937 0xbc610d807705ee) (w 0xbde1a1836706c9 0x81c24ec225057a 0xb54218427f84fe 0xb7c21c449f85ae)) (q (w 0x3ca23ac49f08ea 0xc8a0c5c18b0322 0xb5c21d419186ce 0xdcc1a0449f892e) (w 0xc6e1b0831a8683 0xcf2250c49f0929 0xd2c1a4433d8682 0xd2611383290683))) (q (q (w 0x4c2251c1910631 0xc82176c2ed0632 0x15420b432186e6 0xc5c19f833886e7) (w 0x125219cc0eb03ae 0xd9c18c44a5854e 0x12a61f58004894f 0x67a190c32106e1)) (q (w 0xc5c07543718946 0x12ae02b8138862f 0x4bc18dc31b06d1 0x46c1b8813286d3) (w 0x91c15b44ad818e 0x12be251812e848f 0x12c6045801d0101 0x6460cd819106c9)))) (q (q (q (w 0xd9618c83670611 0xc9218dc31b0259 0x882259c30b06c2 0xeaa044c08903ce) (w 0x61c0ce41e7854e 0xd841984221812e 0x89c0e583450663 0x12d60138376868b)) (q (w 0xc2a25bc17701e5 0x59425b430b86c2 0x12de15383a082cb 0x4e225cc341044d) (w 0x5ec07944bb8296 0xbac174416782ce 0x64c07c80f282f7 0xba60a0813b0272))) (q (q (w 0x95c175c0c701bd 0x12fe17b8228897b 0x66a0c8c1910581 0x7bc11444a38946) (w 0x1306154841e8453 0x124a261c2ad0851 0x17417844c5854e 0xc06177830085e3)) (q (w 0x6a40d3816f0315 0x16403b44c7815a 0x132e0fa82268993 0x1da043c083010d) (w 0x11425d44cd8046 0xc4617783108977 0x133e0f7825b0395 0xbbc18f44d18052))))) (q (q (q (q (w 0xc5618a80ea85df 0x3ca18fc25908f5 0x58c079415d82ba 0xd6c1ac416382ea) (w 0x125c169849282eb 0xc641b382f886b3 0xd9e1a7832e8633 0x4e2269c11b0979)) (q (w 0xd6c19944d581f2 0x133c03c82fd0667 0x2741d844cf8052 0xc2406f44d7814e) (w 0xc361ad830c89b3 0x24c178435b85fa 0xbee1b082fa85e3 0xc640984361864a))) (q (q (w 0xf5a26ec07909b7 0xa9c20244df854e 0x138e153842e89c3 0x1da272c2ad07e5) (w 0x96407144e786c2 0xcf411344e9818e 0xd0c11342038406 0xfe410c8404867b)) (q (w 0x13b6153845889d7 0x105a277c4e107f1 0x13ce20684f1854e 0x105a27ac2a7092d) (w 0x128c09644f78432 0x5760b4815c8947 0x67a0b4c0f902f9 0x50227cc1570136)))) (q (q (q (w 0xd6c03c44fb80ce 0x13f6014825b01ca 0xad2001c00300d9 0xb6c159406d85be) (w 0x3bc0cb44ff84be 0x974126450181da 0x34426a80ce8a07 0x51c0be40038006)) (q (w 0xa4011838282fb 0x57c0b780f28a0b 0x3bc06781368a0f 0x142613182b681df) (w 0x69c0d4818d0a0d 0x143602a813a8a17 0x942287c27d057d 0x94606982870376))) (q (q (w 0x5a2288c25d056d 0x5a609d8139028e 0x6940d481250315 0xce019810e8317) (w 0x3ca087c0d9027d 0x20c0a445138312 0x5600a824c8107 0x20a4c1dd0461)) (q (w 0x36c0a1417b82f6 0x145e08e83848a2b 0x65a018c031007d 0x42409f403f828e) (w 0x5040838142828f 0xfe0a0803f020f 0xcaa0cbc4d50275 0x7cc14d432b865a)))))) (q (q (q (q (q (w 0x41c174803e83e7 0x6c09f41078272 0xcb610a822e85d3 0x33a26ac2a30949) (w 0xa4a07dc0c101f6 0x9dc142427984f2 0x33e06080ce84ef 0x342066c0c10199)) (q (w 0x2fc06b40d18182 0xa1613a828c81af 0x62a077c0f101dd 0xb9c00040f18166) (w 0xa3617180008317 0x3aa000c2e50001 0xcdc0eb40eb8626 0x75e19d81d68527))) (q (q (w 0xa32171c34b05fd 0xd8c075428d86c6 0xa4e1b1829281d7 0x2172c35f0609) (w 0xcfc0c5400186a6 0xb9e1f481d88317 0x1217fc3d90009 0x31c098430587de)) (q (w 0x8ee063823a8627 0x33a19bc0c70259 0xcda19dc13b032e 0x122c0ec4337894e) (w 0xd2e1a78238867f 0x31c13e831b057d 0x9dc07f82c8857f 0xb1c0ff81df01ff)))) (q (q (q (w 0x9f40f9431b8416 0x3fc163411f823e 0x7ce03482fe81ff 0x144a096c3710259) (w 0x6a40d28121024a 0xd7e0f781cc86a7 0x3ca07ec0fd04ed 0x89a092c1250242)) (q (w 0x67a167c299059e 0x2f406f43638236 0x3bc09240bd817e 0xd341ae82ce817f) (w 0x18c00082f481df 0x63c0a04063801a 0x10a40c783d6859f 0xf601a803c85eb))) (q (q (w 0x18a000c00105e5 0x1dc07280470096 0x11e188830100f2 0xa6a025c2a108d5) (w 0x7bc0e680e7046a 0x123c0ec40638052 0xc6015803085e7 0x119a1b8c18f0345)) (q (w 0x9f411b43e98096 0x8de0d58443088e 0xca018c0310951 0x40284033832a) (w 0x14613982388003 0x20f6c1ed0395 0xa403c40018086 0x32401080e68087))))) (q (q (q (q (w 0x1e400680008193 0x3605e80e500ee 0x2f603c835b01cd 0xc2006c0c90019) (w 0x12cc07240318156 0xcac0cd40c9833a 0x66e1b0807881cb 0xc860ce832105a1)) (q (w 0xada1b0c16b0955 0x33c09b444784be 0x12a60cd819c8917 0x122a259c35b01c5) (w 0xfe0a0803f0a02 0x642289c2d30569 0xc7a0c8c20902ae 0xd6c03b431f84b6))) (q (q (w 0xbec264814286b7 0x674064832501a6 0xcc40ba80628193 0x18e19283270616) (w 0x89a16ec2dd0569 0x146603c82fb8932 0x1362243c48703b1 0xac0e944d98696)) (q (w 0x15c001813a8057 0xfc0c38191076a 0xe235842f0796 0x4e201fc195021d) (w 0x13220b1c05702c6 0x5fc1b781410602 0x55c10481910582 0x34c2594191814e)))) (q (q (q (w 0x164062813f00ee 0x58c083813b032a 0xc0c883b500ae 0xf8c23180dd00de) (w 0x964014842f014e 0xe20f845d0896 0xfa4001851308d1 0x32001c46b0552)) (q (w 0x3bc1808311008e 0x18c0ce8183030e 0xc23281ef0236 0x112c014825908d6) (w 0x117421f83e10252 0x12aa001c42f014e 0xa9422f400d8296 0xc031c263008f))) (q (q (w 0xfa415b83e908d6 0x3be1f482dd0007 0xe140b580bf06e1 0x24c05283b50796) (w 0xf8c231808b013a 0x8241b083b4817f 0x8a4031844a820f 0xadc15e836d0682)) (q (w 0x9f406e846b017e 0x41c22e80ef08ca 0xad2031c3e90006 0x18c23480bf85ae) (w 0xe26083e90006 0x11aa031c1e504f1 0x72421e40038006 0x92a06ec1ad0356))))))) (q (q (q (q (q (q (w 0xb5415a40ef848e 0x64611581fe820f 0x520f2c1750531 0x8f406740158026) (w 0x1ec00880808453 0xaf625f82c2848f 0x51a077c0ef0491 0xba40a0410b8216)) (q (w 0x57c09284c6828f 0x4fc00d82fe82bf 0x974077401b8282 0x3c60af80f081df) (w 0xb2209fc155057d 0x84c165415f82e6 0x106c15484488583 0xba615384488587))) (q (q (w 0xae217fc2630561 0x97415842b985be 0x7241b3823686db 0x6ac0d6844304aa) (w 0x7fc16281388357 0x8de13d82c0835b 0x8b20a4c1490599 0x77416342cd843e)) (q (w 0x99613282b683bb 0xa0edc1db03b9 0x86c11241dd855a 0xb1e16982b2844b) (w 0x8b2174c2e9087d 0x1140974215842a 0xb1e12f82c6825f 0x7c60f88095044d)))) (q (q (q (w 0xd9e1f682a707c1 0xbc601481bf05e1 0x46601181190951 0xb2a1f0c02300f1) (w 0x8921f4c27b0296 0xbb418442258126 0x78e0f1823085db 0x47a0a4c20f0291)) (q (w 0xb54158411f84aa 0x4660518118841f 0x95628284b5073d 0xaf60f7827d0579) (w 0xd0a1f6c47903b1 0xad426a441b8696 0x87410d846a887f 0xf2c10c83d68887))) (q (q (w 0xa9c23344438886 0xa9c23b4479892a 0x4e222dc45b0953 0x27c1d644b380aa) (w 0x2541bc437b86f6 0x8ba1bcc37b011e 0xb8415a41e383c6 0xa361b3828c86f7)) (q (w 0x62a0bdc36702f5 0xd9c18b418b86ce 0xc561b38314862f 0xce2075c36701d5) (w 0xd9c000433986ce 0x31c13283f88003 0x128c22f80ef08ba 0x61c1688287012e))))) (q (q (q (q (w 0x119c15282a7043a 0xfe2150c2a1054e 0xdd2152c45d018e 0x25c0c382a101ca) (w 0x3960f78298812f 0x39a0bdc17b03ad 0x33412041d7818e 0x4b6063812c8533)) (q (w 0x67a150c0a70339 0xa9c231412b8256 0xc1e0c5830685a3 0x67a168c2d1091d) (w 0x1c000419b8336 0x1e01481cc8003 0x6060c28181062d 0x61600f805f00e9))) (q (q (w 0x38c073810101ad 0x40601180e681c7 0x9321b3c2970909 0x63c0d2437581b6) (w 0x45c0898314875b 0x113410883b2822f 0x33614080cc8423 0x59a079c2d101e5)) (q (w 0xb440ae416785a2 0xc56168850682bb 0x59222fc2d10a15 0xb441a9416585a2) (w 0x496168812486a7 0x58a0ecc2d103b1 0xb44078416385a2 0xa14089829a81e3)))) (q (q (q (w 0x46c14d4285852e 0x48c147803285a3 0x2b41dd403381b2 0x5ac1e04123886e) (w 0x5340a8831682d7 0x306060813a851f 0x4ee0ca819301e5 0x6260c6818901e5)) (q (w 0x3ca0c9c21f03b1 0xeb2043c13b010e 0x5940b4419582e6 0x87c19f41658272) (w 0x87e16b82b282d3 0x5020bdc1c102f5 0x19418241c18276 0xc6618c807280cb))) (q (q (w 0xcfe02e809100e5 0xe9e1cf82ff074d 0x140a13dc27b0475 0x140a044c10d0112) (w 0x42613c81c70212 0xf82086c0a50999 0x132c24c83ad814a 0x48c0ca43e1814a)) (q (w 0xee2091c3d10776 0xf9c1c483cf01e2 0x6ec069850281e3 0x39c1728116832b) (w 0x584092411781c6 0x63c0598353034e 0x21e0f480868167 0x9e2044c0d90111)))))) (q (q (q (q (q (w 0x21e09d8089010e 0x22611f80cd0485 0x51408880d301c1 0x98422a40cd8346) (w 0x20c07940d984be 0xa6407a82408107 0xdc01a82f281c3 0x2ac13b802d01ee)) (q (w 0xe40828126806b 0x7e401782830082 0xd616580ab006a 0x8e01180a30179) (w 0xb2c140813b0105 0x10600f80768073 0x20e05380290a31 0x66a055c0a7099d))) (q (q (w 0x71a079c0290136 0x9e4125824901b6 0x3de08a828e81b7 0xb42082c349033d) (w 0x3040b2411582ea 0xe60b380388183 0x37a092c2d505fd 0x59c164413b8616)) (q (w 0x1164134848082c3 0x10e021840082cb 0x59e05080a70721 0xc120cdc28b0641) (w 0xd6415841a380d6 0xaec13082a7092a 0x129c18941a7852a 0xa403c82f9038f)))) (q (q (q (w 0x1014240841703d3 0x10420fcc0a708b2 0x7e211fc3f104b2 0xb6415841f9854e) (w 0x1152120c477092a 0xa9c12042438562 0x84c01981608483 0x11b40f4840e8067)) (q (w 0x7e4120424987f6 0xa405384dc83f3 0x3b40b04241818e 0xf4c02c83bd0382) (w 0x10c19f80750136 0xb6410581c705f2 0x11f4014824108e6 0x97c06c84150802))) (q (q (w 0xfaa021c1a703f2 0x10e0f38043058e 0x10e02182c7084d 0xd41eb84db067d) (w 0x741c783c10426 0x2f4011814b02a6 0x95c08d84ad018e 0x29c0cc84930902)) (q (w 0x16c18c8130806b 0x6040cd831681b3 0xd2098c14d02a2 0x3dc0984035854e) (w 0xd601a84e081ef 0xc240ce81030979 0x62c14781c70646 0x36405e801f0042))))) (q (q (q (q (w 0x10c01a84f08263 0xa406380bc806b 0x116424082570236 0x66e15381618926) (w 0x7920d3c4e1014e 0x34c12782fd050e 0x7bc27e81bb00f2 0x8fc08d80ab0052)) (q (w 0x69c20983f10816 0xd602180a7006a 0x6040ce81c70645 0x11bc22084770316) (w 0x60625681510236 0x7f405c821501ed 0xe2c1de818b0416 0x4942448445092a))) (q (q (w 0x54c00f80210302 0x12b406c8023017a 0x60608d80c704ae 0x49625281250951) (w 0x69e248820f08e1 0x6ee22682d50485 0x6ec01482ed01cd 0x135408d8257018e)) (q (w 0x11f4107846c8377 0x69c09281ba8383 0x83c1fd41258382 0x83c20741a78802) (w 0xd40d38125082a 0x98c0cd40358086 0x46c0984125814e 0x11f424884ad018e)))) (q (q (q (w 0x94c0928489088a 0x20a092c4e1014e 0x98c20581ef09ee 0x49420a841307e2) (w 0x78c0ed8486824b 0xbe403c808b0462 0xa416a820b038e 0x4c623d845308e2)) (q (w 0x2e416a832d01ed 0x10f422684510316 0x8412a83b30422 0x5840a98029003e) (w 0x46c25680d9017a 0x3fa00fc0c70262 0xb54105823103b6 0x7e00f808b0952))) (q (q (w 0x2bc0f1814907d9 0x52c0a983cf0772 0xca40ce819f030e 0xfb2010c07905c6) (w 0x22c11881e303b6 0x840b040af8416 0xb541058029015e 0x46c00f846d089e)) (q (w 0x7e12982630262 0xfc0188283024d 0x5a40da802f03c2 0x26c11683d3077a) (w 0x82c0cc808b0122 0x8c1c5818103fa 0x124423980c70236 0x94c00f847d04e2)))))))) (q (q (q (q (q (q (q (w 0xb2200fc4e1024a 0xb8c194819f0296 0x86014811b00f2 0x8bc1e281db0325) (w 0x82c04580910462 0xb54105840b0042 0x104c1f8840f04c6 0xd4092801f082a)) (q (w 0x2c06b401f8086 0x54408180eb0606 0x7c0f3400b829a 0x861538428803f) (w 0x6dc044401f803e 0x13f2017c25d0047 0x46c05380ab032a 0xbc16384c509da))) (q (q (w 0xbc10784a8805f 0x138426a801f04ba 0xbe10c83aa803f 0xcf200fc01f03cd) (w 0xa9c24f4031838e 0x98c15880358576 0x7a4219403f803e 0x22610f8043885a)) (q (w 0xf1c1c082d30065 0x10dc1ee841909ae 0x22410f80a50126 0x16c0d983068067) (w 0x61403a835f01c6 0xa417c8309065e 0x2be06381c70113 0x10ac2168433063e)))) (q (q (q (w 0xcc10f8295048a 0xcc10f84088067 0x24c04e81228067 0x11ec21b82d703d2) (w 0xf2205cc453084a 0x1cc1c1805d0166 0xf7c0e382f9075a 0x86424040d783d2)) (q (w 0x1e4180834d044e 0x35c227802903de 0x2bc20e40d785ae 0x35c06cc2c30846) (w 0x2bc21940438086 0x2be129842b085a 0xf7c1e480b30705 0xcbc06e808881af))) (q (q (w 0x31c06b81ef038e 0x2bc06c82d701e2 0x10c04980a5013a 0xdfa021c2530172) (w 0x24c05283c50166 0xa40f784f70a32 0x1024205841305ae 0x97c02183db080e)) (q (w 0x7c122803f0066 0xaec23a82b08067 0x7ac0d98006807f 0x16c1818231051a) (w 0x1e403a80e30116 0xbe4184832f030a 0x82c01480c7038e 0x10ac218842d0866))))) (q (q (q (q (w 0x1132021c2bb08ea 0xf3202dc1070492 0x26404683870166 0x84c0af408987ca) (w 0x41c04483b7011b 0x78c0ed81d88113 0x224210820b0462 0x11d4021805b0116)) (q (w 0x41c20740438576 0xbfc01f82530086 0x91415d803308ea 0x12640394033803e) (w 0x10e10d805d044e 0x9402dc0b306f9 0xf6402185190786 0x16c1e1402589d6))) (q (q (w 0x7bc0128093014a 0xffc13183fb07ee 0xb5c16382b3020e 0x961ec83f307ea) (w 0x36c03180e10079 0xb60768281005a 0x1ac01c82910211 0xf1c109802d010e)) (q (w 0xe04045809309ae 0x127c10c83e10a32 0x106401481ef06da 0xaec216843707ba) (w 0x3bc011820f004a 0xb1c10f825d007e 0x7c012803304ba 0x5cc04f83908047)))) (q (q (q (w 0x63c05981a506ee 0xd4a012c08b072a 0x2541c8837702e6 0x22c0128393011e) (w 0xe940178031072a 0xea41d181ef04ba 0xb1c08383a70566 0xe5c1cd839d05ae)) (q (w 0x7c12280230732 0x8e15384a0803f 0x7e151801f09a9 0xab400f826509a9) (w 0x960dc81d8803f 0x7340e581b102f5 0xbe02f8040805b 0xc616a836d0635))) (q (q (w 0xca4019c12b01cd 0x1dc17e82e3061a 0x95c22740398236 0x1201ec31f08a6) (w 0x70c0e281b505ce 0xfe13181d303aa 0x93400a80c30009 0x98c01f81ff03a2)) (q (w 0xc61638030802b 0x540e783750009 0xe200ac26303fe 0xca01cc02904b6) (w 0x89a019c32b0622 0xcd41a684d10402 0x29c08d80390066 0xe612d802903de)))))) (q (q (q (q (q (w 0xe424f815f0875 0x11dc15d8265080a 0x84c00a84590062 0x1141f7804d0782) (w 0x541638492802b 0x130c153801f09aa 0xbec03b4015854e 0xa9c00a8416803f)) (q (w 0x46c082403f83ce 0x6240a0404183de 0x39c1b2813280b7 0x1fc03d801d008a) (w 0x135408384a8803b 0xeac178845880bf 0x9d41b3406387ae 0xa9c241407384e6))) (q (q (w 0x21e08e810080ff 0x22619b83e90475 0x23e16580fd0279 0x1fa01cc0390155) (w 0xb1c26a407f8556 0x8d4073409580fe 0x7bc08d835f05a2 0xc7c24084930133)) (q (w 0x27e0ba8333061a 0x5d4199830d0131 0x2ae0a9812c8133 0xb140ff82290a19) (w 0x2be02a84b302ee 0x2ce0a382a70609 0x27c03082fd00ed 0xfca04fc2a70852)))) (q (q (q (w 0x23a05cc4050306 0x5e40ff82c103be 0x27a047c21300ae 0xa9c22c83ab0052) (w 0x59c0bf80b30172 0x59c04f84e08167 0x27c01484e4813f 0x32204fc4ed03ce)) (q (w 0xd641d5811b0052 0x13840b3803d054e 0x23c059809f09da 0x27e03f82bb007e) (w 0xbac0e4825101c9 0x7bc184832f06aa 0x2cc1a780888167 0xd6424084170236))) (q (q (w 0x23c0ff81af054e 0x22615d821300a6 0x105a047c0af056d 0xf0408d80a10156) (w 0x22415383590902 0x1fc27082bb007a 0x25402f809f011e 0x17e27684d5087e)) (q (w 0xad402f803509a9 0x7bc039403589aa 0x82415e405f890a 0x6fc0f7820280ff) (w 0xfbc15383e28113 0x256063834a811f 0x27e053811b0179 0x4e2055c20d03fd))))) (q (q (q (q (w 0x23c00240af82ba 0x1dc00080788167 0x120c155846a8003 0x7dc0fd82f280ef) (w 0x2f615584828173 0x16403284430111 0x284241845900fa 0x11dc132826f01d2)) (q (w 0x12540838359056e 0x10ec15d846b0546 0xad40bc83c102da 0x65c11440658966) (w 0x19415a82b7035a 0x68411582e080cb 0xadc1828267048e 0x22611482b680fb))) (q (q (w 0xad4032807d0675 0x2240ff407d8966 0x1f625980f900fa 0xb8408f80bb071d) (w 0xd5415a81a10876 0x20413e8239069e 0x3a424984590966 0xadc129826d04de)) (q (w 0x125c03e80cb0902 0x105c062837300ca 0x1254132807680cb 0x206288849480fb) (w 0xc8a044c40503ba 0x10ec1b1827d0696 0x13fc16f84970926 0x31404484770062)))) (q (q (q (w 0x116412c81350296 0x20424084950a12 0xc624a82b5080a 0x20607c8233019d) (w 0x58c06081470609 0x1204077810b015e 0x10a409a83ef0102 0xc624a83ab0062)) (q (w 0x26c11480ab0781 0x20616f843b056e 0x29c04e816b0875 0x11dc04082b48113) (w 0xeac24a80310112 0xc603b813501f2 0x39a040c1a30285 0xa400f408986b6))) (q (q (w 0x2ae2238482803f 0x27c02182f50875 0x892057c02903de 0xbd413e82090836) (w 0x4ea060c43b0942 0xa84040832501a6 0x3040cc811b0a02 0x11640b282690916)) (q (w 0x12542148405015e 0xea057c17f04a6 0x2041c780130032 0x10ec03180fb0232) (w 0x99c14e829f04d6 0x2bc24982dd0156 0x15c0a383c102fe 0xadc09c8305008a))))))) (q (q (q (q (q (q (w 0x11ac1568429056a 0xc420283ab018a 0x125420b806500fa 0x27425583c08027) (w 0x1f401883ab0026 0x4e24a841700ca 0x7fc042823d01f5 0x26c1e0820d00ae)) (q (w 0x66045806d0876 0x3ec01280b90599 0x83402b81ff010a 0x28c1e083d7071e) (w 0x96045809b0122 0x6401282b90875 0x9606a84d88033 0x120a01dc0290111))) (q (q (w 0x594284827d004a 0x94c030803b08b2 0x1404134848a804b 0x34c014808108b2) (w 0xc9418580df01ce 0xc140a3817f033a 0xee129843b080a 0xec214802508d5)) (q (w 0xad416d84930236 0x10ec2028107092e 0xadc0368019018a 0x1f4018801308ee) (w 0x125420b80650756 0x6609083148027 0x4a4068851100ed 0x4e009807d092a)))) (q (q (q (w 0x6a2012c2a308d5 0x1e4073808b0222 0x4a018c3010622 0x91c0024013804a) (w 0x8a40c84025816e 0x140cb850d048e 0x4340fa82fa8077 0x641a94061814a)) (q (w 0x4003401988be 0x89a000c029005e 0x12a003c21d0126 0x1341da402f89aa) (w 0xd8a025c40d0742 0x1a428a406389ce 0xbe157802e80cb 0x262021c0930085))) (q (q (w 0x9640eb406984b2 0x1e627a846880ef 0xaa03ec18f09f5 0x6f40f6402b838a) (w 0x2840ab807e8103 0x216223837a80ff 0x7e049821b003d 0x24622e82a70901)) (q (w 0x4da049c2a708c9 0xcc400040138026 0x1a416882fd06ae 0xc05381ef00fe) (w 0x4a4014827d04ae 0x45c00784d08003 0x95c184832f09d2 0xbfa007c0c70052))))) (q (q (q (q (w 0x8420f409985be 0xd4415382848043 0x6f41a3829302ea 0xa40f78345044e) (w 0xee02a803a8137 0xadc01d84b70755 0xee132808f056a 0x56c1d880530049)) (q (w 0xb7c1fa839d057e 0x7cc03d4025856a 0x47c1be80bb025e 0xdbc1b582ef02ea) (w 0xe5c28483f70a1e 0x13cc012813f02aa 0x994010808f0076 0x9e0138076804b))) (q (q (w 0x9401dc5110121 0xae0fe802a804b 0x156048813f09dd 0x1ee02a806d0865) (w 0xa421682630055 0xe040598009022e 0x53c04a8309010e 0x95c13e8245057e)) (q (w 0x15421a807b018e 0x1b42888265004a 0x2403683f48013 0x26132851100aa) (w 0x13cc015c0570675 0x2613285110012 0x15603684e30875 0x1ac280817d0915)))) (q (q (q (w 0x15e05981470a2a 0x144402a81990576 0x156010800904ca 0x1341fe83690a1d) (w 0x13e2035c3af02b6 0x264219811b095e 0x1340ad82bf089e 0x2641d8407b89e6)) (q (w 0x1ec1dc83b3027e 0x4fc1d8407b89e6 0x46c07940878772 0x10ca04cc15b009a) (w 0x21c0ad8099057e 0x1444035807b00da 0x13cc004802504ca 0x41c03c400980aa))) (q (q (w 0x24c24940098012 0xae0158056804b 0x2ca004c0090049 0x634087405580ca) (w 0x89c100806280af 0x7bc01480390682 0xd8c227845d0652 0x18e053813f02aa)) (q (w 0x2241008347044d 0x7bc014803900d2 0x11fc2348457018e 0xe603180a70236) (w 0xd8c14d814b046d 0xcc025832706ba 0x7bc014809f00d2 0xfc22582a508ba)))))) (q (q (q (q (q (w 0x13cc08d80a70072 0x53c04a800e8067 0xb2007c2bf04fa 0x2c073402d8102) (w 0xc241b1819d09a6 0x46c12b80c70646 0x7e02e801e8017 0x3c039849b00a1)) (q (w 0x940f780c7048a 0xe340118018801f 0xb410b80610033 0x124027848d0052) (w 0x10e402683bf015a 0xb60f7801f07aa 0xcd4180810d0031 0x1341df80ad005a))) (q (q (w 0x7bc00f83d50872 0xb626d80748033 0x4a400a81ab0032 0xa40f780c700de) (w 0xa4063802c8033 0xb4046804a805b 0x64217846905ae 0x3c010808f055e)) (q (w 0x4a403780330076 0x144401e8265004a 0x12c16b808c8033 0xc3a016c42f08d2) (w 0x125c06682190972 0x16c0c780ad02de 0x7c21c83bf07aa 0x134038802d002a)))) (q (q (q (w 0x1bc01e8129011e 0x13a2016c0590052 0xc4c069831d061a 0x10e41ea818f028a) (w 0x1bc0948015003e 0xf2a00ac0590052 0xc41a68007059e 0x16c16b817108d6)) (q (w 0xb400a842f08d2 0x84047801900b2 0x3c01481ef018e 0x4a403780330076) (w 0x144401e8265004a 0x3e276844a800f 0x12c403b4007800e 0x2e08d83090016))) (q (q (w 0x54c1e580a90769 0x22c08d83630442 0xe141858026802b 0x7400a80b1064a) (w 0x31c04b83cb00ce 0x6bc13d40158236 0x2c0ff82c1069e 0x54c1da80530426)) (q (w 0x10bc23580150296 0x21401a84610742 0x24007803d048a 0x1c012851104ca) (w 0x91c059400b8042 0xb8200ac053016a 0x2c22e82b5006a 0x2e28882650012))))) (q (q (q (q (w 0xd5400a85170535 0xafc0ad8095076a 0xe8405f846904fa 0xe3c00a83c08033) (w 0x81408983390512 0x17c14d8297040e 0xd0c1aa81f10446 0x56413e81ef012a)) (q (w 0x79c15f815b029e 0x7bc00c821b05d2 0x66401182b4802b 0x7bc00c8015055e) (w 0xa9c03e83aa802b 0xf400c801509be 0x84003800f03de 0x24400580250a22))) (q (q (w 0x143a003c5090a22 0x7bc275822705ee 0x99400384ee8017 0x2c00683ae800f) (w 0xd41fb840300fe 0x29c1fc83fd0a12 0x14241fb400b872e 0x63c1e1804303de)) (q (w 0xfd419d80450036 0xfe402a83970016 0x57415380128017 0x81404d400d80ae) (w 0x9f410c849d04fe 0x10cc21a843b0872 0x102007c42b085a 0x4e0f780830976)))) (q (q (q (w 0x12042248001092d 0x3c27680130432 0xf40478245001a 0xe72000c509006a) (w 0x89c0068347022a 0xeac0f7827d0432 0x41cf83a500f2 0x142401a803d011e)) (q (w 0xdc401b83788003 0x3d428a8011002e 0x122c09b80b301f6 0x22c02b836102ba) (w 0xd402a80010056 0x6284800b011e 0xc1d080650009 0x13cc005808f0002))) (q (w 0x841328511000e 0x111c004845b004a 0xaa423582ad0003 0x11ac02380018002) (w 0xabc153800388ce 0xabc0018001017a 0x2f08f2 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2496666 : (runProg 5 (evenMask 217) (s2496666,get4 s2496666 0) p2496666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h66 h92 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2496666 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2188,Z4031,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z617 u92 92) u108 108),Z2797,(R Z4147 u127 127),(R (R Z617 u92 92) u108 108)⟩,⟨(R u21 Z1130 21),Z3439,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1557,Z3903,Z1557,Z1557⟩⟩,⟨⟨Z155,(R (R (R Z2429 u107 107) u109 109) u127 127),Z4056,Z155⟩,⟨Z793,(R u59 (R u57 Z3000 57) 59),Z793,Z793⟩,⟨Z1216,Z3614,Z1216,Z1216⟩,⟨Z1648,(R Z3930 u107 107),Z1648,Z1648⟩⟩,⟨⟨Z405,(R (R Z2589 u113 113) u122 122),Z4085,Z405⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3758,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z1774,(R Z3960 u127 127),Z1774,Z1774⟩⟩,⟨⟨Z522,Z2679,(R Z4127 u107 107),Z522⟩,⟨Z1012,(R Z3314 u127 127),Z1012,Z1012⟩,⟨Z1530,Z3861,Z1530,Z1530⟩,⟨Z1957,(R Z3997 u107 107),Z1957,Z1957⟩⟩⟩,⟨⟨⟨Z88,Z2345,Z4035,Z88⟩,⟨Z775,Z2814,Z4156,Z775⟩,⟨(R u85 Z1168 85),Z3509,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1580,Z3910,Z1580,Z1580⟩⟩,⟨⟨Z161,(R (R Z2461 u44 44) u64 64),(R Z4064 u127 127),Z161⟩,⟨Z804,(R u59 (R u57 Z3012 57) 59),Z804,Z804⟩,⟨Z1288,Z3618,Z1288,Z1288⟩,⟨(R Z1658 u92 92),Z3936,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨Z462,(R (R Z2641 u113 113) u123 123),(R Z4101 u127 127),Z462⟩,⟨Z899,(R (R Z3207 u122 122) u125 125),Z899,Z899⟩,⟨(R (R Z1496 u89 89) u125 125),Z3762,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z1839 u44 44),Z3969,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z546,Z2687,(R Z4131 u107 107),Z546⟩,⟨Z1031,Z3327,Z1031,Z1031⟩,⟨Z1537,Z3876,Z1537,Z1537⟩,⟨(R u101 Z1998 101),Z4008,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2371,Z4042,(R u65 Z116 65)⟩,⟨Z783,Z2851,Z4162,Z783⟩,⟨Z1182,Z3515,Z1182,Z1182⟩,⟨Z1587,Z3918,Z1587,Z1587⟩⟩,⟨⟨Z331,(R Z2487 u108 108),Z4070,Z331⟩,⟨Z808,(R (R (R Z3099 u108 108) u122 122) u123 123),Z808,Z808⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3654,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1724,Z3946,Z1724,Z1724⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z2646 u113 113) u123 123),Z4108,(R Z484 u42 42)⟩,⟨(R Z933 u66 66),(R (R Z3235 u61 61) u64 64),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1511,Z3820,Z1511,Z1511⟩,⟨Z1848,Z3977,Z1848,Z1848⟩⟩,⟨⟨Z566,Z2699,Z4137,Z566⟩,⟨(R u85 Z1069 85),Z3341,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1541,Z3880,Z1541,Z1541⟩,⟨Z2029,Z4017,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2388,Z4050,(R u65 Z126 65)⟩,⟨Z788,(R Z2884 u64 64),Z788,Z788⟩,⟨Z1199,Z3564,Z1199,Z1199⟩,⟨Z1606,Z3923,Z1606,Z1606⟩⟩,⟨⟨Z401,(R (R Z2563 u49 49) u58 58),Z4077,Z401⟩,⟨Z818,(R (R (R Z3103 u92 92) u108 108) u123 123),Z818,Z818⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3668,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u106 Z1755 106),Z3953,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z512,Z2663,(R Z4113 u127 127),Z512⟩,⟨Z980,Z3304,Z980,Z980⟩,⟨Z1518,Z3829,Z1518,Z1518⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3982,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u101 (R u85 Z2742 85) 101),Z4143,(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1107 85),Z3433,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1545,Z3896,Z1545,Z1545⟩,⟨Z2050,(R Z4024 u107 107),Z2050,Z2050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2192 u41 41) u44 44),Z4032,(R u65 Z26 65)⟩,⟨Z647,Z2799,(R Z4153 u127 127),Z647⟩,⟨(R u21 Z1140 21),Z3500,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1560,Z3906,Z1560,Z1560⟩⟩,⟨⟨Z158,(R (R Z2456 u44 44) u64 64),Z4057,Z158⟩,⟨Z794,(R u59 (R u57 Z3002 57) 59),Z794,Z794⟩,⟨Z1218,Z3615,Z1218,Z1218⟩,⟨(R Z1653 u92 92),Z3931,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2591 u113 113) u122 122),Z4087,(R u1 Z408 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z3184 u58 58) u64 64),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3759,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z1797,Z3963,Z1797,Z1797⟩⟩,⟨⟨Z538,Z2681,(R Z4128 u107 107),Z538⟩,⟨(R Z1013 u28 28),Z3319,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1532,Z3868,Z1532,Z1532⟩,⟨(R u101 Z1986 101),(R Z3998 u107 107),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u106 Z2367 106),Z4038,(R u1 Z91 1)⟩,⟨Z777,Z2815,Z4157,Z777⟩,⟨(R u85 Z1170 85),Z3510,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1582,Z3915,Z1582,Z1582⟩⟩,⟨⟨Z174,Z2477,Z4065,Z174⟩,⟨Z805,(R u59 (R u57 Z3013 57) 59),Z805,Z805⟩,⟨Z1305,Z3619,Z1305,Z1305⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3939 u127 127),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z470,(R (R Z2642 u113 113) u123 123),(R Z4104 u107 107),Z470⟩,⟨Z924,(R (R Z3209 u122 122) u125 125),Z924,Z924⟩,⟨Z1500,Z3763,Z1500,Z1500⟩,⟨(R Z1843 u44 44),(R Z3971 u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z555,Z2690,(R (R Z4132 u107 107) u127 127),Z555⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3328,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1538,Z3877,Z1538,Z1538⟩,⟨Z2011,Z4012,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u106 Z2374 106),Z4046,(R u65 Z117 65)⟩,⟨Z784,(R Z2856 u127 127),(R Z4164 u127 127),Z784⟩,⟨Z1189,Z3519,Z1189,Z1189⟩,⟨Z1591,Z3919,Z1591,Z1591⟩⟩,⟨⟨Z334,Z2541,Z4071,Z334⟩,⟨Z811,(R (R (R Z3100 u92 92) u122 122) u123 123),Z811,Z811⟩,⟨(R (R Z1314 u28 28) u58 58),Z3656,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1728,Z3949,Z1728,Z1728⟩⟩,⟨⟨(R u106 Z498 106),Z2647,Z4110,(R u106 Z498 106)⟩,⟨Z936,Z3301,Z936,Z936⟩,⟨Z1512,Z3823,Z1512,Z1512⟩,⟨(R Z1869 u108 108),Z3978,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R u37 (R u21 Z2710 21) 37),Z4138,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3417,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1542,Z3881,Z1542,Z1542⟩,⟨Z2030,Z4018,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2389,Z4051,(R u65 Z128 65)⟩,⟨Z789,(R Z2885 u64 64),Z789,Z789⟩,⟨Z1200,Z3566,Z1200,Z1200⟩,⟨(R (R Z1629 u28 28) u64 64),Z3924,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z402,(R Z2567 u58 58),(R Z4078 u127 127),Z402⟩,⟨Z821,Z3158,Z821,Z821⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3670,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z1765,Z3957,Z1765,Z1765⟩⟩,⟨⟨Z516,Z2666,(R Z4124 u107 107),Z516⟩,⟨Z982,Z3307,Z982,Z982⟩,⟨Z1519,Z3830,Z1519,Z1519⟩,⟨(R u101 Z1933 101),Z3984,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z2753,Z4144,(R (R Z614 u92 92) u108 108)⟩,⟨(R u85 Z1108 85),Z3434,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1546,Z3897,Z1546,Z1546⟩,⟨Z2052,Z4025,Z2052,Z2052⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z2332,(R Z4033 u127 127),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z723,Z2802,Z4154,Z723⟩,⟨(R u85 Z1158 85),Z3501,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1562,(R Z3908 u107 107),Z1562,Z1562⟩⟩,⟨⟨Z159,(R (R Z2458 u44 44) u64 64),Z4061,Z159⟩,⟨Z795,(R u59 (R u57 Z3010 57) 59),Z795,Z795⟩,⟨Z1222,Z3616,Z1222,Z1222⟩,⟨(R Z1655 u92 92),Z3932,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨Z459,Z2594,Z4097,Z459⟩,⟨Z883,Z3200,Z883,Z883⟩,⟨(R (R Z1392 u92 92) u123 123),Z3760,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z1801,Z3964,Z1801,Z1801⟩⟩,⟨⟨Z543,Z2682,(R Z4129 u107 107),Z543⟩,⟨(R Z1014 u28 28),Z3323,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1533,Z3874,Z1533,Z1533⟩,⟨(R u101 Z1987 101),Z4000,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u106 Z2368 106),(R Z4040 u107 107),(R u1 Z102 1)⟩,⟨Z778,Z2832,Z4158,Z778⟩,⟨(R u85 Z1171 85),Z3512,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1584,Z3916,Z1584,Z1584⟩⟩,⟨⟨Z287,(R Z2483 u108 108),Z4067,Z287⟩,⟨Z806,(R u59 (R u57 Z3015 57) 59),Z806,Z806⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3620,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3940,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z471,(R (R Z2644 u113 113) u123 123),Z4105,Z471⟩,⟨(R Z930 u66 66),(R Z3210 u122 122),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1501,Z3764,Z1501,Z1501⟩,⟨(R Z1844 u44 44),Z3972,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z2691,Z4133,(R (R Z560 u73 73) u107 107)⟩,⟨(R u85 Z1060 85),Z3331,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1539,Z3878,Z1539,Z1539⟩,⟨Z2016,(R Z4015 u127 127),Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2382,Z4047,(R u65 Z118 65)⟩,⟨Z786,Z2859,(R Z4166 u127 127),Z786⟩,⟨Z1191,Z3521,Z1191,Z1191⟩,⟨Z1596,Z3921,Z1596,Z1596⟩⟩,⟨⟨Z335,Z2560,Z4073,Z335⟩,⟨Z814,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z814,Z814⟩,⟨Z1331,Z3660,Z1331,Z1331⟩,⟨(R u106 Z1749 106),(R Z3951 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨(R u106 Z501 106),Z2659,Z4111,(R u106 Z501 106)⟩,⟨Z945,Z3302,Z945,Z945⟩,⟨Z1513,Z3827,Z1513,Z1513⟩,⟨(R Z1870 u108 108),Z3979,(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R u37 (R u21 Z2716 21) 37),Z4139,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1103 85),Z3427,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1543,Z3886,Z1543,Z1543⟩,⟨Z2031,Z4019,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z141,Z2392,Z4053,Z141⟩,⟨Z790,Z2902,Z790,Z790⟩,⟨Z1201,Z3568,Z1201,Z1201⟩,⟨(R (R Z1631 u28 28) u64 64),Z3925,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z403,Z2583,Z4079,Z403⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3716,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1770,Z3958,Z1770,Z1770⟩⟩,⟨⟨Z519,Z2675,(R Z4125 u107 107),Z519⟩,⟨Z989,Z3308,Z989,Z989⟩,⟨Z1527,Z3832,Z1527,Z1527⟩,⟨(R u101 Z1934 101),Z3988,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z2764,Z4145,(R (R Z615 u92 92) u108 108)⟩,⟨(R u85 Z1109 85),Z3436,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1550,Z3900,Z1550,Z1550⟩,⟨Z2055,Z4026,Z2055,Z2055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2343,Z4034,(R u1 Z44 1)⟩,⟨Z773,Z2806,Z4155,Z773⟩,⟨(R u85 Z1166 85),Z3505,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1563,Z3909,Z1563,Z1563⟩⟩,⟨⟨Z160,(R (R Z2460 u44 44) u64 64),Z4062,Z160⟩,⟨Z796,(R u59 (R u57 Z3011 57) 59),Z796,Z796⟩,⟨Z1230,Z3617,Z1230,Z1230⟩,⟨(R Z1657 u92 92),Z3933,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z460,Z2630,Z4099,Z460⟩,⟨Z898,(R (R Z3205 u122 122) u125 125),Z898,Z898⟩,⟨(R u85 Z1475 85),Z3761,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3966,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩,⟨⟨Z544,Z2684,(R Z4130 u107 107),Z544⟩,⟨(R Z1015 u28 28),Z3325,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1536,Z3875,Z1536,Z1536⟩,⟨(R u101 Z1995 101),Z4002,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2369,Z4041,(R u1 Z104 1)⟩,⟨Z781,Z2839,(R Z4161 u127 127),Z781⟩,⟨Z1180,Z3514,Z1180,Z1180⟩,⟨Z1585,(R Z3917 u127 127),Z1585,Z1585⟩⟩,⟨⟨Z288,(R Z2484 u108 108),(R Z4069 u107 107),Z288⟩,⟨Z807,Z3052,Z807,Z807⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3653,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1712,Z3943,Z1712,Z1712⟩⟩,⟨⟨Z473,(R Z2645 u123 123),Z4106,Z473⟩,⟨(R Z932 u66 66),Z3231,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1507,Z3776,Z1507,Z1507⟩,⟨Z1845,Z3973,Z1845,Z1845⟩⟩,⟨⟨Z565,Z2693,Z4135,Z565⟩,⟨(R u85 Z1062 85),Z3339,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1540,Z3879,Z1540,Z1540⟩,⟨Z2028,(R Z4016 u127 127),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2383,(R Z4049 u127 127),(R u65 Z125 65)⟩,⟨Z787,(R Z2880 u64 64),(R Z4167 u127 127),Z787⟩,⟨Z1195,Z3524,Z1195,Z1195⟩,⟨(R Z1603 u127 127),Z3922,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨Z400,(R (R Z2562 u49 49) u58 58),Z4075,Z400⟩,⟨Z816,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z816,Z816⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3663,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u106 Z1752 106),Z3952,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨(R u106 Z504 106),Z2660,Z4112,(R u106 Z504 106)⟩,⟨Z962,Z3303,Z962,Z962⟩,⟨Z1516,Z3828,Z1516,Z1516⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3980 u127 127),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R u101 (R u85 Z2736 85) 101),(R Z4140 u127 127),(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1106 85),Z3432,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1544,Z3895,Z1544,Z1544⟩,⟨Z2046,Z4022,Z2046,Z2046⟩⟩⟩,⟨⟨⟨Z149,Z2417,(R Z4055 u107 107),Z149⟩,⟨Z792,Z2903,Z792,Z792⟩,⟨Z1202,Z3570,Z1202,Z1202⟩,⟨(R (R Z1632 u28 28) u64 64),Z3928,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z404,(R (R Z2588 u113 113) u122 122),(R Z4083 u107 107),Z404⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3756,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z1773,Z3959,Z1773,Z1773⟩⟩,⟨⟨Z521,Z2678,(R Z4126 u107 107),Z521⟩,⟨(R Z1011 u28 28),Z3309,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1529,Z3854,Z1529,Z1529⟩,⟨(R u101 Z1937 101),Z3994,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z2770,Z4146,(R (R Z616 u92 92) u108 108)⟩,⟨(R u85 Z1111 85),Z3437,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1553,Z3901,Z1553,Z1553⟩,⟨(R (R (R u106 Z2169 106) u108 108) u122 122),Z4030,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2496666 ok2496666)
